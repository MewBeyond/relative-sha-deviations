import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`Relative).isPrefixOf n || n == `Conventions

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  let root := System.FilePath.mk dir
  let files ← (root / "Relative").readDir
  let mut entries : Array (Name × System.FilePath) := #[]
  for fn in (files.qsort fun a b => a.fileName < b.fileName) do
    unless fn.path.extension == some "olean" do continue
    let mod := ("Relative." ++ fn.fileName.dropRight 6).toName
    entries := entries.push (mod, fn.path)
  entries := entries.push (`Conventions, root / "Conventions.olean")
  for (mod, path) in entries do
    modules := modules.insert mod
    let (data, _) ← readModuleData path
    for dep in data.imports do
      if localModule dep.module then
        required := required.insert dep.module
      else if !libs.any (fun i => i.module == dep.module) then
        libs := libs.push dep
    for c in data.constants do
      match c with
      | .thmInfo _ => proofs := proofs+1
      | .defnInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
      if let some prev := decls[c.name]? then
        let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
        let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
        unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
          throw <| IO.userError s!"inconsistent theorems {c.name}"
        repeats := repeats+1
        continue
      decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  unless modules.toList.length == 210 do throw <| IO.userError "module count mismatch"
  for key in [`Relative.pair, `Relative.bump, `Relative.total,
      `Relative.coeff, `Relative.Pool, `Relative.Pool.sets,
      `Relative.Pool.fresh, `Relative.Pool.avail, `Relative.Pool.count,
      `Relative.Pool.fibre, `Relative.Pool.batch, `Relative.Pool.next,
      `Relative.Pool.weight, `Relative.Pool.rates, `Relative.Pool.mass,
      `Relative.Pool.cost, `Relative.Pool.blocked, `Relative.Pool.scatter,
      `Relative.Pool.light, `Relative.Euler.mass, `Relative.charge,
      `Relative.harm, `Relative.Euler.box, `Relative.Euler.tally,
      `Relative.Cohomology.v, `Relative.Cohomology.tor, `Relative.lastSet,
      `Relative.shell, `Relative.Completion.Bump, `Relative.Completion.smooth,
      `Relative.Completion.rough, `Relative.Scale.C₀, `Relative.Scale.c₀,
      `Relative.Scale.cut, `Relative.Scale.ratio, `Relative.Scale.Range,
      `Relative.Scale.Large, `Relative.Completion.atMost, `Relative.Completion.Gap,
      `Relative.Letters, `Relative.Letters.pool, `Relative.Letters.sumVal,
      `Relative.Letters.feasible, `Relative.Letters.aim, `Relative.Letters.small,
      `Relative.Letters.big, `Relative.Letters.tiny, `Relative.Letters.excess,
      `Relative.Letters.regular, `Relative.Completion.Classes, `Relative.Completion.Classes.d,
      `Relative.Completion.Classes.R, `Relative.Letters.boost, `Relative.Completion.diff,
      `Relative.Completion.band, `Relative.star, `Relative.Letters.bad,
      `Relative.Letters.Shells, `Relative.Letters.PrimeModel, `Relative.Letters.PrimeLaws] do
    unless decls.contains key do throw <| IO.userError s!"missing definition {key}"
  for key in [`Relative.Pool.only, `Relative.Letters.seeds, `Relative.Letters.last,
      `Relative.Letters.grown, `Relative.Letters.initial, `Relative.Letters.sectionAt,
      `Relative.Letters.largest, `Relative.Letters.marked, `Relative.Letters.residue,
      `Relative.Letters.part, `Relative.Letters.permitted, `Relative.Letters.drop,
      `Relative.Letters.Reserve, `Relative.l1, `Relative.pairMap,
      `Relative.project, `Relative.grid, `Relative.Sheet,
      `Relative.Sheet.CFT, `Relative.Sheet.good, `Relative.Sheet.other,
      `Relative.Sheet.raised, `Relative.Near, `Relative.localTilt,
      `Relative.Envelope, `Relative.Sheet.close, `Relative.Cohomology.onTor,
      `Relative.Cohomology.sel, `Relative.Cohomology.selIn, `Relative.Cohomology.selOut,
      `Relative.Cohomology.selMap, `Relative.Cohomology.liftOf, `Relative.Cohomology.remainder,
      `Relative.Comparison, `Relative.Cohomology.Ab, `Relative.Cohomology.Place,
      `Relative.Cohomology.Place.loose, `Relative.Cohomology.Descent, `Relative.Cohomology.Descent.baseIn,
      `Relative.Cohomology.Descent.F, `Relative.Cohomology.Descent.H, `Relative.Cohomology.Descent.deltaAll,
      `Relative.Cohomology.Descent.d, `Relative.Cohomology.Descent.Z, `Relative.Cohomology.Descent.U,
      `Relative.Cohomology.Descent.fC, `Relative.Cohomology.Descent.hC, `Relative.Cohomology.Descent.sA,
      `Relative.Cohomology.Descent.sC, `Relative.Cohomology.Descent.Laws, `Relative.Cohomology.Perfect,
      `Relative.Cohomology.Descent.Dual, `Relative.Cohomology.Descent.Dual.Square, `Relative.Cohomology.phi,
      `Relative.Cohomology.reversePhi, `Relative.Panel, `Relative.Panel.scale,
      `Relative.Panel.price, `Relative.Panel.cost, `Relative.Panel.capacity] do
    unless decls.contains key do throw <| IO.userError s!"missing definition {key}"
  for key in [`Relative.Panel.width, `Relative.Panel.Valid, `Relative.Sheet.Inputs,
      `Relative.Census, `Relative.Census.labels, `Relative.Census.Generators,
      `Relative.Census.measure, `Relative.Pois.atom, `Relative.Pois.mass,
      `Relative.Cohomology.Descent.NormPlace, `Relative.Cohomology.Descent.Isogeny, `Relative.Cohomology.Descent.Isogeny.phiSel,
      `Relative.Cohomology.Descent.Isogeny.D, `Relative.Cohomology.Descent.Isogeny.k, `Relative.Cohomology.Descent.Isogeny.hA,
      `Relative.Cohomology.Descent.Isogeny.Y, `Relative.Cohomology.Descent.Isogeny.Kummer, `Relative.Cohomology.Descent.Isogeny.Laws,
      `Relative.Pois.previous, `Relative.Stirling.error, `Relative.Stirling.allowance,
      `Relative.Stirling.limit, `Relative.avg, `Relative.flag,
      `Relative.freq, `Relative.expo, `Relative.moment,
      `Relative.logMoment, `Relative.markedSum, `Relative.entropy,
      `Relative.Letters.PrimeSums, `Relative.test, `Relative.tilt,
      `Relative.lap, `Relative.centre, `Relative.Pois.Band,
      `Relative.Pois.floorMass, `Relative.Letters.Distribution, `Relative.Letters.Moving,
      `Relative.Cohomology.Descent.Two, `Relative.Cohomology.Descent.Two.Laws, `Relative.Cohomology.Descent.Observable,
      `Relative.Cohomology.Descent.budget, `Relative.Supported, `Relative.Spanning,
      `Relative.extend, `Relative.Room, `Relative.dimension,
      `Relative.Pivot, `Relative.width, `Relative.Letters.Fixed,
      `Relative.Letters.Growing, `Relative.Letters.PrimeInput, `Relative.Sheet.Arithmetic,
      `Relative.Pivot.free, `Relative.Pivot.choices, `Relative.Pivot.seeds,
      `Relative.weight, `Relative.prefLo, `Relative.prefHi] do
    unless decls.contains key do throw <| IO.userError s!"missing definition {key}"
  for key in [`Relative.Pivot.erase, `Relative.Pivot.boxes, `Relative.logCost,
      `Relative.Pivot.budget, `Relative.Pattern.factor, `Relative.Census.Source,
      `Relative.Pivot.high, `Relative.Pivot.low, `Relative.axis,
      `Relative.dirs, `Relative.Smith.Quotients, `Relative.Smith.Quotients.index,
      `Relative.Smith.Quotients.IntegerMoments, `Relative.Smith.Quotients.Favored, `Relative.Smith.order,
      `Relative.Smith.mult, `Relative.Slice, `Relative.Smith.Height,
      `Relative.Smooth, `Relative.Dual, `Relative.horizon,
      `Relative.Drift, `Relative.Mertens, `Relative.Completion.Relations,
      `Relative.Completion.Relations.bound, `Relative.Completion.Relations.relative, `Relative.Completion.Relations.absolute,
      `Relative.Smith.radius, `Relative.Letters.BadSet, `Relative.Smith.front,
      `Relative.PrimeRates, `Relative.classRate, `Relative.penalized,
      `Relative.Frobenius, `Relative.Frobenius.k, `Relative.Frobenius.L,
      `Relative.Frobenius.B, `Relative.Frobenius.cols, `Relative.Frobenius.u,
      `Relative.Frobenius.α, `Relative.Frobenius.μ, `Relative.Frobenius.A,
      `Relative.Kind, `Relative.Reading, `Relative.Sheet.Groups,
      `Relative.Smith.cost, `Relative.Letters.Sourcing, `Relative.cov,
      `Relative.quadratic, `Relative.Family, `Relative.Family.plus,
      `Relative.Family.T, `Relative.Family.Z, `Relative.Family.b,
      `Relative.Family.j, `Relative.Family.g, `Relative.Family.w,
      `Relative.Family.full, `Relative.Family.a, `Relative.Family.K] do
    unless decls.contains key do throw <| IO.userError s!"missing definition {key}"
  for key in [`Relative.Family.Λ, `Relative.Family.price, `Relative.Trial,
      `Relative.Trial.prob, `Relative.Trial.logZ, `Relative.Trial.logScale,
      `Relative.Trial.Limits, `Relative.Trial.Principle, `Relative.RankMoments,
      `Relative.Smith.Record, `Relative.Smith.Record.base, `Relative.Smith.Record.top,
      `Relative.Smith.Record.cost, `Relative.Smith.Record.span, `Relative.Smith.Record.Input,
      `Relative.Trial.likelihood, `Relative.Trial.under, `Relative.translate,
      `Relative.Constants, `Relative.Constants.U, `Relative.Constants.H₀,
      `Relative.Constants.lowerBound, `Relative.Constants.upperBound, `Relative.Family.E,
      `Relative.Family.factor, `Relative.Family.drift, `Relative.Family.panel,
      `Relative.GaussianRate, `Relative.Entropic.raw, `Relative.Entropic.score,
      `Relative.Family.Prescription, `Relative.loss, `Relative.Symmetric.On,
      `Relative.Symmetric.restriction, `Relative.Symmetric.reduce, `Relative.Symmetric.shadow,
      `Relative.Symmetric.proj, `Relative.Symmetric.inverse, `Relative.Moderate,
      `Relative.Family.usable, `Relative.Family.Marks, `Relative.Symmetric.Penrose,
      `Relative.pseudo, `Relative.PoissonRate, `Relative.Family.BoundedFibres,
      `Relative.Family.Threshold, `Relative.Trial.outlier, `Relative.Trial.Equivalent,
      `Relative.Family.Allowed, `Relative.Family.Segment, `Relative.Family.PrimeTable,
      `Relative.Idele.lifts, `Relative.Idele.residual, `Relative.Idele.diff,
      `Relative.Idele.fibre, `Relative.sample, `Relative.large,
      `Relative.moderate, `Relative.Family.Trim, `Relative.ballTest] do
    unless decls.contains key do throw <| IO.userError s!"missing definition {key}"
  for key in [`Relative.windowLo, `Relative.windowHi, `Relative.windowRate,
      `Relative.amplitude, `Relative.cubicCost, `Relative.firstCost,
      `Relative.secondCost, `Relative.line, `Relative.along,
      `Relative.SmallAt, `Relative.Sheet.Presentation, `Relative.Sheet.Presentation.target,
      `Relative.Sheet.Presentation.cell, `Relative.Sheet.Presentation.toLift, `Relative.Directed,
      `Relative.advance, `Relative.coordinate, `Relative.half,
      `Relative.Jumps, `Relative.Approximation, `Relative.Family.Parameters,
      `Relative.Family.Ready, `Relative.Tail.length, `Relative.Tail.step,
      `Relative.Tail.cost, `Relative.Tail.offset, `Relative.Book,
      `Relative.Family.Archive, `Relative.NormalRate, `Relative.Comparison.rankCost,
      `Relative.Family.Evidence, `Relative.tailHi, `Relative.tailLo,
      `Relative.tailRate, `Relative.Family.I, `Relative.Family.II,
      `Relative.Family.Fixed, `Relative.Benchmark.column, `Relative.Benchmark.arg,
      `Relative.Smith.Quotients.ClosedList, `Relative.Scalar.slope, `Relative.Scalar.cost,
      `Relative.Family.original, `Relative.Cohomology.periodCount, `Relative.Benchmark.target,
      `Relative.Scalar.feasible, `Relative.Scalar.least, `Relative.Smith.Layout,
      `Relative.Smith.Layout.record, `Relative.Family.SmithInputs, `Relative.Benchmark.RationalTwo,
      `Relative.Benchmark.harmonic, `Relative.Family.below, `Relative.Family.orderQuotient,
      `Relative.Orbits.Tuples, `Relative.Orbits.fixedTuple, `Relative.Orbits.tilt,
      `Relative.Orbits.Representation, `Relative.Orbits.count, `Relative.Orbits.index] do
    unless decls.contains key do throw <| IO.userError s!"missing definition {key}"
  for key in [`Relative.Family.sizeAt, `Relative.Orbits.used, `Relative.Orbits.drop,
      `Relative.Orbits.all, `Relative.Orbits.omitted, `Relative.Cohomology.charLift,
      `Relative.Cohomology.Perfect.onCokernel, `Relative.Cohomology.Perfect.descend, `Relative.Cohomology.Perfect.duality,
      `Relative.Cohomology.Perfect.annihilator, `Relative.Orbits.length, `Relative.Pois.prob,
      `Relative.Cohomology.Descent.Dual.embedding, `Relative.Cohomology.Descent.Dual.rangeIso, `Relative.Cohomology.Descent.Isogeny.characterIso,
      `Relative.Family.mass, `Relative.Family.trivialMass, `Relative.Frobenius.euler,
      `Relative.Family.marginal, `Relative.collect, `Relative.Benchmark.Square,
      `Relative.Benchmark.det, `Relative.Benchmark.fixedVectors, `Relative.Benchmark.sizes] do
    unless decls.contains key do throw <| IO.userError s!"missing definition {key}"
  for key in [`Relative.pair_add, `Relative.bump_self, `Relative.bump_inj,
      `Relative.unbump, `Relative.total_bump, `Relative.le_total,
      `Relative.counts_induction, `Relative.coeff_nonneg, `Relative.coeff_pos,
      `Relative.coeff_zero, `Relative.coeff_bump, `Relative.Pool.weight_nn,
      `Relative.Pool.rates_nn, `Relative.Pool.mass_nn, `Relative.Pool.mem_sets,
      `Relative.Pool.mem_avail, `Relative.Pool.mem_fibre, `Relative.Pool.mem_batch,
      `Relative.Pool.mem_next, `Relative.Pool.fresh.notMem, `Relative.Pool.not_mem_of_avail,
      `Relative.Pool.next_sub, `Relative.Pool.insert_sets, `Relative.Pool.erase_sets,
      `Relative.Pool.count_insert, `Relative.Pool.erase_fibre, `Relative.Pool.insert_fibre,
      `Relative.Pool.point, `Relative.Pool.point_color, `Relative.Pool.weight_insert,
      `Relative.Pool.point_sum, `Relative.Pool.mass_bump, `Relative.Pool.fibre_zero,
      `Relative.Pool.mass_zero, `Relative.Pool.coeff_nn, `Relative.Pool.mass_upper,
      `Relative.Pool.cost_step, `Relative.Pool.cost_zero, `Relative.Pool.rate_cost,
      `Relative.Pool.budget, `Relative.Pool.blocked_nn, `Relative.Pool.scatter_nn,
      `Relative.Pool.loss, `Relative.Pool.shortfall, `Relative.Pool.collision_bound,
      `Relative.marker, `Relative.Pool.retained, `Relative.Pool.enough,
      `Relative.pack, `Relative.sum_split_le, `Relative.bin_sum,
      `Relative.bounded_lifts, `Relative.one_lift, `Relative.Euler.factored,
      `Relative.Euler.upper, `Relative.Euler.log_defect, `Relative.Euler.lower,
      `Relative.Euler.unmarked, `Relative.Euler.point_first, `Relative.Euler.retain] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Relative.charge_insert, `Relative.charge_split, `Relative.harm_prod,
      `Relative.Euler.log_pointed, `Relative.Euler.log_slack, `Relative.Euler.upper_box,
      `Relative.Cohomology.mem_tor, `Relative.Cohomology.order_map, `Relative.Cohomology.order_onto,
      `Relative.Cohomology.order_exact, `Relative.Cohomology.v_congr, `Relative.Cohomology.v_count,
      `Relative.Cohomology.v_map, `Relative.Cohomology.v_onto, `Relative.Cohomology.v_exact,
      `Relative.Cohomology.v_sub, `Relative.Cohomology.v_inj, `Relative.Cohomology.v_killed,
      `Relative.Cohomology.v_tor_zero, `Relative.charge_dominates, `Relative.unique_large,
      `Relative.last_inj, `Relative.mem_shell, `Relative.shell_large,
      `Relative.shell_append, `Relative.Completion.relation_size, `Relative.Completion.all_targets,
      `Relative.Completion.marked_density, `Relative.Completion.kummer_degree, `Relative.Completion.shell_norm,
      `Relative.Completion.minorant, `Relative.Completion.cover, `Relative.Completion.majorant,
      `Relative.Completion.density_bracket, `Relative.Completion.discriminant, `Relative.Completion.disc_envelope,
      `Relative.coeff_mono, `Relative.coeff_tilt, `Relative.coeff_compare,
      `Relative.Pool.lower_harmonic, `Relative.Scale.C_pos, `Relative.Scale.c_pos,
      `Relative.Scale.scale_id, `Relative.Scale.cut_bound, `Relative.Scale.Range.kp,
      `Relative.Scale.Range.origin, `Relative.Scale.Range.Tpos, `Relative.Scale.Range.zpos,
      `Relative.Scale.Range.ylarge, `Relative.Scale.Range.ypos, `Relative.Scale.Range.upos,
      `Relative.Scale.Range.zy, `Relative.Scale.Range.anchor_lower, `Relative.Scale.Range.x_condition,
      `Relative.Completion.growth, `Relative.Completion.log_cost, `Relative.Completion.smooth_error,
      `Relative.Completion.discard_error, `Relative.Scale.exp_half_sq, `Relative.Scale.root_range] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Relative.Scale.Range.full_cap, `Relative.Scale.Range.cap_cut, `Relative.Scale.Range.exp_lower,
      `Relative.Scale.Range.log_lower, `Relative.Completion.low_rationals, `Relative.Completion.atMost.sub,
      `Relative.Completion.Gap.weight, `Relative.Letters.weight_exp, `Relative.Letters.split,
      `Relative.Letters.mem_feasible, `Relative.Letters.subset, `Relative.Letters.cover,
      `Relative.Completion.Classes.d_nn, `Relative.Completion.Classes.sum_R, `Relative.Completion.Classes.sharp,
      `Relative.Letters.boosted, `Relative.Letters.boost_nn, `Relative.Letters.boost_sum,
      `Relative.Letters.euler_bound, `Relative.Letters.tiny_bound, `Relative.Letters.excess_bound,
      `Relative.Letters.rankin, `Relative.Scale.Range.jump, `Relative.Scale.Range.beat_two,
      `Relative.Scale.Range.root, `Relative.Scale.Range.big_u, `Relative.Scale.Range.separation,
      `Relative.Scale.Range.margin, `Relative.Completion.difference, `Relative.Completion.supply,
      `Relative.Completion.step, `Relative.Completion.dyadic, `Relative.star_pos,
      `Relative.star_mul, `Relative.star_error, `Relative.Letters.exceptional,
      `Relative.Letters.intensity_sum, `Relative.Letters.tilt_budget, `Relative.Letters.shells_of_R,
      `Relative.Letters.Shells.cumulative, `Relative.Letters.seed_facts, `Relative.Letters.last_fresh,
      `Relative.Letters.initial_insert, `Relative.Letters.grown_facts, `Relative.Letters.tag_charge,
      `Relative.Letters.mem_marked, `Relative.Letters.marked_nonempty, `Relative.Letters.marked_fibre,
      `Relative.Letters.count_residue, `Relative.Letters.allowed_erase, `Relative.Letters.permitted_bound,
      `Relative.Letters.drop_pack, `Relative.Letters.part_upper, `Relative.Letters.last_number,
      `Relative.Letters.growth_harmonic, `Relative.Letters.growth_lower, `Relative.pair_comm,
      `Relative.pair_sub, `Relative.pair_smul, `Relative.pair_smul_left] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Relative.pair_add_left, `Relative.pair_zero, `Relative.zero_pair,
      `Relative.l1_nn, `Relative.coord_le, `Relative.pair_norm,
      `Relative.pair_dist, `Relative.project_apply, `Relative.pair_project,
      `Relative.grid_bump, `Relative.grid_dist, `Relative.Sheet.CFT.split_sum,
      `Relative.Sheet.CFT.restrict, `Relative.Sheet.CFT.raised_card, `Relative.Sheet.raised_pack,
      `Relative.localTilt_pos, `Relative.count_transform, `Relative.Sheet.near_raised,
      `Relative.Sheet.near_good, `Relative.Cohomology.onTor_val, `Relative.Cohomology.onTor_injective,
      `Relative.Cohomology.tor_ker_order, `Relative.Cohomology.tor_rank, `Relative.Cohomology.tor_middle,
      `Relative.Cohomology.tor_tail, `Relative.Cohomology.tor_exact, `Relative.Cohomology.multiple_loc,
      `Relative.Cohomology.finite_w, `Relative.Cohomology.multiple_count, `Relative.Cohomology.finite_v,
      `Relative.Cohomology.invariant_order, `Relative.Cohomology.full_two, `Relative.Cohomology.selIn_injective,
      `Relative.Cohomology.selLift, `Relative.Cohomology.selOut_spec, `Relative.Cohomology.selOut_onto,
      `Relative.Cohomology.sel_exact, `Relative.Cohomology.sel_dimension, `Relative.Cohomology.sel_left_square,
      `Relative.Cohomology.sel_right_square, `Relative.Cohomology.sel_restrict, `Relative.Cohomology.liftOf_spec,
      `Relative.Cohomology.lift_independent, `Relative.Cohomology.remainder_value, `Relative.Cohomology.remainder_kernel,
      `Relative.Cohomology.restricted_image_order, `Relative.Cohomology.remainder_count, `Relative.Sheet.lower,
      `Relative.Sheet.good_upper, `Relative.Sheet.other_tiny, `Relative.Sheet.other_upper,
      `Relative.Envelope.shrink, `Relative.star_mono, `Relative.star_floor,
      `Relative.Cohomology.char_sum, `Relative.Cohomology.Perfect.sizes, `Relative.Cohomology.Perfect.ann,
      `Relative.Cohomology.Perfect.adjoint, `Relative.Cohomology.Descent.Dual.intersection, `Relative.Cohomology.Descent.Dual.kernel_card] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Relative.Cohomology.Perfect.smul_swap, `Relative.Cohomology.Perfect.torsion_orders, `Relative.Cohomology.phi_kernel,
      `Relative.Cohomology.phi_reverse, `Relative.Cohomology.reverse_phi, `Relative.Cohomology.dual_square,
      `Relative.Panel.Valid.price_pos, `Relative.Panel.Valid.cost_pos, `Relative.Sheet.upper_cost,
      `Relative.Sheet.compare, `Relative.Census.label_count, `Relative.Census.labels_pos,
      `Relative.Census.tally, `Relative.Census.measure_clear, `Relative.Stirling.increases,
      `Relative.Stirling.midpoint, `Relative.Stirling.endpoints, `Relative.Stirling.two_sided,
      `Relative.Pois.atom_nn, `Relative.Pois.atom_pos, `Relative.Pois.mass_nn,
      `Relative.Pois.factor, `Relative.Pois.series, `Relative.Pois.atom_sum,
      `Relative.Pois.product_bound, `Relative.Pois.mass_sum, `Relative.Pois.coeff_sum,
      `Relative.Pois.approach, `Relative.Cohomology.Descent.Isogeny.phiSel_iff, `Relative.Cohomology.local_dimension,
      `Relative.Cohomology.Descent.emb_base, `Relative.Cohomology.Descent.finite_points, `Relative.Cohomology.Descent.finite_relaxed,
      `Relative.Cohomology.Descent.finite_base, `Relative.Cohomology.Descent.finite_h2, `Relative.Cohomology.Descent.finite_inflation,
      `Relative.Cohomology.Descent.regular, `Relative.Cohomology.Descent.relaxed, `Relative.Cohomology.Descent.relaxation,
      `Relative.Cohomology.Descent.norm_bounds, `Relative.Cohomology.Descent.herbrand, `Relative.Cohomology.Descent.image_dimension,
      `Relative.Cohomology.Descent.Isogeny.phiSel_strict, `Relative.Cohomology.Descent.Isogeny.injectNorm, `Relative.Cohomology.Descent.Isogeny.perfect_base,
      `Relative.Cohomology.Descent.Isogeny.cokernel_adjoint, `Relative.Cohomology.Descent.Isogeny.cokernel_card, `Relative.Cohomology.Descent.Isogeny.cokernel_dim,
      `Relative.Cohomology.Descent.Isogeny.cokernel_power, `Relative.Cohomology.Descent.Isogeny.ker_killed, `Relative.Cohomology.Descent.Isogeny.kernel_power,
      `Relative.Cohomology.Descent.Isogeny.primal_dimensions, `Relative.Cohomology.Descent.Isogeny.norm_bounds_A, `Relative.Cohomology.Descent.Isogeny.relative_order,
      `Relative.Census.comparison, `Relative.Pois.retract, `Relative.Pois.first_marginal,
      `Relative.Pois.first, `Relative.Pois.truncated, `Relative.Pois.recursion] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Relative.Pois.raises, `Relative.Pois.falls, `Relative.Pois.mode,
      `Relative.Stirling.step, `Relative.Stirling.telescope, `Relative.Stirling.bounds,
      `Relative.Stirling.bdd, `Relative.Stirling.converges, `Relative.Stirling.remainder,
      `Relative.flag_eq, `Relative.flag_off, `Relative.flag_nn,
      `Relative.flag_le, `Relative.flag_mono, `Relative.freq_eq,
      `Relative.avg_mono, `Relative.avg_add, `Relative.avg_mul,
      `Relative.avg_nn, `Relative.avg_pos, `Relative.avg_const,
      `Relative.moment_pos, `Relative.exp_logMoment, `Relative.expo_shift,
      `Relative.expo_compare, `Relative.Cohomology.Descent.torsion_defects, `Relative.Cohomology.Descent.full_defects,
      `Relative.Cohomology.Descent.fixed_bounds, `Relative.Cohomology.Descent.invariant_bounds, `Relative.Cohomology.Descent.fixed_exact,
      `Relative.Cohomology.Descent.invariant_exact, `Relative.Cohomology.Descent.full_two_bounds, `Relative.Cohomology.Descent.Isogeny.log_ratio,
      `Relative.Cohomology.Descent.Isogeny.ratio_dimension, `Relative.Cohomology.Descent.Isogeny.rank_cancellation, `Relative.Cohomology.Descent.Isogeny.ratio_exact,
      `Relative.Cohomology.Descent.Isogeny.cokernel_bounds, `Relative.Cohomology.Descent.Isogeny.ratio_bounds, `Relative.Cohomology.Descent.Isogeny.strict_zero,
      `Relative.Cohomology.Descent.Isogeny.quadratic, `Relative.entropy_zero, `Relative.entropy_nn,
      `Relative.entropy_upper, `Relative.Pois.log_atom, `Relative.Pois.atom_exponential,
      `Relative.Letters.scatter_bound, `Relative.Letters.lost, `Relative.Letters.PrimeSums.reserve,
      `Relative.test_zero, `Relative.tilt_zero, `Relative.lap_zero,
      `Relative.lap_eq, `Relative.tilt_pair, `Relative.coeff_exp,
      `Relative.change_law, `Relative.tilt_nn, `Relative.test_bound,
      `Relative.tilt_total, `Relative.Pois.floorMass_pos, `Relative.Pois.Band.pos] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Relative.Pois.Band.central, `Relative.Pois.Band.local_atom, `Relative.Pois.Band.largest,
      `Relative.Letters.distribution_d, `Relative.Letters.Moving.into, `Relative.Cohomology.Descent.from_nat,
      `Relative.Cohomology.Descent.Observable.bound, `Relative.Cohomology.Descent.Observable.exact_vanishing, `Relative.Cohomology.Descent.Observable.comparison,
      `Relative.spanning_basis, `Relative.extend_restrict, `Relative.extend_supported,
      `Relative.extend_inj, `Relative.shifted_sum, `Relative.Comparison.tilted_lower,
      `Relative.Comparison.tilted_upper, `Relative.Pois.retain, `Relative.Comparison.exp_total,
      `Relative.Comparison.field_count, `Relative.Comparison.realized, `Relative.has_pivot,
      `Relative.width_nn, `Relative.project_box, `Relative.Letters.PrimeInput.bounds,
      `Relative.Sheet.grid_count, `Relative.Sheet.Arithmetic.coordinate, `Relative.Sheet.readout,
      `Relative.Pivot.many_seeds, `Relative.Pivot.seed_coord, `Relative.weight_nn,
      `Relative.weight_sum, `Relative.prefLo_pos, `Relative.prefHi_pos,
      `Relative.lower_transfer, `Relative.upper_transfer, `Relative.Pivot.erase_nn,
      `Relative.Pivot.factor, `Relative.Pivot.diameter_card, `Relative.Pivot.boxes_pos,
      `Relative.Pivot.fibre, `Relative.log_strip, `Relative.logCost_nn,
      `Relative.Comparison.log_count, `Relative.Comparison.log_mgf, `Relative.Comparison.compact_log_mgf,
      `Relative.Pivot.solve, `Relative.Pivot.pre_round, `Relative.Pattern.positive,
      `Relative.Pattern.log_factor, `Relative.Pattern.beyond, `Relative.Pattern.price_error,
      `Relative.Pattern.count_condition, `Relative.Census.Source.inputs, `Relative.Census.Source.compare,
      `Relative.Census.Source.upper_cost, `Relative.Pattern.log_density, `Relative.Pattern.from_log,
      `Relative.Pattern.density, `Relative.Pivot.high_pos, `Relative.Pivot.upper] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Relative.Pivot.exceptional, `Relative.Pivot.rounding, `Relative.Pivot.low_pos,
      `Relative.Pivot.lower, `Relative.Comparison.event_lower, `Relative.Comparison.event_upper,
      `Relative.Pattern.mass_balance, `Relative.Pattern.transfer, `Relative.Pattern.price_linear,
      `Relative.Census.relative_scale, `Relative.Census.configuration, `Relative.pair_neg,
      `Relative.pair_axis, `Relative.axis_mem, `Relative.neg_axis_mem,
      `Relative.dirs_bound, `Relative.dirs_cover, `Relative.pair_self,
      `Relative.pair_nn, `Relative.pair_sq, `Relative.pair_cont,
      `Relative.pair_cont_left, `Relative.pair_cont_diag, `Relative.Scale.small_c,
      `Relative.Scale.Range.cap_exp, `Relative.Pattern.removed_cost, `Relative.Pattern.small_loss,
      `Relative.Smith.Quotients.index_pos, `Relative.Smith.order_pos, `Relative.Smith.order_size,
      `Relative.Smith.favored_weight, `Relative.Slice.scale, `Relative.Slice.pos,
      `Relative.Slice.bound_nn, `Relative.Slice.from_rates, `Relative.Smith.Height.count,
      `Relative.Dual.mono, `Relative.Dual.nonneg, `Relative.dual_closed,
      `Relative.horizon_nn, `Relative.horizon_cut, `Relative.dual_compact,
      `Relative.log_root, `Relative.Mertens.drift, `Relative.band_drift,
      `Relative.band_total, `Relative.pair_ray, `Relative.ray_exp,
      `Relative.ray_sq, `Relative.ray_norm, `Relative.Completion.Relations.bounds,
      `Relative.Completion.Relations.degree, `Relative.Smith.radius_pos, `Relative.Smith.height_threshold,
      `Relative.Smith.log_threshold, `Relative.Smith.admissible, `Relative.Letters.BadSet.discBound,
      `Relative.Smith.front_pos, `Relative.Smith.harmonic_cost, `Relative.Smith.Height.relative] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Relative.PrimeRates.estimate, `Relative.PrimeRates.fixed_rates, `Relative.class_sum,
      `Relative.class_pos, `Relative.Smooth.extremum, `Relative.Smooth.stationary,
      `Relative.Smith.cover, `Relative.Smith.raw, `Relative.Smooth.approximate,
      `Relative.Smooth.in_open, `Relative.Smooth.closed_lift, `Relative.Frobenius.k_one,
      `Relative.Frobenius.k_pos, `Relative.Frobenius.L_pos, `Relative.Frobenius.B_nn,
      `Relative.Frobenius.id_pos, `Relative.Frobenius.u_pos, `Relative.Frobenius.α_pos,
      `Relative.Frobenius.μ_pos, `Relative.Frobenius.sum_rate, `Relative.Frobenius.A_one,
      `Relative.Frobenius.A_pos, `Relative.Frobenius.bands, `Relative.Holder.center,
      `Relative.Holder.average, `Relative.Holder.logarithm, `Relative.Reading.observable,
      `Relative.Sheet.Groups.arithmetic, `Relative.Smith.cost_nn, `Relative.Smith.exponent,
      `Relative.Smith.normalize, `Relative.Smith.rank_average, `Relative.Letters.Sourcing.input,
      `Relative.freq_nn, `Relative.freq_le_one, `Relative.freq_mono,
      `Relative.avg_sum, `Relative.freq_union, `Relative.freq_packing,
      `Relative.freq_or, `Relative.cov_pair, `Relative.cov_symm,
      `Relative.cov_energy, `Relative.smooth_quad, `Relative.Family.weights,
      `Relative.Family.loss, `Relative.Trial.Principle.replace, `Relative.Trial.tilt_Z,
      `Relative.Trial.prob_mono, `Relative.beat_constant, `Relative.jump_norm,
      `Relative.Holder.three, `Relative.Holder.extrapolate, `Relative.Trial.under_zero,
      `Relative.Trial.total_likelihood, `Relative.Trial.complement, `Relative.Trial.cover,
      `Relative.Trial.unweight, `Relative.l1_scale, `Relative.l1_double] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Relative.lap_upper, `Relative.lap_floor, `Relative.tilt_cap,
      `Relative.Comparison.curvature, `Relative.finite_gap, `Relative.Smooth.unique,
      `Relative.Holder.numerators, `Relative.Holder.gap, `Relative.RankMoments.holder,
      `Relative.Constants.H₀_nn, `Relative.Constants.U_one, `Relative.Constants.lower_pos,
      `Relative.Constants.upper_pos, `Relative.Family.E_pos, `Relative.Family.factor_pos,
      `Relative.Family.capacity, `Relative.Family.cap_size, `Relative.same_energy,
      `Relative.quad_bound, `Relative.quadratic_dual, `Relative.dual_of_projection,
      `Relative.covariance_range, `Relative.gaussian_compact, `Relative.Trial.markov,
      `Relative.Trial.Limits.log_change, `Relative.Trial.Limits.half_space, `Relative.Trial.Limits.union_bound,
      `Relative.Entropic.scalar, `Relative.Entropic.sharp, `Relative.Entropic.test_at,
      `Relative.Entropic.sublevel, `Relative.Entropic.compact, `Relative.Family.Prescription.anchor,
      `Relative.Family.Prescription.normBound, `Relative.Family.Prescription.range, `Relative.Family.Prescription.mainRange,
      `Relative.Family.Prescription.rates, `Relative.Family.Prescription.estimate, `Relative.Family.Prescription.drift,
      `Relative.Family.Prescription.band, `Relative.loss_identity, `Relative.Comparison.uncorrected,
      `Relative.loss_cap, `Relative.Symmetric.cancel_range, `Relative.Symmetric.regular,
      `Relative.Symmetric.s_proj, `Relative.Symmetric.fixes, `Relative.Symmetric.s_inv,
      `Relative.Symmetric.inv_s, `Relative.root_top, `Relative.square_top,
      `Relative.log_top, `Relative.log_speed, `Relative.Moderate.height,
      `Relative.Moderate.log_height, `Relative.Moderate.ratio, `Relative.class_lap,
      `Relative.class_project, `Relative.lap_sub, `Relative.lap_error] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Relative.Mertens.lap, `Relative.Mertens.compact, `Relative.Trial.Limits.upper,
      `Relative.Trial.Limits.concentrate, `Relative.Trial.Limits.untilt, `Relative.Family.Marks.sum,
      `Relative.Family.Marks.restrict, `Relative.Family.Marks.rates, `Relative.Family.Marks.fibre,
      `Relative.Symmetric.proj_symm, `Relative.Symmetric.penrose, `Relative.Symmetric.Penrose.solve,
      `Relative.cov_penrose, `Relative.penrose_rate, `Relative.pseudo_dual,
      `Relative.smooth_lap, `Relative.entropy_compact, `Relative.entropy_tilt,
      `Relative.poisson_dual, `Relative.norm_square, `Relative.Family.reciprocal,
      `Relative.Family.BoundedFibres.tail, `Relative.Family.BoundedFibres.total, `Relative.Family.time_top,
      `Relative.Family.cutoff_top, `Relative.Family.threshold, `Relative.Family.Threshold.valid,
      `Relative.Family.Threshold.pos, `Relative.Family.Threshold.bands, `Relative.Family.Threshold.full,
      `Relative.Family.Threshold.total, `Relative.Family.Threshold.reserve, `Relative.enlarge,
      `Relative.shrink, `Relative.Trial.Equivalent.symm, `Relative.Trial.Equivalent.prob,
      `Relative.Trial.Limits.lower, `Relative.Trial.Limits.principle, `Relative.Trial.Limits.poisson,
      `Relative.Trial.Limits.gaussian, `Relative.Trial.Limits.pseudoinverse, `Relative.Family.PrimeTable.sum_error,
      `Relative.Family.PrimeTable.small, `Relative.Family.PrimeTable.prescribed, `Relative.Census.Source.scale_le,
      `Relative.Census.Source.log_pos, `Relative.Census.Source.rank_moments, `Relative.Idele.restriction,
      `Relative.sample_log, `Relative.large_log, `Relative.moderate_log,
      `Relative.exp_cubic, `Relative.exp_linear, `Relative.scale_test,
      `Relative.taylor_lap, `Relative.Family.Marks.truncate, `Relative.windowLo_pos,
      `Relative.windowHi_pos, `Relative.Comparison.window_lower, `Relative.Comparison.window_upper] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Relative.Comparison.window, `Relative.divide_error, `Relative.root_error,
      `Relative.moderate_error, `Relative.amplitude_nn, `Relative.test_amplitude,
      `Relative.Drift.fixed, `Relative.Drift.moving, `Relative.Drift.expansion,
      `Relative.Trial.Principle.transfer, `Relative.pair_line, `Relative.l1_line,
      `Relative.dist_line, `Relative.line_surj, `Relative.dimension_one,
      `Relative.in_line, `Relative.along_compatible, `Relative.Comparison.along_coord,
      `Relative.Family.PrimeTable.high, `Relative.Family.PrimeTable.cut_loss, `Relative.Family.PrimeTable.regular,
      `Relative.negligible_cost, `Relative.time_small, `Relative.fixed_small,
      `Relative.Sheet.Presentation.compatible, `Relative.Sheet.Presentation.facts, `Relative.RankMoments.rare,
      `Relative.sample_error, `Relative.sample_rare, `Relative.Sheet.Presentation.toLift_inj,
      `Relative.Sheet.Presentation.toLift_onto, `Relative.Sheet.Presentation.exact_fibre, `Relative.Sheet.Presentation.at_most,
      `Relative.Sheet.Presentation.cft, `Relative.Directed.abs_t, `Relative.Directed.position,
      `Relative.Directed.separation, `Relative.Directed.shift, `Relative.Directed.shift_exp,
      `Relative.Directed.half_weight, `Relative.Jumps.equivalent, `Relative.Jumps.large_equiv,
      `Relative.Jumps.moderate_equiv, `Relative.Approximation.large_limits, `Relative.Approximation.moderate_limits,
      `Relative.Family.Parameters.prescribed, `Relative.Family.Parameters.ready, `Relative.Tail.geometric,
      `Relative.Tail.length_pos, `Relative.Tail.length_le, `Relative.Tail.step_sep,
      `Relative.Tail.step_size, `Relative.Family.Archive.cft, `Relative.Family.Archive.source,
      `Relative.Family.Archive.compare, `Relative.class_quad, `Relative.class_cov,
      `Relative.Approximation.ldp, `Relative.Approximation.mdp, `Relative.Jumps.ldp] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Relative.Jumps.mdp, `Relative.Tail.cover, `Relative.Tail.unique,
      `Relative.Tail.pack, `Relative.Comparison.fixed_mgf, `Relative.Comparison.rank_mgf,
      `Relative.Family.Ready.room, `Relative.Family.Ready.slice, `Relative.Family.Evidence.size,
      `Relative.Family.Evidence.time, `Relative.Family.Evidence.ready, `Relative.Family.Evidence.realized,
      `Relative.Family.Evidence.rates, `Relative.Family.Evidence.compact, `Relative.Family.Evidence.approx,
      `Relative.tailHi_pos, `Relative.tailLo_pos, `Relative.Comparison.half_raw,
      `Relative.Comparison.strips_bound, `Relative.Comparison.half_weighted, `Relative.Comparison.tail_upper,
      `Relative.Family.Fixed.b_zero, `Relative.Family.Fixed.negligible, `Relative.Family.Evidence.adjusted_ldp,
      `Relative.Family.Evidence.adjusted_mdp, `Relative.Family.Evidence.fixed_mgf, `Relative.Comparison.step_lower,
      `Relative.Comparison.tail_lower, `Relative.Comparison.tails, `Relative.Benchmark.positive,
      `Relative.Benchmark.sign, `Relative.Benchmark.tilt_eq, `Relative.Benchmark.mean,
      `Relative.Benchmark.exponent, `Relative.Benchmark.pattern, `Relative.Benchmark.counts,
      `Relative.Smith.Quotients.ClosedList.select, `Relative.Smith.Quotients.ClosedList.favored, `Relative.Scalar.slope_eq,
      `Relative.Scalar.at_zero, `Relative.Scalar.cont, `Relative.Scalar.cost_cont,
      `Relative.Scalar.left_limit, `Relative.Scalar.increasing, `Relative.Scalar.solve,
      `Relative.Family.original_fixed, `Relative.Family.original_a, `Relative.Family.original_inert,
      `Relative.Family.weights_le, `Relative.Family.price_pos, `Relative.Family.price_eq,
      `Relative.Family.Evidence.density, `Relative.Cohomology.period_card, `Relative.Cohomology.Descent.many,
      `Relative.Benchmark.price, `Relative.Benchmark.quadratic, `Relative.Scalar.test_bound,
      `Relative.Scalar.attained, `Relative.Scalar.optimal, `Relative.Scalar.positive] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Relative.Scalar.strict_side, `Relative.Family.SmithInputs.input, `Relative.Benchmark.RationalTwo.k,
      `Relative.Benchmark.RationalTwo.L, `Relative.Benchmark.RationalTwo.Z, `Relative.Benchmark.RationalTwo.B,
      `Relative.Benchmark.RationalTwo.group_rate, `Relative.Benchmark.RationalTwo.reciprocal, `Relative.Benchmark.RationalTwo.lambda,
      `Relative.Benchmark.RationalTwo.pattern_bounds, `Relative.Benchmark.root_scale, `Relative.Benchmark.benchmark_cost,
      `Relative.Family.Evidence.jumps, `Relative.Family.Evidence.rank_ldp, `Relative.Family.Evidence.rank_mdp,
      `Relative.Family.Evidence.fixed_ldp, `Relative.Family.Evidence.fixed_mdp, `Relative.Family.Evidence.rank_mgf,
      `Relative.Family.Evidence.fixed_rank_mgf, `Relative.Scalar.upper, `Relative.Scalar.lower,
      `Relative.Scalar.exact_log, `Relative.Family.Evidence.tails, `Relative.Census.Generators.cover,
      `Relative.Family.Archive.actual, `Relative.Family.Archive.periods, `Relative.Benchmark.RationalTwo.density,
      `Relative.Benchmark.RationalTwo.tail, `Relative.Family.below_eq, `Relative.Family.Evidence.strict_tail,
      `Relative.Family.Evidence.torsors, `Relative.Cohomology.Descent.Isogeny.unlog, `Relative.Family.Archive.quotient,
      `Relative.Family.Evidence.rank_limit, `Relative.Family.Evidence.mean_quotient, `Relative.Family.Evidence.exponent_three,
      `Relative.Orbits.fixed_exp, `Relative.Orbits.orbit_exponent, `Relative.Orbits.tuple_exp,
      `Relative.Family.Evidence.orbit_moments, `Relative.Orbits.drop_mul, `Relative.Orbits.point_low,
      `Relative.Orbits.avoid, `Relative.Orbits.point_high, `Relative.Cohomology.Perfect.represents,
      `Relative.Cohomology.Perfect.separate, `Relative.Cohomology.charLift_mk, `Relative.Cohomology.Perfect.descend_mk,
      `Relative.Cohomology.Perfect.descend_bijective, `Relative.Orbits.drop_test, `Relative.Orbits.smaller,
      `Relative.Cohomology.Perfect.transpose, `Relative.Cohomology.Perfect.image_ann, `Relative.Cohomology.Perfect.killed,
      `Relative.Orbits.length_pos, `Relative.Orbits.all_pos, `Relative.Orbits.marked_scale,
      `Relative.Pois.finite_mass, `Relative.Pois.normalized, `Relative.Pois.prob_nn] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Relative.Pois.summable_event, `Relative.Pois.prob_univ, `Relative.Pois.convert_sum,
      `Relative.Pois.bounded_sum, `Relative.Family.Evidence.window, `Relative.Cohomology.Descent.Dual.embedding_bijective,
      `Relative.Cohomology.Descent.Isogeny.characterIso_apply, `Relative.Cohomology.Descent.Isogeny.cokernel_killed, `Relative.Auxiliary.finite_columns,
      `Relative.Auxiliary.away, `Relative.Auxiliary.vanish, `Relative.Auxiliary.split_support,
      `Relative.Auxiliary.complete, `Relative.Auxiliary.multiplicity, `Relative.Euler.append_lower,
      `Relative.Euler.lower_box, `Relative.Comparison.inner_set, `Relative.Census.Source.outer_set,
      `Relative.compact_tilts, `Relative.window_time, `Relative.equivalent_norm,
      `Relative.Census.Source.top_rank, `Relative.Family.Evidence.torsor_size, `Relative.Family.Evidence.monomials,
      `Relative.Family.Evidence.any_window, `Relative.Cohomology.Descent.Isogeny.power, `Relative.Letters.fixed_source,
      `Relative.Frobenius.origin, `Relative.Frobenius.centered, `Relative.Frobenius.image,
      `Relative.Frobenius.degrees, `Relative.Auxiliary.charge_change, `Relative.Auxiliary.lift_weight,
      `Relative.Euler.two_sided, `Relative.Scalar.derivative, `Relative.Scalar.line_lap,
      `Relative.Scalar.line_mean, `Relative.Family.marginal_slope, `Relative.Family.Evidence.scalar_tails,
      `Relative.Family.Evidence.total_rank, `Relative.Family.Evidence.fixed_sum, `Relative.Family.Evidence.uncorrected,
      `Relative.Family.Evidence.column_pos, `Relative.Family.Evidence.room_for, `Relative.Family.Evidence.sets,
      `Relative.pair_collect, `Relative.lap_collect, `Relative.Family.Evidence.joint,
      `Relative.Benchmark.two_table, `Relative.Benchmark.three_table, `Relative.Family.Evidence.trivial_entry,
      `Relative.Article.arithmetic, `Relative.Article.complete_orders, `Relative.Article.scale,
      `Relative.Article.intensity, `Relative.Article.fixed, `Relative.Article.configuration,
      `Relative.Article.windows, `Relative.Article.adjusted, `Relative.Article.rank_removal] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} distinct declarations and {proofs} theorem entries. Exact repeats = {repeats}."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
