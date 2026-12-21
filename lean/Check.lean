import Conventions

/-! Definitions, types and foundations in dependency order. -/

#print Relative.pair
#print Relative.bump
#print Relative.total
#print Relative.coeff
#print Relative.Pool
#print Relative.Pool.sets
#print Relative.Pool.fresh
#print Relative.Pool.avail
#print Relative.Pool.count
#print Relative.Pool.fibre
#print Relative.Pool.batch
#print Relative.Pool.next
#print Relative.Pool.weight
#print Relative.Pool.rates
#print Relative.Pool.mass
#print Relative.Pool.cost
#print Relative.Pool.blocked
#print Relative.Pool.scatter
#print Relative.Pool.light
#print Relative.Euler.mass
#print Relative.charge
#print Relative.harm
#print Relative.Euler.box
#print Relative.Euler.tally
#print Relative.Cohomology.v
#print Relative.Cohomology.tor
#print Relative.lastSet
#print Relative.shell
#print Relative.Completion.Bump
#print Relative.Completion.smooth
#print Relative.Completion.rough
#print Relative.Scale.C₀
#print Relative.Scale.c₀
#print Relative.Scale.cut
#print Relative.Scale.ratio
#print Relative.Scale.Range
#print Relative.Scale.Large
#print Relative.Completion.atMost
#print Relative.Completion.Gap
#print Relative.Letters
#print Relative.Letters.pool
#print Relative.Letters.sumVal
#print Relative.Letters.feasible
#print Relative.Letters.aim
#print Relative.Letters.small
#print Relative.Letters.big
#print Relative.Letters.tiny
#print Relative.Letters.excess
#print Relative.Letters.regular
#print Relative.Completion.Classes
#print Relative.Completion.Classes.d
#print Relative.Completion.Classes.R
#print Relative.Letters.boost
#print Relative.Completion.diff
#print Relative.Completion.band
#print Relative.star
#print Relative.Letters.bad
#print Relative.Letters.Shells
#print Relative.Letters.PrimeModel
#print Relative.Letters.PrimeLaws
#print Relative.Pool.only
#print Relative.Letters.seeds
#print Relative.Letters.last
#print Relative.Letters.grown
#print Relative.Letters.initial
#print Relative.Letters.sectionAt
#print Relative.Letters.largest
#print Relative.Letters.marked
#print Relative.Letters.residue
#print Relative.Letters.part
#print Relative.Letters.permitted
#print Relative.Letters.drop
#print Relative.Letters.Reserve
#print Relative.l1
#print Relative.pairMap
#print Relative.project
#print Relative.grid
#print Relative.Sheet
#print Relative.Sheet.CFT
#print Relative.Sheet.good
#print Relative.Sheet.other
#print Relative.Sheet.raised
#print Relative.Near
#print Relative.localTilt
#print Relative.Envelope
#print Relative.Sheet.close
#print Relative.Cohomology.onTor
#print Relative.Cohomology.sel
#print Relative.Cohomology.selIn
#print Relative.Cohomology.selOut
#print Relative.Cohomology.selMap
#print Relative.Cohomology.liftOf
#print Relative.Cohomology.remainder
#print Relative.Comparison
#print Relative.Cohomology.Ab
#print Relative.Cohomology.Place
#print Relative.Cohomology.Place.loose
#print Relative.Cohomology.Descent
#print Relative.Cohomology.Descent.baseIn
#print Relative.Cohomology.Descent.F
#print Relative.Cohomology.Descent.H
#print Relative.Cohomology.Descent.deltaAll
#print Relative.Cohomology.Descent.d
#print Relative.Cohomology.Descent.Z
#print Relative.Cohomology.Descent.U
#print Relative.Cohomology.Descent.fC
#print Relative.Cohomology.Descent.hC
#print Relative.Cohomology.Descent.sA
#print Relative.Cohomology.Descent.sC
#print Relative.Cohomology.Descent.Laws
#print Relative.Cohomology.Perfect
#print Relative.Cohomology.Descent.Dual
#print Relative.Cohomology.Descent.Dual.Square
#print Relative.Cohomology.phi
#print Relative.Cohomology.reversePhi
#print Relative.Panel
#print Relative.Panel.scale
#print Relative.Panel.price
#print Relative.Panel.cost
#print Relative.Panel.capacity
#print Relative.Panel.width
#print Relative.Panel.Valid
#print Relative.Sheet.Inputs
#print Relative.Census
#print Relative.Census.labels
#print Relative.Census.Generators
#print Relative.Census.measure
#print Relative.Pois.atom
#print Relative.Pois.mass
#print Relative.Cohomology.Descent.NormPlace
#print Relative.Cohomology.Descent.Isogeny
#print Relative.Cohomology.Descent.Isogeny.phiSel
#print Relative.Cohomology.Descent.Isogeny.D
#print Relative.Cohomology.Descent.Isogeny.k
#print Relative.Cohomology.Descent.Isogeny.hA
#print Relative.Cohomology.Descent.Isogeny.Y
#print Relative.Cohomology.Descent.Isogeny.Kummer
#print Relative.Cohomology.Descent.Isogeny.Laws
#print Relative.Pois.previous
#print Relative.Stirling.error
#print Relative.Stirling.allowance
#print Relative.Stirling.limit
#print Relative.avg
#print Relative.flag
#print Relative.freq
#print Relative.expo
#print Relative.moment
#print Relative.logMoment
#print Relative.markedSum
#print Relative.entropy
#print Relative.Letters.PrimeSums
#print Relative.test
#print Relative.tilt
#print Relative.lap
#print Relative.centre
#print Relative.Pois.Band
#print Relative.Pois.floorMass
#print Relative.Letters.Distribution
#print Relative.Letters.Moving
#print Relative.Cohomology.Descent.Two
#print Relative.Cohomology.Descent.Two.Laws
#print Relative.Cohomology.Descent.Observable
#print Relative.Cohomology.Descent.budget
#print Relative.Supported
#print Relative.Spanning
#print Relative.extend
#print Relative.Room
#print Relative.dimension
#print Relative.Pivot
#print Relative.width
#print Relative.Letters.Fixed
#print Relative.Letters.Growing
#print Relative.Letters.PrimeInput
#print Relative.Sheet.Arithmetic
#print Relative.Pivot.free
#print Relative.Pivot.choices
#print Relative.Pivot.seeds
#print Relative.weight
#print Relative.prefLo
#print Relative.prefHi
#print Relative.Pivot.erase
#print Relative.Pivot.boxes
#print Relative.logCost
#print Relative.Pivot.budget
#print Relative.Pattern.factor
#print Relative.Census.Source
#print Relative.Pivot.high
#print Relative.Pivot.low
#print Relative.axis
#print Relative.dirs
#print Relative.Smith.Quotients
#print Relative.Smith.Quotients.index
#print Relative.Smith.Quotients.IntegerMoments
#print Relative.Smith.Quotients.Favored
#print Relative.Smith.order
#print Relative.Smith.mult
#print Relative.Slice
#print Relative.Smith.Height
#print Relative.Smooth
#print Relative.Dual
#print Relative.horizon
#print Relative.Drift
#print Relative.Mertens
#print Relative.Completion.Relations
#print Relative.Completion.Relations.bound
#print Relative.Completion.Relations.relative
#print Relative.Completion.Relations.absolute
#print Relative.Smith.radius
#print Relative.Letters.BadSet
#print Relative.Smith.front
#print Relative.PrimeRates
#print Relative.classRate
#print Relative.penalized
#print Relative.Frobenius
#print Relative.Frobenius.k
#print Relative.Frobenius.L
#print Relative.Frobenius.B
#print Relative.Frobenius.cols
#print Relative.Frobenius.u
#print Relative.Frobenius.α
#print Relative.Frobenius.μ
#print Relative.Frobenius.A
#print Relative.Kind
#print Relative.Reading
#print Relative.Sheet.Groups
#print Relative.Smith.cost
#print Relative.Letters.Sourcing
#print Relative.cov
#print Relative.quadratic
#print Relative.Family
#print Relative.Family.plus
#print Relative.Family.T
#print Relative.Family.Z
#print Relative.Family.b
#print Relative.Family.j
#print Relative.Family.g
#print Relative.Family.w
#print Relative.Family.full
#print Relative.Family.a
#print Relative.Family.K
#print Relative.Family.Λ
#print Relative.Family.price
#print Relative.Trial
#print Relative.Trial.prob
#print Relative.Trial.logZ
#print Relative.Trial.logScale
#print Relative.Trial.Limits
#print Relative.Trial.Principle
#print Relative.RankMoments
#print Relative.Smith.Record
#print Relative.Smith.Record.base
#print Relative.Smith.Record.top
#print Relative.Smith.Record.cost
#print Relative.Smith.Record.span
#print Relative.Smith.Record.Input
#print Relative.Trial.likelihood
#print Relative.Trial.under
#print Relative.translate
#print Relative.Constants
#print Relative.Constants.U
#print Relative.Constants.H₀
#print Relative.Constants.lowerBound
#print Relative.Constants.upperBound
#print Relative.Family.E
#print Relative.Family.factor
#print Relative.Family.drift
#print Relative.Family.panel
#print Relative.GaussianRate
#print Relative.Entropic.raw
#print Relative.Entropic.score
#print Relative.Family.Prescription
#print Relative.loss
#print Relative.Symmetric.On
#print Relative.Symmetric.restriction
#print Relative.Symmetric.reduce
#print Relative.Symmetric.shadow
#print Relative.Symmetric.proj
#print Relative.Symmetric.inverse
#print Relative.Moderate
#print Relative.Family.usable
#print Relative.Family.Marks
#print Relative.Symmetric.Penrose
#print Relative.pseudo
#print Relative.PoissonRate
#print Relative.Family.BoundedFibres
#print Relative.Family.Threshold
#print Relative.Trial.outlier
#print Relative.Trial.Equivalent
#print Relative.Family.Allowed
#print Relative.Family.Segment
#print Relative.Family.PrimeTable
#print Relative.Idele.lifts
#print Relative.Idele.residual
#print Relative.Idele.diff
#print Relative.Idele.fibre
#print Relative.sample
#print Relative.large
#print Relative.moderate
#print Relative.Family.Trim
#print Relative.ballTest
#print Relative.windowLo
#print Relative.windowHi
#print Relative.windowRate
#print Relative.amplitude
#print Relative.cubicCost
#print Relative.firstCost
#print Relative.secondCost
#print Relative.line
#print Relative.along
#print Relative.SmallAt
#print Relative.Sheet.Presentation
#print Relative.Sheet.Presentation.target
#print Relative.Sheet.Presentation.cell
#print Relative.Sheet.Presentation.toLift
#print Relative.Directed
#print Relative.advance
#print Relative.coordinate
#print Relative.half
#print Relative.Jumps
#print Relative.Approximation
#print Relative.Family.Parameters
#print Relative.Family.Ready
#print Relative.Tail.length
#print Relative.Tail.step
#print Relative.Tail.cost
#print Relative.Tail.offset
#print Relative.Book
#print Relative.Family.Archive
#print Relative.NormalRate
#print Relative.Comparison.rankCost
#print Relative.Family.Evidence
#print Relative.tailHi
#print Relative.tailLo
#print Relative.tailRate
#print Relative.Family.I
#print Relative.Family.II
#print Relative.Family.Fixed
#print Relative.Benchmark.column
#print Relative.Benchmark.arg
#print Relative.Smith.Quotients.ClosedList
#print Relative.Scalar.slope
#print Relative.Scalar.cost
#print Relative.Family.original
#print Relative.Cohomology.periodCount
#print Relative.Benchmark.target
#print Relative.Scalar.feasible
#print Relative.Scalar.least
#print Relative.Smith.Layout
#print Relative.Smith.Layout.record
#print Relative.Family.SmithInputs
#print Relative.Benchmark.RationalTwo
#print Relative.Benchmark.harmonic
#print Relative.Family.below
#print Relative.Family.orderQuotient
#print Relative.Orbits.Tuples
#print Relative.Orbits.fixedTuple
#print Relative.Orbits.tilt
#print Relative.Orbits.Representation
#print Relative.Orbits.count
#print Relative.Orbits.index
#print Relative.Family.sizeAt
#print Relative.Orbits.used
#print Relative.Orbits.drop
#print Relative.Orbits.all
#print Relative.Orbits.omitted
#print Relative.Cohomology.charLift
#print Relative.Cohomology.Perfect.onCokernel
#print Relative.Cohomology.Perfect.descend
#print Relative.Cohomology.Perfect.duality
#print Relative.Cohomology.Perfect.annihilator
#print Relative.Orbits.length
#print Relative.Pois.prob
#print Relative.Cohomology.Descent.Dual.embedding
#print Relative.Cohomology.Descent.Dual.rangeIso
#print Relative.Cohomology.Descent.Isogeny.characterIso
#print Relative.Family.mass
#print Relative.Family.trivialMass
#print Relative.Frobenius.euler
#print Relative.Family.marginal
#print Relative.collect
#print Relative.Benchmark.Square
#print Relative.Benchmark.det
#print Relative.Benchmark.fixedVectors
#print Relative.Benchmark.sizes

#check Relative.pair_add
#check Relative.bump_self
#check Relative.bump_inj
#check Relative.unbump
#check Relative.total_bump
#check Relative.le_total
#check Relative.counts_induction
#check Relative.coeff_nonneg
#check Relative.coeff_pos
#check Relative.coeff_zero
#check Relative.coeff_bump
#check Relative.Pool.weight_nn
#check Relative.Pool.rates_nn
#check Relative.Pool.mass_nn
#check Relative.Pool.mem_sets
#check Relative.Pool.mem_avail
#check Relative.Pool.mem_fibre
#check Relative.Pool.mem_batch
#check Relative.Pool.mem_next
#check Relative.Pool.fresh.notMem
#check Relative.Pool.not_mem_of_avail
#check Relative.Pool.next_sub
#check Relative.Pool.insert_sets
#check Relative.Pool.erase_sets
#check Relative.Pool.count_insert
#check Relative.Pool.erase_fibre
#check Relative.Pool.insert_fibre
#check Relative.Pool.point
#check Relative.Pool.point_color
#check Relative.Pool.weight_insert
#check Relative.Pool.point_sum
#check Relative.Pool.mass_bump
#check Relative.Pool.fibre_zero
#check Relative.Pool.mass_zero
#check Relative.Pool.coeff_nn
#check Relative.Pool.mass_upper
#check Relative.Pool.cost_step
#check Relative.Pool.cost_zero
#check Relative.Pool.rate_cost
#check Relative.Pool.budget
#check Relative.Pool.blocked_nn
#check Relative.Pool.scatter_nn
#check Relative.Pool.loss
#check Relative.Pool.shortfall
#check Relative.Pool.collision_bound
#check Relative.marker
#check Relative.Pool.retained
#check Relative.Pool.enough
#check Relative.pack
#check Relative.sum_split_le
#check Relative.bin_sum
#check Relative.bounded_lifts
#check Relative.one_lift
#check Relative.Euler.factored
#check Relative.Euler.upper
#check Relative.Euler.log_defect
#check Relative.Euler.lower
#check Relative.Euler.unmarked
#check Relative.Euler.point_first
#check Relative.Euler.retain
#check Relative.charge_insert
#check Relative.charge_split
#check Relative.harm_prod
#check Relative.Euler.log_pointed
#check Relative.Euler.log_slack
#check Relative.Euler.upper_box
#check Relative.Cohomology.mem_tor
#check Relative.Cohomology.order_map
#check Relative.Cohomology.order_onto
#check Relative.Cohomology.order_exact
#check Relative.Cohomology.v_congr
#check Relative.Cohomology.v_count
#check Relative.Cohomology.v_map
#check Relative.Cohomology.v_onto
#check Relative.Cohomology.v_exact
#check Relative.Cohomology.v_sub
#check Relative.Cohomology.v_inj
#check Relative.Cohomology.v_killed
#check Relative.Cohomology.v_tor_zero
#check Relative.charge_dominates
#check Relative.unique_large
#check Relative.last_inj
#check Relative.mem_shell
#check Relative.shell_large
#check Relative.shell_append
#check Relative.Completion.relation_size
#check Relative.Completion.all_targets
#check Relative.Completion.marked_density
#check Relative.Completion.kummer_degree
#check Relative.Completion.shell_norm
#check Relative.Completion.minorant
#check Relative.Completion.cover
#check Relative.Completion.majorant
#check Relative.Completion.density_bracket
#check Relative.Completion.discriminant
#check Relative.Completion.disc_envelope
#check Relative.coeff_mono
#check Relative.coeff_tilt
#check Relative.coeff_compare
#check Relative.Pool.lower_harmonic
#check Relative.Scale.C_pos
#check Relative.Scale.c_pos
#check Relative.Scale.scale_id
#check Relative.Scale.cut_bound
#check Relative.Scale.Range.kp
#check Relative.Scale.Range.origin
#check Relative.Scale.Range.Tpos
#check Relative.Scale.Range.zpos
#check Relative.Scale.Range.ylarge
#check Relative.Scale.Range.ypos
#check Relative.Scale.Range.upos
#check Relative.Scale.Range.zy
#check Relative.Scale.Range.anchor_lower
#check Relative.Scale.Range.x_condition
#check Relative.Completion.growth
#check Relative.Completion.log_cost
#check Relative.Completion.smooth_error
#check Relative.Completion.discard_error
#check Relative.Scale.exp_half_sq
#check Relative.Scale.root_range
#check Relative.Scale.Range.full_cap
#check Relative.Scale.Range.cap_cut
#check Relative.Scale.Range.exp_lower
#check Relative.Scale.Range.log_lower
#check Relative.Completion.low_rationals
#check Relative.Completion.atMost.sub
#check Relative.Completion.Gap.weight
#check Relative.Letters.weight_exp
#check Relative.Letters.split
#check Relative.Letters.mem_feasible
#check Relative.Letters.subset
#check Relative.Letters.cover
#check Relative.Completion.Classes.d_nn
#check Relative.Completion.Classes.sum_R
#check Relative.Completion.Classes.sharp
#check Relative.Letters.boosted
#check Relative.Letters.boost_nn
#check Relative.Letters.boost_sum
#check Relative.Letters.euler_bound
#check Relative.Letters.tiny_bound
#check Relative.Letters.excess_bound
#check Relative.Letters.rankin
#check Relative.Scale.Range.jump
#check Relative.Scale.Range.beat_two
#check Relative.Scale.Range.root
#check Relative.Scale.Range.big_u
#check Relative.Scale.Range.separation
#check Relative.Scale.Range.margin
#check Relative.Completion.difference
#check Relative.Completion.supply
#check Relative.Completion.step
#check Relative.Completion.dyadic
#check Relative.star_pos
#check Relative.star_mul
#check Relative.star_error
#check Relative.Letters.exceptional
#check Relative.Letters.intensity_sum
#check Relative.Letters.tilt_budget
#check Relative.Letters.shells_of_R
#check Relative.Letters.Shells.cumulative
#check Relative.Letters.seed_facts
#check Relative.Letters.last_fresh
#check Relative.Letters.initial_insert
#check Relative.Letters.grown_facts
#check Relative.Letters.tag_charge
#check Relative.Letters.mem_marked
#check Relative.Letters.marked_nonempty
#check Relative.Letters.marked_fibre
#check Relative.Letters.count_residue
#check Relative.Letters.allowed_erase
#check Relative.Letters.permitted_bound
#check Relative.Letters.drop_pack
#check Relative.Letters.part_upper
#check Relative.Letters.last_number
#check Relative.Letters.growth_harmonic
#check Relative.Letters.growth_lower
#check Relative.pair_comm
#check Relative.pair_sub
#check Relative.pair_smul
#check Relative.pair_smul_left
#check Relative.pair_add_left
#check Relative.pair_zero
#check Relative.zero_pair
#check Relative.l1_nn
#check Relative.coord_le
#check Relative.pair_norm
#check Relative.pair_dist
#check Relative.project_apply
#check Relative.pair_project
#check Relative.grid_bump
#check Relative.grid_dist
#check Relative.Sheet.CFT.split_sum
#check Relative.Sheet.CFT.restrict
#check Relative.Sheet.CFT.raised_card
#check Relative.Sheet.raised_pack
#check Relative.localTilt_pos
#check Relative.count_transform
#check Relative.Sheet.near_raised
#check Relative.Sheet.near_good
#check Relative.Cohomology.onTor_val
#check Relative.Cohomology.onTor_injective
#check Relative.Cohomology.tor_ker_order
#check Relative.Cohomology.tor_rank
#check Relative.Cohomology.tor_middle
#check Relative.Cohomology.tor_tail
#check Relative.Cohomology.tor_exact
#check Relative.Cohomology.multiple_loc
#check Relative.Cohomology.finite_w
#check Relative.Cohomology.multiple_count
#check Relative.Cohomology.finite_v
#check Relative.Cohomology.invariant_order
#check Relative.Cohomology.full_two
#check Relative.Cohomology.selIn_injective
#check Relative.Cohomology.selLift
#check Relative.Cohomology.selOut_spec
#check Relative.Cohomology.selOut_onto
#check Relative.Cohomology.sel_exact
#check Relative.Cohomology.sel_dimension
#check Relative.Cohomology.sel_left_square
#check Relative.Cohomology.sel_right_square
#check Relative.Cohomology.sel_restrict
#check Relative.Cohomology.liftOf_spec
#check Relative.Cohomology.lift_independent
#check Relative.Cohomology.remainder_value
#check Relative.Cohomology.remainder_kernel
#check Relative.Cohomology.restricted_image_order
#check Relative.Cohomology.remainder_count
#check Relative.Sheet.lower
#check Relative.Sheet.good_upper
#check Relative.Sheet.other_tiny
#check Relative.Sheet.other_upper
#check Relative.Envelope.shrink
#check Relative.star_mono
#check Relative.star_floor
#check Relative.Cohomology.char_sum
#check Relative.Cohomology.Perfect.sizes
#check Relative.Cohomology.Perfect.ann
#check Relative.Cohomology.Perfect.adjoint
#check Relative.Cohomology.Descent.Dual.intersection
#check Relative.Cohomology.Descent.Dual.kernel_card
#check Relative.Cohomology.Perfect.smul_swap
#check Relative.Cohomology.Perfect.torsion_orders
#check Relative.Cohomology.phi_kernel
#check Relative.Cohomology.phi_reverse
#check Relative.Cohomology.reverse_phi
#check Relative.Cohomology.dual_square
#check Relative.Panel.Valid.price_pos
#check Relative.Panel.Valid.cost_pos
#check Relative.Sheet.upper_cost
#check Relative.Sheet.compare
#check Relative.Census.label_count
#check Relative.Census.labels_pos
#check Relative.Census.tally
#check Relative.Census.measure_clear
#check Relative.Stirling.increases
#check Relative.Stirling.midpoint
#check Relative.Stirling.endpoints
#check Relative.Stirling.two_sided
#check Relative.Pois.atom_nn
#check Relative.Pois.atom_pos
#check Relative.Pois.mass_nn
#check Relative.Pois.factor
#check Relative.Pois.series
#check Relative.Pois.atom_sum
#check Relative.Pois.product_bound
#check Relative.Pois.mass_sum
#check Relative.Pois.coeff_sum
#check Relative.Pois.approach
#check Relative.Cohomology.Descent.Isogeny.phiSel_iff
#check Relative.Cohomology.local_dimension
#check Relative.Cohomology.Descent.emb_base
#check Relative.Cohomology.Descent.finite_points
#check Relative.Cohomology.Descent.finite_relaxed
#check Relative.Cohomology.Descent.finite_base
#check Relative.Cohomology.Descent.finite_h2
#check Relative.Cohomology.Descent.finite_inflation
#check Relative.Cohomology.Descent.regular
#check Relative.Cohomology.Descent.relaxed
#check Relative.Cohomology.Descent.relaxation
#check Relative.Cohomology.Descent.norm_bounds
#check Relative.Cohomology.Descent.herbrand
#check Relative.Cohomology.Descent.image_dimension
#check Relative.Cohomology.Descent.Isogeny.phiSel_strict
#check Relative.Cohomology.Descent.Isogeny.injectNorm
#check Relative.Cohomology.Descent.Isogeny.perfect_base
#check Relative.Cohomology.Descent.Isogeny.cokernel_adjoint
#check Relative.Cohomology.Descent.Isogeny.cokernel_card
#check Relative.Cohomology.Descent.Isogeny.cokernel_dim
#check Relative.Cohomology.Descent.Isogeny.cokernel_power
#check Relative.Cohomology.Descent.Isogeny.ker_killed
#check Relative.Cohomology.Descent.Isogeny.kernel_power
#check Relative.Cohomology.Descent.Isogeny.primal_dimensions
#check Relative.Cohomology.Descent.Isogeny.norm_bounds_A
#check Relative.Cohomology.Descent.Isogeny.relative_order
#check Relative.Census.comparison
#check Relative.Pois.retract
#check Relative.Pois.first_marginal
#check Relative.Pois.first
#check Relative.Pois.truncated
#check Relative.Pois.recursion
#check Relative.Pois.raises
#check Relative.Pois.falls
#check Relative.Pois.mode
#check Relative.Stirling.step
#check Relative.Stirling.telescope
#check Relative.Stirling.bounds
#check Relative.Stirling.bdd
#check Relative.Stirling.converges
#check Relative.Stirling.remainder
#check Relative.flag_eq
#check Relative.flag_off
#check Relative.flag_nn
#check Relative.flag_le
#check Relative.flag_mono
#check Relative.freq_eq
#check Relative.avg_mono
#check Relative.avg_add
#check Relative.avg_mul
#check Relative.avg_nn
#check Relative.avg_pos
#check Relative.avg_const
#check Relative.moment_pos
#check Relative.exp_logMoment
#check Relative.expo_shift
#check Relative.expo_compare
#check Relative.Cohomology.Descent.torsion_defects
#check Relative.Cohomology.Descent.full_defects
#check Relative.Cohomology.Descent.fixed_bounds
#check Relative.Cohomology.Descent.invariant_bounds
#check Relative.Cohomology.Descent.fixed_exact
#check Relative.Cohomology.Descent.invariant_exact
#check Relative.Cohomology.Descent.full_two_bounds
#check Relative.Cohomology.Descent.Isogeny.log_ratio
#check Relative.Cohomology.Descent.Isogeny.ratio_dimension
#check Relative.Cohomology.Descent.Isogeny.rank_cancellation
#check Relative.Cohomology.Descent.Isogeny.ratio_exact
#check Relative.Cohomology.Descent.Isogeny.cokernel_bounds
#check Relative.Cohomology.Descent.Isogeny.ratio_bounds
#check Relative.Cohomology.Descent.Isogeny.strict_zero
#check Relative.Cohomology.Descent.Isogeny.quadratic
#check Relative.entropy_zero
#check Relative.entropy_nn
#check Relative.entropy_upper
#check Relative.Pois.log_atom
#check Relative.Pois.atom_exponential
#check Relative.Letters.scatter_bound
#check Relative.Letters.lost
#check Relative.Letters.PrimeSums.reserve
#check Relative.test_zero
#check Relative.tilt_zero
#check Relative.lap_zero
#check Relative.lap_eq
#check Relative.tilt_pair
#check Relative.coeff_exp
#check Relative.change_law
#check Relative.tilt_nn
#check Relative.test_bound
#check Relative.tilt_total
#check Relative.Pois.floorMass_pos
#check Relative.Pois.Band.pos
#check Relative.Pois.Band.central
#check Relative.Pois.Band.local_atom
#check Relative.Pois.Band.largest
#check Relative.Letters.distribution_d
#check Relative.Letters.Moving.into
#check Relative.Cohomology.Descent.from_nat
#check Relative.Cohomology.Descent.Observable.bound
#check Relative.Cohomology.Descent.Observable.exact_vanishing
#check Relative.Cohomology.Descent.Observable.comparison
#check Relative.spanning_basis
#check Relative.extend_restrict
#check Relative.extend_supported
#check Relative.extend_inj
#check Relative.shifted_sum
#check Relative.Comparison.tilted_lower
#check Relative.Comparison.tilted_upper
#check Relative.Pois.retain
#check Relative.Comparison.exp_total
#check Relative.Comparison.field_count
#check Relative.Comparison.realized
#check Relative.has_pivot
#check Relative.width_nn
#check Relative.project_box
#check Relative.Letters.PrimeInput.bounds
#check Relative.Sheet.grid_count
#check Relative.Sheet.Arithmetic.coordinate
#check Relative.Sheet.readout
#check Relative.Pivot.many_seeds
#check Relative.Pivot.seed_coord
#check Relative.weight_nn
#check Relative.weight_sum
#check Relative.prefLo_pos
#check Relative.prefHi_pos
#check Relative.lower_transfer
#check Relative.upper_transfer
#check Relative.Pivot.erase_nn
#check Relative.Pivot.factor
#check Relative.Pivot.diameter_card
#check Relative.Pivot.boxes_pos
#check Relative.Pivot.fibre
#check Relative.log_strip
#check Relative.logCost_nn
#check Relative.Comparison.log_count
#check Relative.Comparison.log_mgf
#check Relative.Comparison.compact_log_mgf
#check Relative.Pivot.solve
#check Relative.Pivot.pre_round
#check Relative.Pattern.positive
#check Relative.Pattern.log_factor
#check Relative.Pattern.beyond
#check Relative.Pattern.price_error
#check Relative.Pattern.count_condition
#check Relative.Census.Source.inputs
#check Relative.Census.Source.compare
#check Relative.Census.Source.upper_cost
#check Relative.Pattern.log_density
#check Relative.Pattern.from_log
#check Relative.Pattern.density
#check Relative.Pivot.high_pos
#check Relative.Pivot.upper
#check Relative.Pivot.exceptional
#check Relative.Pivot.rounding
#check Relative.Pivot.low_pos
#check Relative.Pivot.lower
#check Relative.Comparison.event_lower
#check Relative.Comparison.event_upper
#check Relative.Pattern.mass_balance
#check Relative.Pattern.transfer
#check Relative.Pattern.price_linear
#check Relative.Census.relative_scale
#check Relative.Census.configuration
#check Relative.pair_neg
#check Relative.pair_axis
#check Relative.axis_mem
#check Relative.neg_axis_mem
#check Relative.dirs_bound
#check Relative.dirs_cover
#check Relative.pair_self
#check Relative.pair_nn
#check Relative.pair_sq
#check Relative.pair_cont
#check Relative.pair_cont_left
#check Relative.pair_cont_diag
#check Relative.Scale.small_c
#check Relative.Scale.Range.cap_exp
#check Relative.Pattern.removed_cost
#check Relative.Pattern.small_loss
#check Relative.Smith.Quotients.index_pos
#check Relative.Smith.order_pos
#check Relative.Smith.order_size
#check Relative.Smith.favored_weight
#check Relative.Slice.scale
#check Relative.Slice.pos
#check Relative.Slice.bound_nn
#check Relative.Slice.from_rates
#check Relative.Smith.Height.count
#check Relative.Dual.mono
#check Relative.Dual.nonneg
#check Relative.dual_closed
#check Relative.horizon_nn
#check Relative.horizon_cut
#check Relative.dual_compact
#check Relative.log_root
#check Relative.Mertens.drift
#check Relative.band_drift
#check Relative.band_total
#check Relative.pair_ray
#check Relative.ray_exp
#check Relative.ray_sq
#check Relative.ray_norm
#check Relative.Completion.Relations.bounds
#check Relative.Completion.Relations.degree
#check Relative.Smith.radius_pos
#check Relative.Smith.height_threshold
#check Relative.Smith.log_threshold
#check Relative.Smith.admissible
#check Relative.Letters.BadSet.discBound
#check Relative.Smith.front_pos
#check Relative.Smith.harmonic_cost
#check Relative.Smith.Height.relative
#check Relative.PrimeRates.estimate
#check Relative.PrimeRates.fixed_rates
#check Relative.class_sum
#check Relative.class_pos
#check Relative.Smooth.extremum
#check Relative.Smooth.stationary
#check Relative.Smith.cover
#check Relative.Smith.raw
#check Relative.Smooth.approximate
#check Relative.Smooth.in_open
#check Relative.Smooth.closed_lift
#check Relative.Frobenius.k_one
#check Relative.Frobenius.k_pos
#check Relative.Frobenius.L_pos
#check Relative.Frobenius.B_nn
#check Relative.Frobenius.id_pos
#check Relative.Frobenius.u_pos
#check Relative.Frobenius.α_pos
#check Relative.Frobenius.μ_pos
#check Relative.Frobenius.sum_rate
#check Relative.Frobenius.A_one
#check Relative.Frobenius.A_pos
#check Relative.Frobenius.bands
#check Relative.Holder.center
#check Relative.Holder.average
#check Relative.Holder.logarithm
#check Relative.Reading.observable
#check Relative.Sheet.Groups.arithmetic
#check Relative.Smith.cost_nn
#check Relative.Smith.exponent
#check Relative.Smith.normalize
#check Relative.Smith.rank_average
#check Relative.Letters.Sourcing.input
#check Relative.freq_nn
#check Relative.freq_le_one
#check Relative.freq_mono
#check Relative.avg_sum
#check Relative.freq_union
#check Relative.freq_packing
#check Relative.freq_or
#check Relative.cov_pair
#check Relative.cov_symm
#check Relative.cov_energy
#check Relative.smooth_quad
#check Relative.Family.weights
#check Relative.Family.loss
#check Relative.Trial.Principle.replace
#check Relative.Trial.tilt_Z
#check Relative.Trial.prob_mono
#check Relative.beat_constant
#check Relative.jump_norm
#check Relative.Holder.three
#check Relative.Holder.extrapolate
#check Relative.Trial.under_zero
#check Relative.Trial.total_likelihood
#check Relative.Trial.complement
#check Relative.Trial.cover
#check Relative.Trial.unweight
#check Relative.l1_scale
#check Relative.l1_double
#check Relative.lap_upper
#check Relative.lap_floor
#check Relative.tilt_cap
#check Relative.Comparison.curvature
#check Relative.finite_gap
#check Relative.Smooth.unique
#check Relative.Holder.numerators
#check Relative.Holder.gap
#check Relative.RankMoments.holder
#check Relative.Constants.H₀_nn
#check Relative.Constants.U_one
#check Relative.Constants.lower_pos
#check Relative.Constants.upper_pos
#check Relative.Family.E_pos
#check Relative.Family.factor_pos
#check Relative.Family.capacity
#check Relative.Family.cap_size
#check Relative.same_energy
#check Relative.quad_bound
#check Relative.quadratic_dual
#check Relative.dual_of_projection
#check Relative.covariance_range
#check Relative.gaussian_compact
#check Relative.Trial.markov
#check Relative.Trial.Limits.log_change
#check Relative.Trial.Limits.half_space
#check Relative.Trial.Limits.union_bound
#check Relative.Entropic.scalar
#check Relative.Entropic.sharp
#check Relative.Entropic.test_at
#check Relative.Entropic.sublevel
#check Relative.Entropic.compact
#check Relative.Family.Prescription.anchor
#check Relative.Family.Prescription.normBound
#check Relative.Family.Prescription.range
#check Relative.Family.Prescription.mainRange
#check Relative.Family.Prescription.rates
#check Relative.Family.Prescription.estimate
#check Relative.Family.Prescription.drift
#check Relative.Family.Prescription.band
#check Relative.loss_identity
#check Relative.Comparison.uncorrected
#check Relative.loss_cap
#check Relative.Symmetric.cancel_range
#check Relative.Symmetric.regular
#check Relative.Symmetric.s_proj
#check Relative.Symmetric.fixes
#check Relative.Symmetric.s_inv
#check Relative.Symmetric.inv_s
#check Relative.root_top
#check Relative.square_top
#check Relative.log_top
#check Relative.log_speed
#check Relative.Moderate.height
#check Relative.Moderate.log_height
#check Relative.Moderate.ratio
#check Relative.class_lap
#check Relative.class_project
#check Relative.lap_sub
#check Relative.lap_error
#check Relative.Mertens.lap
#check Relative.Mertens.compact
#check Relative.Trial.Limits.upper
#check Relative.Trial.Limits.concentrate
#check Relative.Trial.Limits.untilt
#check Relative.Family.Marks.sum
#check Relative.Family.Marks.restrict
#check Relative.Family.Marks.rates
#check Relative.Family.Marks.fibre
#check Relative.Symmetric.proj_symm
#check Relative.Symmetric.penrose
#check Relative.Symmetric.Penrose.solve
#check Relative.cov_penrose
#check Relative.penrose_rate
#check Relative.pseudo_dual
#check Relative.smooth_lap
#check Relative.entropy_compact
#check Relative.entropy_tilt
#check Relative.poisson_dual
#check Relative.norm_square
#check Relative.Family.reciprocal
#check Relative.Family.BoundedFibres.tail
#check Relative.Family.BoundedFibres.total
#check Relative.Family.time_top
#check Relative.Family.cutoff_top
#check Relative.Family.threshold
#check Relative.Family.Threshold.valid
#check Relative.Family.Threshold.pos
#check Relative.Family.Threshold.bands
#check Relative.Family.Threshold.full
#check Relative.Family.Threshold.total
#check Relative.Family.Threshold.reserve
#check Relative.enlarge
#check Relative.shrink
#check Relative.Trial.Equivalent.symm
#check Relative.Trial.Equivalent.prob
#check Relative.Trial.Limits.lower
#check Relative.Trial.Limits.principle
#check Relative.Trial.Limits.poisson
#check Relative.Trial.Limits.gaussian
#check Relative.Trial.Limits.pseudoinverse
#check Relative.Family.PrimeTable.sum_error
#check Relative.Family.PrimeTable.small
#check Relative.Family.PrimeTable.prescribed
#check Relative.Census.Source.scale_le
#check Relative.Census.Source.log_pos
#check Relative.Census.Source.rank_moments
#check Relative.Idele.restriction
#check Relative.sample_log
#check Relative.large_log
#check Relative.moderate_log
#check Relative.exp_cubic
#check Relative.exp_linear
#check Relative.scale_test
#check Relative.taylor_lap
#check Relative.Family.Marks.truncate
#check Relative.windowLo_pos
#check Relative.windowHi_pos
#check Relative.Comparison.window_lower
#check Relative.Comparison.window_upper
#check Relative.Comparison.window
#check Relative.divide_error
#check Relative.root_error
#check Relative.moderate_error
#check Relative.amplitude_nn
#check Relative.test_amplitude
#check Relative.Drift.fixed
#check Relative.Drift.moving
#check Relative.Drift.expansion
#check Relative.Trial.Principle.transfer
#check Relative.pair_line
#check Relative.l1_line
#check Relative.dist_line
#check Relative.line_surj
#check Relative.dimension_one
#check Relative.in_line
#check Relative.along_compatible
#check Relative.Comparison.along_coord
#check Relative.Family.PrimeTable.high
#check Relative.Family.PrimeTable.cut_loss
#check Relative.Family.PrimeTable.regular
#check Relative.negligible_cost
#check Relative.time_small
#check Relative.fixed_small
#check Relative.Sheet.Presentation.compatible
#check Relative.Sheet.Presentation.facts
#check Relative.RankMoments.rare
#check Relative.sample_error
#check Relative.sample_rare
#check Relative.Sheet.Presentation.toLift_inj
#check Relative.Sheet.Presentation.toLift_onto
#check Relative.Sheet.Presentation.exact_fibre
#check Relative.Sheet.Presentation.at_most
#check Relative.Sheet.Presentation.cft
#check Relative.Directed.abs_t
#check Relative.Directed.position
#check Relative.Directed.separation
#check Relative.Directed.shift
#check Relative.Directed.shift_exp
#check Relative.Directed.half_weight
#check Relative.Jumps.equivalent
#check Relative.Jumps.large_equiv
#check Relative.Jumps.moderate_equiv
#check Relative.Approximation.large_limits
#check Relative.Approximation.moderate_limits
#check Relative.Family.Parameters.prescribed
#check Relative.Family.Parameters.ready
#check Relative.Tail.geometric
#check Relative.Tail.length_pos
#check Relative.Tail.length_le
#check Relative.Tail.step_sep
#check Relative.Tail.step_size
#check Relative.Family.Archive.cft
#check Relative.Family.Archive.source
#check Relative.Family.Archive.compare
#check Relative.class_quad
#check Relative.class_cov
#check Relative.Approximation.ldp
#check Relative.Approximation.mdp
#check Relative.Jumps.ldp
#check Relative.Jumps.mdp
#check Relative.Tail.cover
#check Relative.Tail.unique
#check Relative.Tail.pack
#check Relative.Comparison.fixed_mgf
#check Relative.Comparison.rank_mgf
#check Relative.Family.Ready.room
#check Relative.Family.Ready.slice
#check Relative.Family.Evidence.size
#check Relative.Family.Evidence.time
#check Relative.Family.Evidence.ready
#check Relative.Family.Evidence.realized
#check Relative.Family.Evidence.rates
#check Relative.Family.Evidence.compact
#check Relative.Family.Evidence.approx
#check Relative.tailHi_pos
#check Relative.tailLo_pos
#check Relative.Comparison.half_raw
#check Relative.Comparison.strips_bound
#check Relative.Comparison.half_weighted
#check Relative.Comparison.tail_upper
#check Relative.Family.Fixed.b_zero
#check Relative.Family.Fixed.negligible
#check Relative.Family.Evidence.adjusted_ldp
#check Relative.Family.Evidence.adjusted_mdp
#check Relative.Family.Evidence.fixed_mgf
#check Relative.Comparison.step_lower
#check Relative.Comparison.tail_lower
#check Relative.Comparison.tails
#check Relative.Benchmark.positive
#check Relative.Benchmark.sign
#check Relative.Benchmark.tilt_eq
#check Relative.Benchmark.mean
#check Relative.Benchmark.exponent
#check Relative.Benchmark.pattern
#check Relative.Benchmark.counts
#check Relative.Smith.Quotients.ClosedList.select
#check Relative.Smith.Quotients.ClosedList.favored
#check Relative.Scalar.slope_eq
#check Relative.Scalar.at_zero
#check Relative.Scalar.cont
#check Relative.Scalar.cost_cont
#check Relative.Scalar.left_limit
#check Relative.Scalar.increasing
#check Relative.Scalar.solve
#check Relative.Family.original_fixed
#check Relative.Family.original_a
#check Relative.Family.original_inert
#check Relative.Family.weights_le
#check Relative.Family.price_pos
#check Relative.Family.price_eq
#check Relative.Family.Evidence.density
#check Relative.Cohomology.period_card
#check Relative.Cohomology.Descent.many
#check Relative.Benchmark.price
#check Relative.Benchmark.quadratic
#check Relative.Scalar.test_bound
#check Relative.Scalar.attained
#check Relative.Scalar.optimal
#check Relative.Scalar.positive
#check Relative.Scalar.strict_side
#check Relative.Family.SmithInputs.input
#check Relative.Benchmark.RationalTwo.k
#check Relative.Benchmark.RationalTwo.L
#check Relative.Benchmark.RationalTwo.Z
#check Relative.Benchmark.RationalTwo.B
#check Relative.Benchmark.RationalTwo.group_rate
#check Relative.Benchmark.RationalTwo.reciprocal
#check Relative.Benchmark.RationalTwo.lambda
#check Relative.Benchmark.RationalTwo.pattern_bounds
#check Relative.Benchmark.root_scale
#check Relative.Benchmark.benchmark_cost
#check Relative.Family.Evidence.jumps
#check Relative.Family.Evidence.rank_ldp
#check Relative.Family.Evidence.rank_mdp
#check Relative.Family.Evidence.fixed_ldp
#check Relative.Family.Evidence.fixed_mdp
#check Relative.Family.Evidence.rank_mgf
#check Relative.Family.Evidence.fixed_rank_mgf
#check Relative.Scalar.upper
#check Relative.Scalar.lower
#check Relative.Scalar.exact_log
#check Relative.Family.Evidence.tails
#check Relative.Census.Generators.cover
#check Relative.Family.Archive.actual
#check Relative.Family.Archive.periods
#check Relative.Benchmark.RationalTwo.density
#check Relative.Benchmark.RationalTwo.tail
#check Relative.Family.below_eq
#check Relative.Family.Evidence.strict_tail
#check Relative.Family.Evidence.torsors
#check Relative.Cohomology.Descent.Isogeny.unlog
#check Relative.Family.Archive.quotient
#check Relative.Family.Evidence.rank_limit
#check Relative.Family.Evidence.mean_quotient
#check Relative.Family.Evidence.exponent_three
#check Relative.Orbits.fixed_exp
#check Relative.Orbits.orbit_exponent
#check Relative.Orbits.tuple_exp
#check Relative.Family.Evidence.orbit_moments
#check Relative.Orbits.drop_mul
#check Relative.Orbits.point_low
#check Relative.Orbits.avoid
#check Relative.Orbits.point_high
#check Relative.Cohomology.Perfect.represents
#check Relative.Cohomology.Perfect.separate
#check Relative.Cohomology.charLift_mk
#check Relative.Cohomology.Perfect.descend_mk
#check Relative.Cohomology.Perfect.descend_bijective
#check Relative.Orbits.drop_test
#check Relative.Orbits.smaller
#check Relative.Cohomology.Perfect.transpose
#check Relative.Cohomology.Perfect.image_ann
#check Relative.Cohomology.Perfect.killed
#check Relative.Orbits.length_pos
#check Relative.Orbits.all_pos
#check Relative.Orbits.marked_scale
#check Relative.Pois.finite_mass
#check Relative.Pois.normalized
#check Relative.Pois.prob_nn
#check Relative.Pois.summable_event
#check Relative.Pois.prob_univ
#check Relative.Pois.convert_sum
#check Relative.Pois.bounded_sum
#check Relative.Family.Evidence.window
#check Relative.Cohomology.Descent.Dual.embedding_bijective
#check Relative.Cohomology.Descent.Isogeny.characterIso_apply
#check Relative.Cohomology.Descent.Isogeny.cokernel_killed
#check Relative.Auxiliary.finite_columns
#check Relative.Auxiliary.away
#check Relative.Auxiliary.vanish
#check Relative.Auxiliary.split_support
#check Relative.Auxiliary.complete
#check Relative.Auxiliary.multiplicity
#check Relative.Euler.append_lower
#check Relative.Euler.lower_box
#check Relative.Comparison.inner_set
#check Relative.Census.Source.outer_set
#check Relative.compact_tilts
#check Relative.window_time
#check Relative.equivalent_norm
#check Relative.Census.Source.top_rank
#check Relative.Family.Evidence.torsor_size
#check Relative.Family.Evidence.monomials
#check Relative.Family.Evidence.any_window
#check Relative.Cohomology.Descent.Isogeny.power
#check Relative.Letters.fixed_source
#check Relative.Frobenius.origin
#check Relative.Frobenius.centered
#check Relative.Frobenius.image
#check Relative.Frobenius.degrees
#check Relative.Auxiliary.charge_change
#check Relative.Auxiliary.lift_weight
#check Relative.Euler.two_sided
#check Relative.Scalar.derivative
#check Relative.Scalar.line_lap
#check Relative.Scalar.line_mean
#check Relative.Family.marginal_slope
#check Relative.Family.Evidence.scalar_tails
#check Relative.Family.Evidence.total_rank
#check Relative.Family.Evidence.fixed_sum
#check Relative.Family.Evidence.uncorrected
#check Relative.Family.Evidence.column_pos
#check Relative.Family.Evidence.room_for
#check Relative.Family.Evidence.sets
#check Relative.pair_collect
#check Relative.lap_collect
#check Relative.Family.Evidence.joint
#check Relative.Benchmark.two_table
#check Relative.Benchmark.three_table
#check Relative.Family.Evidence.trivial_entry
#check Relative.Article.arithmetic
#check Relative.Article.complete_orders
#check Relative.Article.scale
#check Relative.Article.intensity
#check Relative.Article.fixed
#check Relative.Article.configuration
#check Relative.Article.windows
#check Relative.Article.adjusted
#check Relative.Article.rank_removal

#print axioms Relative.pair_add
#print axioms Relative.bump_self
#print axioms Relative.bump_inj
#print axioms Relative.unbump
#print axioms Relative.total_bump
#print axioms Relative.le_total
#print axioms Relative.counts_induction
#print axioms Relative.coeff_nonneg
#print axioms Relative.coeff_pos
#print axioms Relative.coeff_zero
#print axioms Relative.coeff_bump
#print axioms Relative.Pool.weight_nn
#print axioms Relative.Pool.rates_nn
#print axioms Relative.Pool.mass_nn
#print axioms Relative.Pool.mem_sets
#print axioms Relative.Pool.mem_avail
#print axioms Relative.Pool.mem_fibre
#print axioms Relative.Pool.mem_batch
#print axioms Relative.Pool.mem_next
#print axioms Relative.Pool.fresh.notMem
#print axioms Relative.Pool.not_mem_of_avail
#print axioms Relative.Pool.next_sub
#print axioms Relative.Pool.insert_sets
#print axioms Relative.Pool.erase_sets
#print axioms Relative.Pool.count_insert
#print axioms Relative.Pool.erase_fibre
#print axioms Relative.Pool.insert_fibre
#print axioms Relative.Pool.point
#print axioms Relative.Pool.point_color
#print axioms Relative.Pool.weight_insert
#print axioms Relative.Pool.point_sum
#print axioms Relative.Pool.mass_bump
#print axioms Relative.Pool.fibre_zero
#print axioms Relative.Pool.mass_zero
#print axioms Relative.Pool.coeff_nn
#print axioms Relative.Pool.mass_upper
#print axioms Relative.Pool.cost_step
#print axioms Relative.Pool.cost_zero
#print axioms Relative.Pool.rate_cost
#print axioms Relative.Pool.budget
#print axioms Relative.Pool.blocked_nn
#print axioms Relative.Pool.scatter_nn
#print axioms Relative.Pool.loss
#print axioms Relative.Pool.shortfall
#print axioms Relative.Pool.collision_bound
#print axioms Relative.marker
#print axioms Relative.Pool.retained
#print axioms Relative.Pool.enough
#print axioms Relative.pack
#print axioms Relative.sum_split_le
#print axioms Relative.bin_sum
#print axioms Relative.bounded_lifts
#print axioms Relative.one_lift
#print axioms Relative.Euler.factored
#print axioms Relative.Euler.upper
#print axioms Relative.Euler.log_defect
#print axioms Relative.Euler.lower
#print axioms Relative.Euler.unmarked
#print axioms Relative.Euler.point_first
#print axioms Relative.Euler.retain
#print axioms Relative.charge_insert
#print axioms Relative.charge_split
#print axioms Relative.harm_prod
#print axioms Relative.Euler.log_pointed
#print axioms Relative.Euler.log_slack
#print axioms Relative.Euler.upper_box
#print axioms Relative.Cohomology.mem_tor
#print axioms Relative.Cohomology.order_map
#print axioms Relative.Cohomology.order_onto
#print axioms Relative.Cohomology.order_exact
#print axioms Relative.Cohomology.v_congr
#print axioms Relative.Cohomology.v_count
#print axioms Relative.Cohomology.v_map
#print axioms Relative.Cohomology.v_onto
#print axioms Relative.Cohomology.v_exact
#print axioms Relative.Cohomology.v_sub
#print axioms Relative.Cohomology.v_inj
#print axioms Relative.Cohomology.v_killed
#print axioms Relative.Cohomology.v_tor_zero
#print axioms Relative.charge_dominates
#print axioms Relative.unique_large
#print axioms Relative.last_inj
#print axioms Relative.mem_shell
#print axioms Relative.shell_large
#print axioms Relative.shell_append
#print axioms Relative.Completion.relation_size
#print axioms Relative.Completion.all_targets
#print axioms Relative.Completion.marked_density
#print axioms Relative.Completion.kummer_degree
#print axioms Relative.Completion.shell_norm
#print axioms Relative.Completion.minorant
#print axioms Relative.Completion.cover
#print axioms Relative.Completion.majorant
#print axioms Relative.Completion.density_bracket
#print axioms Relative.Completion.discriminant
#print axioms Relative.Completion.disc_envelope
#print axioms Relative.coeff_mono
#print axioms Relative.coeff_tilt
#print axioms Relative.coeff_compare
#print axioms Relative.Pool.lower_harmonic
#print axioms Relative.Scale.C_pos
#print axioms Relative.Scale.c_pos
#print axioms Relative.Scale.scale_id
#print axioms Relative.Scale.cut_bound
#print axioms Relative.Scale.Range.kp
#print axioms Relative.Scale.Range.origin
#print axioms Relative.Scale.Range.Tpos
#print axioms Relative.Scale.Range.zpos
#print axioms Relative.Scale.Range.ylarge
#print axioms Relative.Scale.Range.ypos
#print axioms Relative.Scale.Range.upos
#print axioms Relative.Scale.Range.zy
#print axioms Relative.Scale.Range.anchor_lower
#print axioms Relative.Scale.Range.x_condition
#print axioms Relative.Completion.growth
#print axioms Relative.Completion.log_cost
#print axioms Relative.Completion.smooth_error
#print axioms Relative.Completion.discard_error
#print axioms Relative.Scale.exp_half_sq
#print axioms Relative.Scale.root_range
#print axioms Relative.Scale.Range.full_cap
#print axioms Relative.Scale.Range.cap_cut
#print axioms Relative.Scale.Range.exp_lower
#print axioms Relative.Scale.Range.log_lower
#print axioms Relative.Completion.low_rationals
#print axioms Relative.Completion.atMost.sub
#print axioms Relative.Completion.Gap.weight
#print axioms Relative.Letters.weight_exp
#print axioms Relative.Letters.split
#print axioms Relative.Letters.mem_feasible
#print axioms Relative.Letters.subset
#print axioms Relative.Letters.cover
#print axioms Relative.Completion.Classes.d_nn
#print axioms Relative.Completion.Classes.sum_R
#print axioms Relative.Completion.Classes.sharp
#print axioms Relative.Letters.boosted
#print axioms Relative.Letters.boost_nn
#print axioms Relative.Letters.boost_sum
#print axioms Relative.Letters.euler_bound
#print axioms Relative.Letters.tiny_bound
#print axioms Relative.Letters.excess_bound
#print axioms Relative.Letters.rankin
#print axioms Relative.Scale.Range.jump
#print axioms Relative.Scale.Range.beat_two
#print axioms Relative.Scale.Range.root
#print axioms Relative.Scale.Range.big_u
#print axioms Relative.Scale.Range.separation
#print axioms Relative.Scale.Range.margin
#print axioms Relative.Completion.difference
#print axioms Relative.Completion.supply
#print axioms Relative.Completion.step
#print axioms Relative.Completion.dyadic
#print axioms Relative.star_pos
#print axioms Relative.star_mul
#print axioms Relative.star_error
#print axioms Relative.Letters.exceptional
#print axioms Relative.Letters.intensity_sum
#print axioms Relative.Letters.tilt_budget
#print axioms Relative.Letters.shells_of_R
#print axioms Relative.Letters.Shells.cumulative
#print axioms Relative.Letters.seed_facts
#print axioms Relative.Letters.last_fresh
#print axioms Relative.Letters.initial_insert
#print axioms Relative.Letters.grown_facts
#print axioms Relative.Letters.tag_charge
#print axioms Relative.Letters.mem_marked
#print axioms Relative.Letters.marked_nonempty
#print axioms Relative.Letters.marked_fibre
#print axioms Relative.Letters.count_residue
#print axioms Relative.Letters.allowed_erase
#print axioms Relative.Letters.permitted_bound
#print axioms Relative.Letters.drop_pack
#print axioms Relative.Letters.part_upper
#print axioms Relative.Letters.last_number
#print axioms Relative.Letters.growth_harmonic
#print axioms Relative.Letters.growth_lower
#print axioms Relative.pair_comm
#print axioms Relative.pair_sub
#print axioms Relative.pair_smul
#print axioms Relative.pair_smul_left
#print axioms Relative.pair_add_left
#print axioms Relative.pair_zero
#print axioms Relative.zero_pair
#print axioms Relative.l1_nn
#print axioms Relative.coord_le
#print axioms Relative.pair_norm
#print axioms Relative.pair_dist
#print axioms Relative.project_apply
#print axioms Relative.pair_project
#print axioms Relative.grid_bump
#print axioms Relative.grid_dist
#print axioms Relative.Sheet.CFT.split_sum
#print axioms Relative.Sheet.CFT.restrict
#print axioms Relative.Sheet.CFT.raised_card
#print axioms Relative.Sheet.raised_pack
#print axioms Relative.localTilt_pos
#print axioms Relative.count_transform
#print axioms Relative.Sheet.near_raised
#print axioms Relative.Sheet.near_good
#print axioms Relative.Cohomology.onTor_val
#print axioms Relative.Cohomology.onTor_injective
#print axioms Relative.Cohomology.tor_ker_order
#print axioms Relative.Cohomology.tor_rank
#print axioms Relative.Cohomology.tor_middle
#print axioms Relative.Cohomology.tor_tail
#print axioms Relative.Cohomology.tor_exact
#print axioms Relative.Cohomology.multiple_loc
#print axioms Relative.Cohomology.finite_w
#print axioms Relative.Cohomology.multiple_count
#print axioms Relative.Cohomology.finite_v
#print axioms Relative.Cohomology.invariant_order
#print axioms Relative.Cohomology.full_two
#print axioms Relative.Cohomology.selIn_injective
#print axioms Relative.Cohomology.selLift
#print axioms Relative.Cohomology.selOut_spec
#print axioms Relative.Cohomology.selOut_onto
#print axioms Relative.Cohomology.sel_exact
#print axioms Relative.Cohomology.sel_dimension
#print axioms Relative.Cohomology.sel_left_square
#print axioms Relative.Cohomology.sel_right_square
#print axioms Relative.Cohomology.sel_restrict
#print axioms Relative.Cohomology.liftOf_spec
#print axioms Relative.Cohomology.lift_independent
#print axioms Relative.Cohomology.remainder_value
#print axioms Relative.Cohomology.remainder_kernel
#print axioms Relative.Cohomology.restricted_image_order
#print axioms Relative.Cohomology.remainder_count
#print axioms Relative.Sheet.lower
#print axioms Relative.Sheet.good_upper
#print axioms Relative.Sheet.other_tiny
#print axioms Relative.Sheet.other_upper
#print axioms Relative.Envelope.shrink
#print axioms Relative.star_mono
#print axioms Relative.star_floor
#print axioms Relative.Cohomology.char_sum
#print axioms Relative.Cohomology.Perfect.sizes
#print axioms Relative.Cohomology.Perfect.ann
#print axioms Relative.Cohomology.Perfect.adjoint
#print axioms Relative.Cohomology.Descent.Dual.intersection
#print axioms Relative.Cohomology.Descent.Dual.kernel_card
#print axioms Relative.Cohomology.Perfect.smul_swap
#print axioms Relative.Cohomology.Perfect.torsion_orders
#print axioms Relative.Cohomology.phi_kernel
#print axioms Relative.Cohomology.phi_reverse
#print axioms Relative.Cohomology.reverse_phi
#print axioms Relative.Cohomology.dual_square
#print axioms Relative.Panel.Valid.price_pos
#print axioms Relative.Panel.Valid.cost_pos
#print axioms Relative.Sheet.upper_cost
#print axioms Relative.Sheet.compare
#print axioms Relative.Census.label_count
#print axioms Relative.Census.labels_pos
#print axioms Relative.Census.tally
#print axioms Relative.Census.measure_clear
#print axioms Relative.Stirling.increases
#print axioms Relative.Stirling.midpoint
#print axioms Relative.Stirling.endpoints
#print axioms Relative.Stirling.two_sided
#print axioms Relative.Pois.atom_nn
#print axioms Relative.Pois.atom_pos
#print axioms Relative.Pois.mass_nn
#print axioms Relative.Pois.factor
#print axioms Relative.Pois.series
#print axioms Relative.Pois.atom_sum
#print axioms Relative.Pois.product_bound
#print axioms Relative.Pois.mass_sum
#print axioms Relative.Pois.coeff_sum
#print axioms Relative.Pois.approach
#print axioms Relative.Cohomology.Descent.Isogeny.phiSel_iff
#print axioms Relative.Cohomology.local_dimension
#print axioms Relative.Cohomology.Descent.emb_base
#print axioms Relative.Cohomology.Descent.finite_points
#print axioms Relative.Cohomology.Descent.finite_relaxed
#print axioms Relative.Cohomology.Descent.finite_base
#print axioms Relative.Cohomology.Descent.finite_h2
#print axioms Relative.Cohomology.Descent.finite_inflation
#print axioms Relative.Cohomology.Descent.regular
#print axioms Relative.Cohomology.Descent.relaxed
#print axioms Relative.Cohomology.Descent.relaxation
#print axioms Relative.Cohomology.Descent.norm_bounds
#print axioms Relative.Cohomology.Descent.herbrand
#print axioms Relative.Cohomology.Descent.image_dimension
#print axioms Relative.Cohomology.Descent.Isogeny.phiSel_strict
#print axioms Relative.Cohomology.Descent.Isogeny.injectNorm
#print axioms Relative.Cohomology.Descent.Isogeny.perfect_base
#print axioms Relative.Cohomology.Descent.Isogeny.cokernel_adjoint
#print axioms Relative.Cohomology.Descent.Isogeny.cokernel_card
#print axioms Relative.Cohomology.Descent.Isogeny.cokernel_dim
#print axioms Relative.Cohomology.Descent.Isogeny.cokernel_power
#print axioms Relative.Cohomology.Descent.Isogeny.ker_killed
#print axioms Relative.Cohomology.Descent.Isogeny.kernel_power
#print axioms Relative.Cohomology.Descent.Isogeny.primal_dimensions
#print axioms Relative.Cohomology.Descent.Isogeny.norm_bounds_A
#print axioms Relative.Cohomology.Descent.Isogeny.relative_order
#print axioms Relative.Census.comparison
#print axioms Relative.Pois.retract
#print axioms Relative.Pois.first_marginal
#print axioms Relative.Pois.first
#print axioms Relative.Pois.truncated
#print axioms Relative.Pois.recursion
#print axioms Relative.Pois.raises
#print axioms Relative.Pois.falls
#print axioms Relative.Pois.mode
#print axioms Relative.Stirling.step
#print axioms Relative.Stirling.telescope
#print axioms Relative.Stirling.bounds
#print axioms Relative.Stirling.bdd
#print axioms Relative.Stirling.converges
#print axioms Relative.Stirling.remainder
#print axioms Relative.flag_eq
#print axioms Relative.flag_off
#print axioms Relative.flag_nn
#print axioms Relative.flag_le
#print axioms Relative.flag_mono
#print axioms Relative.freq_eq
#print axioms Relative.avg_mono
#print axioms Relative.avg_add
#print axioms Relative.avg_mul
#print axioms Relative.avg_nn
#print axioms Relative.avg_pos
#print axioms Relative.avg_const
#print axioms Relative.moment_pos
#print axioms Relative.exp_logMoment
#print axioms Relative.expo_shift
#print axioms Relative.expo_compare
#print axioms Relative.Cohomology.Descent.torsion_defects
#print axioms Relative.Cohomology.Descent.full_defects
#print axioms Relative.Cohomology.Descent.fixed_bounds
#print axioms Relative.Cohomology.Descent.invariant_bounds
#print axioms Relative.Cohomology.Descent.fixed_exact
#print axioms Relative.Cohomology.Descent.invariant_exact
#print axioms Relative.Cohomology.Descent.full_two_bounds
#print axioms Relative.Cohomology.Descent.Isogeny.log_ratio
#print axioms Relative.Cohomology.Descent.Isogeny.ratio_dimension
#print axioms Relative.Cohomology.Descent.Isogeny.rank_cancellation
#print axioms Relative.Cohomology.Descent.Isogeny.ratio_exact
#print axioms Relative.Cohomology.Descent.Isogeny.cokernel_bounds
#print axioms Relative.Cohomology.Descent.Isogeny.ratio_bounds
#print axioms Relative.Cohomology.Descent.Isogeny.strict_zero
#print axioms Relative.Cohomology.Descent.Isogeny.quadratic
#print axioms Relative.entropy_zero
#print axioms Relative.entropy_nn
#print axioms Relative.entropy_upper
#print axioms Relative.Pois.log_atom
#print axioms Relative.Pois.atom_exponential
#print axioms Relative.Letters.scatter_bound
#print axioms Relative.Letters.lost
#print axioms Relative.Letters.PrimeSums.reserve
#print axioms Relative.test_zero
#print axioms Relative.tilt_zero
#print axioms Relative.lap_zero
#print axioms Relative.lap_eq
#print axioms Relative.tilt_pair
#print axioms Relative.coeff_exp
#print axioms Relative.change_law
#print axioms Relative.tilt_nn
#print axioms Relative.test_bound
#print axioms Relative.tilt_total
#print axioms Relative.Pois.floorMass_pos
#print axioms Relative.Pois.Band.pos
#print axioms Relative.Pois.Band.central
#print axioms Relative.Pois.Band.local_atom
#print axioms Relative.Pois.Band.largest
#print axioms Relative.Letters.distribution_d
#print axioms Relative.Letters.Moving.into
#print axioms Relative.Cohomology.Descent.from_nat
#print axioms Relative.Cohomology.Descent.Observable.bound
#print axioms Relative.Cohomology.Descent.Observable.exact_vanishing
#print axioms Relative.Cohomology.Descent.Observable.comparison
#print axioms Relative.spanning_basis
#print axioms Relative.extend_restrict
#print axioms Relative.extend_supported
#print axioms Relative.extend_inj
#print axioms Relative.shifted_sum
#print axioms Relative.Comparison.tilted_lower
#print axioms Relative.Comparison.tilted_upper
#print axioms Relative.Pois.retain
#print axioms Relative.Comparison.exp_total
#print axioms Relative.Comparison.field_count
#print axioms Relative.Comparison.realized
#print axioms Relative.has_pivot
#print axioms Relative.width_nn
#print axioms Relative.project_box
#print axioms Relative.Letters.PrimeInput.bounds
#print axioms Relative.Sheet.grid_count
#print axioms Relative.Sheet.Arithmetic.coordinate
#print axioms Relative.Sheet.readout
#print axioms Relative.Pivot.many_seeds
#print axioms Relative.Pivot.seed_coord
#print axioms Relative.weight_nn
#print axioms Relative.weight_sum
#print axioms Relative.prefLo_pos
#print axioms Relative.prefHi_pos
#print axioms Relative.lower_transfer
#print axioms Relative.upper_transfer
#print axioms Relative.Pivot.erase_nn
#print axioms Relative.Pivot.factor
#print axioms Relative.Pivot.diameter_card
#print axioms Relative.Pivot.boxes_pos
#print axioms Relative.Pivot.fibre
#print axioms Relative.log_strip
#print axioms Relative.logCost_nn
#print axioms Relative.Comparison.log_count
#print axioms Relative.Comparison.log_mgf
#print axioms Relative.Comparison.compact_log_mgf
#print axioms Relative.Pivot.solve
#print axioms Relative.Pivot.pre_round
#print axioms Relative.Pattern.positive
#print axioms Relative.Pattern.log_factor
#print axioms Relative.Pattern.beyond
#print axioms Relative.Pattern.price_error
#print axioms Relative.Pattern.count_condition
#print axioms Relative.Census.Source.inputs
#print axioms Relative.Census.Source.compare
#print axioms Relative.Census.Source.upper_cost
#print axioms Relative.Pattern.log_density
#print axioms Relative.Pattern.from_log
#print axioms Relative.Pattern.density
#print axioms Relative.Pivot.high_pos
#print axioms Relative.Pivot.upper
#print axioms Relative.Pivot.exceptional
#print axioms Relative.Pivot.rounding
#print axioms Relative.Pivot.low_pos
#print axioms Relative.Pivot.lower
#print axioms Relative.Comparison.event_lower
#print axioms Relative.Comparison.event_upper
#print axioms Relative.Pattern.mass_balance
#print axioms Relative.Pattern.transfer
#print axioms Relative.Pattern.price_linear
#print axioms Relative.Census.relative_scale
#print axioms Relative.Census.configuration
#print axioms Relative.pair_neg
#print axioms Relative.pair_axis
#print axioms Relative.axis_mem
#print axioms Relative.neg_axis_mem
#print axioms Relative.dirs_bound
#print axioms Relative.dirs_cover
#print axioms Relative.pair_self
#print axioms Relative.pair_nn
#print axioms Relative.pair_sq
#print axioms Relative.pair_cont
#print axioms Relative.pair_cont_left
#print axioms Relative.pair_cont_diag
#print axioms Relative.Scale.small_c
#print axioms Relative.Scale.Range.cap_exp
#print axioms Relative.Pattern.removed_cost
#print axioms Relative.Pattern.small_loss
#print axioms Relative.Smith.Quotients.index_pos
#print axioms Relative.Smith.order_pos
#print axioms Relative.Smith.order_size
#print axioms Relative.Smith.favored_weight
#print axioms Relative.Slice.scale
#print axioms Relative.Slice.pos
#print axioms Relative.Slice.bound_nn
#print axioms Relative.Slice.from_rates
#print axioms Relative.Smith.Height.count
#print axioms Relative.Dual.mono
#print axioms Relative.Dual.nonneg
#print axioms Relative.dual_closed
#print axioms Relative.horizon_nn
#print axioms Relative.horizon_cut
#print axioms Relative.dual_compact
#print axioms Relative.log_root
#print axioms Relative.Mertens.drift
#print axioms Relative.band_drift
#print axioms Relative.band_total
#print axioms Relative.pair_ray
#print axioms Relative.ray_exp
#print axioms Relative.ray_sq
#print axioms Relative.ray_norm
#print axioms Relative.Completion.Relations.bounds
#print axioms Relative.Completion.Relations.degree
#print axioms Relative.Smith.radius_pos
#print axioms Relative.Smith.height_threshold
#print axioms Relative.Smith.log_threshold
#print axioms Relative.Smith.admissible
#print axioms Relative.Letters.BadSet.discBound
#print axioms Relative.Smith.front_pos
#print axioms Relative.Smith.harmonic_cost
#print axioms Relative.Smith.Height.relative
#print axioms Relative.PrimeRates.estimate
#print axioms Relative.PrimeRates.fixed_rates
#print axioms Relative.class_sum
#print axioms Relative.class_pos
#print axioms Relative.Smooth.extremum
#print axioms Relative.Smooth.stationary
#print axioms Relative.Smith.cover
#print axioms Relative.Smith.raw
#print axioms Relative.Smooth.approximate
#print axioms Relative.Smooth.in_open
#print axioms Relative.Smooth.closed_lift
#print axioms Relative.Frobenius.k_one
#print axioms Relative.Frobenius.k_pos
#print axioms Relative.Frobenius.L_pos
#print axioms Relative.Frobenius.B_nn
#print axioms Relative.Frobenius.id_pos
#print axioms Relative.Frobenius.u_pos
#print axioms Relative.Frobenius.α_pos
#print axioms Relative.Frobenius.μ_pos
#print axioms Relative.Frobenius.sum_rate
#print axioms Relative.Frobenius.A_one
#print axioms Relative.Frobenius.A_pos
#print axioms Relative.Frobenius.bands
#print axioms Relative.Holder.center
#print axioms Relative.Holder.average
#print axioms Relative.Holder.logarithm
#print axioms Relative.Reading.observable
#print axioms Relative.Sheet.Groups.arithmetic
#print axioms Relative.Smith.cost_nn
#print axioms Relative.Smith.exponent
#print axioms Relative.Smith.normalize
#print axioms Relative.Smith.rank_average
#print axioms Relative.Letters.Sourcing.input
#print axioms Relative.freq_nn
#print axioms Relative.freq_le_one
#print axioms Relative.freq_mono
#print axioms Relative.avg_sum
#print axioms Relative.freq_union
#print axioms Relative.freq_packing
#print axioms Relative.freq_or
#print axioms Relative.cov_pair
#print axioms Relative.cov_symm
#print axioms Relative.cov_energy
#print axioms Relative.smooth_quad
#print axioms Relative.Family.weights
#print axioms Relative.Family.loss
#print axioms Relative.Trial.Principle.replace
#print axioms Relative.Trial.tilt_Z
#print axioms Relative.Trial.prob_mono
#print axioms Relative.beat_constant
#print axioms Relative.jump_norm
#print axioms Relative.Holder.three
#print axioms Relative.Holder.extrapolate
#print axioms Relative.Trial.under_zero
#print axioms Relative.Trial.total_likelihood
#print axioms Relative.Trial.complement
#print axioms Relative.Trial.cover
#print axioms Relative.Trial.unweight
#print axioms Relative.l1_scale
#print axioms Relative.l1_double
#print axioms Relative.lap_upper
#print axioms Relative.lap_floor
#print axioms Relative.tilt_cap
#print axioms Relative.Comparison.curvature
#print axioms Relative.finite_gap
#print axioms Relative.Smooth.unique
#print axioms Relative.Holder.numerators
#print axioms Relative.Holder.gap
#print axioms Relative.RankMoments.holder
#print axioms Relative.Constants.H₀_nn
#print axioms Relative.Constants.U_one
#print axioms Relative.Constants.lower_pos
#print axioms Relative.Constants.upper_pos
#print axioms Relative.Family.E_pos
#print axioms Relative.Family.factor_pos
#print axioms Relative.Family.capacity
#print axioms Relative.Family.cap_size
#print axioms Relative.same_energy
#print axioms Relative.quad_bound
#print axioms Relative.quadratic_dual
#print axioms Relative.dual_of_projection
#print axioms Relative.covariance_range
#print axioms Relative.gaussian_compact
#print axioms Relative.Trial.markov
#print axioms Relative.Trial.Limits.log_change
#print axioms Relative.Trial.Limits.half_space
#print axioms Relative.Trial.Limits.union_bound
#print axioms Relative.Entropic.scalar
#print axioms Relative.Entropic.sharp
#print axioms Relative.Entropic.test_at
#print axioms Relative.Entropic.sublevel
#print axioms Relative.Entropic.compact
#print axioms Relative.Family.Prescription.anchor
#print axioms Relative.Family.Prescription.normBound
#print axioms Relative.Family.Prescription.range
#print axioms Relative.Family.Prescription.mainRange
#print axioms Relative.Family.Prescription.rates
#print axioms Relative.Family.Prescription.estimate
#print axioms Relative.Family.Prescription.drift
#print axioms Relative.Family.Prescription.band
#print axioms Relative.loss_identity
#print axioms Relative.Comparison.uncorrected
#print axioms Relative.loss_cap
#print axioms Relative.Symmetric.cancel_range
#print axioms Relative.Symmetric.regular
#print axioms Relative.Symmetric.s_proj
#print axioms Relative.Symmetric.fixes
#print axioms Relative.Symmetric.s_inv
#print axioms Relative.Symmetric.inv_s
#print axioms Relative.root_top
#print axioms Relative.square_top
#print axioms Relative.log_top
#print axioms Relative.log_speed
#print axioms Relative.Moderate.height
#print axioms Relative.Moderate.log_height
#print axioms Relative.Moderate.ratio
#print axioms Relative.class_lap
#print axioms Relative.class_project
#print axioms Relative.lap_sub
#print axioms Relative.lap_error
#print axioms Relative.Mertens.lap
#print axioms Relative.Mertens.compact
#print axioms Relative.Trial.Limits.upper
#print axioms Relative.Trial.Limits.concentrate
#print axioms Relative.Trial.Limits.untilt
#print axioms Relative.Family.Marks.sum
#print axioms Relative.Family.Marks.restrict
#print axioms Relative.Family.Marks.rates
#print axioms Relative.Family.Marks.fibre
#print axioms Relative.Symmetric.proj_symm
#print axioms Relative.Symmetric.penrose
#print axioms Relative.Symmetric.Penrose.solve
#print axioms Relative.cov_penrose
#print axioms Relative.penrose_rate
#print axioms Relative.pseudo_dual
#print axioms Relative.smooth_lap
#print axioms Relative.entropy_compact
#print axioms Relative.entropy_tilt
#print axioms Relative.poisson_dual
#print axioms Relative.norm_square
#print axioms Relative.Family.reciprocal
#print axioms Relative.Family.BoundedFibres.tail
#print axioms Relative.Family.BoundedFibres.total
#print axioms Relative.Family.time_top
#print axioms Relative.Family.cutoff_top
#print axioms Relative.Family.threshold
#print axioms Relative.Family.Threshold.valid
#print axioms Relative.Family.Threshold.pos
#print axioms Relative.Family.Threshold.bands
#print axioms Relative.Family.Threshold.full
#print axioms Relative.Family.Threshold.total
#print axioms Relative.Family.Threshold.reserve
#print axioms Relative.enlarge
#print axioms Relative.shrink
#print axioms Relative.Trial.Equivalent.symm
#print axioms Relative.Trial.Equivalent.prob
#print axioms Relative.Trial.Limits.lower
#print axioms Relative.Trial.Limits.principle
#print axioms Relative.Trial.Limits.poisson
#print axioms Relative.Trial.Limits.gaussian
#print axioms Relative.Trial.Limits.pseudoinverse
#print axioms Relative.Family.PrimeTable.sum_error
#print axioms Relative.Family.PrimeTable.small
#print axioms Relative.Family.PrimeTable.prescribed
#print axioms Relative.Census.Source.scale_le
#print axioms Relative.Census.Source.log_pos
#print axioms Relative.Census.Source.rank_moments
#print axioms Relative.Idele.restriction
#print axioms Relative.sample_log
#print axioms Relative.large_log
#print axioms Relative.moderate_log
#print axioms Relative.exp_cubic
#print axioms Relative.exp_linear
#print axioms Relative.scale_test
#print axioms Relative.taylor_lap
#print axioms Relative.Family.Marks.truncate
#print axioms Relative.windowLo_pos
#print axioms Relative.windowHi_pos
#print axioms Relative.Comparison.window_lower
#print axioms Relative.Comparison.window_upper
#print axioms Relative.Comparison.window
#print axioms Relative.divide_error
#print axioms Relative.root_error
#print axioms Relative.moderate_error
#print axioms Relative.amplitude_nn
#print axioms Relative.test_amplitude
#print axioms Relative.Drift.fixed
#print axioms Relative.Drift.moving
#print axioms Relative.Drift.expansion
#print axioms Relative.Trial.Principle.transfer
#print axioms Relative.pair_line
#print axioms Relative.l1_line
#print axioms Relative.dist_line
#print axioms Relative.line_surj
#print axioms Relative.dimension_one
#print axioms Relative.in_line
#print axioms Relative.along_compatible
#print axioms Relative.Comparison.along_coord
#print axioms Relative.Family.PrimeTable.high
#print axioms Relative.Family.PrimeTable.cut_loss
#print axioms Relative.Family.PrimeTable.regular
#print axioms Relative.negligible_cost
#print axioms Relative.time_small
#print axioms Relative.fixed_small
#print axioms Relative.Sheet.Presentation.compatible
#print axioms Relative.Sheet.Presentation.facts
#print axioms Relative.RankMoments.rare
#print axioms Relative.sample_error
#print axioms Relative.sample_rare
#print axioms Relative.Sheet.Presentation.toLift_inj
#print axioms Relative.Sheet.Presentation.toLift_onto
#print axioms Relative.Sheet.Presentation.exact_fibre
#print axioms Relative.Sheet.Presentation.at_most
#print axioms Relative.Sheet.Presentation.cft
#print axioms Relative.Directed.abs_t
#print axioms Relative.Directed.position
#print axioms Relative.Directed.separation
#print axioms Relative.Directed.shift
#print axioms Relative.Directed.shift_exp
#print axioms Relative.Directed.half_weight
#print axioms Relative.Jumps.equivalent
#print axioms Relative.Jumps.large_equiv
#print axioms Relative.Jumps.moderate_equiv
#print axioms Relative.Approximation.large_limits
#print axioms Relative.Approximation.moderate_limits
#print axioms Relative.Family.Parameters.prescribed
#print axioms Relative.Family.Parameters.ready
#print axioms Relative.Tail.geometric
#print axioms Relative.Tail.length_pos
#print axioms Relative.Tail.length_le
#print axioms Relative.Tail.step_sep
#print axioms Relative.Tail.step_size
#print axioms Relative.Family.Archive.cft
#print axioms Relative.Family.Archive.source
#print axioms Relative.Family.Archive.compare
#print axioms Relative.class_quad
#print axioms Relative.class_cov
#print axioms Relative.Approximation.ldp
#print axioms Relative.Approximation.mdp
#print axioms Relative.Jumps.ldp
#print axioms Relative.Jumps.mdp
#print axioms Relative.Tail.cover
#print axioms Relative.Tail.unique
#print axioms Relative.Tail.pack
#print axioms Relative.Comparison.fixed_mgf
#print axioms Relative.Comparison.rank_mgf
#print axioms Relative.Family.Ready.room
#print axioms Relative.Family.Ready.slice
#print axioms Relative.Family.Evidence.size
#print axioms Relative.Family.Evidence.time
#print axioms Relative.Family.Evidence.ready
#print axioms Relative.Family.Evidence.realized
#print axioms Relative.Family.Evidence.rates
#print axioms Relative.Family.Evidence.compact
#print axioms Relative.Family.Evidence.approx
#print axioms Relative.tailHi_pos
#print axioms Relative.tailLo_pos
#print axioms Relative.Comparison.half_raw
#print axioms Relative.Comparison.strips_bound
#print axioms Relative.Comparison.half_weighted
#print axioms Relative.Comparison.tail_upper
#print axioms Relative.Family.Fixed.b_zero
#print axioms Relative.Family.Fixed.negligible
#print axioms Relative.Family.Evidence.adjusted_ldp
#print axioms Relative.Family.Evidence.adjusted_mdp
#print axioms Relative.Family.Evidence.fixed_mgf
#print axioms Relative.Comparison.step_lower
#print axioms Relative.Comparison.tail_lower
#print axioms Relative.Comparison.tails
#print axioms Relative.Benchmark.positive
#print axioms Relative.Benchmark.sign
#print axioms Relative.Benchmark.tilt_eq
#print axioms Relative.Benchmark.mean
#print axioms Relative.Benchmark.exponent
#print axioms Relative.Benchmark.pattern
#print axioms Relative.Benchmark.counts
#print axioms Relative.Smith.Quotients.ClosedList.select
#print axioms Relative.Smith.Quotients.ClosedList.favored
#print axioms Relative.Scalar.slope_eq
#print axioms Relative.Scalar.at_zero
#print axioms Relative.Scalar.cont
#print axioms Relative.Scalar.cost_cont
#print axioms Relative.Scalar.left_limit
#print axioms Relative.Scalar.increasing
#print axioms Relative.Scalar.solve
#print axioms Relative.Family.original_fixed
#print axioms Relative.Family.original_a
#print axioms Relative.Family.original_inert
#print axioms Relative.Family.weights_le
#print axioms Relative.Family.price_pos
#print axioms Relative.Family.price_eq
#print axioms Relative.Family.Evidence.density
#print axioms Relative.Cohomology.period_card
#print axioms Relative.Cohomology.Descent.many
#print axioms Relative.Benchmark.price
#print axioms Relative.Benchmark.quadratic
#print axioms Relative.Scalar.test_bound
#print axioms Relative.Scalar.attained
#print axioms Relative.Scalar.optimal
#print axioms Relative.Scalar.positive
#print axioms Relative.Scalar.strict_side
#print axioms Relative.Family.SmithInputs.input
#print axioms Relative.Benchmark.RationalTwo.k
#print axioms Relative.Benchmark.RationalTwo.L
#print axioms Relative.Benchmark.RationalTwo.Z
#print axioms Relative.Benchmark.RationalTwo.B
#print axioms Relative.Benchmark.RationalTwo.group_rate
#print axioms Relative.Benchmark.RationalTwo.reciprocal
#print axioms Relative.Benchmark.RationalTwo.lambda
#print axioms Relative.Benchmark.RationalTwo.pattern_bounds
#print axioms Relative.Benchmark.root_scale
#print axioms Relative.Benchmark.benchmark_cost
#print axioms Relative.Family.Evidence.jumps
#print axioms Relative.Family.Evidence.rank_ldp
#print axioms Relative.Family.Evidence.rank_mdp
#print axioms Relative.Family.Evidence.fixed_ldp
#print axioms Relative.Family.Evidence.fixed_mdp
#print axioms Relative.Family.Evidence.rank_mgf
#print axioms Relative.Family.Evidence.fixed_rank_mgf
#print axioms Relative.Scalar.upper
#print axioms Relative.Scalar.lower
#print axioms Relative.Scalar.exact_log
#print axioms Relative.Family.Evidence.tails
#print axioms Relative.Census.Generators.cover
#print axioms Relative.Family.Archive.actual
#print axioms Relative.Family.Archive.periods
#print axioms Relative.Benchmark.RationalTwo.density
#print axioms Relative.Benchmark.RationalTwo.tail
#print axioms Relative.Family.below_eq
#print axioms Relative.Family.Evidence.strict_tail
#print axioms Relative.Family.Evidence.torsors
#print axioms Relative.Cohomology.Descent.Isogeny.unlog
#print axioms Relative.Family.Archive.quotient
#print axioms Relative.Family.Evidence.rank_limit
#print axioms Relative.Family.Evidence.mean_quotient
#print axioms Relative.Family.Evidence.exponent_three
#print axioms Relative.Orbits.fixed_exp
#print axioms Relative.Orbits.orbit_exponent
#print axioms Relative.Orbits.tuple_exp
#print axioms Relative.Family.Evidence.orbit_moments
#print axioms Relative.Orbits.drop_mul
#print axioms Relative.Orbits.point_low
#print axioms Relative.Orbits.avoid
#print axioms Relative.Orbits.point_high
#print axioms Relative.Cohomology.Perfect.represents
#print axioms Relative.Cohomology.Perfect.separate
#print axioms Relative.Cohomology.charLift_mk
#print axioms Relative.Cohomology.Perfect.descend_mk
#print axioms Relative.Cohomology.Perfect.descend_bijective
#print axioms Relative.Orbits.drop_test
#print axioms Relative.Orbits.smaller
#print axioms Relative.Cohomology.Perfect.transpose
#print axioms Relative.Cohomology.Perfect.image_ann
#print axioms Relative.Cohomology.Perfect.killed
#print axioms Relative.Orbits.length_pos
#print axioms Relative.Orbits.all_pos
#print axioms Relative.Orbits.marked_scale
#print axioms Relative.Pois.finite_mass
#print axioms Relative.Pois.normalized
#print axioms Relative.Pois.prob_nn
#print axioms Relative.Pois.summable_event
#print axioms Relative.Pois.prob_univ
#print axioms Relative.Pois.convert_sum
#print axioms Relative.Pois.bounded_sum
#print axioms Relative.Family.Evidence.window
#print axioms Relative.Cohomology.Descent.Dual.embedding_bijective
#print axioms Relative.Cohomology.Descent.Isogeny.characterIso_apply
#print axioms Relative.Cohomology.Descent.Isogeny.cokernel_killed
#print axioms Relative.Auxiliary.finite_columns
#print axioms Relative.Auxiliary.away
#print axioms Relative.Auxiliary.vanish
#print axioms Relative.Auxiliary.split_support
#print axioms Relative.Auxiliary.complete
#print axioms Relative.Auxiliary.multiplicity
#print axioms Relative.Euler.append_lower
#print axioms Relative.Euler.lower_box
#print axioms Relative.Comparison.inner_set
#print axioms Relative.Census.Source.outer_set
#print axioms Relative.compact_tilts
#print axioms Relative.window_time
#print axioms Relative.equivalent_norm
#print axioms Relative.Census.Source.top_rank
#print axioms Relative.Family.Evidence.torsor_size
#print axioms Relative.Family.Evidence.monomials
#print axioms Relative.Family.Evidence.any_window
#print axioms Relative.Cohomology.Descent.Isogeny.power
#print axioms Relative.Letters.fixed_source
#print axioms Relative.Frobenius.origin
#print axioms Relative.Frobenius.centered
#print axioms Relative.Frobenius.image
#print axioms Relative.Frobenius.degrees
#print axioms Relative.Auxiliary.charge_change
#print axioms Relative.Auxiliary.lift_weight
#print axioms Relative.Euler.two_sided
#print axioms Relative.Scalar.derivative
#print axioms Relative.Scalar.line_lap
#print axioms Relative.Scalar.line_mean
#print axioms Relative.Family.marginal_slope
#print axioms Relative.Family.Evidence.scalar_tails
#print axioms Relative.Family.Evidence.total_rank
#print axioms Relative.Family.Evidence.fixed_sum
#print axioms Relative.Family.Evidence.uncorrected
#print axioms Relative.Family.Evidence.column_pos
#print axioms Relative.Family.Evidence.room_for
#print axioms Relative.Family.Evidence.sets
#print axioms Relative.pair_collect
#print axioms Relative.lap_collect
#print axioms Relative.Family.Evidence.joint
#print axioms Relative.Benchmark.two_table
#print axioms Relative.Benchmark.three_table
#print axioms Relative.Family.Evidence.trivial_entry
#print axioms Relative.Article.arithmetic
#print axioms Relative.Article.complete_orders
#print axioms Relative.Article.scale
#print axioms Relative.Article.intensity
#print axioms Relative.Article.fixed
#print axioms Relative.Article.configuration
#print axioms Relative.Article.windows
#print axioms Relative.Article.adjusted
#print axioms Relative.Article.rank_removal
