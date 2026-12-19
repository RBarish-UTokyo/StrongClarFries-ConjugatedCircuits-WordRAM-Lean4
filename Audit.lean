module

import Solution
import ClarFries

/-!
# Axiom audit

Prints the axioms of the 10 compared theorems of `Challenge.lean` (proved in
`ClarFries/Theorems.lean`, imported by `Solution.lean`) and of 80 further theorems of the library.
Every report must name only `propext`, `Classical.choice` and `Quot.sound` (or fewer):

    lake build && lake env lean Audit.lean
-/

-- The compared theorems (comparator.json)
#print axioms ClarFries.theorem_A
#print axioms ClarFries.theorem_B
#print axioms ClarFries.nanotorus_A
#print axioms ClarFries.nanotorus_B
#print axioms ClarFries.nanotorus_fries_eq_two_clar
#print axioms ClarFries.Spec.Skeleton.unenclosed_iff
#print axioms ClarFries.Spec.Skeleton.flipConnected_iff
#print axioms ClarFries.flipConnected_decision
#print axioms ClarFries.bipartite_flipConnected_decision
#print axioms ClarFries.bipartite_flipConnected_flow_decision
#print axioms ClarFries.Skeleton.theoremA
#print axioms ClarFries.Skeleton.theoremB

-- Further theorems of the library
#print axioms ClarFries.HexSystem.theoremA_of_lifts
#print axioms ClarFries.HexSystem.theoremB_of_lifts
#print axioms ClarFries.Skeleton.face_once
#print axioms ClarFries.Skeleton.flip_face_isPerfectMatching
#print axioms ClarFries.Skeleton.not_alternating_defect
#print axioms ClarFries.Skeleton.boundary_even
#print axioms ClarFries.Skeleton.cycle_cut
#print axioms ClarFries.Skeleton.height_of_encloses
#print axioms ClarFries.Skeleton.odd_crossings_of_encloses
#print axioms ClarFries.Skeleton.parity_change
#print axioms ClarFries.Skeleton.encloses_of_parity
#print axioms ClarFries.Skeleton.unenclosed_iff_parity
#print axioms ClarFries.Skeleton.unenclosed_iff_parity_fixed
#print axioms ClarFries.Skeleton.exists_ray
#print axioms ClarFries.Skeleton.flipConnected_iff_unenclosed
#print axioms ClarFries.Skeleton.flipConnected_of_unenclosed
#print axioms ClarFries.Skeleton.unenclosed_of_flipConnected
#print axioms ClarFries.Skeleton.flipConnected_iff_no_enclosing_cycle
#print axioms ClarFries.Skeleton.unenclosed_iff_rayParity_const
#print axioms ClarFries.Skeleton.flipConnected_iff_rayParity_const
#print axioms ClarFries.Skeleton.flipConnected_iff_parity
#print axioms ClarFries.Skeleton.flipConnected_iff_parity_fixed
#print axioms ClarFries.Skeleton.crossings_flip_mod
#print axioms ClarFries.Skeleton.hexFaceFlip_isPerfectMatching
#print axioms ClarFries.deterministic_pfaffian_test
#print axioms ClarFries.deterministic_steps_le
#print axioms ClarFries.nth_prime_le
#print axioms ClarFries.Spec.Skeleton.two_mul_card_edges_le
#print axioms ClarFries.Primality.isPrime_runsWithin
#print axioms ClarFries.PfaffianRun.pfaffian_test
#print axioms ClarFries.Skeleton.parity_decision
#print axioms ClarFries.bipartite_decision
#print axioms ClarFries.Color.color_runsWithin
#print axioms ClarFries.Code.color_gcode
#print axioms ClarFries.Skeleton.bipartite_pipeline
#print axioms ClarFries.Skeleton.unenclosed_iff_reach
#print axioms ClarFries.HK.hk_runsWithin
#print axioms ClarFries.DW.dw_runsWithin
#print axioms ClarFries.Search.search_runsWithin
#print axioms Kasteleyn.pf_sq
#print axioms Kasteleyn.pf_eq_sum_of_adj
#print axioms Kasteleyn.pf_signedAdj_eq
#print axioms Kasteleyn.pf_signedAdj_one_eq
#print axioms Kasteleyn.det_signedAdj_eq
#print axioms Kasteleyn.exists_det_signedAdj_eq
#print axioms Kasteleyn.RotationSystem.isKasteleyn_kasteleynOrientation
#print axioms Kasteleyn.RotationSystem.exists_isKasteleyn
#print axioms Kasteleyn.Orient.orient_runsWithin
#print axioms Kasteleyn.Orient.orient_rotationSystem
#print axioms NestedDissection.DetMod.detMod_runsWithin
#print axioms NestedDissection.RandomPrime.error_le
#print axioms NestedDissection.RandomPrime.two_pow_le
#print axioms NestedDissection.DetMod.build_runsWithin
#print axioms NestedDissection.DetMod.signs_build_detMod
#print axioms NestedDissection.DetMod.signs_runsWithin
#print axioms WordRAM.Program.isWord_of_all
#print axioms WordRAM.Machine.Stmt.compile_wordOnly
#print axioms WordRAM.Machine.Stmt.isWord_compile_halt
#print axioms ClarFries.bipartite_flow_decision
#print axioms ClarFries.Spec.Skeleton.bkIn_eq
#print axioms ClarFries.Skeleton.bipartite_pipeline_bkmnw
#print axioms ClarFries.Skeleton.bkIn_pmIn
#print axioms ClarFries.Skeleton.bkIn_perfect_iff
#print axioms PlanarFlow.BKMNW.PmP.pm_pipeline
#print axioms PlanarFlow.BKMNW.PmP.penc_match
#print axioms PlanarFlow.BKMNW.PmP.encP_runsWithin
#print axioms PlanarFlow.BKMNW.PmP.decP_runsWithin
#print axioms PlanarFlow.BKMNW.Pp.maxFlowMachine_holds
#print axioms WordRAM.Machine.Interp.call_exec
#print axioms WordRAM.Machine.Copy.callAt_exec
#print axioms ClarFries.Single.oneBip_exec
#print axioms ClarFries.Single.oneFlow_exec
#print axioms ClarFries.Single.onePf_exec
#print axioms ClarFries.Skeleton.kekule_iff_val
#print axioms ClarFries.Skeleton.pf_single_decision
#print axioms ClarFries.bipartite_single
#print axioms ClarFries.bipartite_flow_single
#print axioms ClarFries.pfaffian_single
