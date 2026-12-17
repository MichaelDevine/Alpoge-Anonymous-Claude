import Proofs.Matrix.MatrixFinrankSubmoduleDefs
import Proofs.Submodule.FinrankSubmoduleLinearMap2
set_option autoImplicit false

open Filter Topology
open scoped InnerProductSpace
namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_15599 : normDef_6 → auxDef_59 → finrankComplexNormDef := by
  intro aux_sym_5736 sl S _ _ P hP
  obtain ⟨k, e1, e2, -, -, -, -, -, -, -, -, -, -, -, -, -, nn⟩ := aux_sym_5736 S P hP.1
  have st := (sl S P hP).1
  obtain ⟨J, aux_sym_5952⟩ := hP.2
  have ad : ∀ u v, ⟪P.d u, v⟫_ℂ = ⟪u, P.d' v⟫_ℂ := fun u v => by
    rw [e1, e2, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, k.adj u v, k.fld_9 u v]
  have aux_sym_7403 : ∀ u v, ⟪P.d' u, v⟫_ℂ = ⟪u, P.d v⟫_ℂ := fun u v => by rw [← inner_conj_symm, ← ad v u, inner_conj_symm]
  obtain ⟨n, A, R, hA, hR, e⟩ := (aux_sym_5952.homotopy (1 / 4) (by norm_num)).exists
  obtain ⟨m, F, hF⟩ := aux_sym_5952.compact n (1 / 4) (by norm_num)
  refine aux_sym_7296.aux_sym_10411 (P.d + P.d') (fun u v => ?_) P.AuxNs5091 (fun u => (st u).2.2.2) (fun u hu => ?_) F fun s =>
    aux_sym_7296.aux_sym_6827 ad hA hR (e s) (hF s) (nn s).1 (norm_nonneg _) (norm_nonneg _)
  · rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, ad, aux_sym_7403, add_comm]
  · obtain ⟨s, s1, s2⟩ := (st u).1.1 hu
    have := ((s2 P.aux_sym_310 (by simp)).add (s2 P.aux_sym_2528 (by simp))).add ((s2 P.complexDef_409 (by simp)).add (s2 P.complexDef_181 (by simp)))
    rw [add_zero, add_zero] at this
    refine ⟨s, s1, this.congr fun j => ?_⟩
    exact (congrArg₂ (· + ·) (LinearMap.congr_fun e1 (s j)) (LinearMap.congr_fun e2 (s j))).symm

end aux_sym_7646.aux_sym_8701
