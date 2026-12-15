import Proofs.CoreArithmetic.WittSubspaceNs1058

open MvPolynomial
noncomputable section
namespace ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
open Arithmetic2
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

private theorem matrix_linear_mem_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {v : Fin 3}
    {e : ℕ} {g g' : ℝ}
    {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} (h : P ∈ submoduleDef_190 p K m v e g) (hg : g' ≤ g) :
        P ∈ submoduleDef_190 p K m v e g' := by
  refine witt_subspace_iff_lem_34.2 fun I => ?_
  have hI := witt_subspace_iff_lem_34.1 h I
  rw [IsSubmoduleAbsLePred14, mem_restrictSupport_iff] at hI ⊢
  intro a ha
  exact (sub_le_sub_right hg _).trans (hI ha)

private theorem matrix_linear_mem_of_prime_lem_14 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m d i N : ℕ}
    {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} (hr : r < p) (hi : 1 ≤ i) (hPN : P ∈ submoduleAbsDef_16 p _ K 1 N)
    (h_step_hyp_54458 : ∀ j : Fin 2, P ∈ IsSubmoduleAbsLePred p _ K (wittSubspaceDef_564 {j}) (N - d - i))
    (h_step_hyp_25710 : ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ submoduleDef_190 p K m v e ((e - 1) * d))
    {I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))} (hI : deg_ne_lem p 1 I ≤ 4 * m + 3) :
        D p K I P ∈ IsSubmoduleLePred p K r m d N := by
  have h1 : 0 ≤ deg_ne_lem p 1 I := witt_subspace_le_lem_98 (fun _ => zero_le_one) I
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  simp only [IsSubmoduleLePred, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨?_, fun j => ?_⟩, fun v e he matrix_linear_eq_lem_4016 => ?_⟩
  · have hD := witt_subspace_mem_lem_516 I (supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 hPN a ha).le)
    exact supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hD a ha).trans (by linarith)
  · have hj : 0 ≤ deg_ne_lem p (wittSubspaceDef_564 {j}) I := witt_subspace_le_lem_98
      (fun l => by unfold wittSubspaceDef_564; split_ifs <;> norm_num) I
    have hD := witt_subspace_mem_lem_516 I (h_step_hyp_54458 j)
    exact supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hD a ha).trans (by linarith)
  · have hpe : ¬ p ∣ e := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    refine matrix_linear_mem_of_prime_lem_12 (witt_subspace_mem_lem_396 (h_step_hyp_25710 v e hpe) I) ?_
    have : (0 : ℝ) ≤ e + m + 1 := by positivity
    nlinarith

theorem matrix_linear_eq_lem_6944 : MatrixLinearNs882 := by
  intro aux elim r m d i N T hT hm hi hN h_card_lt_hyp p _ hr hκ
  obtain ⟨P, hP0, hPN, h_step_hyp_54458, h_step_hyp_25710⟩ := aux p (AlgClosureLoc6 p) m d i N T hT hm hi h_card_lt_hyp
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, hI⟩ := elim p (AlgClosureLoc6 p) 2 m N P N hN hκ hP0 hPN le_rfl
  refine ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, ?_⟩
  refine Submodule.span_le.2 ?_ (submodule_abs_exists_lem_22 hPN (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine Submodule.mul_mem_mul (matrix_linear_mem_of_prime_lem_14 hr hi hPN h_step_hyp_54458 h_step_hyp_25710 ?_) hA
  push_cast at hIc
  linarith

end ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
