import Proofs.CoreArithmetic.WittSubspaceNs1058
import Proofs.PolynomialRings.PolynomialRingsNs940MvpolyPolyExists
import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMem

noncomputable section
namespace ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
open Arithmetic2
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem matrix_linear_mem_of_submodule_lem_122 {S : Submodule K (CoreArithmeticNs16 K dep)} {γ γ' : ℝ} {x y : CoreArithmeticNs16 K dep}
    (hx : x ∈ S * IsSubmoduleAbsLePred p dep K 1 γ) (hy : y ∈ IsSubmoduleAbsLePred p dep K 1 γ') :
    x * y ∈ S * IsSubmoduleAbsLePred p dep K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul ha (witt_subspace_mem_lem_190 hb hy)
  · rw [add_mul]
    exact add_mem h₁ h₂

private theorem submodule_le_lem_158 {γ γ' : ℝ} (h : γ ≤ γ') : IsSubmoduleAbsLePred p dep K 1 γ ≤ IsSubmoduleAbsLePred p dep K 1 γ' :=
  fun _ hx => PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) h hx

private theorem submodule_le_lem_88 {M N P Q : Submodule K (CoreArithmeticNs16 K dep)} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

end Lemmas

theorem matrix_linear_le_lem_1214 : IsMatrixLinearEqPred498 := by
  intro hU hF p _ r m D N κ k τ hC hm hDN hk hkp hτ
  have hk' : r + 4 * κ + 2 ≤ k := by
    have h1 : r + 2 ≤ (r + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold submodulePrimeDef at hk
    omega
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hC p (by omega) (by omega)
  have h_lin_indep_not_hyp : ∀ l : MatrixLinearStruct354 r, 1 ≤ (fun _ : MatrixLinearStruct354 r => m + 1) l := fun _ => Nat.le_add_left 1 m
  set T : CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : MatrixLinearStruct354 r => m + 1) :=
    IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) with hT
  have val_fld_5822 : T ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((2 * (2 * κ + 1) : ℕ) : ℝ) := by
    have hl : (X (.inl 1) * (X (.inl 0) + X (.inl 1)) : MvPolynomial (MatrixLinearStruct354 r)
        (AlgClosureLoc6 p)).IsHomogeneous 2 :=
      (isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).add (isHomogeneous_X _ _))
    exact PolynomialRingsNs940.matrix_linear_mem_lem_370 (witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (K := AlgClosureLoc6 p) h_lin_indep_not_hyp (hl.pow (2 * κ + 1)))
  have h_mem_hyp_2734 : T ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k :=
    PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) (by exact_mod_cast
                                                                                   (by omega : 2 * (2 * κ + 1) ≤ k)) val_fld_5822
  have h_mem_hyp_3216 : T ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) τ ((2 * κ + 1) / 2) := by
    refine supp_iff_lem_50.2 fun a ha => ?_
    have h1 := sum_le_lem_1482 (p := p) (ω' := fun _ => (1 / 4 : ℝ)) (fun l => (hτ l).2) a
    rw [PolynomialRingsNs940.matrix_linear_le_lem_2118] at h1
    have h2 := supp_iff_lem_50.1 val_fld_5822 a ha
    push_cast at h2
    linarith
  have key : ∀ (ℓ : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) (q₁ q₂ : MvPolynomial (Fin 2) (AlgClosureLoc6 p)),
      ℓ.IsHomogeneous 1 → q₁.IsHomogeneous (2 * (2 * κ + 1) - δ) → q₂.IsHomogeneous
          (2 * (2 * κ + 1) - (3 * κ + 2)) →
      (X 1 * (X 0 + X 1)) ^ (2 * κ + 1) = h * q₁ + ℓ ^ (3 * κ + 2) * q₂ →
      ∀ V, V = IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) (rename Sum.inl ℓ) ^ (3 * κ + 2) →
      T ∈ (Submodule.span (AlgClosureLoc6 p) {V} ⊔ submoduleAbsDef_20 p (AlgClosureLoc6 p) (m + 1) k (submoduleDef_218 p (AlgClosureLoc6 p) r m) ⊔
        wittPrimeDef_2 p (AlgClosureLoc6 p) r m D N κ k τ 1) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k := by
    intro ℓ q₁ q₂ hℓ hq₁ hq₂ e V hV
    have h_step_hyp_45116 : T = matrixLinearDef_654 p (AlgClosureLoc6 p) r m (IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) h) * IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) (rename Sum.inl q₁) +
        V * IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) (rename Sum.inl q₂) := by
      have e' := congrArg (fun f => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearStruct354 r => m + 1) (AlgClosureLoc6 p) (rename Sum.inl f)) e
      rw [hV, (hU p (AlgClosureLoc6 p) r m).2, hT]
      simp only [map_add, map_mul, map_pow, rename_X] at e' ⊢
      linear_combination e'
    have hA : matrixLinearDef_654 p (AlgClosureLoc6 p) r m (IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) h) ∈
        wittPrimeDef_2 p (AlgClosureLoc6 p) r m D N κ k τ 1 * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (δ : ℝ) := by
      have := Submodule.mem_map_of_mem (f := (matrixLinearDef_654 p (AlgClosureLoc6 p) r m).toLinearMap) hmem
      rw [Submodule.map_mul] at this
      refine submodule_le_lem_88 ?_ ?_ this
      · rintro _ ⟨P, hP, rfl⟩
        exact hF p (AlgClosureLoc6 p) r m D N κ k τ hm hDN hk hτ P hP
      · rintro _ ⟨P, hP, rfl⟩
        exact (hU p (AlgClosureLoc6 p) r m).1 1 δ P hP
    have h_step_hyp_27734 : IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) (rename Sum.inl q₁) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1
        ((2 * (2 * κ + 1) - δ : ℕ) : ℝ) :=
      PolynomialRingsNs940.matrix_linear_mem_lem_370 (witt_subspace_mem_of_mvpoly_poly_lem_142 h_lin_indep_not_hyp (hq₁.rename_isHomogeneous))
    have h_step_hyp_17264 : IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) (rename Sum.inl q₂) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k :=
      PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) (by exact_mod_cast
                                                                                     (by omega : 2 * (2 * κ + 1) -
                                                                                           (3 * κ + 2) ≤ k))
        (PolynomialRingsNs940.matrix_linear_mem_lem_370 (witt_subspace_mem_of_mvpoly_poly_lem_142 h_lin_indep_not_hyp (hq₂.rename_isHomogeneous)))
    rw [h_step_hyp_45116]
    refine add_mem ?_ ?_
    · refine submodule_le_lem_88 le_sup_right (submodule_le_lem_158 ?_) (matrix_linear_mem_of_submodule_lem_122 hA h_step_hyp_27734)
      have : δ + (2 * (2 * κ + 1) - δ) ≤ k := by omega
      exact_mod_cast this.trans' (by omega)
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self V))) h_step_hyp_17264
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_mem_hyp_2734, h_mem_hyp_3216⟩, Submodule.mem_iInf _ |>.2 fun f => ?_⟩
  rcases f with x | i
  · simpa [combinatoricsGraphDef_18] using Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self (1 : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : MatrixLinearStruct354 r => m + 1)))) h_mem_hyp_2734
  · have h_le_hyp_576 : δ ≤ 2 * κ + 1 := by omega
    have h_step_hyp_17988 : δ + (3 * κ + 2) ≤ 2  * (2 * κ + 1) := by omega
    fin_cases i
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   PolynomialRingsNs940.mvpoly_poly_eq_lem_262 h0 hh h_le_hyp_576 h_step_hyp_17988
      exact key (X 1) q₁ q₂ (isHomogeneous_X _ _) hq₁ hq₂ e _ (by simp [norm_iff_lem, combinatoricsGraphDef_18, sum_eq_lem_32])
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   PolynomialRingsNs940.mvpoly_poly_eq_lem_1480 h0 hh h_le_hyp_576 h_step_hyp_17988
      exact key (X 0 + X 1) q₁ q₂ ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)) hq₁ hq₂ e _
        (by simp [norm_iff_lem, combinatoricsGraphDef_18, sum_eq_lem_32])

end ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
