import Proofs.MatrixLinear.CoreArithmeticNs1312HelpersWittSubspaceMem
import Proofs.MatrixLinear.CoreArithmeticNs1312FactorsMvpolyPolyMvpoly
import Proofs.MatrixLinear.CoreArithmeticNs1312WeightsWittSubspaceMem

section

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1312

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ExplicitBounds.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

private theorem witt_subspace_mem_of_submodule_lem_24 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k j : ℕ} {rel : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n} {x : CoreArithmeticNs16 K fun _ : ι => n}
    (h₁ : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k) (h₂ : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K τ (γ j))
    (h₃ : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ Arithmetic2.submoduleAbsDef_20 p K n k rel ⊔
      Arithmetic2.null p K n k rel τ γ U j) * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic2.null p K n k rel τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h₁, h₂⟩, (Submodule.mem_iInf _).2 h₃⟩)

private theorem witt_subspace_prop_of_submodule_lem_4 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k d IsCoreArithmeticLePred110 : ℕ} {rel : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n} (F : ℕ → CoreArithmeticNs16 K fun _ : ι => n) (hd : 1 ≤ d)
    (hk : 2 * IsCoreArithmeticLePred110 ≤ k)
    (h₀ : F 0 ∈ (Arithmetic2.null p K n k rel τ γ U 1 ⊔ Arithmetic2.submoduleAbsDef_20 p K n k rel) *
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ))
    (core_arithmetic_exists_lem_630 : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ Arithmetic2.submoduleAbsDef_20 p K n k
        rel ⊔
      Submodule.span K {F j}) * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ))
    (IsPolyCoeffNatDegLePred6 : ∀ j, 1 ≤ j → j ≤ d → F j ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (k : ℝ) ∧
      F j ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ Arithmetic2.null p K n k rel τ γ U (d + 1) := by
  have h_le_hyp_916 : IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (IsCoreArithmeticLePred110 : ℝ) ≤ IsSubmoduleAbsLePred p _ K 1 (k : ℝ) :=
    witt_subspace_mem_lem_394 (by exact_mod_cast (by omega : IsCoreArithmeticLePred110 ≤ k))
  suffices ∀ j, 1 ≤ j → j ≤ d → F j ∈ Arithmetic2.null p K n k rel τ γ U (j + 1) from this d hd le_rfl
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ h_lt_hyp_170
    obtain ⟨h_nat_deg_hyp_24, h_step_hyp_31756⟩ := IsPolyCoeffNatDegLePred6 (j + 1) (by omega) h_lt_hyp_170
    refine witt_subspace_mem_of_submodule_lem_24 h_nat_deg_hyp_24 h_step_hyp_31756 fun f => ?_
    set S := Submodule.span K {U (j + 1) f} ⊔ Arithmetic2.submoduleAbsDef_20 p K n k rel ⊔
      Arithmetic2.null p K n k rel τ γ U (j + 1)
    have hF : Submodule.span K {F j} * IsSubmoduleAbsLePred p _ K 1 (IsCoreArithmeticLePred110 : ℝ) ≤ S * IsSubmoduleAbsLePred p _ K 1 (k : ℝ) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · calc Submodule.span K {F 0} * IsSubmoduleAbsLePred p _ K 1 (IsCoreArithmeticLePred110 : ℝ)
            ≤ (Arithmetic2.null p K n k rel τ γ U 1 ⊔ Arithmetic2.submoduleAbsDef_20 p K n k rel) * IsSubmoduleAbsLePred p _ K 1 (IsCoreArithmeticLePred110 : ℝ) *
                IsSubmoduleAbsLePred p _ K 1 (IsCoreArithmeticLePred110 : ℝ) :=
              mul_le_mul' ((Submodule.span_singleton_le_iff_mem _ _).2 h₀) le_rfl
          _ = (Arithmetic2.null p K n k rel τ γ U 1 ⊔ Arithmetic2.submoduleAbsDef_20 p K n k rel) *
                (IsSubmoduleAbsLePred p _ K 1 (IsCoreArithmeticLePred110 : ℝ) * IsSubmoduleAbsLePred p _ K 1 (IsCoreArithmeticLePred110 : ℝ)) := mul_assoc _ _ _
          _ ≤ S * IsSubmoduleAbsLePred p _ K 1 (k : ℝ) :=
              mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                ((submodule_le_lem_22 _ _).trans (witt_subspace_mem_lem_394 (by exact_mod_cast (by omega : IsCoreArithmeticLePred110 + IsCoreArithmeticLePred110 ≤ k))))
      · exact mul_le_mul'
          ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega)) |>.trans le_sup_right) h_le_hyp_916
    have hle : (Submodule.span K {U (j + 1) f} ⊔ Arithmetic2.submoduleAbsDef_20 p K n k rel ⊔ Submodule.span K {F
        j}) *
        IsSubmoduleAbsLePred p _ K 1 (IsCoreArithmeticLePred110 : ℝ) ≤ S * IsSubmoduleAbsLePred p _ K 1 (k : ℝ) := by
      rw [Submodule.sup_mul]
      exact sup_le (mul_le_mul' le_sup_left h_le_hyp_916) hF
    exact hle (core_arithmetic_exists_lem_630 j (by omega) f)

theorem matrix_linear_prop_of_submodule_prime_lem (p : ℕ) [Fact p.Prime] (d r m k IsCoreArithmeticLePred110 : ℕ) (τ : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ) (γ : ℕ →
    ℝ)
    (g : ℕ → ℕ) (F : ℕ → CoreArithmeticNs16 (AlgClosureLoc6 p) (primeDef_132 d r m)) (hd : 1 ≤ d) (hk : 2 * IsCoreArithmeticLePred110 ≤ k)
    (h₀ : F 0 ∈ (Arithmetic2.WittSubspaceNs70.submodulePrimeDef_8 p (AlgClosureLoc6 p) d r m k τ γ g 1 ⊔ submoduleDef_300 p (AlgClosureLoc6 p) d r m
        k) *
      IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 (IsCoreArithmeticLePred110 : ℝ))
    (core_arithmetic_exists_lem_630 : ∀ j < d, F (j + 1) ∈
      (Submodule.span (AlgClosureLoc6 p) {(∏ i, IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) _ (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i))) ^ g
          (j + 1)} ⊔
          submoduleDef_300 p (AlgClosureLoc6 p) d r m k ⊔ Submodule.span (AlgClosureLoc6 p) {F j}) *
        IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 (IsCoreArithmeticLePred110 : ℝ))
    (IsPolyCoeffNatDegLePred6 : ∀ j, 1 ≤ j → j ≤ d → F j ∈ IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 (k : ℝ) ∧
      F j ∈ IsSubmoduleAbsLePred p (primeDef_132 d r m) _ (fun x => τ x.1) (γ j)) :
    F d ∈ Arithmetic2.WittSubspaceNs70.submodulePrimeDef_8 p (AlgClosureLoc6 p) d r m k τ γ g (d + 1) :=
  witt_subspace_prop_of_submodule_lem_4 F hd hk h₀ (fun j hj _ => core_arithmetic_exists_lem_630 j hj) IsPolyCoeffNatDegLePred6

theorem core_arithmetic_eq_lem_21770 : Arithmetic2.WittSubspaceNs70.MvpolyPolyPrimeStruct16 := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨hr₂, hκ, -⟩ := combinatorics_graph_le_lem_2138 s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, h_eq_hyp_6184⟩ := hC p (AlgClosureLoc6 p) (r ^ 2) (by omega) (by omega)
  refine ⟨sumDef_178 d κ δ, mvpolyPolyDef_662 d κ, ?_⟩
  rw [← prod_eq_of_mvpoly_poly_lem_52 (AlgClosureLoc6 p) d r κ δ h]
  exact matrix_linear_prop_of_submodule_prime_lem p d r m k (Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ / 2) τ (Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432 d r s l m κ τ)
      (Arithmetic2.WittSubspaceNs70.absSumAbsDef d s l m κ)
    (fun j => IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) _ (IsMvpolyPolyProdLePred (AlgClosureLoc6 p) d r h κ δ j)) hd (by omega)
    (matrix_linear_prop_of_mvpoly_poly_lem_496 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ h_eq_hyp_6184 τ hτ)
    (fun j hj => submodule_prod_mem_of_mvpoly_poly_lem s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    fun j hj₁ hj₂ =>
      have hF := matrix_linear_mem_of_mvpoly_poly_lem_94 s l m κ d r hd hr p h δ hh hδ τ hτ j hj₁ hj₂
      ⟨witt_subspace_mem_lem_182 hF.1 (by exact_mod_cast hk), hF.2⟩

end ExplicitBounds.CoreArithmeticNs1312
