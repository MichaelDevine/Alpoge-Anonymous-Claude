module
public import Proofs.WittSubspace.EffectiveFormMvpolyPolyPred106
public import Proofs.WittSubspace.CurveReductionMvpolyPolyInf

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceNs70 (discrLogAbsDef_6)

def WittSubspaceNs284 (G : ℕ → ℕ) : Prop :=
  CoreArithmeticNs3170 G ∧ ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι)
    (β : φ → ι) (s : ℕ), 0 < s → Fintype.card ι ≤ s → Fintype.card ζ ≤ s → Fintype.card φ ≤ s →
    (∀ q ∈ S, Bounded2 s q) → IsPrimeCoeffMvpolyExistsPred (Ideal.span S) z β s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), discrLogAbsDef_6 F ≤ J / G s →
        IsInfPlaceFinPlaceMvpolyEqZeroPred (Ideal.span S) t → (∀ f i, ht (t (z f i)) ≤ s * J) → (∀ f, ht (t (β f)) ≤ s * J) →
        (∀ f, t (β f) ≠ 0) → (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (J / G s)) →
        infPlaceFinPlaceDef_2 (fun f => t (β f)) a b < J / s

theorem witt_subspace_prop_of_mvpoly_poly_lem_106 {ι ζ φ : Type} {I : Ideal (MvPolynomial ι ℤ)} {z : φ → ζ → ι} {β : φ → ι} {k k' : ℕ}
    (hk : k ≤ k') (h : IsPrimeCoeffMvpolyExistsPred I z β k) : IsPrimeCoeffMvpolyExistsPred I z β k' := by
  intro p _ hp x₀ h₀ h₁
  obtain ⟨R, hR, h₂⟩ := h p (hk.trans_lt hp) x₀ h₀ h₁
  exact ⟨R, fun f => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 (hR f) a ha).trans (Nat.cast_le.2 hk), h₂⟩

theorem witt_subspace_prop_lem_390 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsLePred138) {G G' : ℕ → ℕ} (hG : Lift G G') (hG' : CoreArithmeticNs3170 G')
    (h : IsMvpolyPolyInfPlaceLePred4 G) : WittSubspaceNs284 G' := by
  refine ⟨hG', ?_⟩
  intro ι ζ φ _ _ _ S z β s hs h1 h2 h3 hS hf F _ _ hd J t a b hD matrix_linear_exists_lem_1318 hz hβ h_ne_zero_hyp_1696 hfin hinf
  have deriv_coeff_nat_deg_le_lem_6 : 3 * s ≤ G s := by
    have h4 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.1.2 s
    nlinarith
  have hle : G (3 * s) ≤ G' s :=
    (hG.1.1 deriv_coeff_nat_deg_le_lem_6).trans (((witt_subspace_eq_of_mvpoly_poly_lem_350 G hG.1).2.2.2.1 2 99 s s (by norm_num) le_rfl).trans (hG.2 s))
  have h_le_hyp_16 : (G (3 * s) : ℝ) ≤ G' s := Nat.cast_le.2 hle
  have hpos : (0 : ℝ) < G' s := Nat.cast_pos.2 ((Nat.zero_le s).trans_lt ((witt_subspace_eq_of_mvpoly_poly_lem_350 G' hG').1 s))
  have h_le_hyp_15032 : 1 ≤ discrLogAbsDef_6 F := by
    have h5 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg h5
    unfold discrLogAbsDef_6
    linarith
  have hq : 0 < J / G' s := by linarith
  have matrix_eq_zero_lem_168 : 0 < J := (div_pos_iff_of_pos_right hpos).1 hq
  have h_lt_hyp_96 : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have scale : ∀ x : ℝ, x ≤ J / G' s → (G (3 * s) : ℝ) * x ≤ J := fun x hx =>
    calc (G (3 * s) : ℝ) * x ≤ G (3 * s) * (J / G' s) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
      _ ≤ G' s * (J / G' s) := mul_le_mul_of_nonneg_right h_le_hyp_16 hq.le
      _ = J := mul_div_cancel₀ J hpos.ne'
  have up : ∀ x : ℝ, x ≤ s * J → x ≤ ((3 * s : ℕ) : ℝ) * J := fun x hx => by
    push_cast
    nlinarith [mul_pos h_lt_hyp_96 matrix_eq_zero_lem_168]
  have key := h ι ζ φ S z β (3 * s) (by omega)
    (fun q hq => ⟨(hS q hq).1.trans (by omega), (hS q hq).2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩)
    (witt_subspace_prop_of_mvpoly_poly_lem_106 (by omega) hf) F (by omega) J t a b (scale _ hD) (fun q hq => matrix_linear_exists_lem_1318 q (Ideal.subset_span hq))
    (fun f i => up _ (hz f i)) (fun f => ⟨h_ne_zero_hyp_1696 f, up _ (hβ f)⟩) hfin fun v i => scale _ (by
      rcases (apply_nonneg v (t (z (a v) i))).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]
        exact hq.le
      · exact (Real.log_le_iff_le_exp h0).2 (hinf v i))
  rw [lt_div_iff₀ h_lt_hyp_96]
  push_cast at key
  nlinarith

theorem WittSubspaceNs284.witt_subspace_eq_lem_1448 {G : ℕ → ℕ} (h : WittSubspaceNs284 G) : Arithmetic2.CurveReduction.IsMvpolyPolyInfPlaceLePred4 G := h

theorem witt_subspace_prop_lem_264 (s : WittSubspaceNs1034) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (abelian_heights_prop_lem_146 : IsCardLePred42 G) :
    WittSubspaceNs284 (jump^[8] G) :=
  witt_subspace_prop_lem_390 s.witt_subspace_eq_of_mvpoly_poly_lem_350 (witt_subspace_prop_lem_260 s.witt_subspace_eq_of_mvpoly_poly_lem_350 hG 7 0).2 (witt_subspace_prop_lem_260 s.witt_subspace_eq_of_mvpoly_poly_lem_350 hG 8 0).2.1
    (witt_subspace_prop_lem_808 s hG abelian_heights_prop_lem_146)

end Arithmetic2.CurveReduction.EffectiveForm
