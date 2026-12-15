import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart3
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
import Proofs.MatrixLinear.WittSubspaceNs1048CountCardNcardAbs
import Proofs.WittSubspace.PolynomialRingsNs1992IdealLe74

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private theorem abelian_heights_eq_lem_390 {σ : Type} (w : σ → ℕ) (β : σ →₀ ℕ) :
    ((weight w β : ℕ) : ℝ) = weight (fun v => (w v : ℝ)) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Nat.cast_add, ha, hb]
  | single v k => rw [weight_single, weight_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]

private theorem matrix_linear_eq_lem_7436 {σ φ : Type} (w : σ → ℕ) (f : φ → σ) (β : φ →₀ ℕ) :
    weight w (β.mapDomain f) = weight (w ∘ f) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single v k => rw [mapDomain_single, weight_single, weight_single, Function.comp_apply]

private theorem matrix_linear_eq_of_prime_lem_70 {p : ℕ} [Fact p.Prime] {r m : ℕ} (a : CombinatoricsGraphNs4 (primeDef_54 r (m + 1))) :
    ((weight (fun v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) => p ^ v.1.2) a : ℕ) : ℝ) = (p : ℝ) ^ m * deg_ne_lem p 1 a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem]
  | add a b ha hb => rw [map_add, Nat.cast_add, ha, hb, witt_subspace_le_lem_1044, mul_add]
  | single v k =>
    have core_arithmetic_eq_lem_15176 : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
    rw [weight_single, PolynomialRingsNs1992.polynomial_rings_eq_lem_1690, val_iff_lem_160, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    show (k : ℝ) * (p : ℝ) ^ v.1.2 = (p : ℝ) ^ m * (k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)))
    rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
    generalize v.1.2 = j at core_arithmetic_eq_lem_15176 ⊢
    rw [← Nat.add_sub_cancel' core_arithmetic_eq_lem_15176, pow_add]
    field_simp

theorem coeff_eq_lem_734 : IsPolynomialRingsEqPred60 := by
  intro diff_det_eq_of_matrix_lem_6 hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ h_le_hyp_10204 he h_step_hyp_35970
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m + 1) S hS
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have matrix_linear_eq_lem_7668 : 0 < p ^ m := pow_pos hp0 m
  have h_lt_hyp_568 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast matrix_linear_eq_lem_7668
  set w : ConvexMeasureNs106 (primeDef_54 r (m + 1)) → ℕ := fun v => p ^ v.1.2
  set f : {v // v ∉ S} ↪ ConvexMeasureNs106 (primeDef_54 r (m + 1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex : {v // v ∉ S} → ℕ := fun v => (γ + 1) * p ^ (m - v.1.1.2)
  set U : Submodule K (CoreArithmeticNs16 K (primeDef_54 r (m + 1))) :=
    Submodule.span K ((fun I => D p K I Q) '' {I : CombinatoricsGraphNs4 (primeDef_54 r (m + 1)) | deg_ne_lem p 1 I ≤ c})
  have h_mem_hyp_1084 : ∀ Q' ∈ U, Q' ∈ IsIdealSuppAbsExistsPred p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (IsIdealSuppAbsExistsPred p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact PolynomialRingsNs1992.ideal_prime_eq_zero_lem_2 hI Q) hQ'
  have h_mem_hyp_1662 : ∀ Q' ∈ U, Q' ∈ IsSubmoduleAbsLePred p (primeDef_54 r (m + 1)) K 1 γ := fun Q' hQ' =>
    (Submodule.span_le (p := IsSubmoduleAbsLePred p (primeDef_54 r (m + 1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩ a ha
      have : deg_ne_lem p 1 a ≤ γ - deg_ne_lem p 1 I := witt_subspace_mem_lem_516 I hQ ha
      show deg_ne_lem p 1 a ≤ γ
      linarith [PolynomialRingsNs1992.witt_subspace_le_lem_214 (p := p) I]) hQ'
  have hrange : (Set.range f)ᶜ = S := by
    ext v
    simp [hf]
  have hfd : MvpolyPolyStruct176 w f τ U ex (γ * p ^ m) ((γ + 1) * p ^ m) := by
    refine ⟨hτ, Submodule.fg_span ((abs_le_lem_1396 (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_, fun v => ?_, ?_⟩
    · have h1 : deg_ne_lem p 1 a ≤ γ := h_mem_hyp_1662 Q' hQ' ha
      have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m : ℕ) : ℝ) := by
        rw [matrix_linear_eq_of_prime_lem_70, Nat.cast_mul, Nat.cast_pow, mul_comm (γ : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 h_lt_hyp_568.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) matrix_linear_eq_lem_7668
    · have core_arithmetic_eq_lem_15176 : v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
      show (γ + 1) * p ^ (m - v.1.1.2) * p ^ v.1.1.2 = (γ + 1) * p ^ m
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel core_arithmetic_eq_lem_15176]
    · obtain ⟨R, hR, h_step_hyp_14068, hRS⟩ := h_step_hyp_35970
      refine ⟨R, ?_, h_step_hyp_14068, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt : δ * p ^ m < (γ + 1) * p ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le h_le_hyp_10204) matrix_linear_eq_lem_7668
  have matrix_eq_zero_lem_168 : ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ * p ^ m → (τ Q').coeff β ∈ IsIdealSuppAbsExistsPred p (c + δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    refine PolynomialRingsNs1992.ideal_le_lem_74 ?_ Q (witt_subspace_le_lem_1230 (h_mem_hyp_1084 Q' hQ') _)
    have h2 : weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (matrix_linear_eq_lem_7436 w _ β).symm
    have h3 : ((weight (w ∘ f) β : ℕ) : ℝ) ≤ ((δ * p ^ m : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [h2, matrix_linear_eq_of_prime_lem_70, Nat.cast_mul, Nat.cast_pow, mul_comm (δ : ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 h_lt_hyp_568]
  obtain ⟨R, h_step_hyp_14068, hRS, h_eq_hyp_7892, h_weighted_homog_hyp_12⟩ :=
    diff_det_eq_of_matrix_lem_6 (ConvexMeasureNs106 (primeDef_54 r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m) (IsIdealSuppAbsExistsPred p (c + δ) Q) hfd hlt matrix_eq_zero_lem_168
  set A : Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ * p ^ m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk : Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  set wr : {v // v ∉ S} → ℝ := fun v => (((w ∘ f) v : ℕ) : ℝ) with hwr
  have h_lt_hyp_888 : ∀ v, 0 < wr v := fun v => by
    show (0 : ℝ) < ((p ^ v.1.1.2 : ℕ) : ℝ)
    exact_mod_cast pow_pos hp0 _
  set T : ℝ := ((δ * p ^ m : ℕ) : ℝ) with h_step_hyp_60652
  have hT : 0 < T := by
    rw [h_step_hyp_60652]
    exact_mod_cast Nat.mul_pos hδ matrix_linear_eq_lem_7668
  have h_sum_mem_hyp_72 : A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_ofPred_eq, h_step_hyp_60652, hwr, ← abelian_heights_eq_lem_390, Nat.cast_le]
  have hfin : A.Finite := h_sum_mem_hyp_72 ▸ card_ncard_abs_le_lem_4 h_lt_hyp_888 T
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A := fun β hβ => h_sum_mem_hyp_72 ▸ (le_of_lt hβ : weight wr β ≤ T)
  have h_card_hyp_132 := card_ncard_abs_le_lem_8 h_lt_hyp_888 hT
  have hρ : (({β : {v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP : 0 < ∏ v, wr v := Finset.prod_pos fun v _ => h_lt_hyp_888 v
  have prod_prop_lem : ((∏ v, ex v : ℕ) : ℝ) * ∏ v, wr v = (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k := by
    have h : (∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ + 1) * p ^ m) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hfd.box v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have IsSumExistsPred28 : (((γ + 1) * p ^ m : ℕ) : ℝ) ≤ e * T := by
    have h : (γ + 1) * p ^ m ≤ e * (δ * p ^ m) := by
      calc (γ + 1) * p ^ m ≤ e * δ * p ^ m := Nat.mul_le_mul_right _ he
        _ = e * (δ * p ^ m) := by ring
    rw [h_step_hyp_60652]
    exact_mod_cast h
  have h1 : T ^ k ≤ A.ncard * (k.factorial * ∏ v, wr v) := by
    rw [div_le_iff₀ (by positivity)] at h_card_hyp_132
    exact h_card_hyp_132.trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have h_eq_hyp_1326 : ((∏ v, ex v : ℕ) : ℝ) ≤ k.factorial * e ^ k * A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [prod_prop_lem]
    calc (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k ≤ (e * T) ^ k := pow_le_pow_left₀ (by positivity) IsSumExistsPred28 k
      _ = e ^ k * T ^ k := mul_pow _ _ _
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, h_step_hyp_14068, by rwa [hrange] at hRS, h_eq_hyp_7892, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast h_weighted_homog_hyp_12 a ha
  rw [matrix_linear_eq_of_prime_lem_70, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show deg_ne_lem p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ h_lt_hyp_568
  calc (p : ℝ) ^ m * deg_ne_lem p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) := mul_le_mul_of_nonneg_left h_eq_hyp_1326 (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end Arithmetic2.PolynomialRingsNs1992
