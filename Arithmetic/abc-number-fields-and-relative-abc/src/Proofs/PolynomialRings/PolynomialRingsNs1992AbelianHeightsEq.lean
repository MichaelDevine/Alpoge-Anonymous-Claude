import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart4
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
import Proofs.MatrixLinear.WittSubspaceNs1048CountCardNcardAbs
import Proofs.WittSubspace.PolynomialRingsNs1992IdealLe74
import Proofs.PolynomialRings.PolynomialRingsNs1992SupportedSuppAbsIff

section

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
    refine ⟨hτ, Submodule.fg_span ((abs_le_lem_1396 (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_,
        fun v => ?_, ?_⟩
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
    diff_det_eq_of_matrix_lem_6 (ConvexMeasureNs106 (primeDef_54 r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m)
        (IsIdealSuppAbsExistsPred p (c + δ) Q) hfd hlt matrix_eq_zero_lem_168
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
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A :=
      fun β hβ => h_sum_mem_hyp_72 ▸ (le_of_lt hβ : weight wr β ≤ T)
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
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, h_step_hyp_14068, by rwa [hrange] at hRS,
      h_eq_hyp_7892, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast h_weighted_homog_hyp_12 a ha
  rw [matrix_linear_eq_of_prime_lem_70, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show deg_ne_lem p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ h_lt_hyp_568
  calc (p : ℝ) ^ m * deg_ne_lem p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) :=
        mul_le_mul_of_nonneg_left h_eq_hyp_1326 (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end Arithmetic2.PolynomialRingsNs1992

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (CoreArithmeticNs16 K (primeDef_54 r n))}

private theorem matrix_linear_prop_lem_1594 {θ : ℝ} {A B : CoreArithmeticNs16 K (primeDef_54 r n)} (hA : IsIdealPrimePropPred p q θ A)
    (hB : IsIdealPrimePropPred p q θ B) :
    IsIdealPrimePropPred p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem matrix_linear_prop_lem_1876 {s t : ℝ} {A B : CoreArithmeticNs16 K (primeDef_54 r n)} (hA : IsIdealPrimePropPred p q s A)
    (hB : IsIdealPrimePropPred p q t B) :
    IsIdealPrimePropPred p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [sum_mem_lem_210]
  refine Ideal.sum_mem _ fun x hx => ?_
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 x.1 + deg_ne_lem p 1 x.2 = deg_ne_lem p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, witt_subspace_le_lem_1044]
  by_cases h₁ : deg_ne_lem p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem matrix_linear_mem_lem_1554 : IsIdealPrimeLePred := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ IsIdealSuppAbsExistsPred p c Q, IsIdealPrimePropPred p q δ A := fun A hA I hI =>
    hq (PolynomialRingsNs1992.ideal_le_lem_74 (by linarith) Q (PolynomialRingsNs1992.witt_subspace_mem_lem_572 hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : IsIdealPrimePropPred p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb =>
          matrix_linear_prop_lem_1876 (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => matrix_linear_prop_lem_1594 hx hy
    convert h using 2
    push_cast
    ring

end Arithmetic2.PolynomialRingsNs1992

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

variable {σ A : Type} [CommRing A]

private theorem coeff_eq_of_mvpoly_poly_lem_258 (w : σ → ℝ) (F G : MvPolynomial σ A) (m n : ℝ)
    (hF : ∀ x ∈ F.support, m ≤ weight w x) (hG : ∀ y ∈ G.support, n ≤ weight w y) (c : σ →₀ ℕ)
    (hc : weight w c = m + n) :
    (F * G).coeff c = (weightedHomogeneousComponent w m F * weightedHomogeneousComponent w n
        G).coeff c := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun idealDef_14 hxy => ?_
  have hsum : weight w idealDef_14.1 + weight w idealDef_14.2 = m + n := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, hc]
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  by_cases hx : F.coeff idealDef_14.1 = 0
  · simp [hx]
  by_cases hy : G.coeff idealDef_14.2 = 0
  · simp [hy]
  have h1 := hF _ (MvPolynomial.mem_support_iff.mpr hx)
  have h2 := hG _ (MvPolynomial.mem_support_iff.mpr hy)
  simp [show weight w idealDef_14.1 = m by linarith, show weight w idealDef_14.2 = n by linarith]

private theorem matrix_linear_exists_of_mvpoly_poly_lem_12 [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A) (a : σ →₀ ℕ)
    (ha : a ∈ F.support) (b : σ →₀ ℕ) (hb : b ∈ G.support) :
    ∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b := by
  classical
  obtain ⟨a₀, ha₀, artin_galois_exists_of_submodule_matrix_lem⟩ := F.support.exists_min_image (weight w) ⟨a, ha⟩
  obtain ⟨b₀, hb₀, h_step_hyp_23352⟩ := G.support.exists_min_image (weight w) ⟨b, hb⟩
  set F₀ := weightedHomogeneousComponent w (weight w a₀) F
  set G₀ := weightedHomogeneousComponent w (weight w b₀) G
  have hF₀ : F₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff a₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp ha₀ this
  have hG₀ : G₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff b₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp hb₀ this
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr
      (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hF₀ hG₀))
  have hwc : weight w c = weight w a₀ + weight w b₀ :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ F).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) (MvPolynomial.mem_support_iff.mp hc)
  refine ⟨c, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, coeff_eq_of_mvpoly_poly_lem_258 w F G _ _ artin_galois_exists_of_submodule_matrix_lem h_step_hyp_23352 c hwc]
    exact MvPolynomial.mem_support_iff.mp hc
  · rw [hwc]
    exact add_le_add (artin_galois_exists_of_submodule_matrix_lem a ha) (h_step_hyp_23352 b hb)

private theorem polynomial_rings_eq_lem_5906 (w : σ → ℝ) (c : σ →₀ ℕ) : weight (-w) c = -weight w c := by
  simp [weight_apply, Finsupp.sum]

theorem polynomial_rings_eq_lem_838 : MvpolyPolySuppStruct := by
  intro σ A _ _ w F G a ha b hb
  refine ⟨matrix_linear_exists_of_mvpoly_poly_lem_12 w F G a ha b hb, ?_⟩
  obtain ⟨c, hc, hle⟩ := matrix_linear_exists_of_mvpoly_poly_lem_12 (-w) F G a ha b hb
  refine ⟨c, hc, ?_⟩
  simp only [polynomial_rings_eq_lem_5906] at hle
  linarith

end Arithmetic2.PolynomialRingsNs1992

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def mvpolyPolyIdealDef_166 (q : Ideal (CoreArithmeticNs16 K (primeDef_54 r n))) :
    CoreArithmeticNs16 K (primeDef_54 r n) →+* MvPolynomial (ConvexMeasureNs106 (primeDef_54 r n)) (CoreArithmeticNs16 K (primeDef_54 r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K).toRingHom

private theorem supp_iff_of_ideal_lem_8 (q : Ideal (CoreArithmeticNs16 K (primeDef_54 r n))) (F : CoreArithmeticNs16 K (primeDef_54 r n))
    (I : CombinatoricsGraphNs4 (primeDef_54 r n)) :
    I ∈ (mvpolyPolyIdealDef_166 p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def IsSuppIdealExistsPred (q : Ideal (CoreArithmeticNs16 K (primeDef_54 r n))) (F : CoreArithmeticNs16 K (primeDef_54 r n)) : Prop :=
  ∃ I ∈ (mvpolyPolyIdealDef_166 p K q F).support, ∃ a ∈ F.support, deg_ne_lem p 1 I ≤ deg_ne_lem p 1 a / p

theorem polynomial_rings_lt_lem_214 : IsPolynomialRingsEqPred738 := by
  intro ext p _ K _ r n q R θ hq hR IsPolyCoeffNatDegLePred6 hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : ConvexMeasureNs106 (primeDef_54 r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * val_iff_lem_160 p v
  have hw : ∀ a : CombinatoricsGraphNs4 (primeDef_54 r n), deg_ne_lem p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : CoreArithmeticNs16 K (primeDef_54 r n), x ≠ 0 → x ∣ R → IsSuppIdealExistsPred p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have h_step_hyp_5396 : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (supp_iff_of_ideal_lem_8 q _ 0).2 ?_, 0, ?_, by simp [deg_ne_lem]⟩
      · have hcop : core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih matrix_eq_lem_2288 log_height_le_lem_26
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans log_height_le_lem_26)
      obtain ⟨a₁, ha₁, h_step_hyp_23802⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans log_height_le_lem_26)
      unfold IsIdealPrimePropPred at h_step_hyp_23802
      push Not at h_step_hyp_23802
      obtain ⟨I₁, hle₁, hI₁⟩ := h_step_hyp_23802
      rw [← supp_iff_of_ideal_lem_8] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', h_step_hyp_47724⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : deg_ne_lem p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 IsPolyCoeffNatDegLePred6) ha
  have hθ : deg_ne_lem p 1 I ≤ θ := by
    calc deg_ne_lem p 1 I ≤ deg_ne_lem p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (supp_iff_of_ideal_lem_8 q R I).1 hI (hind I hθ)

end Arithmetic2.PolynomialRingsNs1992

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private theorem mvpoly_poly_eq_lem_1426 {p : ℕ} [Fact p.Prime] {σ K : Type} [Field K] [CharP K p]
    [PerfectRing K p]
    (F : MvPolynomial σ K) (h : ∀ a ∈ F.support, ∀ v, p ∣ a v) : ∃ G : MvPolynomial σ K,
        G ^ p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p))
      ((frobeniusEquiv K p).symm (F.coeff a)),
    ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

theorem polynomial_rings_eq_zero_lem_202 : IsPrimeIrredExistsPred := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : ConvexMeasureNs106 (primeDef_54 r n), D p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < primeDef_54 r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : D p K (single (⟨(l, 0), h0⟩ : ConvexMeasureNs106 (primeDef_54 r n)) 1) F = 0 := h _ rfl
    rw [← PolynomialRingsNs1992.polynomial_rings_eq_lem_1500 l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    PolynomialRingsNs1992.abs_le_of_deriv_supp_lem (deriv_eq_zero_lem_46 (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := mvpoly_poly_eq_lem_1426 F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF

end Arithmetic2.PolynomialRingsNs1992

end

end
