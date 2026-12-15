module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial IntermediateField

namespace ArtinGaloisNs1770

def artinGaloisDef_400 {B : Type} [CommRing B] [Algebra ℚ B] (t u w : B) (s : BinaryPolynomial[X]) : B :=
  s.eval₂ (aevalAeval t u).toRingHom w

lemma artin_galois_eq_lem_8456 {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (φ : B →ₐ[ℚ] C) (x y : B) (p : BinaryPolynomial) : φ (aevalAeval x y p) = aevalAeval (φ x) (φ y) p := by
  have : φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) :=
    (aevalAevalEquiv ℚ C).symm.injective (by simp)
  exact congr($this p)

lemma artin_galois_eq_lem_9636 {B : Type} [CommRing B] [Algebra ℚ B] (x y : B) (p : BinaryPolynomial) :
    aevalAeval x y p = p.eval₂ (aeval x).toRingHom y := by
  have : aevalAeval x y = (eval₂RingHom (aeval x).toRingHom y).toRatAlgHom :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congr($this p)

lemma artin_galois_eq_lem_8902 (p : BinaryPolynomial) : aevalAeval (R := ℚ) (C X : BinaryPolynomial) X p = p := by
  have : aevalAeval (R := ℚ) (C X : BinaryPolynomial) X = AlgHom.id ℚ BinaryPolynomial :=
    (aevalAevalEquiv ℚ BinaryPolynomial).symm.injective (by simp)
  exact congr($this p)

lemma artin_galois_eq_lem_4366 {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (φ : B →+* C) (t u w : B) (s : BinaryPolynomial[X]) : φ (artinGaloisDef_400 t u w s) = artinGaloisDef_400 (φ t) (φ u) (φ w) s := by
  unfold artinGaloisDef_400
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => artin_galois_eq_lem_8456 φ.toRatAlgHom t u p

lemma artin_galois_mem_lem_1024 {B : Type} [CommRing B] [Algebra ℚ B] (S : Subalgebra ℚ B) {x y : B}
    (hx : x ∈ S) (hy : y ∈ S) (p : BinaryPolynomial) : aevalAeval x y p ∈ S := by
  have := artin_galois_eq_lem_8456 S.val ⟨x, hx⟩ ⟨y, hy⟩ p
  simp only [Subalgebra.coe_val] at this
  exact this ▸ (aevalAeval (⟨x, hx⟩ : S) ⟨y, hy⟩ p).2

lemma artin_galois_mem_lem_558 {B : Type} [CommRing B] [Algebra ℚ B] (S : Subalgebra ℚ B) {t u w : B}
    (ht : t ∈ S) (hu : u ∈ S) (hw : w ∈ S) (s : BinaryPolynomial[X]) : artinGaloisDef_400 t u w s ∈ S := by
  have := artin_galois_eq_lem_4366 S.val.toRingHom ⟨t, ht⟩ ⟨u, hu⟩ ⟨w, hw⟩ s
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
  exact this ▸ (artinGaloisDef_400 (⟨t, ht⟩ : S) ⟨u, hu⟩ ⟨w, hw⟩ s).2

def polyPolyDef_2 (c : BinaryPolynomial) (s : BinaryPolynomial[X]) : BinaryPolynomial[X] := C c - C X * X * s

lemma artin_galois_eq_lem_8706 {B : Type} [CommRing B] [Algebra ℚ B] (t u w : B) (c : BinaryPolynomial) (s : BinaryPolynomial[X]) :
    artinGaloisDef_400 t u w (polyPolyDef_2 c s) = aevalAeval t u c - u * w * artinGaloisDef_400 t u w s := by
  simp [artinGaloisDef_400, polyPolyDef_2]

lemma deriv_eq_zero_lem_34 (f A : BinaryPolynomial) (δ : BinaryPolynomial[X]) (hA : A ≠ 0)
    (hrel : artinGaloisDef_400 (ι f) (ι A * (ι (C X * A))⁻¹) (ι (derivative f) * (ι (C X * A))⁻¹) δ = 0)
    {Ω : Type} [Field Ω] [CharZero Ω] (x ρ : Ω) (hx : x ≠ 0) (hα : aevalAeval x ρ A ≠ 0) :
    artinGaloisDef_400 (aevalAeval x ρ f) (aevalAeval x ρ A * (x * aevalAeval x ρ A)⁻¹)
      (aevalAeval x ρ (derivative f) * (x * aevalAeval x ρ A)⁻¹) δ = 0 := by
  set m : BinaryPolynomial := C X * A
  have hm0 : m ≠ 0 := mul_ne_zero (by simp) hA
  have h_step_hyp_43500 : IsUnit (algebraMap BinaryPolynomial E m) :=
    (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).mpr hm0 |>.isUnit
  have h_step_hyp_29382 : IsUnit ((aevalAeval x ρ).toRingHom m) := by
    refine Ne.isUnit ?_
    change aevalAeval x ρ (C X * A) ≠ 0
    rw [map_mul, aevalAeval_X]
    exact mul_ne_zero hx hα
  let R := Localization.Away m
  let h_step_hyp_32544 : R →+* E := IsLocalization.Away.lift m h_step_hyp_43500
  let h_step_hyp_32392 : R →+* Ω := IsLocalization.Away.lift m h_step_hyp_29382
  let κ : R := IsLocalization.Away.invSelf m
  have hκ : κ * algebraMap BinaryPolynomial R m = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := R) m
  have hE : ∀ p, h_step_hyp_32544 (algebraMap BinaryPolynomial R p) = ι p := fun p => IsLocalization.lift_eq _ p
  have h_step_hyp_61992 : ∀ p, h_step_hyp_32392 (algebraMap BinaryPolynomial R p) = aevalAeval x ρ p := fun p => IsLocalization.lift_eq _ p
  have h_step_hyp_33898 : h_step_hyp_32544 κ = (ι m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hE, ← map_mul, hκ, map_one]
  have h_step_hyp_25506 : h_step_hyp_32392 κ = (aevalAeval x ρ m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h_step_hyp_61992, ← map_mul, hκ, map_one]
  set r := artinGaloisDef_400 (algebraMap BinaryPolynomial R f) (algebraMap BinaryPolynomial R A * κ)
    (algebraMap BinaryPolynomial R (derivative f) * κ) δ
  have h_step_hyp_8888 : h_step_hyp_32544 r = 0 := by
    rw [artin_galois_eq_lem_4366]
    simpa only [map_mul, hE, h_step_hyp_33898] using hrel
  have h_step_hyp_23228 : h_step_hyp_32392 r = 0 := by
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (S := R) m r
    have h1 := congr(h_step_hyp_32544 $hp)
    rw [map_mul, h_step_hyp_8888, zero_mul, hE] at h1
    have hp0 : p = 0 := (map_eq_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).mp h1.symm
    have h2 := congr(h_step_hyp_32392 $hp)
    rw [map_mul, hp0, map_zero, map_zero, map_pow, h_step_hyp_61992] at h2
    exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ h_step_hyp_29382.ne_zero)
  rw [artin_galois_eq_lem_4366] at h_step_hyp_23228
  simpa only [map_mul, h_step_hyp_61992, h_step_hyp_25506, m, aevalAeval_X] using h_step_hyp_23228

lemma val_eq_lem_38 {Ω : Type} [Field Ω] [CharZero Ω] (O : ValuationSubring Ω)
    (hQ : ∀ q : ℚ, (q : Ω) ∈ O) {q : ℚ} (hq : q ≠ 0) : O.valuation (q : Ω) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hQ q)
  have h2 := (O.valuation_le_one_iff _).mpr (hQ q⁻¹)
  have coeff_ne_zero_of_val_lem : O.valuation (q : Ω) ≠ 0 := by simpa using hq
  rw [Rat.cast_inv, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr coeff_ne_zero_of_val_lem)).mp h2)

lemma nat_deg_eq_lem_8 {f : BinaryPolynomial} (hf : f.Monic) (hd : 1 ≤ f.natDegree) (a : ℚ) :
    (f - C (C a)).Monic ∧ (f - C (C a)).natDegree = f.natDegree := by
  refine ⟨hf.sub_of_left ?_, natDegree_sub_C⟩
  calc degree (C (C a)) ≤ 0 := degree_C_le
    _ < degree f := by
      rw [degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hd

theorem artin_galois_prop_of_deriv_coeff_lem_2 (f A c : BinaryPolynomial) (s : BinaryPolynomial[X]) (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (hA : A ≠ 0) (hrel : aevalAeval (ι f) (ι (C X))⁻¹ c = (ι (C X))⁻¹ *
      (ι (derivative f) / (ι (C X) * ι A)) *
        artinGaloisDef_400 (ι f) (ι (C X))⁻¹ (ι (derivative f) / (ι (C X) * ι A)) s)
    (a : ℚ) (ha : (c.coeff 0).eval a ≠ 0) : IsContExistsPred2 (f - C (C a)) (A %ₘ (f - C (C a))) := by
  obtain ⟨hG, h_eq_hyp_7670⟩ := nat_deg_eq_lem_8 hf hd a
  refine ⟨natDegree_modByMonic_lt _ hG (fun h => by
    have := congr_arg natDegree h
    rw [natDegree_one, h_eq_hyp_7670] at this
    omega), ?_⟩
  intro Ω _ _ O x ρ hQ h_eq_hyp_5250 witt_subspace_prop_of_mvpoly_poly_lem_138
  have matrix_eq_lem_2288 : aevalAeval x ρ f = algebraMap ℚ Ω a := by
    rw [map_sub, aevalAeval_C, aeval_C, sub_eq_zero] at witt_subspace_prop_of_mvpoly_poly_lem_138
    exact witt_subspace_prop_of_mvpoly_poly_lem_138
  have absDef_164 : aevalAeval x ρ (A %ₘ (f - C (C a))) = aevalAeval x ρ A := by
    rw [modByMonic_eq_sub_mul_div A (f - C (C a)), map_sub, map_mul, witt_subspace_prop_of_mvpoly_poly_lem_138, zero_mul, sub_zero]
  have diff_deriv_eq_lem_12 : derivative (f - C (C a)) = derivative f := by simp
  rw [absDef_164, diff_deriv_eq_lem_12]
  set α := aevalAeval x ρ A with h_step_hyp_17980
  set d := aevalAeval x ρ (derivative f) with h_step_hyp_16406
  have hx0 : x ≠ 0 := fun h => h_eq_hyp_5250 (h ▸ O.zero_mem)
  by_cases core_arithmetic_exists_lem_828 : d = 0
  · simp [core_arithmetic_exists_lem_828]
  by_cases hα0 : α = 0
  · simp [hα0]
  by_contra hW
  push Not at hW
  have h_step_hyp_30568 : ι A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).mpr hA
  have h_step_hyp_35778 : ι (C X) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).mpr (by simp)
  have h_sum_mem_hyp_138 : artinGaloisDef_400 (ι f) (ι A * (ι (C X * A))⁻¹) (ι (derivative f) * (ι (C X * A))⁻¹)
      (polyPolyDef_2 c s) = 0 := by
    have e1 : ι A * (ι (C X * A))⁻¹ = (ι (C X))⁻¹ := by
      simp only [ι, map_mul] at h_step_hyp_30568 h_step_hyp_35778 ⊢
      field_simp
    have e2 : ι (derivative f) * (ι (C X * A))⁻¹ = ι (derivative f) / (ι (C X) * ι A) := by
      simp only [ι, map_mul, div_eq_mul_inv]
    rw [e1, e2, artin_galois_eq_lem_8706, hrel, sub_self]
  have matrix_linear_exists_lem_288 := deriv_eq_zero_lem_34 f A (polyPolyDef_2 c s) hA h_sum_mem_hyp_138 x ρ hx0 hα0
  have matrix_linear_eq_lem_9940 : α * (x * α)⁻¹ = x⁻¹ := by field_simp
  have matrix_linear_eq_lem_662 : d * (x * α)⁻¹ = (x * α / d)⁻¹ := by field_simp
  rw [← h_step_hyp_17980, ← h_step_hyp_16406, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_eq_lem_2288, artin_galois_eq_lem_8706, sub_eq_zero] at matrix_linear_exists_lem_288
  set W := x * α / d
  set v := O.valuation
  let matrixLinearDef_1202 : Subalgebra ℚ Ω := { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }
  have hvx : 1 < v x := not_le.mp fun h => h_eq_hyp_5250 ((O.valuation_le_one_iff x).mp h)
  have hvu : v x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hvx
  have hvw : v W⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hW
  have hmem : ∀ z : Ω, v z ≤ 1 → z ∈ matrixLinearDef_1202 := fun z hz => (O.valuation_le_one_iff z).mp hz
  have hs : v (artinGaloisDef_400 (algebraMap ℚ Ω a) x⁻¹ W⁻¹ s) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr
      (artin_galois_mem_lem_558 matrixLinearDef_1202 (matrixLinearDef_1202.algebraMap_mem a) (hmem _ hvu.le) (hmem _ hvw) s)
  have hR : v (x⁻¹ * W⁻¹ * artinGaloisDef_400 (algebraMap ℚ Ω a) x⁻¹ W⁻¹ s) < 1 := by
    rw [map_mul, map_mul, mul_assoc]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (mul_le_one' hvw hs)) hvu
  have hc : aevalAeval (algebraMap ℚ Ω a) x⁻¹ c = x⁻¹ * aevalAeval (algebraMap ℚ Ω a) x⁻¹ c.divX +
      (((c.coeff 0).eval a : ℚ) : Ω) := by
    conv_lhs => rw [← X_mul_divX_add c]
    rw [map_add, map_mul, aevalAeval_Y, aevalAeval_C, aeval_algebraMap_apply_eq_algebraMap_eval]
    congr 1
  have hL : v (aevalAeval (algebraMap ℚ Ω a) x⁻¹ c) = 1 := by
    rw [hc, Valuation.map_add_eq_of_lt_right, val_eq_lem_38 O hQ ha]
    rw [val_eq_lem_38 O hQ ha, map_mul]
    have := (O.valuation_le_one_iff _).mpr
      (artin_galois_mem_lem_1024 matrixLinearDef_1202 (matrixLinearDef_1202.algebraMap_mem a) (hmem _ hvu.le) c.divX)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this) hvu
  rw [matrix_linear_exists_lem_288] at hL
  exact (hR.trans_eq hL.symm).false

def artinGaloisDef_378 (t u w : E) : Subring E where
  carrier := {e | ∃ c : BinaryPolynomial, c.coeff 0 ≠ 0 ∧ ∃ s : BinaryPolynomial[X], e * aevalAeval t u c = artinGaloisDef_400 t u w s}
  mul_mem' := by
    rintro e₁ e₂ ⟨c₁, h₁, s₁, hs₁⟩ ⟨c₂, h₂, s₂, hs₂⟩
    refine ⟨c₁ * c₂, by rw [mul_coeff_zero]; exact mul_ne_zero h₁ h₂, s₁ * s₂, ?_⟩
    simp only [map_mul, artinGaloisDef_400, eval₂_mul] at hs₁ hs₂ ⊢
    linear_combination (e₂ * aevalAeval t u c₂) * hs₁ + eval₂ (aevalAeval t u).toRingHom w s₁ * hs₂
  one_mem' := ⟨1, by simp, 1, by simp [artinGaloisDef_400]⟩
  add_mem' := by
    rintro e₁ e₂ ⟨c₁, h₁, s₁, hs₁⟩ ⟨c₂, h₂, s₂, hs₂⟩
    refine ⟨c₁ * c₂, by rw [mul_coeff_zero]; exact mul_ne_zero h₁ h₂, s₁ * C c₂ + s₂ * C c₁, ?_⟩
    simp only [map_mul, artinGaloisDef_400, eval₂_mul, eval₂_add, eval₂_C] at hs₁ hs₂ ⊢
    linear_combination aevalAeval t u c₂ * hs₁ + aevalAeval t u c₁ * hs₂
  zero_mem' := ⟨1, by simp, 0, by simp [artinGaloisDef_400]⟩
  neg_mem' := by
    rintro e ⟨c, h, s, hs⟩
    exact ⟨c, h, -s, by simp only [artinGaloisDef_400, eval₂_neg] at hs ⊢; linear_combination -hs⟩

lemma coeff_ne_zero_lem_50 (t u w : E) (s : BinaryPolynomial[X]) : artinGaloisDef_400 t u w s ∈ artinGaloisDef_378 t u w :=
  ⟨1, by simp, s, by simp⟩

lemma artin_galois_mem_of_coeff_lem_2 (t u w : E) {c : BinaryPolynomial} (hc : c.coeff 0 ≠ 0) (h : aevalAeval t u c ≠ 0) :
    (aevalAeval t u c)⁻¹ ∈ artinGaloisDef_378 t u w :=
  ⟨c, hc, 1, by rw [artinGaloisDef_400, eval₂_one]; exact inv_mul_cancel₀ h⟩

lemma artin_galois_mem_lem_680 (t u w : E) {e : E} (he : e ∈ ℚ⟮t⟯) : e ∈ artinGaloisDef_378 t u w := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff ℚ e).mp he
  have hr : aeval t r ∈ artinGaloisDef_378 t u w := by
    simpa [artinGaloisDef_400] using coeff_ne_zero_lem_50 t u w (C (C r))
  by_cases hq : aeval t q = 0
  · simp [hq]
  have polynomial_rings_eq_lem_1442 : (C q : BinaryPolynomial).coeff 0 ≠ 0 := by
    rw [coeff_C_zero]
    rintro rfl
    simp at hq
  have := artin_galois_mem_of_coeff_lem_2 t u w polynomial_rings_eq_lem_1442 (by simpa using hq)
  rw [aevalAeval_C] at this
  rw [div_eq_mul_inv]
  exact Subring.mul_mem _ hr this

lemma artin_galois_eq_lem_8864 (g : BinaryPolynomial) : ι g = aevalAeval (ι (C X)) (ι X) g := by
  have := artin_galois_eq_lem_8456 (algebraMap BinaryPolynomial E).toRatAlgHom (C X) X g
  rw [artin_galois_eq_lem_8902] at this
  exact this

lemma artin_galois_prop_of_nat_deg_lem_4 (f A : BinaryPolynomial) (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    IsAlgebraic (aevalAeval (R := ℚ) (ι f) (ι (C X))).range
      (ι (C X) * ι A / ι (derivative f)) := by
  set D := (aevalAeval (R := ℚ) (ι f) (ι (C X))).range
  have hxD : ι (C X) ∈ D := ⟨X, aevalAeval_Y _ _⟩
  have h_le_hyp_3840 : ι f ∈ D := ⟨C X, aevalAeval_X _ _⟩
  let κ : ℚ[X] →+* D := (aeval (⟨ι (C X), hxD⟩ : D)).toRingHom
  have hκ : (algebraMap D E).comp κ = (aeval (ι (C X))).toRingHom := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp [κ]
    · simp [κ]
  have hy : IsIntegral D (ι X) := by
    refine ⟨f.map κ - C ⟨ι f, h_le_hyp_3840⟩, (hf.map κ).sub_of_left ?_, ?_⟩
    · rw [hf.degree_map κ, degree_eq_natDegree hf.ne_zero]
      exact degree_C_le.trans_lt (by exact_mod_cast hd)
    · rw [eval₂_sub, eval₂_map, hκ, eval₂_C, ← artin_galois_eq_lem_9636, ← artin_galois_eq_lem_8864]
      exact sub_eq_zero.mpr rfl
  have hint : ∀ g : BinaryPolynomial, IsIntegral D (ι g) := fun g => by
    rw [artin_galois_eq_lem_8864]
    exact artin_galois_mem_lem_1024 ((integralClosure D E).restrictScalars ℚ)
      (isIntegral_algebraMap (x := (⟨ι (C X), hxD⟩ : D))) hy g
  have e : ι (C X) * ι A / ι (derivative f) = ι (C X * A) * (ι (derivative f))⁻¹ := by
    simp only [ι, map_mul, div_eq_mul_inv]
  rw [e]
  exact (hint _).isAlgebraic.mul (IsAlgebraic.inv_iff.mpr (hint _).isAlgebraic)

lemma polynomial_rings_mem_of_val_lem_8 (f A : BinaryPolynomial) (hf : f.Monic) (hd : 1 ≤ f.natDegree) (w : E) (V : ValuationSubring E)
    (hB : ∀ e ∈ artinGaloisDef_378 (ι f) (ι (C X))⁻¹ w, e ∈ V) (hu : V.valuation (ι (C X))⁻¹ = 1) :
    ι (C X) * ι A / ι (derivative f) ∈ V := by
  set x₁ := ι (C X)
  set t := ι f
  set z := x₁ * ι A / ι (derivative f)
  have hx₁ : x₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).mpr (by simp)
  have hvx : V.valuation x₁ = 1 := by
    rw [map_inv₀, inv_eq_one] at hu
    exact hu
  let integralDef_36 : Subalgebra ℚ E := { V.toSubring with algebraMap_mem' := fun q => hB _ (by
    simpa [artinGaloisDef_400] using coeff_ne_zero_lem_50 t x₁⁻¹ w (C (C (C q)))) }
  have hxV : x₁ ∈ integralDef_36 := (V.valuation_le_one_iff _).mp hvx.le
  have htV : t ∈ integralDef_36 := hB _ (by simpa [artinGaloisDef_400] using coeff_ne_zero_lem_50 t x₁⁻¹ w (C (C X)))
  set D := (aevalAeval (R := ℚ) t x₁).range
  have h_step_hyp_9514 : ∀ r : D, (r : E) ∈ V := by
    rintro ⟨_, g, rfl⟩
    exact artin_galois_mem_lem_1024 integralDef_36 htV hxV g
  obtain ⟨r, hr0, hint⟩ := (artin_galois_prop_of_nat_deg_lem_4 f A hf hd).exists_integral_multiple
  let φ : D →+* V := (algebraMap D E).codRestrict V.toSubring h_step_hyp_9514
  have hint' : IsIntegral V (r • z) :=
    IsIntegral.map_of_comp_eq φ (RingHom.id E) (RingHom.ext fun _ => rfl) hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have h_ne_zero_hyp_1034 : V.valuation ((r : E) * z) ≤ 1 := by
    have e : (r : E) * z = algebraMap V E y := by rw [hy]; rfl
    rw [e]
    exact V.valuation_le_one y
  obtain ⟨g, hg⟩ := r.2
  replace hg : aevalAeval t x₁ g = r := hg
  have h_poly_hyp_34 : (r : E) ≠ 0 := fun h => hr0 (Subtype.ext h)
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h_poly_hyp_34 (by rw [← hg, map_zero])
  set N := g.natDegree
  have hc0 : (reflect N g).coeff 0 ≠ 0 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le N), Nat.sub_zero]
    exact leadingCoeff_ne_zero.mpr hg0
  have hcx : aevalAeval t x₁⁻¹ (reflect N g) * x₁ ^ N = r := by
    let _ := invertibleOfNonzero hx₁
    rw [← hg, artin_galois_eq_lem_9636, artin_galois_eq_lem_9636, ← invOf_eq_inv]
    exact eval₂_reflect_mul_pow _ _ _ _ le_rfl
  have hc : aevalAeval t x₁⁻¹ (reflect N g) ≠ 0 := fun h => h_poly_hyp_34 (by rw [← hcx, h, zero_mul])
  have hvc : V.valuation (aevalAeval t x₁⁻¹ (reflect N g)) = 1 := by
    have hm := coeff_ne_zero_lem_50 t x₁⁻¹ w (C (reflect N g))
    simp only [artinGaloisDef_400, eval₂_C] at hm
    have h1 := (V.valuation_le_one_iff _).mpr (hB _ hm)
    have h2 := (V.valuation_le_one_iff _).mpr (hB _ (artin_galois_mem_of_coeff_lem_2 t x₁⁻¹ w hc0 hc))
    have coeff_ne_zero_of_val_lem : V.valuation (aevalAeval t x₁⁻¹ (reflect N g)) ≠ 0 := by simpa using hc
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr coeff_ne_zero_of_val_lem)).mp h2)
  have h_step_hyp_868 : V.valuation (r : E) = 1 := by
    rw [← hcx, map_mul, map_pow, hvc, hvx, one_pow, one_mul]
  rw [map_mul, h_step_hyp_868, one_mul] at h_ne_zero_hyp_1034
  exact (V.valuation_le_one_iff _).mp h_ne_zero_hyp_1034

theorem mvpoly_poly_tot_deg_ne_zero_lem_24 (f A : BinaryPolynomial) (hf : f.Monic) (hd : 1 ≤ f.natDegree) (hA : A ≠ 0)
    (hG : IsDerivValLtPred f A) : ∃ c : BinaryPolynomial, c.coeff 0 ≠ 0 ∧ ∃ s : BinaryPolynomial[X],
      aevalAeval (ι f) (ι (C X))⁻¹ c = (ι (C X))⁻¹ * (ι (derivative f) / (ι (C X) * ι A)) *
        artinGaloisDef_400 (ι f) (ι (C X))⁻¹ (ι (derivative f) / (ι (C X) * ι A)) s := by
  set x₁ := ι (C X)
  set t := ι f
  set u := x₁⁻¹
  set w := ι (derivative f) / (x₁ * ι A)
  set B := artinGaloisDef_378 t u w
  have hx₁ : x₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).mpr (by simp)
  have h_step_hyp_30568 : ι A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).mpr hA
  have hfy : ι (derivative f) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).mpr fun h => ?_
    have := derivative_eq_zero.mp h
    omega
  have hzw : x₁ * ι A / ι (derivative f) * w = 1 := by
    simp only [w]
    field_simp
  have huB : u ∈ B := by simpa [artinGaloisDef_400] using coeff_ne_zero_lem_50 t u w (C X)
  have hwB : w ∈ B := by simpa [artinGaloisDef_400] using coeff_ne_zero_lem_50 t u w X
  by_contra hno
  push Not at hno
  let I : Ideal B := Ideal.span {⟨u * w, B.mul_mem huB hwB⟩}
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (h ▸ Submodule.mem_top : (1 : B) ∈ I)
    obtain ⟨c, hc0, s, hs⟩ := e.2
    apply hno c hc0 s
    have matrix_linear_eq_zero_lem_1192 : (e : E) * (u * w) = 1 := congr_arg Subtype.val he
    calc aevalAeval t u c = (e * (u * w)) * aevalAeval t u c := by rw [matrix_linear_eq_zero_lem_1192, one_mul]
      _ = u * w * (e * aevalAeval t u c) := by ring
      _ = u * w * artinGaloisDef_400 t u w s := by rw [hs]
  obtain ⟨V, h_prod_eq_hyp_14, h_eq_hyp_2426⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hB : ∀ e ∈ B, e ∈ V := fun e he => h_prod_eq_hyp_14 he
  have huw : V.valuation (u * w) < 1 :=
    (V.mem_nonunits_iff).mp (h_eq_hyp_2426 ⟨_, Ideal.subset_span rfl, rfl⟩)
  have hvu := (V.valuation_le_one_iff u).mpr (hB _ huB)
  have hvw := (V.valuation_le_one_iff w).mpr (hB _ hwB)
  rcases lt_or_eq_of_le hvu with hlt | heq
  · have hat : IsSubmoduleEqPred28 f V := by
      refine ⟨fun c hc => hB c (artin_galois_mem_lem_680 t u w hc), fun hx => ?_⟩
      have h1 := (V.valuation_le_one_iff x₁).mpr hx
      have : V.valuation (x₁ * u) < 1 := by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hlt
      rw [mul_inv_cancel₀ hx₁, map_one] at this
      exact lt_irrefl _ this
    have hz := hG V hat
    have : V.valuation (x₁ * ι A / ι (derivative f) * w) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hvw) hz
    rw [hzw, map_one] at this
    exact lt_irrefl _ this
  · rw [map_mul, heq, one_mul] at huw
    have hzV := (V.valuation_le_one_iff _).mpr (polynomial_rings_mem_of_val_lem_8 f A hf hd w V hB heq)
    have : V.valuation (x₁ * ι A / ι (derivative f) * w) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hzV) huw
    rw [hzw, map_one] at this
    exact lt_irrefl _ this

end ArtinGaloisNs1770

theorem specialise : ArtinGaloisNs1770 := by
  intro f A hf hd hG
  by_cases hA : A = 0
  · refine Set.Finite.subset Set.finite_empty fun a ha => ha ?_
    obtain ⟨hG', h_eq_hyp_7670⟩ := ArtinGaloisNs1770.nat_deg_eq_lem_8 hf hd a
    refine ⟨?_, fun Ω _ _ O x ρ _ _ _ => ?_⟩
    · rw [hA, zero_modByMonic, natDegree_zero, h_eq_hyp_7670]
      omega
    · simp [hA]
  obtain ⟨c, hc0, s, hrel⟩ := ArtinGaloisNs1770.mvpoly_poly_tot_deg_ne_zero_lem_24 f A hf hd hA hG
  exact (finite_setOfPred_isRoot hc0).subset fun a ha =>
    by_contra fun witt_subspace_prop_of_mvpoly_poly_lem_138 => ha (ArtinGaloisNs1770.artin_galois_prop_of_deriv_coeff_lem_2 f A c s hf hd hA hrel a witt_subspace_prop_of_mvpoly_poly_lem_138)

end Arithmetic2.Deduction.RationalValues
