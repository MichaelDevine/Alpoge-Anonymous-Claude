module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial IntermediateField

namespace AuxNs3918

def polyEvalDef_8 {B : Type} [CommRing B] [Algebra ℚ B] (t u w : B) (s : aux_sym_3199[X]) : B :=
  s.eval₂ (aevalAeval t u).toRingHom w

lemma eq_of_alg_hom_lem_244 {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (φ : B →ₐ[ℚ] C) (x y : B) (p : aux_sym_3199) : φ (aevalAeval x y p) = aevalAeval (φ x) (φ y) p := by
  have : φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) :=
    (aevalAevalEquiv ℚ C).symm.injective (by simp)
  exact congr($this p)

lemma aeval_eval_eq_lem_9 {B : Type} [CommRing B] [Algebra ℚ B] (x y : B) (p : aux_sym_3199) :
    aevalAeval x y p = p.eval₂ (aeval x).toRingHom y := by
  have : aevalAeval x y = (eval₂RingHom (aeval x).toRingHom y).toRatAlgHom :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congr($this p)

lemma aux_eq_lem_14007 (p : aux_sym_3199) : aevalAeval (R := ℚ) (C X : aux_sym_3199) X p = p := by
  have : aevalAeval (R := ℚ) (C X : aux_sym_3199) X = AlgHom.id ℚ aux_sym_3199 :=
    (aevalAevalEquiv ℚ aux_sym_3199).symm.injective (by simp)
  exact congr($this p)

lemma eq_of_poly_ring_hom_lem_25 {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (φ : B →+* C) (t u w : B) (s : aux_sym_3199[X]) : φ (polyEvalDef_8 t u w s) = polyEvalDef_8 (φ t) (φ u) (φ w) s := by
  unfold polyEvalDef_8
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => eq_of_alg_hom_lem_244 φ.toRatAlgHom t u p

lemma aux_mem_lem_2049 {B : Type} [CommRing B] [Algebra ℚ B] (S : Subalgebra ℚ B) {x y : B}
    (hx : x ∈ S) (hy : y ∈ S) (p : aux_sym_3199) : aevalAeval x y p ∈ S := by
  have := eq_of_alg_hom_lem_244 S.val ⟨x, hx⟩ ⟨y, hy⟩ p
  simp only [Subalgebra.coe_val] at this
  exact this ▸ (aevalAeval (⟨x, hx⟩ : S) ⟨y, hy⟩ p).2

lemma mem_of_poly_subalgebra_lem {B : Type} [CommRing B] [Algebra ℚ B] (S : Subalgebra ℚ B) {t u w : B}
    (ht : t ∈ S) (hu : u ∈ S) (hw : w ∈ S) (s : aux_sym_3199[X]) : polyEvalDef_8 t u w s ∈ S := by
  have := eq_of_poly_ring_hom_lem_25 S.val.toRingHom ⟨t, ht⟩ ⟨u, hu⟩ ⟨w, hw⟩ s
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
  exact this ▸ (polyEvalDef_8 (⟨t, ht⟩ : S) ⟨u, hu⟩ ⟨w, hw⟩ s).2

def auxDef_3921 (c : aux_sym_3199) (s : aux_sym_3199[X]) : aux_sym_3199[X] := C c - C X * X * s

lemma eq_of_poly_lem_252 {B : Type} [CommRing B] [Algebra ℚ B] (t u w : B) (c : aux_sym_3199) (s : aux_sym_3199[X]) :
    polyEvalDef_8 t u w (auxDef_3921 c s) = aevalAeval t u c - u * w * polyEvalDef_8 t u w s := by
  simp [polyEvalDef_8, auxDef_3921]

lemma eq_zero_of_poly_lem_10 (f A : aux_sym_3199) (δ : aux_sym_3199[X]) (hA : A ≠ 0)
    (hrel : polyEvalDef_8 (ι f) (ι A * (ι (C X * A))⁻¹) (ι (derivative f) * (ι (C X * A))⁻¹) δ = 0)
    {Ω : Type} [Field Ω] [CharZero Ω] (x ρ : Ω) (hx : x ≠ 0) (hα : aevalAeval x ρ A ≠ 0) :
    polyEvalDef_8 (aevalAeval x ρ f) (aevalAeval x ρ A * (x * aevalAeval x ρ A)⁻¹)
      (aevalAeval x ρ (derivative f) * (x * aevalAeval x ρ A)⁻¹) δ = 0 := by
  set m : aux_sym_3199 := C X * A
  have hm0 : m ≠ 0 := mul_ne_zero (by simp) hA
  have h_step_38414 : IsUnit (algebraMap aux_sym_3199 E m) :=
    (map_ne_zero_iff _ (IsFractionRing.injective aux_sym_3199 E)).mpr hm0 |>.isUnit
  have h_step_25953 : IsUnit ((aevalAeval x ρ).toRingHom m) := by
    refine Ne.isUnit ?_
    change aevalAeval x ρ (C X * A) ≠ 0
    rw [map_mul, aevalAeval_X]
    exact mul_ne_zero hx hα
  let R := Localization.Away m
  let h_step_28677 : R →+* E := IsLocalization.Away.lift m h_step_38414
  let h_step_28554 : R →+* Ω := IsLocalization.Away.lift m h_step_25953
  let κ : R := IsLocalization.Away.invSelf m
  have hκ : κ * algebraMap aux_sym_3199 R m = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := R) m
  have hE : ∀ p, h_step_28677 (algebraMap aux_sym_3199 R p) = ι p := fun p => IsLocalization.lift_eq _ p
  have h_step_54887 : ∀ p, h_step_28554 (algebraMap aux_sym_3199 R p) = aevalAeval x ρ p := fun p => IsLocalization.lift_eq _ p
  have h_step_29867 : h_step_28677 κ = (ι m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hE, ← map_mul, hκ, map_one]
  have h_step_22553 : h_step_28554 κ = (aevalAeval x ρ m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h_step_54887, ← map_mul, hκ, map_one]
  set r := polyEvalDef_8 (algebraMap aux_sym_3199 R f) (algebraMap aux_sym_3199 R A * κ)
    (algebraMap aux_sym_3199 R (derivative f) * κ) δ
  have h_step_7814 : h_step_28677 r = 0 := by
    rw [eq_of_poly_ring_hom_lem_25]
    simpa only [map_mul, hE, h_step_29867] using hrel
  have h_step_20552 : h_step_28554 r = 0 := by
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (S := R) m r
    have h1 := congr(h_step_28677 $hp)
    rw [map_mul, h_step_7814, zero_mul, hE] at h1
    have hp0 : p = 0 := (map_eq_zero_iff _ (IsFractionRing.injective aux_sym_3199 E)).mp h1.symm
    have h2 := congr(h_step_28554 $hp)
    rw [map_mul, hp0, map_zero, map_zero, map_pow, h_step_54887] at h2
    exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ h_step_25953.ne_zero)
  rw [eq_of_poly_ring_hom_lem_25] at h_step_20552
  simpa only [map_mul, h_step_54887, h_step_22553, m, aevalAeval_X] using h_step_20552

lemma aux_eq_lem_1526 {Ω : Type} [Field Ω] [CharZero Ω] (O : ValuationSubring Ω)
    (hQ : ∀ q : ℚ, (q : Ω) ∈ O) {q : ℚ} (hq : q ≠ 0) : O.valuation (q : Ω) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hQ q)
  have h2 := (O.valuation_le_one_iff _).mpr (hQ q⁻¹)
  have aux_sym_8036 : O.valuation (q : Ω) ≠ 0 := by simpa using hq
  rw [Rat.cast_inv, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr aux_sym_8036)).mp h2)

lemma poly_lem_4 {f : aux_sym_3199} (hf : f.Monic) (hd : 1 ≤ f.natDegree) (a : ℚ) :
    (f - C (C a)).Monic ∧ (f - C (C a)).natDegree = f.natDegree := by
  refine ⟨hf.sub_of_left ?_, natDegree_sub_C⟩
  calc degree (C (C a)) ≤ 0 := degree_C_le
    _ < degree f := by
      rw [degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hd

theorem of_poly_coeff_lem_37 (f A c : aux_sym_3199) (s : aux_sym_3199[X]) (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (hA : A ≠ 0) (hrel : aevalAeval (ι f) (ι (C X))⁻¹ c = (ι (C X))⁻¹ *
      (ι (derivative f) / (ι (C X) * ι A)) *
        polyEvalDef_8 (ι f) (ι (C X))⁻¹ (ι (derivative f) / (ι (C X) * ι A)) s)
    (a : ℚ) (ha : (c.coeff 0).eval a ≠ 0) : auxDef_163 (f - C (C a)) (A %ₘ (f - C (C a))) := by
  obtain ⟨hG, h_step_43943⟩ := poly_lem_4 hf hd a
  refine ⟨natDegree_modByMonic_lt _ hG (fun h => by
    have := congr_arg natDegree h
    rw [natDegree_one, h_step_43943] at this
    omega), ?_⟩
  intro Ω _ _ O x ρ hQ h_step_30374 aux_sym_5102
  have aux_sym_8343 : aevalAeval x ρ f = algebraMap ℚ Ω a := by
    rw [map_sub, aevalAeval_C, aeval_C, sub_eq_zero] at aux_sym_5102
    exact aux_sym_5102
  have aux_sym_3024 : aevalAeval x ρ (A %ₘ (f - C (C a))) = aevalAeval x ρ A := by
    rw [modByMonic_eq_sub_mul_div A (f - C (C a)), map_sub, map_mul, aux_sym_5102, zero_mul, sub_zero]
  have aux_sym_2511 : derivative (f - C (C a)) = derivative f := by simp
  rw [aux_sym_3024, aux_sym_2511]
  set α := aevalAeval x ρ A with h_step_15877
  set d := aevalAeval x ρ (derivative f) with h_step_14440
  have hx0 : x ≠ 0 := fun h => h_step_30374 (h ▸ O.zero_mem)
  by_cases aux_sym_6653 : d = 0
  · simp [aux_sym_6653]
  by_cases hα0 : α = 0
  · simp [hα0]
  by_contra hW
  push Not at hW
  have h_step_26977 : ι A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective aux_sym_3199 E)).mpr hA
  have h_step_31556 : ι (C X) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective aux_sym_3199 E)).mpr (by simp)
  have h_step_46589 : polyEvalDef_8 (ι f) (ι A * (ι (C X * A))⁻¹) (ι (derivative f) * (ι (C X * A))⁻¹)
      (auxDef_3921 c s) = 0 := by
    have e1 : ι A * (ι (C X * A))⁻¹ = (ι (C X))⁻¹ := by
      simp only [ι, map_mul] at h_step_26977 h_step_31556 ⊢
      field_simp
    have e2 : ι (derivative f) * (ι (C X * A))⁻¹ = ι (derivative f) / (ι (C X) * ι A) := by
      simp only [ι, map_mul, div_eq_mul_inv]
    rw [e1, e2, eq_of_poly_lem_252, hrel, sub_self]
  have aux_sym_2202 := eq_zero_of_poly_lem_10 f A (auxDef_3921 c s) hA h_step_46589 x ρ hx0 hα0
  have aux_sym_7858 : α * (x * α)⁻¹ = x⁻¹ := by field_simp
  have aux_sym_755 : d * (x * α)⁻¹ = (x * α / d)⁻¹ := by field_simp
  rw [← h_step_15877, ← h_step_14440, aux_sym_7858, aux_sym_755, aux_sym_8343, eq_of_poly_lem_252, sub_eq_zero] at aux_sym_2202
  set W := x * α / d
  set v := O.valuation
  let aux_sym_8223 : Subalgebra ℚ Ω := { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }
  have hvx : 1 < v x := not_le.mp fun h => h_step_30374 ((O.valuation_le_one_iff x).mp h)
  have hvu : v x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hvx
  have hvw : v W⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hW
  have hmem : ∀ z : Ω, v z ≤ 1 → z ∈ aux_sym_8223 := fun z hz => (O.valuation_le_one_iff z).mp hz
  have hs : v (polyEvalDef_8 (algebraMap ℚ Ω a) x⁻¹ W⁻¹ s) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr
      (mem_of_poly_subalgebra_lem aux_sym_8223 (aux_sym_8223.algebraMap_mem a) (hmem _ hvu.le) (hmem _ hvw) s)
  have hR : v (x⁻¹ * W⁻¹ * polyEvalDef_8 (algebraMap ℚ Ω a) x⁻¹ W⁻¹ s) < 1 := by
    rw [map_mul, map_mul, mul_assoc]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (mul_le_one' hvw hs)) hvu
  have hc : aevalAeval (algebraMap ℚ Ω a) x⁻¹ c = x⁻¹ * aevalAeval (algebraMap ℚ Ω a) x⁻¹ c.divX +
      (((c.coeff 0).eval a : ℚ) : Ω) := by
    conv_lhs => rw [← X_mul_divX_add c]
    rw [map_add, map_mul, aevalAeval_Y, aevalAeval_C, aeval_algebraMap_apply_eq_algebraMap_eval]
    congr 1
  have hL : v (aevalAeval (algebraMap ℚ Ω a) x⁻¹ c) = 1 := by
    rw [hc, Valuation.map_add_eq_of_lt_right, aux_eq_lem_1526 O hQ ha]
    rw [aux_eq_lem_1526 O hQ ha, map_mul]
    have := (O.valuation_le_one_iff _).mpr
      (aux_mem_lem_2049 aux_sym_8223 (aux_sym_8223.algebraMap_mem a) (hmem _ hvu.le) c.divX)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this) hvu
  rw [aux_sym_2202] at hL
  exact (hR.trans_eq hL.symm).false

def subringDef_9 (t u w : E) : Subring E where
  carrier := {e | ∃ c : aux_sym_3199, c.coeff 0 ≠ 0 ∧ ∃ s : aux_sym_3199[X], e * aevalAeval t u c = polyEvalDef_8 t u w s}
  mul_mem' := by
    rintro e₁ e₂ ⟨c₁, h₁, s₁, hs₁⟩ ⟨c₂, h₂, s₂, hs₂⟩
    refine ⟨c₁ * c₂, by rw [mul_coeff_zero]; exact mul_ne_zero h₁ h₂, s₁ * s₂, ?_⟩
    simp only [map_mul, polyEvalDef_8, eval₂_mul] at hs₁ hs₂ ⊢
    linear_combination (e₂ * aevalAeval t u c₂) * hs₁ + eval₂ (aevalAeval t u).toRingHom w s₁ * hs₂
  one_mem' := ⟨1, by simp, 1, by simp [polyEvalDef_8]⟩
  add_mem' := by
    rintro e₁ e₂ ⟨c₁, h₁, s₁, hs₁⟩ ⟨c₂, h₂, s₂, hs₂⟩
    refine ⟨c₁ * c₂, by rw [mul_coeff_zero]; exact mul_ne_zero h₁ h₂, s₁ * C c₂ + s₂ * C c₁, ?_⟩
    simp only [map_mul, polyEvalDef_8, eval₂_mul, eval₂_add, eval₂_C] at hs₁ hs₂ ⊢
    linear_combination aevalAeval t u c₂ * hs₁ + aevalAeval t u c₁ * hs₂
  zero_mem' := ⟨1, by simp, 0, by simp [polyEvalDef_8]⟩
  neg_mem' := by
    rintro e ⟨c, h, s, hs⟩
    exact ⟨c, h, -s, by simp only [polyEvalDef_8, eval₂_neg] at hs ⊢; linear_combination -hs⟩

lemma mem_of_poly_lem_29 (t u w : E) (s : aux_sym_3199[X]) : polyEvalDef_8 t u w s ∈ subringDef_9 t u w :=
  ⟨1, by simp, s, by simp⟩

lemma mem_of_coeff_lem_6 (t u w : E) {c : aux_sym_3199} (hc : c.coeff 0 ≠ 0) (h : aevalAeval t u c ≠ 0) :
    (aevalAeval t u c)⁻¹ ∈ subringDef_9 t u w :=
  ⟨c, hc, 1, by rw [polyEvalDef_8, eval₂_one]; exact inv_mul_cancel₀ h⟩

lemma aux_mem_lem_1361 (t u w : E) {e : E} (he : e ∈ ℚ⟮t⟯) : e ∈ subringDef_9 t u w := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff ℚ e).mp he
  have hr : aeval t r ∈ subringDef_9 t u w := by
    simpa [polyEvalDef_8] using mem_of_poly_lem_29 t u w (C (C r))
  by_cases hq : aeval t q = 0
  · simp [hq]
  have aux_sym_2439 : (C q : aux_sym_3199).coeff 0 ≠ 0 := by
    rw [coeff_C_zero]
    rintro rfl
    simp at hq
  have := mem_of_coeff_lem_6 t u w aux_sym_2439 (by simpa using hq)
  rw [aevalAeval_C] at this
  rw [div_eq_mul_inv]
  exact Subring.mul_mem _ hr this

lemma aux_eq_lem_13948 (g : aux_sym_3199) : ι g = aevalAeval (ι (C X)) (ι X) g := by
  have := eq_of_alg_hom_lem_244 (algebraMap aux_sym_3199 E).toRatAlgHom (C X) X g
  rw [aux_eq_lem_14007] at this
  exact this

lemma of_poly_lem_13 (f A : aux_sym_3199) (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    IsAlgebraic (aevalAeval (R := ℚ) (ι f) (ι (C X))).range
      (ι (C X) * ι A / ι (derivative f)) := by
  set D := (aevalAeval (R := ℚ) (ι f) (ι (C X))).range
  have hxD : ι (C X) ∈ D := ⟨X, aevalAeval_Y _ _⟩
  have h_step_13995 : ι f ∈ D := ⟨C X, aevalAeval_X _ _⟩
  let κ : ℚ[X] →+* D := (aeval (⟨ι (C X), hxD⟩ : D)).toRingHom
  have hκ : (algebraMap D E).comp κ = (aeval (ι (C X))).toRingHom := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp [κ]
    · simp [κ]
  have hy : IsIntegral D (ι X) := by
    refine ⟨f.map κ - C ⟨ι f, h_step_13995⟩, (hf.map κ).sub_of_left ?_, ?_⟩
    · rw [hf.degree_map κ, degree_eq_natDegree hf.ne_zero]
      exact degree_C_le.trans_lt (by exact_mod_cast hd)
    · rw [eval₂_sub, eval₂_map, hκ, eval₂_C, ← aeval_eval_eq_lem_9, ← aux_eq_lem_13948]
      exact sub_eq_zero.mpr rfl
  have hint : ∀ g : aux_sym_3199, IsIntegral D (ι g) := fun g => by
    rw [aux_eq_lem_13948]
    exact aux_mem_lem_2049 ((integralClosure D E).restrictScalars ℚ)
      (isIntegral_algebraMap (x := (⟨ι (C X), hxD⟩ : D))) hy g
  have e : ι (C X) * ι A / ι (derivative f) = ι (C X * A) * (ι (derivative f))⁻¹ := by
    simp only [ι, map_mul, div_eq_mul_inv]
  rw [e]
  exact (hint _).isAlgebraic.mul (IsAlgebraic.inv_iff.mpr (hint _).isAlgebraic)

lemma aux_sym_2929 (f A : aux_sym_3199) (hf : f.Monic) (hd : 1 ≤ f.natDegree) (w : E) (V : ValuationSubring E)
    (hB : ∀ e ∈ subringDef_9 (ι f) (ι (C X))⁻¹ w, e ∈ V) (hu : V.valuation (ι (C X))⁻¹ = 1) :
    ι (C X) * ι A / ι (derivative f) ∈ V := by
  set x₁ := ι (C X)
  set t := ι f
  set z := x₁ * ι A / ι (derivative f)
  have hx₁ : x₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective aux_sym_3199 E)).mpr (by simp)
  have hvx : V.valuation x₁ = 1 := by
    rw [map_inv₀, inv_eq_one] at hu
    exact hu
  let aux_sym_8658 : Subalgebra ℚ E := { V.toSubring with algebraMap_mem' := fun q => hB _ (by
    simpa [polyEvalDef_8] using mem_of_poly_lem_29 t x₁⁻¹ w (C (C (C q)))) }
  have hxV : x₁ ∈ aux_sym_8658 := (V.valuation_le_one_iff _).mp hvx.le
  have htV : t ∈ aux_sym_8658 := hB _ (by simpa [polyEvalDef_8] using mem_of_poly_lem_29 t x₁⁻¹ w (C (C X)))
  set D := (aevalAeval (R := ℚ) t x₁).range
  have h_step_8360 : ∀ r : D, (r : E) ∈ V := by
    rintro ⟨_, g, rfl⟩
    exact aux_mem_lem_2049 aux_sym_8658 htV hxV g
  obtain ⟨r, hr0, hint⟩ := (of_poly_lem_13 f A hf hd).exists_integral_multiple
  let φ : D →+* V := (algebraMap D E).codRestrict V.toSubring h_step_8360
  have hint' : IsIntegral V (r • z) :=
    IsIntegral.map_of_comp_eq φ (RingHom.id E) (RingHom.ext fun _ => rfl) hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have h_step_28515 : V.valuation ((r : E) * z) ≤ 1 := by
    have e : (r : E) * z = algebraMap V E y := by rw [hy]; rfl
    rw [e]
    exact V.valuation_le_one y
  obtain ⟨g, hg⟩ := r.2
  replace hg : aevalAeval t x₁ g = r := hg
  have h_step_19245 : (r : E) ≠ 0 := fun h => hr0 (Subtype.ext h)
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h_step_19245 (by rw [← hg, map_zero])
  set N := g.natDegree
  have hc0 : (reflect N g).coeff 0 ≠ 0 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le N), Nat.sub_zero]
    exact leadingCoeff_ne_zero.mpr hg0
  have hcx : aevalAeval t x₁⁻¹ (reflect N g) * x₁ ^ N = r := by
    let _ := invertibleOfNonzero hx₁
    rw [← hg, aeval_eval_eq_lem_9, aeval_eval_eq_lem_9, ← invOf_eq_inv]
    exact eval₂_reflect_mul_pow _ _ _ _ le_rfl
  have hc : aevalAeval t x₁⁻¹ (reflect N g) ≠ 0 := fun h => h_step_19245 (by rw [← hcx, h, zero_mul])
  have hvc : V.valuation (aevalAeval t x₁⁻¹ (reflect N g)) = 1 := by
    have hm := mem_of_poly_lem_29 t x₁⁻¹ w (C (reflect N g))
    simp only [polyEvalDef_8, eval₂_C] at hm
    have h1 := (V.valuation_le_one_iff _).mpr (hB _ hm)
    have h2 := (V.valuation_le_one_iff _).mpr (hB _ (mem_of_coeff_lem_6 t x₁⁻¹ w hc0 hc))
    have aux_sym_8036 : V.valuation (aevalAeval t x₁⁻¹ (reflect N g)) ≠ 0 := by simpa using hc
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr aux_sym_8036)).mp h2)
  have h_step_714 : V.valuation (r : E) = 1 := by
    rw [← hcx, map_mul, map_pow, hvc, hvx, one_pow, one_mul]
  rw [map_mul, h_step_714, one_mul] at h_step_28515
  exact (V.valuation_le_one_iff _).mp h_step_28515

theorem aux_ne_zero_lem_520 (f A : aux_sym_3199) (hf : f.Monic) (hd : 1 ≤ f.natDegree) (hA : A ≠ 0)
    (hG : auxDef_8450 f A) : ∃ c : aux_sym_3199, c.coeff 0 ≠ 0 ∧ ∃ s : aux_sym_3199[X],
      aevalAeval (ι f) (ι (C X))⁻¹ c = (ι (C X))⁻¹ * (ι (derivative f) / (ι (C X) * ι A)) *
        polyEvalDef_8 (ι f) (ι (C X))⁻¹ (ι (derivative f) / (ι (C X) * ι A)) s := by
  set x₁ := ι (C X)
  set t := ι f
  set u := x₁⁻¹
  set w := ι (derivative f) / (x₁ * ι A)
  set B := subringDef_9 t u w
  have hx₁ : x₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective aux_sym_3199 E)).mpr (by simp)
  have h_step_26977 : ι A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective aux_sym_3199 E)).mpr hA
  have hfy : ι (derivative f) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective aux_sym_3199 E)).mpr fun h => ?_
    have := derivative_eq_zero.mp h
    omega
  have hzw : x₁ * ι A / ι (derivative f) * w = 1 := by
    simp only [w]
    field_simp
  have huB : u ∈ B := by simpa [polyEvalDef_8] using mem_of_poly_lem_29 t u w (C X)
  have hwB : w ∈ B := by simpa [polyEvalDef_8] using mem_of_poly_lem_29 t u w X
  by_contra hno
  push Not at hno
  let I : Ideal B := Ideal.span {⟨u * w, B.mul_mem huB hwB⟩}
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (h ▸ Submodule.mem_top : (1 : B) ∈ I)
    obtain ⟨c, hc0, s, hs⟩ := e.2
    apply hno c hc0 s
    have aux_sym_7719 : (e : E) * (u * w) = 1 := congr_arg Subtype.val he
    calc aevalAeval t u c = (e * (u * w)) * aevalAeval t u c := by rw [aux_sym_7719, one_mul]
      _ = u * w * (e * aevalAeval t u c) := by ring
      _ = u * w * polyEvalDef_8 t u w s := by rw [hs]
  obtain ⟨V, h_step_36524, h_step_13830⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hB : ∀ e ∈ B, e ∈ V := fun e he => h_step_36524 he
  have huw : V.valuation (u * w) < 1 :=
    (V.mem_nonunits_iff).mp (h_step_13830 ⟨_, Ideal.subset_span rfl, rfl⟩)
  have hvu := (V.valuation_le_one_iff u).mpr (hB _ huB)
  have hvw := (V.valuation_le_one_iff w).mpr (hB _ hwB)
  rcases lt_or_eq_of_le hvu with hlt | heq
  · have hat : auxDef_12910 f V := by
      refine ⟨fun c hc => hB c (aux_mem_lem_1361 t u w hc), fun hx => ?_⟩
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
    have hzV := (V.valuation_le_one_iff _).mpr (aux_sym_2929 f A hf hd w V hB heq)
    have : V.valuation (x₁ * ι A / ι (derivative f) * w) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hzV) huw
    rw [hzw, map_one] at this
    exact lt_irrefl _ this

end AuxNs3918

theorem aux_sym_9076 : AuxNs3918 := by
  intro f A hf hd hG
  by_cases hA : A = 0
  · refine Set.Finite.subset Set.finite_empty fun a ha => ha ?_
    obtain ⟨hG', h_step_43943⟩ := AuxNs3918.poly_lem_4 hf hd a
    refine ⟨?_, fun Ω _ _ O x ρ _ _ _ => ?_⟩
    · rw [hA, zero_modByMonic, natDegree_zero, h_step_43943]
      omega
    · simp [hA]
  obtain ⟨c, hc0, s, hrel⟩ := AuxNs3918.aux_ne_zero_lem_520 f A hf hd hA hG
  exact (finite_setOfPred_isRoot hc0).subset fun a ha =>
    by_contra fun aux_sym_5102 => ha (AuxNs3918.of_poly_coeff_lem_37 f A c s hf hd hA hrel a aux_sym_5102)

end aux_sym_5167.AuxNs288.AuxNs2543
