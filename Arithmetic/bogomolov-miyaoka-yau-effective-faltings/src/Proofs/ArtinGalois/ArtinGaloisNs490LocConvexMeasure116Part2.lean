import Proofs.WittSubspace.ArtinGaloisNs490FinrankEq

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace ArtinGaloisLocNs2
open IsDedekindDomain

section CoreArithmeticNs2110
variable {O : Type} [CommRing O] (G₀ : O[X])

def convexMeasureDef_116 : O[X][X] := X ^ 2 - C G₀

variable {M : Type} [CommRing M] (i : O →+* M) (t z : M)

def lift (h : z ^ 2 = eval₂ i t G₀) : AdjoinRoot (convexMeasureDef_116 G₀) →+* M :=
  AdjoinRoot.lift (eval₂RingHom i t) z (by simp [convexMeasureDef_116, h])

lemma artin_galois_eq_lem_64 (h : z ^ 2 = eval₂ i t G₀) (P Q : O[X]) :
    lift G₀ i t z h (AdjoinRoot.mk _ (C P + C Q * X)) = eval₂ i t P + eval₂ i t Q * z := by
  simp [lift]

lemma artin_galois_eq_lem_24 (h : z ^ 2 = eval₂ i t G₀) (P : O[X]) :
    lift G₀ i t z h (AdjoinRoot.of _ P) = eval₂ i t P := by
  simp [lift]

lemma artin_galois_eq_lem_72 (h : z ^ 2 = eval₂ i t G₀) : lift G₀ i t z h (AdjoinRoot.root _) = z := by
  simp [lift]

lemma nat_deg_eq_lem_60 : (convexMeasureDef_116 G₀).Monic := monic_X_pow_sub_C _ two_ne_zero

variable [Nontrivial O]

lemma nat_deg_exists_lem_34 : (convexMeasureDef_116 G₀).natDegree = 2 := natDegree_X_pow_sub_C

lemma core_arithmetic_exists_of_abs_lem (r : AdjoinRoot (convexMeasureDef_116 G₀)) :
    ∃ P Q : O[X], r = AdjoinRoot.mk _ (C P + C Q * X) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  refine ⟨(p %ₘ convexMeasureDef_116 G₀).coeff 0, (p %ₘ convexMeasureDef_116 G₀).coeff 1, ?_⟩
  have coeff_ne_zero_of_val_lem : convexMeasureDef_116 G₀ ≠ 1 := by
    intro h; have := nat_deg_exists_lem_34 G₀; rw [h] at this; simp at this
  have IsPolyCoeffNatDegLePred6 : (p %ₘ convexMeasureDef_116 G₀).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p (nat_deg_eq_lem_60 G₀) coeff_ne_zero_of_val_lem
    rw [nat_deg_exists_lem_34] at this; omega
  have h2 := eq_X_add_C_of_natDegree_le_one IsPolyCoeffNatDegLePred6
  rw [add_comm, ← h2, AdjoinRoot.mk_eq_mk]
  refine ⟨p /ₘ convexMeasureDef_116 G₀, ?_⟩
  have := modByMonic_add_div p (convexMeasureDef_116 G₀)
  linear_combination (-1 : O[X][X]) * this

end CoreArithmeticNs2110

section Loc
variable {R K L : Type} [CommRing R] [Field K] [Field L] (φ : R →+* K) (ψ : R →+* L)

def core_arithmetic_prop_lem_12 : Subring K where
  carrier := {f | ∃ a b, ψ b ≠ 0 ∧ f * φ b = φ a}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro f f' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by simp [hb, hb'], ?_⟩
    simp only [map_add, map_mul]; linear_combination (φ b') * h + (φ b) * h'
  mul_mem' := by
    rintro f f' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by simp [hb, hb'], ?_⟩
    simp only [map_mul]; linear_combination (f' * φ b') * h + φ a * h'
  neg_mem' := by
    rintro f ⟨a, b, hb, h⟩
    exact ⟨-a, b, hb, by simp only [map_neg]; linear_combination -h⟩

variable {φ ψ} (zmodDef_48 : ∀ f : K, f ∈ core_arithmetic_prop_lem_12 φ ψ ∨ f⁻¹ ∈ core_arithmetic_prop_lem_12 φ ψ)

def IsArtinGaloisIffPred126 : ValuationSubring K := { core_arithmetic_prop_lem_12 φ ψ with mem_or_inv_mem' := zmodDef_48 }

lemma artin_galois_iff_lem_10 {f : K} : f ∈ IsArtinGaloisIffPred126 zmodDef_48 ↔ ∃ a b, ψ b ≠ 0 ∧ f * φ b = φ a := Iff.rfl

def injDef_76 (f : IsArtinGaloisIffPred126 zmodDef_48) : L :=
  ψ ((artin_galois_iff_lem_10 zmodDef_48).1 f.2).choose / ψ ((artin_galois_iff_lem_10 zmodDef_48).1 f.2).choose_spec.choose

variable (hφ : Function.Injective φ)
include hφ

lemma polynomial_rings_eq_lem_3860 {f : K} {a b a' b' : R} (hb : ψ b ≠ 0) (h : f * φ b = φ a) (hb' : ψ b' ≠ 0)
    (h' : f * φ b' = φ a') : ψ a / ψ b = ψ a' / ψ b' := by
  have : a * b' = a' * b := hφ (by simp only [map_mul, ← h, ← h']; ring)
  rw [div_eq_div_iff hb hb', ← map_mul, this, map_mul]

lemma artin_galois_eq_lem_2758 (f : IsArtinGaloisIffPred126 zmodDef_48) {a b : R} (hb : ψ b ≠ 0) (h : f.1 * φ b = φ a) :
    injDef_76 zmodDef_48 f = ψ a / ψ b := by
  have hs := ((artin_galois_iff_lem_10 zmodDef_48).1 f.2).choose_spec.choose_spec
  exact polynomial_rings_eq_lem_3860 hφ hs.1 hs.2 hb h

def rho : IsArtinGaloisIffPred126 zmodDef_48 →+* L where
  toFun := injDef_76 zmodDef_48
  map_one' := by rw [artin_galois_eq_lem_2758 zmodDef_48 hφ 1 (a := 1) (b := 1) (by simp) (by simp)]; simp
  map_zero' := by rw [artin_galois_eq_lem_2758 zmodDef_48 hφ 0 (a := 0) (b := 1) (by simp) (by simp)]; simp
  map_mul' f f' := by
    obtain ⟨a, b, hb, h⟩ := (artin_galois_iff_lem_10 zmodDef_48).1 f.2
    obtain ⟨a', b', hb', h'⟩ := (artin_galois_iff_lem_10 zmodDef_48).1 f'.2
    rw [artin_galois_eq_lem_2758 zmodDef_48 hφ f hb h, artin_galois_eq_lem_2758 zmodDef_48 hφ f' hb' h',
      artin_galois_eq_lem_2758 zmodDef_48 hφ (f * f') (a := a * a') (b := b * b') (by simp [hb, hb'])
        (by simp only [map_mul, MulMemClass.coe_mul]
            linear_combination (f'.1 * φ b') * h + φ a * h')]
    rw [map_mul, map_mul, mul_div_mul_comm]
  map_add' f f' := by
    obtain ⟨a, b, hb, h⟩ := (artin_galois_iff_lem_10 zmodDef_48).1 f.2
    obtain ⟨a', b', hb', h'⟩ := (artin_galois_iff_lem_10 zmodDef_48).1 f'.2
    rw [artin_galois_eq_lem_2758 zmodDef_48 hφ f hb h, artin_galois_eq_lem_2758 zmodDef_48 hφ f' hb' h',
      artin_galois_eq_lem_2758 zmodDef_48 hφ (f + f') (a := a * b' + a' * b) (b := b * b') (by simp [hb, hb'])
        (by simp only [map_mul, map_add, AddMemClass.coe_add]
            linear_combination (φ b') * h + (φ b) * h')]
    rw [div_add_div _ _ hb hb']; simp only [map_add, map_mul]; ring

lemma artin_galois_eq_lem_1514 (a : R) (hm : φ a ∈ IsArtinGaloisIffPred126 zmodDef_48) : rho zmodDef_48 hφ ⟨φ a, hm⟩ = ψ a := by
  change injDef_76 zmodDef_48 _ = _
  rw [artin_galois_eq_lem_2758 zmodDef_48 hφ _ (a := a) (b := 1) (by simp) (by simp)]; simp

lemma matrix_linear_mem_lem_1038 (ℓ : L) (hℓ : ℓ ∈ (rho zmodDef_48 hφ).range) : ℓ⁻¹ ∈ (rho zmodDef_48 hφ).range := by
  obtain ⟨f, rfl⟩ := hℓ
  obtain ⟨a, b, hb, h⟩ := (artin_galois_iff_lem_10 zmodDef_48).1 f.2
  change (injDef_76 zmodDef_48 f)⁻¹ ∈ _
  rw [artin_galois_eq_lem_2758 zmodDef_48 hφ f hb h]
  by_cases ha : ψ a = 0
  · rw [ha, zero_div, inv_zero]; exact zero_mem _
  have hφa : φ a ≠ 0 := fun h0 => ha (by rw [hφ (h0.trans (map_zero φ).symm), map_zero])
  have hm : φ b / φ a ∈ IsArtinGaloisIffPred126 zmodDef_48 := (artin_galois_iff_lem_10 zmodDef_48).2 ⟨b, a, ha, div_mul_cancel₀ _ hφa⟩
  refine ⟨⟨_, hm⟩, ?_⟩
  change injDef_76 zmodDef_48 _ = _
  rw [artin_galois_eq_lem_2758 zmodDef_48 hφ _ ha (div_mul_cancel₀ _ hφa), inv_div]

end Loc

section Place
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

abbrev ring : ValuationSubring F := w.maximalIdeal.valuationSubringAtPrime F

lemma schemes_curves_iff_lem_180 (a : F) : a ∈ ring w ↔ w a ≤ 1 := by
  have : w a ≤ 1 ↔ w.maximalIdeal.valuation F a ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one]
    exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)
  rw [this, ring, HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact Valuation.mem_valuationSubring_iff _ _

abbrev artinGaloisDef_992 : Type := IsLocalRing.ResidueField (ring w)

instance : Finite (artinGaloisDef_992 w) := by
  have : Finite (𝓞 F ⧸ w.maximalIdeal.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient w.maximalIdeal.ne_bot
  exact Finite.of_equiv _
    (IsLocalization.AtPrime.equivQuotMaximalIdeal w.maximalIdeal.asIdeal (ring w)).toEquiv

abbrev tensor_liouville_le_lem_2 : ring w →+* artinGaloisDef_992 w := IsLocalRing.residue _

lemma artin_galois_iff_lem_360 (a : ring w) : tensor_liouville_le_lem_2 w a = 0 ↔ w a.1 < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  have h1 := (ring w).mem_nonunits_iff_exists_mem_maximalIdeal (a := a.1)
  rw [(ring w).mem_nonunits_iff_or, schemes_curves_iff_lem_180] at h1
  by_cases h0 : a.1 = 0
  · have : a = 0 := Subtype.ext h0
    simp [this]
  have hpos : 0 < w a.1 := FinitePlace.pos_iff.2 h0
  rw [map_inv₀, not_le, one_lt_inv₀ hpos] at h1
  constructor
  · intro h
    rcases h1.2 ⟨a.2, h⟩ with h2 | h2
    · exact absurd h2 h0
    · exact h2
  · intro h
    obtain ⟨_, hm⟩ := h1.1 (Or.inr h)
    exact hm

lemma sqrtNormDef (p q : F[X]) (h : p ≠ 0 ∨ q ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ P Q : (ring w)[X],
    p = C c * P.map (ring w).subtype ∧ q = C c * Q.map (ring w).subtype ∧
      (P.map (tensor_liouville_le_lem_2 w) ≠ 0 ∨ Q.map (tensor_liouville_le_lem_2 w) ≠ 0) := by
  classical
  have coeff_ne_zero_of_val_lem : (p.coeffs ∪ q.coeffs).Nonempty := by
    rcases h with h | h
    · exact (coeffs_nonempty_iff.2 h).mono Finset.subset_union_left
    · exact (coeffs_nonempty_iff.2 h).mono Finset.subset_union_right
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (fun d => w d) coeff_ne_zero_of_val_lem
  have hc0 : c ≠ 0 := by
    rcases Finset.mem_union.1 hc with hc | hc <;>
    · obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc; exact mem_support_iff.1 hn
  have hwc : 0 < w c := FinitePlace.pos_iff.2 hc0
  have hbound : ∀ r : F[X], (∀ n, r.coeff n ≠ 0 → r.coeff n ∈ p.coeffs ∪ q.coeffs) →
      ((C c⁻¹ * r).coeffs : Set F) ⊆ (ring w).toSubring := by
    intro r hr d hd
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hd
    rw [coeff_C_mul]
    have : r.coeff n ≠ 0 := by intro h0; apply mem_support_iff.1 hn; rw [coeff_C_mul, h0, mul_zero]
    change _ ∈ ring w
    rw [schemes_curves_iff_lem_180, map_mul, map_inv₀, inv_mul_le_iff₀ hwc, mul_one]
    exact hmax _ (hr n this)
  have hp := hbound p (fun n hn => Finset.mem_union_left _ (coeff_mem_coeffs hn))
  have hq := hbound q (fun n hn => Finset.mem_union_right _ (coeff_mem_coeffs hn))
  have back : ∀ r : F[X], r = C c * (C c⁻¹ * r) := fun r => by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
  have one : ∀ (r : F[X]) (hr : ((C c⁻¹ * r).coeffs : Set F) ⊆ (ring w).toSubring) (n : ℕ),
      c = r.coeff n → ((C c⁻¹ * r).toSubring _ hr).map (tensor_liouville_le_lem_2 w) ≠ 0 := by
    intro r hr n hn h0
    have h1 : ((C c⁻¹ * r).toSubring _ hr).coeff n = 1 :=
      Subtype.ext (by rw [coeff_toSubring, coeff_C_mul, ← hn, inv_mul_cancel₀ hc0]; rfl)
    have := congrArg (fun P => P.coeff n) h0
    simp only [coeff_map, coeff_zero] at this
    rw [h1, map_one] at this
    exact one_ne_zero this
  refine ⟨c, hc0, (C c⁻¹ * p).toSubring _ hp, (C c⁻¹ * q).toSubring _ hq, ?_, ?_, ?_⟩
  · exact (back p).trans (congrArg _ (map_toSubring _ _ hp).symm)
  · exact (back q).trans (congrArg _ (map_toSubring _ _ hq).symm)
  · rcases Finset.mem_union.1 hc with hc' | hc'
    · obtain ⟨n, -, hn⟩ := mem_coeffs_iff.1 hc'
      exact Or.inl (one p hp n hn)
    · obtain ⟨n, -, hn⟩ := mem_coeffs_iff.1 hc'
      exact Or.inr (one q hq n hn)

end Place

lemma artin_galois_eq_lem_5954 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t : B) (G : ℤ[X]) :
    eval₂ f t (G.map (Int.castRingHom A)) = eval₂ (Int.castRingHom B) t G := by
  rw [eval₂_map]; congr 1; exact RingHom.ext_int _ _

theorem ideal_exists_of_prime_lem : IsWittSubspaceEqPred252 := by
  intro b F K _ _ _ _ G N x y w hG hN hH
  have submodule_le_lem_96 := b.val_fld_3602
  have matrix_linear_prop_lem_2132 := b.normal
  have hNF : (N : F) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hN; exact zero_ne_one hN
  obtain ⟨h_ne_zero_hyp_556, h_separable_eq_hyp_12, h_nat_deg_hyp_76⟩ := hG F hNF
  have h_ne_zero_hyp_710 : (N : artinGaloisDef_992 w) ≠ 0 := by
    rw [← map_intCast (tensor_liouville_le_lem_2 w), Ne, artin_galois_iff_lem_360, not_lt]
    have : ((N : ring w) : F) = N := by push_cast; rfl
    rw [this, hN]
  obtain ⟨h_le_hyp_6378, h_step_hyp_27756, h_step_hyp_17414⟩ := hG (artinGaloisDef_992 w) h_ne_zero_hyp_710
  obtain ⟨L, _, _, coreArithmeticDef_2134, yb, h_step_hyp_60686⟩ := submodule_le_lem_96 (artinGaloisDef_992 w) (G.map (Int.castRingHom _))
  have h_eq_hyp_2468 := matrix_linear_prop_lem_2132 F K _ x y h_ne_zero_hyp_556 h_separable_eq_hyp_12 h_nat_deg_hyp_76 hH
  have h_eq_hyp_7706 := matrix_linear_prop_lem_2132 (artinGaloisDef_992 w) L _ coreArithmeticDef_2134 yb h_le_hyp_6378 h_step_hyp_27756 h_step_hyp_17414 h_step_hyp_60686
  let h_eq_hyp_1610 : (ring w)[X] := G.map (Int.castRingHom _)
  let i : ring w →+* K := (algebraMap F K).comp (ring w).subtype
  let j : ring w →+* L := (algebraMap (artinGaloisDef_992 w) L).comp (tensor_liouville_le_lem_2 w)
  have hy : y ^ 2 = eval₂ i x h_eq_hyp_1610 := by rw [hH.2.1, aeval_def, artin_galois_eq_lem_5954, artin_galois_eq_lem_5954]
  have hyb : yb ^ 2 = eval₂ j coreArithmeticDef_2134 h_eq_hyp_1610 := by rw [h_step_hyp_60686.2.1, aeval_def, artin_galois_eq_lem_5954, artin_galois_eq_lem_5954]
  obtain ⟨φ, h_diff_hyp_44⟩ : ∃ φ, φ = lift h_eq_hyp_1610 i x y hy := ⟨_, rfl⟩
  obtain ⟨ψ, h_diff_on_diff_hyp_28⟩ : ∃ ψ, ψ = lift h_eq_hyp_1610 j coreArithmeticDef_2134 yb hyb := ⟨_, rfl⟩
  have h_step_hyp_57684 : ∀ P Q : (ring w)[X], φ (AdjoinRoot.mk _ (C P + C Q * X)) =
      aeval x (P.map (ring w).subtype) + aeval x (Q.map (ring w).subtype) * y := by
    intro P Q; rw [h_diff_hyp_44, artin_galois_eq_lem_64, aeval_def, aeval_def, eval₂_map, eval₂_map]
  have h_step_hyp_32600 : ∀ P Q : (ring w)[X], ψ (AdjoinRoot.mk _ (C P + C Q * X)) =
      aeval coreArithmeticDef_2134 (P.map (tensor_liouville_le_lem_2 w)) + aeval coreArithmeticDef_2134 (Q.map (tensor_liouville_le_lem_2 w)) * yb := by
    intro P Q; rw [h_diff_on_diff_hyp_28, artin_galois_eq_lem_64, aeval_def, aeval_def, eval₂_map, eval₂_map]
  have hφc : ∀ o : ring w, φ (AdjoinRoot.of _ (C o)) = algebraMap F K o := by
    intro o; rw [h_diff_hyp_44, artin_galois_eq_lem_24, eval₂_C]; rfl
  have h_step_hyp_23174 : ∀ o : ring w, ψ (AdjoinRoot.of _ (C o)) = algebraMap (artinGaloisDef_992 w) L (tensor_liouville_le_lem_2 w o) := by
    intro o; rw [h_diff_on_diff_hyp_28, artin_galois_eq_lem_24, eval₂_C]; rfl
  have h_step_hyp_15812 : φ (AdjoinRoot.of _ X) = x := by rw [h_diff_hyp_44, artin_galois_eq_lem_24, eval₂_X]
  have h_step_hyp_46422 : ψ (AdjoinRoot.of _ X) = coreArithmeticDef_2134 := by rw [h_diff_on_diff_hyp_28, artin_galois_eq_lem_24, eval₂_X]
  have h_step_hyp_8018 : φ (AdjoinRoot.root _) = y := by rw [h_diff_hyp_44, artin_galois_eq_lem_72]
  have h_step_hyp_36232 : ψ (AdjoinRoot.root _) = yb := by rw [h_diff_on_diff_hyp_28, artin_galois_eq_lem_72]
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨P, Q, rfl⟩ := core_arithmetic_exists_of_abs_lem h_eq_hyp_1610 r
    rw [h_step_hyp_57684] at hr
    obtain ⟨hP, hQ⟩ := h_eq_hyp_2468.2.1 _ _ hr
    rw [Polynomial.map_eq_zero_iff Subtype.val_injective] at hP hQ
    simp [hP, hQ]
  have h_eventually_hyp_120 : ∀ P Q : (ring w)[X], P.map (tensor_liouville_le_lem_2 w) ≠ 0 ∨ Q.map (tensor_liouville_le_lem_2 w) ≠ 0 →
      ψ (AdjoinRoot.mk _ (C P + C Q * X)) ≠ 0 := by
    intro P Q h h0
    rw [h_step_hyp_32600] at h0
    obtain ⟨h1, h2⟩ := h_eq_hyp_7706.2.1 _ _ h0
    tauto
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ (p q : F[X]) (c : F) (P Q : (ring w)[X]), p = C c * P.map (ring w).subtype →
      q = C c * Q.map (ring w).subtype →
        aeval x p + aeval x q * y = algebraMap F K c * φ (AdjoinRoot.mk _ (C P + C Q * X)) := by
    intro p q c P Q hp hq
    rw [h_step_hyp_57684, hp, hq]; simp only [map_mul, aeval_C]; ring
  have zmodDef_48 : ∀ f : K, f ∈ core_arithmetic_prop_lem_12 φ ψ ∨ f⁻¹ ∈ core_arithmetic_prop_lem_12 φ ψ := by
    intro f
    by_cases hf : f = 0
    · left; rw [hf]; exact zero_mem _
    obtain ⟨⟨p, q, s, hs, matrix_eq_lem_1888⟩, -⟩ := h_eq_hyp_2468.2.2 f
    have hxs : aeval x s ≠ 0 := fun h0 => hH.1 ⟨s, hs, h0⟩
    have hpq : p ≠ 0 ∨ q ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2] at matrix_eq_lem_1888
      simp only [map_zero, zero_mul, add_zero, mul_eq_zero] at matrix_eq_lem_1888
      tauto
    obtain ⟨c₁, hc₁, S₁, S₂, hS₁, hS₂, h_step_hyp_39036⟩ := sqrtNormDef w s 0 (Or.inl hs)
    obtain ⟨c₂, hc₂, P, Q, hP, hQ, h_prod_le_hyp_18⟩ := sqrtNormDef w p q hpq
    have e1 := nat_deg_eq_of_mvpoly_poly_lem_12 s 0 c₁ S₁ S₂ hS₁ hS₂
    have e2 := nat_deg_eq_of_mvpoly_poly_lem_12 p q c₂ P Q hP hQ
    simp only [map_zero, zero_mul, add_zero] at e1
    have h_ne_zero_hyp_1434 : algebraMap F K c₁ ≠ 0 := (_root_.map_ne_zero _).2 hc₁
    have key : f * φ (AdjoinRoot.mk _ (C S₁ + C S₂ * X)) =
        algebraMap F K (c₂ / c₁) * φ (AdjoinRoot.mk _ (C P + C Q * X)) := by
      have h3 := matrix_eq_lem_1888
      rw [e1, e2] at h3
      rw [map_div₀, div_mul_eq_mul_div, eq_div_iff h_ne_zero_hyp_1434]
      linear_combination h3
    by_cases hc : w (c₂ / c₁) ≤ 1
    · left
      refine ⟨AdjoinRoot.of _ (C ⟨_, (schemes_curves_iff_lem_180 w _).2 hc⟩) * AdjoinRoot.mk _ (C P + C Q * X),
        AdjoinRoot.mk _ (C S₁ + C S₂ * X), h_eventually_hyp_120 _ _ h_step_hyp_39036, ?_⟩
      rw [map_mul, hφc, key]
    · right
      have hc' : w (c₂ / c₁)⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc))
      refine ⟨AdjoinRoot.of _ (C ⟨_, (schemes_curves_iff_lem_180 w _).2 hc'⟩) * AdjoinRoot.mk _ (C S₁ + C S₂ * X),
        AdjoinRoot.mk _ (C P + C Q * X), h_eventually_hyp_120 _ _ h_prod_le_hyp_18, ?_⟩
      have h_le_hyp_15204 : algebraMap F K (c₂ / c₁) ≠ 0 := (_root_.map_ne_zero _).2 (div_ne_zero hc₂ hc₁)
      rw [map_mul, hφc]
      change _ = algebraMap F K (c₂ / c₁)⁻¹ * _
      rw [map_inv₀, eq_inv_mul_iff_mul_eq₀ h_le_hyp_15204, mul_left_comm, ← key, ← mul_assoc,
        inv_mul_cancel₀ hf, one_mul]
  have hmem : ∀ r, φ r ∈ IsArtinGaloisIffPred126 zmodDef_48 := fun r => (artin_galois_iff_lem_10 zmodDef_48).2 ⟨r, 1, by simp, by simp⟩
  have hconst : ∀ a : F, algebraMap F K a ∈ IsArtinGaloisIffPred126 zmodDef_48 ↔ w a ≤ 1 := by
    intro a
    constructor
    · rintro ⟨c, b, hb, h⟩
      by_contra hlt
      rw [not_le] at hlt
      have ha : a ≠ 0 := by rintro rfl; rw [map_zero] at hlt; linarith
      have hlt' : w a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt
      have hres : tensor_liouville_le_lem_2 w ⟨a⁻¹, (schemes_curves_iff_lem_180 w _).2 hlt'.le⟩ = 0 := (artin_galois_iff_lem_360 w _).2 hlt'
      have hbc : b = AdjoinRoot.of _ (C ⟨a⁻¹, (schemes_curves_iff_lem_180 w _).2 hlt'.le⟩) * c := by
        apply hφ
        rw [map_mul, hφc, ← h]
        change _ = algebraMap F K a⁻¹ * _
        rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((_root_.map_ne_zero _).2 ha), one_mul]
      apply hb
      rw [hbc, map_mul, h_step_hyp_23174, hres, map_zero, zero_mul]
    · intro ha
      have := hmem (AdjoinRoot.of _ (C ⟨a, (schemes_curves_iff_lem_180 w _).2 ha⟩))
      rwa [hφc] at this
  let ρ := rho zmodDef_48 hφ
  have h_step_hyp_13148 : ∀ r, ρ ⟨φ r, hmem r⟩ = ψ r := fun r => artin_galois_eq_lem_1514 zmodDef_48 hφ r (hmem r)
  have hsurj : Function.Surjective ρ := by
    let S : Subalgebra (artinGaloisDef_992 w) L :=
      { ρ.range.toSubsemiring with
        algebraMap_mem' := by
          intro c
          obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective c
          exact ⟨⟨_, hmem (AdjoinRoot.of _ (C o))⟩, by rw [h_step_hyp_13148, h_step_hyp_23174]⟩ }
    let E : IntermediateField (artinGaloisDef_992 w) L :=
      S.toIntermediateField (fun ℓ hℓ => matrix_linear_mem_lem_1038 zmodDef_48 hφ ℓ hℓ)
    have hE : adjoin (artinGaloisDef_992 w) {coreArithmeticDef_2134, yb} ≤ E := by
      rw [adjoin_le_iff]
      rintro ℓ (rfl | rfl)
      · exact ⟨⟨_, hmem (AdjoinRoot.of _ X)⟩, by rw [h_step_hyp_13148, h_step_hyp_46422]⟩
      · exact ⟨⟨_, hmem (AdjoinRoot.root _)⟩, by rw [h_step_hyp_13148, h_step_hyp_36232]⟩
    rw [h_step_hyp_60686.2.2] at hE
    intro ℓ
    exact hE (IntermediateField.mem_top (x := ℓ))
  have hx : x ∈ IsArtinGaloisIffPred126 zmodDef_48 := h_step_hyp_15812 ▸ hmem _
  have h_step_hyp_63056 : ρ ⟨x, hx⟩ = coreArithmeticDef_2134 := by
    have : (⟨x, hx⟩ : IsArtinGaloisIffPred126 zmodDef_48) = ⟨φ (AdjoinRoot.of _ X), hmem _⟩ := Subtype.ext h_step_hyp_15812.symm
    rw [this, h_step_hyp_13148, h_step_hyp_46422]
  have hy' : y ∈ IsArtinGaloisIffPred126 zmodDef_48 := h_step_hyp_8018 ▸ hmem _
  have h_mem_hyp_240 : ρ ⟨y, hy'⟩ = yb := by
    have : (⟨y, hy'⟩ : IsArtinGaloisIffPred126 zmodDef_48) = ⟨φ (AdjoinRoot.root _), hmem _⟩ := Subtype.ext h_step_hyp_8018.symm
    rw [this, h_step_hyp_13148, h_step_hyp_36232]
  refine ⟨IsArtinGaloisIffPred126 zmodDef_48, artinGaloisDef_992 w, L, inferInstance, inferInstance, inferInstance, ρ, hx, hy',
    inferInstance, h_ne_zero_hyp_710, ⟨hconst, hsurj, ?_, ?_, ?_⟩, ?_⟩
  · ext ℓ
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hwa : w a ≤ 1 := (hconst a).1 (ha ▸ f.2)
      have : f = ⟨φ (AdjoinRoot.of _ (C ⟨a, (schemes_curves_iff_lem_180 w _).2 hwa⟩)), hmem _⟩ :=
        Subtype.ext (ha.symm.trans (hφc ⟨a, (schemes_curves_iff_lem_180 w _).2 hwa⟩).symm :)
      rw [this, h_step_hyp_13148, h_step_hyp_23174]
      exact ⟨_, rfl⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨⟨_, hmem (AdjoinRoot.of _ (C o))⟩, ⟨o.1, (hφc o).symm⟩, ?_⟩
      rw [h_step_hyp_13148, h_step_hyp_23174]
  · rw [h_step_hyp_63056]
    rintro ⟨c, hc⟩
    exact h_step_hyp_60686.1 (hc ▸ isAlgebraic_algebraMap c)
  · rw [h_step_hyp_63056, h_eq_hyp_7706.1, h_eq_hyp_2468.1]
  · rw [h_step_hyp_63056, h_mem_hyp_240]
    exact h_step_hyp_60686

end ArtinGaloisLocNs2

theorem ArtinGaloisLocNs2 : IsWittSubspaceEqPred252 := by
  exact ArtinGaloisLocNs2.ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.ArtinGaloisNs490
