import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionIdeal70
import Proofs.WittSubspace.DeductionZmodZmod72

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

private theorem artin_galois_prop_of_ideal_coprime_lem_2 {I J : Ideal (𝓞 K)} (h : I = J) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (matrix_eq_zero_lem_168 : J ≠ ⊥ ∧ IsCoprime J m) : cardIdealCoprimeDef (M := M) hI = cardIdealCoprimeDef matrix_eq_zero_lem_168 := by
  subst h; rfl

private theorem artin_galois_ne_zero_of_inf_place_lem (v : {v : InfinitePlace K // v.IsReal}) {a : 𝓞 K} (ha : a ≠ 0) :
    embedding_of_isReal v.2 (a : K) ≠ 0 := by
  rw [map_ne_zero]
  exact_mod_cast ha

private theorem artin_galois_mem_lem_806 (a b : 𝓞 K) : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := by
  push_cast; ring

private theorem artin_galois_mem_lem_978 {a b : 𝓞 K} (h1 : a - 1 ∈ m) (h_eq_hyp_8490 : b - 1 ∈ m) :
    a * b - 1 ∈ m := by
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [e]; exact m.add_mem (m.mul_mem_right b h1) h_eq_hyp_8490

private theorem artin_galois_prop_lem_1138 {a b : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) (hb : b ≠ 0)
    (h_eq_hyp_8490 : b - 1 ∈ m)
    (hs : ∀ v ∈ IsInfPlaceIdealExistsPred K M,
      (0 < embedding_of_isReal v.2 (a : K) ↔ 0 < embedding_of_isReal v.2 (b : K))) :
    cardIdealCoprimeDef (M := M) (ideal_coprime_ne_lem_10 ha h1) = cardIdealCoprimeDef (ideal_coprime_ne_lem_10 hb h_eq_hyp_8490) := by
  rw [artin_galois_prop_of_ideal_coprime_lem_6]
  have h_lt_hyp_2078 : (1 : Ideal (𝓞 M)) ≠ ⊥ := by rw [Ideal.one_eq_top]; exact top_ne_bot
  refine ⟨b * b, a * b, 1, 1, ⟨mul_ne_zero hb hb, artin_galois_mem_lem_978 h_eq_hyp_8490 h_eq_hyp_8490, ?_⟩,
    ⟨mul_ne_zero ha hb, artin_galois_mem_lem_978 h1 h_eq_hyp_8490, ?_⟩, h_lt_hyp_2078, h_lt_hyp_2078,
    isCoprime_one_left, isCoprime_one_left, ?_⟩
  · intro v _
    rw [artin_galois_mem_lem_806, map_mul]
    exact mul_self_pos.mpr (artin_galois_ne_zero_of_inf_place_lem v hb)
  · intro v core_arithmetic_eq_lem_15176
    rw [artin_galois_mem_lem_806, map_mul]
    rcases lt_or_gt_of_ne (artin_galois_ne_zero_of_inf_place_lem v ha) with hneg | hpos
    · have core_arithmetic_prop_lem_3428 : embedding_of_isReal v.2 (b : K) < 0 := by
        rcases lt_or_gt_of_ne (artin_galois_ne_zero_of_inf_place_lem v hb) with h | h
        · exact h
        · exact absurd ((hs v core_arithmetic_eq_lem_15176).mpr h) (not_lt.mpr hneg.le)
      exact mul_pos_of_neg_of_neg hneg core_arithmetic_prop_lem_3428
    · exact mul_pos hpos ((hs v core_arithmetic_eq_lem_15176).mp hpos)
  · rw [map_one, mul_one, mul_one, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, show b * b * a = a * b * b by ring]

private noncomputable def schemesCurvesDef_666 (a : 𝓞 K) : {v // v ∈ IsInfPlaceIdealExistsPred K M} → ℤˣ :=
  fun v => if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1

private theorem artin_galois_ne_zero_lem_666 : schemesCurvesDef_666 (M := M) (1 : 𝓞 K) = 1 := by
  funext v
  simp [schemesCurvesDef_666]

private theorem artin_galois_prop_lem_208 {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    schemesCurvesDef_666 (M := M) (a * b) = schemesCurvesDef_666 (M := M) a * schemesCurvesDef_666 (M := M) b := by
  funext v
  simp only [schemesCurvesDef_666, Pi.mul_apply, artin_galois_mem_lem_806, map_mul]
  rcases lt_or_gt_of_ne (artin_galois_ne_zero_of_inf_place_lem v.1 ha) with h | h <;>
  rcases lt_or_gt_of_ne (artin_galois_ne_zero_of_inf_place_lem v.1 hb) with h' | h'
  · rw [if_pos (mul_pos_of_neg_of_neg h h'), if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h'.le)]
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos h h').le), if_neg (not_lt.mpr h.le), if_pos h']
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg h h').le), if_pos h, if_neg (not_lt.mpr h'.le)]
    simp
  · rw [if_pos (mul_pos h h'), if_pos h, if_pos h']
    simp

private theorem artin_galois_iff_lem_554 {a b : 𝓞 K} (h : schemesCurvesDef_666 (M := M) a = schemesCurvesDef_666 (M := M) b) :
    ∀ v ∈ IsInfPlaceIdealExistsPred K M,
      (0 < embedding_of_isReal v.2 (a : K) ↔ 0 < embedding_of_isReal v.2 (b : K)) := by
  intro v core_arithmetic_eq_lem_15176
  have e := congrFun h ⟨v, core_arithmetic_eq_lem_15176⟩
  simp only [schemesCurvesDef_666] at e
  by_cases ha : 0 < embedding_of_isReal v.2 (a : K) <;>
    by_cases hb : 0 < embedding_of_isReal v.2 (b : K)
  · exact iff_of_true ha hb
  · rw [if_pos ha, if_neg hb] at e
    exact absurd e (by decide)
  · rw [if_neg ha, if_pos hb] at e
    exact absurd e (by decide)
  · exact iff_of_false ha hb

private def artinGaloisDef_1118 : Subgroup ({v // v ∈ IsInfPlaceIdealExistsPred K M} → ℤˣ) where
  carrier := {u | ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ schemesCurvesDef_666 (M := M) a = u}
  one_mem' := ⟨1, one_ne_zero, by simp, artin_galois_ne_zero_lem_666⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, h1, rfl⟩ ⟨b, hb, h_eq_hyp_8490, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, artin_galois_mem_lem_978 h1 h_eq_hyp_8490, artin_galois_prop_lem_208 ha hb⟩
  inv_mem' := by
    rintro _ ⟨a, ha, h1, rfl⟩
    refine ⟨a, ha, h1, ?_⟩
    funext v
    simp [Int.units_inv_eq_self]

private theorem artin_galois_mem_lem_956 {u : {v // v ∈ IsInfPlaceIdealExistsPred K M} → ℤˣ} :
    u ∈ artinGaloisDef_1118 (M := M) (m := m) ↔ ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ schemesCurvesDef_666 (M := M) a = u := Iff.rfl

private noncomputable def artinGaloisDef_536 (χ : IdealCoprimeStruct K M m →* ℂˣ) (x : artinGaloisDef_1118 (M := M) (m := m)) : ℂˣ :=
  χ (cardIdealCoprimeDef (ideal_coprime_ne_lem_10 (artin_galois_mem_lem_956.mp x.2).choose_spec.1 (artin_galois_mem_lem_956.mp x.2).choose_spec.2.1))

private theorem artin_galois_prop_lem_1286 (χ : IdealCoprimeStruct K M m →* ℂˣ) (x : artinGaloisDef_1118 (M := M) (m := m)) {a : 𝓞 K} (ha : a ≠ 0)
    (h1 : a - 1 ∈ m) (hs : schemesCurvesDef_666 (M := M) a = x) : artinGaloisDef_536 χ x = χ (cardIdealCoprimeDef (ideal_coprime_ne_lem_10 ha h1)) := by
  unfold artinGaloisDef_536
  congr 1
  exact artin_galois_prop_lem_1138 (artin_galois_mem_lem_956.mp x.2).choose_spec.1 (artin_galois_mem_lem_956.mp x.2).choose_spec.2.1 ha h1
    (artin_galois_iff_lem_554 ((artin_galois_mem_lem_956.mp x.2).choose_spec.2.2.trans hs.symm))

private noncomputable def artinGaloisDef_734 (χ : IdealCoprimeStruct K M m →* ℂˣ) : artinGaloisDef_1118 (M := M) (m := m) →* ℂˣ where
  toFun := artinGaloisDef_536 χ
  map_one' := by
    rw [artin_galois_prop_lem_1286 χ 1 one_ne_zero (by simp) artin_galois_ne_zero_lem_666,
      artin_galois_prop_of_ideal_coprime_lem_2 Ideal.span_singleton_one _ (ideal_coprime_ne_zero_lem m), ideal_coprime_exists_lem, map_one]
  map_mul' x y := by
    obtain ⟨a, ha, h1, hx⟩ := artin_galois_mem_lem_956.mp x.2
    obtain ⟨b, hb, h_eq_hyp_8490, hy⟩ := artin_galois_mem_lem_956.mp y.2
    rw [artin_galois_prop_lem_1286 χ x ha h1 hx, artin_galois_prop_lem_1286 χ y hb h_eq_hyp_8490 hy,
      artin_galois_prop_lem_1286 χ (x * y) (mul_ne_zero ha hb) (artin_galois_mem_lem_978 h1 h_eq_hyp_8490)
        (by rw [artin_galois_prop_lem_208 ha hb, hx, hy]; rfl),
      artin_galois_prop_of_ideal_coprime_lem_2 (Ideal.span_singleton_mul_span_singleton a b).symm _
        (coprime_ne_of_ideal_lem (ideal_coprime_ne_lem_10 ha h1) (ideal_coprime_ne_lem_10 hb h_eq_hyp_8490)), artin_galois_prop_of_ideal_coprime_lem, map_mul]

private theorem inf_place_exists_lem_2 (χ : IdealCoprimeStruct K M m →* ℂˣ) (x : artinGaloisDef_1118 (M := M) (m := m)) : artinGaloisDef_734 χ x = artinGaloisDef_536 χ x := rfl

theorem inf_place_ne_zero_lem (χ : IdealCoprimeStruct K M m →* ℂˣ) :
    ∃ A : Finset {v : InfinitePlace K // v.IsReal}, ∀ (a : 𝓞 K) (ha : a ≠ 0) (h1 : a - 1 ∈ m),
      (χ (cardIdealCoprimeDef (M := M) (ideal_coprime_ne_lem_10 ha h1)) : ℂ) =
        ∏ v ∈ A, IsZetaLseriesLtPred (embedding_of_isReal v.2 (a : K)) := by
  obtain ⟨A₀, hA₀⟩ := prod_mem_lem_358 (artinGaloisDef_1118 (M := M) (m := m)) (artinGaloisDef_734 χ)
  refine ⟨A₀.map (Function.Embedding.subtype _), fun a ha h1 => ?_⟩
  have hx : schemesCurvesDef_666 (M := M) a ∈ artinGaloisDef_1118 (M := M) (m := m) := ⟨a, ha, h1, rfl⟩
  have e := hA₀ ⟨schemesCurvesDef_666 (M := M) a, hx⟩
  rw [inf_place_exists_lem_2, artin_galois_prop_lem_1286 χ _ ha h1 rfl] at e
  rw [e, Finset.prod_map]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [schemesCurvesDef_666, Function.Embedding.coe_subtype, IsZetaLseriesLtPred]
  by_cases h : 0 < embedding_of_isReal v.1.2 (a : K)
  · simp [h]
  · simp [h]

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction
