import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace17
import Proofs.NumberField.NumberFieldPlaceSubmodule5

namespace AuxNs288

namespace AuxNs3766

namespace aux_sym_28

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

private theorem eq_of_ideal_lem_74 {I J : Ideal (𝓞 K)} (h : I = J) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (aux_sym_5952 : J ≠ ⊥ ∧ IsCoprime J m) : idealDef_102 (M := M) hI = idealDef_102 aux_sym_5952 := by
  subst h; rfl

private theorem aux_sym_919 (v : {v : InfinitePlace K // v.IsReal}) {a : 𝓞 K} (ha : a ≠ 0) :
    embedding_of_isReal v.2 (a : K) ≠ 0 := by
  rw [map_ne_zero]
  exact_mod_cast ha

private theorem aux_eq_lem_9491 (a b : 𝓞 K) : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := by
  push_cast; ring

private theorem aux_mem_lem_1984 {a b : 𝓞 K} (h1 : a - 1 ∈ m) (h_step_48525 : b - 1 ∈ m) :
    a * b - 1 ∈ m := by
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [e]; exact m.add_mem (m.mul_mem_right b h1) h_step_48525

private theorem aux_eq_lem_5731 {a b : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) (hb : b ≠ 0)
    (h_step_48525 : b - 1 ∈ m)
    (hs : ∀ v ∈ placeAlgHomFinsetDef K M,
      (0 < embedding_of_isReal v.2 (a : K) ↔ 0 < embedding_of_isReal v.2 (b : K))) :
    idealDef_102 (M := M) (ideal_ne_lem_14 ha h1) = idealDef_102 (ideal_ne_lem_14 hb h_step_48525) := by
  rw [iff_of_ideal_lem_42]
  have h_step_50117 : (1 : Ideal (𝓞 M)) ≠ ⊥ := by rw [Ideal.one_eq_top]; exact top_ne_bot
  refine ⟨b * b, a * b, 1, 1, ⟨mul_ne_zero hb hb, aux_mem_lem_1984 h_step_48525 h_step_48525, ?_⟩,
    ⟨mul_ne_zero ha hb, aux_mem_lem_1984 h1 h_step_48525, ?_⟩, h_step_50117, h_step_50117,
    isCoprime_one_left, isCoprime_one_left, ?_⟩
  · intro v _
    rw [aux_eq_lem_9491, map_mul]
    exact mul_self_pos.mpr (aux_sym_919 v hb)
  · intro v aux_sym_6589
    rw [aux_eq_lem_9491, map_mul]
    rcases lt_or_gt_of_ne (aux_sym_919 v ha) with hneg | hpos
    · have aux_sym_9715 : embedding_of_isReal v.2 (b : K) < 0 := by
        rcases lt_or_gt_of_ne (aux_sym_919 v hb) with h | h
        · exact h
        · exact absurd ((hs v aux_sym_6589).mpr h) (not_lt.mpr hneg.le)
      exact mul_pos_of_neg_of_neg hneg aux_sym_9715
    · exact mul_pos hpos ((hs v aux_sym_6589).mp hpos)
  · rw [map_one, mul_one, mul_one, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, show b * b * a = a * b * b by ring]

private noncomputable def aux_sym_8367 (a : 𝓞 K) : {v // v ∈ placeAlgHomFinsetDef K M} → ℤˣ :=
  fun v => if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1

private theorem aux_eq_lem_12693 : aux_sym_8367 (M := M) (1 : 𝓞 K) = 1 := by
  funext v
  simp [aux_sym_8367]

private theorem aux_eq_lem_1160 {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_8367 (M := M) (a * b) = aux_sym_8367 (M := M) a * aux_sym_8367 (M := M) b := by
  funext v
  simp only [aux_sym_8367, Pi.mul_apply, aux_eq_lem_9491, map_mul]
  rcases lt_or_gt_of_ne (aux_sym_919 v.1 ha) with h | h <;>
  rcases lt_or_gt_of_ne (aux_sym_919 v.1 hb) with h' | h'
  · rw [if_pos (mul_pos_of_neg_of_neg h h'), if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h'.le)]
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos h h').le), if_neg (not_lt.mpr h.le), if_pos h']
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg h h').le), if_pos h, if_neg (not_lt.mpr h'.le)]
    simp
  · rw [if_pos (mul_pos h h'), if_pos h, if_pos h']
    simp

private theorem aux_iff_lem_1428 {a b : 𝓞 K} (h : aux_sym_8367 (M := M) a = aux_sym_8367 (M := M) b) :
    ∀ v ∈ placeAlgHomFinsetDef K M,
      (0 < embedding_of_isReal v.2 (a : K) ↔ 0 < embedding_of_isReal v.2 (b : K)) := by
  intro v aux_sym_6589
  have e := congrFun h ⟨v, aux_sym_6589⟩
  simp only [aux_sym_8367] at e
  by_cases ha : 0 < embedding_of_isReal v.2 (a : K) <;>
    by_cases hb : 0 < embedding_of_isReal v.2 (b : K)
  · exact iff_of_true ha hb
  · rw [if_pos ha, if_neg hb] at e
    exact absurd e (by decide)
  · rw [if_neg ha, if_pos hb] at e
    exact absurd e (by decide)
  · exact iff_of_false ha hb

private def subgroupDef_43 : Subgroup ({v // v ∈ placeAlgHomFinsetDef K M} → ℤˣ) where
  carrier := {u | ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ aux_sym_8367 (M := M) a = u}
  one_mem' := ⟨1, one_ne_zero, by simp, aux_eq_lem_12693⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, h1, rfl⟩ ⟨b, hb, h_step_48525, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, aux_mem_lem_1984 h1 h_step_48525, aux_eq_lem_1160 ha hb⟩
  inv_mem' := by
    rintro _ ⟨a, ha, h1, rfl⟩
    refine ⟨a, ha, h1, ?_⟩
    funext v
    simp [Int.units_inv_eq_self]

private theorem aux_iff_lem_1494 {u : {v // v ∈ placeAlgHomFinsetDef K M} → ℤˣ} :
    u ∈ subgroupDef_43 (M := M) (m := m) ↔ ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ aux_sym_8367 (M := M) a = u := Iff.rfl

private noncomputable def complexDef_192 (χ : aux_sym_5508 K M m →* ℂˣ) (x : subgroupDef_43 (M := M) (m := m)) : ℂˣ :=
  χ (idealDef_102 (ideal_ne_lem_14 (aux_iff_lem_1494.mp x.2).choose_spec.1 (aux_iff_lem_1494.mp x.2).choose_spec.2.1))

private theorem eq_of_complex_lem_424 (χ : aux_sym_5508 K M m →* ℂˣ) (x : subgroupDef_43 (M := M) (m := m)) {a : 𝓞 K} (ha : a ≠ 0)
    (h1 : a - 1 ∈ m) (hs : aux_sym_8367 (M := M) a = x) : complexDef_192 χ x = χ (idealDef_102 (ideal_ne_lem_14 ha h1)) := by
  unfold complexDef_192
  congr 1
  exact aux_eq_lem_5731 (aux_iff_lem_1494.mp x.2).choose_spec.1 (aux_iff_lem_1494.mp x.2).choose_spec.2.1 ha h1
    (aux_iff_lem_1428 ((aux_iff_lem_1494.mp x.2).choose_spec.2.2.trans hs.symm))

private noncomputable def idealComplexDef_7 (χ : aux_sym_5508 K M m →* ℂˣ) : subgroupDef_43 (M := M) (m := m) →* ℂˣ where
  toFun := complexDef_192 χ
  map_one' := by
    rw [eq_of_complex_lem_424 χ 1 one_ne_zero (by simp) aux_eq_lem_12693,
      eq_of_ideal_lem_74 Ideal.span_singleton_one _ (ideal_ne_lem_2 m), aux_eq_lem_9076, map_one]
  map_mul' x y := by
    obtain ⟨a, ha, h1, hx⟩ := aux_iff_lem_1494.mp x.2
    obtain ⟨b, hb, h_step_48525, hy⟩ := aux_iff_lem_1494.mp y.2
    rw [eq_of_complex_lem_424 χ x ha h1 hx, eq_of_complex_lem_424 χ y hb h_step_48525 hy,
      eq_of_complex_lem_424 χ (x * y) (mul_ne_zero ha hb) (aux_mem_lem_1984 h1 h_step_48525)
        (by rw [aux_eq_lem_1160 ha hb, hx, hy]; rfl),
      eq_of_ideal_lem_74 (Ideal.span_singleton_mul_span_singleton a b).symm _
        (ne_of_ideal_lem_3 (ideal_ne_lem_14 ha h1) (ideal_ne_lem_14 hb h_step_48525)), eq_of_ideal_lem_38, map_mul]

private theorem eq_of_complex_lem_621 (χ : aux_sym_5508 K M m →* ℂˣ) (x : subgroupDef_43 (M := M) (m := m)) : idealComplexDef_7 χ x = complexDef_192 χ x := rfl

theorem place_complex_ne_zero_lem (χ : aux_sym_5508 K M m →* ℂˣ) :
    ∃ A : Finset {v : InfinitePlace K // v.IsReal}, ∀ (a : 𝓞 K) (ha : a ≠ 0) (h1 : a - 1 ∈ m),
      (χ (idealDef_102 (M := M) (ideal_ne_lem_14 ha h1)) : ℂ) =
        ∏ v ∈ A, complexDef_348 (embedding_of_isReal v.2 (a : K)) := by
  obtain ⟨A₀, hA₀⟩ := complex_finset_eq_of_subgroup_lem_2 (subgroupDef_43 (M := M) (m := m)) (idealComplexDef_7 χ)
  refine ⟨A₀.map (Function.Embedding.subtype _), fun a ha h1 => ?_⟩
  have hx : aux_sym_8367 (M := M) a ∈ subgroupDef_43 (M := M) (m := m) := ⟨a, ha, h1, rfl⟩
  have e := hA₀ ⟨aux_sym_8367 (M := M) a, hx⟩
  rw [eq_of_complex_lem_621, eq_of_complex_lem_424 χ _ ha h1 rfl] at e
  rw [e, Finset.prod_map]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [aux_sym_8367, Function.Embedding.coe_subtype, complexDef_348]
  by_cases h : 0 < embedding_of_isReal v.1.2 (a : K)
  · simp [h]
  · simp [h]

end aux_sym_28

end AuxNs3766

end AuxNs288
