import Proofs.ArtinGalois.FieldArtinGaloisMemPart2

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field
open Genus Genus.PolynomialRingsNs50

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem coeff_eq_lem_460 {x y : k⸨X⸩} (hx : 0 ≤ x.order) (hy : 0 ≤ y.order) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have h1 := HahnSeries.coeff_mul_order_add_order x y
    rwa [← h, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, show x.order = 0 by omega,
      show y.order = 0 by omega] at h1
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  rw [HahnSeries.coeff_eq_zero_of_lt_order (HahnSeries.order_mul hx0 hy0 ▸ h)]
  rcases show 0 < x.order ∨ 0 < y.order by omega with h | h <;> simp [HahnSeries.coeff_eq_zero_of_lt_order h]

def abelianHeightsDef_132 (j : K →ₐ[k] k⸨X⸩) : ValuationSubring K := (artin_galois_iff_lem_480 j).choose

theorem artin_galois_iff_lem_100 {j : K →ₐ[k] k⸨X⸩} {y : K} : y ∈ abelianHeightsDef_132 j ↔ 0 ≤ (j y).order :=
  (artin_galois_iff_lem_480 j).choose_spec y

def artinGaloisDef_1284 (j : K →ₐ[k] k⸨X⸩) : abelianHeightsDef_132 j →+* k where
  toFun y := (j y).coeff 0
  map_one' := by simp
  map_mul' a b := by simpa using coeff_eq_lem_460 (artin_galois_iff_lem_100.1 a.2) (artin_galois_iff_lem_100.1 b.2)
  map_zero' := by simp
  map_add' a b := by simp

@[simp] theorem coeff_mem_lem_196 (j : K →ₐ[k] k⸨X⸩) (y : abelianHeightsDef_132 j) : artinGaloisDef_1284 j y = (j y).coeff 0 := rfl

theorem coeff_mem_lem_138 (j : K →ₐ[k] k⸨X⸩) (a : k) :
    algebraMap k K a ∈ abelianHeightsDef_132 j ∧ (j (algebraMap k K a)).coeff 0 = a :=
  ⟨artin_galois_iff_lem_100.2 (artin_galois_ne_zero_lem_178 j a).ge, by rw [j.commutes, matrix_linear_le_lem_1900, HahnSeries.coeff_single_same]⟩

theorem coeff_iff_lem_74 {y : k⸨X⸩} (h : 0 ≤ y.order) : 0 < y.order ↔ y ≠ 0 ∧ y.coeff 0 = 0 :=
  ⟨fun h' => ⟨fun h0 => by simp [h0] at h', HahnSeries.coeff_eq_zero_of_lt_order h'⟩,
    fun h' => h.lt_of_ne fun h0 => h'.1 (HahnSeries.coeff_order_eq_zero.1 (h0 ▸ h'.2))⟩

theorem coeff_exists_lem_100 (j : K →ₐ[k] k⸨X⸩) (R : Subring K) {s u : K} (hR : ∀ f ∈ R, 0 ≤ (j f).order)
    (h_eq_hyp_7502 : ∀ y : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ y = a / b) (hs : 0 < (j s).order) (hu : u ∈ R)
    (hu0 : (j u).coeff 0 ≠ 0) (log_height_le_lem_26 : ∀ f ∈ R, (j f).coeff 0 = 0 → u * f / s ∈ R) {y : K} (hy : 0 ≤ (j y).order) :
    ∃ a ∈ R, ∃ b ∈ R, (j b).coeff 0 ≠ 0 ∧ y = a / b := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, R.zero_mem, 1, R.one_mem, by simp, by simp⟩
  obtain ⟨a, ha, b, hb, polynomial_rings_eq_lem_496, hab⟩ := h_eq_hyp_7502 y
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hu1 : u ≠ 0 := fun h => by simp [h] at hu0
  have huo : (j u).order = 0 := (HahnSeries.order_le_of_coeff_ne_zero hu0).antisymm (hR u hu)
  induction hn : (j b).order.toNat using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases h : (j b).coeff 0 = 0
    · have hpos := (coeff_iff_lem_74 (hR b hb)).2 ⟨(map_ne_zero j).2 polynomial_rings_eq_lem_496, h⟩
      have ha' : (j a).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_order <| by
        rw [← (eq_div_iff polynomial_rings_eq_lem_496).1 hab, artin_galois_eq_lem_10218 j hy0 polynomial_rings_eq_lem_496]
        omega
      have hlt : (j (u * b / s)).order = (j b).order - (j s).order := by
        rw [div_eq_mul_inv, artin_galois_eq_lem_10218 j (mul_ne_zero hu1 polynomial_rings_eq_lem_496) (inv_ne_zero hs0), artin_galois_eq_lem_10218 j hu1 polynomial_rings_eq_lem_496,
          abs_eq_lem_364, huo, zero_add, sub_eq_add_neg]
      exact ih _ (by omega) _ (log_height_le_lem_26 a ha ha') _ (log_height_le_lem_26 b hb h) (div_ne_zero (mul_ne_zero hu1 polynomial_rings_eq_lem_496) hs0)
        (by rw [hab]; field_simp) rfl
    · exact ⟨a, ha, b, hb, h, hab⟩

theorem abs_eq_lem_1254 {μ : kˣ} {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h : IsCoeffEqZeroPred6 μ Φ) (y : k⸨X⸩) : (Φ y).order = y.order := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨h1, h2⟩ := h y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  exact (HahnSeries.order_le_of_coeff_ne_zero (h2 ▸ mul_ne_zero (Units.ne_zero _)
    (HahnSeries.coeff_order_eq_zero.not.2 hy))).antisymm (not_lt.1 fun hlt =>
      (map_ne_zero Φ).2 hy (HahnSeries.coeff_order_eq_zero.1 (h1 _ hlt)))

theorem coeff_eq_lem_776 {μ : kˣ} {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h : IsCoeffEqZeroPred6 μ Φ) {y : k⸨X⸩} (hy : 0 ≤ y.order) :
    (Φ y).coeff 0 = y.coeff 0 := by
  simpa using (h 0 y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (hm.trans_le hy)).2

end Arithmetic2.MilnorWood.Field
