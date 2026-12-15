import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs2088.MatrixLinearNs1140
open Arithmetic2.MilnorWood.Genus

variable {K : Type} [Field K]

def IsAbsExistsPred40 (A : Subalgebra K K⸨X⸩) : Set ℕ := {k | ∃ f ∈ A, f.order = -(k : ℤ)}

def IsCoeffNeZeroPred2 (A : Subalgebra K K⸨X⸩) (j : ℕ) (e : K⸨X⸩) : Prop :=
  e ∈ A ∧ (∀ n < -(j : ℤ), e.coeff n = 0) ∧ e.coeff (-(j : ℤ)) = 1 ∧
    ∀ i ∈ IsAbsExistsPred40 A, i ≠ j → e.coeff (-(i : ℤ)) = 0

theorem matrix_linear_eq_of_coeff_lem_12 {x : K⸨X⸩} {m : ℤ} (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ n < m, x.coeff n = 0)
    (hm : x.coeff m ≠ 0) : x.order = m := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hm rfl
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) ?_
  by_contra h
  push Not at h
  exact (mt HahnSeries.coeff_order_eq_zero.mp hx) (polynomial_rings_le_of_mvpoly_poly_lem_152 _ h)

theorem matrix_linear_exists_lem_682 (A : Subalgebra K K⸨X⸩) : 0 ∈ IsAbsExistsPred40 A := by
  exact ⟨1, A.one_mem, by simp⟩

theorem matrix_linear_exists_lem_52 {A : Subalgebra K K⸨X⸩} {k : ℕ}
    (hk : k ∈ IsAbsExistsPred40 A) : ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ) := by
  obtain ⟨f, hf, hfo⟩ := hk
  by_cases h0 : f = 0
  · subst h0
    have core_arithmetic_exists_lem_758 : (k : ℤ) = 0 := by simpa using hfo.symm
    exact ⟨1, A.one_mem, one_ne_zero, by simp [core_arithmetic_exists_lem_758]⟩
  · exact ⟨f, hf, h0, hfo⟩

theorem matrix_linear_mem_lem_2742 {A : Subalgebra K K⸨X⸩} {i j : ℕ} (hi : i ∈ IsAbsExistsPred40 A)
    (hj : j ∈ IsAbsExistsPred40 A) : i + j ∈ IsAbsExistsPred40 A := by
  obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46, hfo⟩ := matrix_linear_exists_lem_52 hi
  obtain ⟨h, hh, infPlaceFinPlaceDiscrDef, h_le_hyp_1424⟩ := matrix_linear_exists_lem_52 hj
  refine ⟨f * h, A.mul_mem hf hh, ?_⟩
  rw [HahnSeries.order_mul core_arithmetic_eq_zero_lem_46 infPlaceFinPlaceDiscrDef, hfo, h_le_hyp_1424]
  push_cast
  ring

theorem matrix_linear_eq_zero_of_coeff_lem_2 {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {z : K⸨X⸩} (hz : z ∈ A) (N : ℕ) (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ n < -(N : ℤ), z.coeff n = 0)
    (hmid : ∀ i ≤ N, i ∈ IsAbsExistsPred40 A → z.coeff (-(i : ℤ)) = 0) : z = 0 := by
  by_contra h0
  have h_step_hyp_30152 := hA z hz
  have coeff_ne_zero_of_val_lem : z.coeff z.order ≠ 0 := (mt HahnSeries.coeff_order_eq_zero.mp h0)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, z.order = -(k : ℤ) := ⟨(-z.order).toNat, by omega⟩
  have h_le_hyp_13218 : k ≤ N := by
    by_contra hlt
    exact coeff_ne_zero_of_val_lem (polynomial_rings_le_of_mvpoly_poly_lem_152 _ (by omega))
  exact coeff_ne_zero_of_val_lem (by rw [hk]; exact hmid k h_le_hyp_13218 ⟨z, hz, hk⟩)

theorem matrix_linear_exists_lem_1140 (A : Subalgebra K K⸨X⸩) (j : ℕ) (hj : j ∈ IsAbsExistsPred40 A) :
    ∃ e, IsCoeffNeZeroPred2 A j e := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  choose! E hE using ih
  obtain ⟨h, abelianHeightsDef_168, infPlaceFinPlaceDiscrDef, h_le_hyp_1424⟩ := matrix_linear_exists_lem_52 hj
  have hc : h.coeff (-(j : ℤ)) ≠ 0 := by rw [← h_le_hyp_1424]; exact (mt HahnSeries.coeff_order_eq_zero.mp infPlaceFinPlaceDiscrDef)
  set c := h.coeff (-(j : ℤ))
  have h_lt_hyp_1988 : ∀ n < -(j : ℤ), h.coeff n = 0 := fun n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (h_le_hyp_1424 ▸ hn)
  set T := (Finset.range j).filter (· ∈ IsAbsExistsPred40 A)
  have hT : ∀ i ∈ T, i < j ∧ i ∈ IsAbsExistsPred40 A := fun i hi => by
    simp only [T, Finset.mem_filter, Finset.mem_range] at hi
    exact hi
  set e := c⁻¹ • h - ∑ i ∈ T, (c⁻¹ * h.coeff (-(i : ℤ))) • E i
  have hcoeff : ∀ n, e.coeff n = c⁻¹ * h.coeff n - ∑ i ∈ T, c⁻¹ * h.coeff (-(i : ℤ)) * (E i).coeff n := by
    intro n
    simp [e, HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ n < -(j : ℤ), e.coeff n = 0 := by
    intro n hn
    rw [hcoeff, h_lt_hyp_1988 n hn, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(hE i (hT i hi).1 (hT i hi).2).2.1 n (by have := (hT i hi).1; omega), mul_zero]
  refine ⟨e, ?_, polynomial_rings_le_of_mvpoly_poly_lem_152, ?_, ?_⟩
  · refine A.sub_mem (core_arithmetic_mem_lem_1086 A _ abelianHeightsDef_168) (A.sum_mem fun i hi => ?_)
    exact core_arithmetic_mem_lem_1086 A _ (hE i (hT i hi).1 (hT i hi).2).1
  · rw [hcoeff, inv_mul_cancel₀ hc]
    rw [Finset.sum_eq_zero fun i hi => by
      rw [(hE i (hT i hi).1 (hT i hi).2).2.2.2 j hj (by have := (hT i hi).1; omega), mul_zero]]
    simp
  · intro i' hi' coeff_ne_zero_of_val_lem
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hgt
    · have h_mem_hyp_2064 : i' ∈ T := by simp [T, hlt, hi']
      rw [hcoeff, Finset.sum_eq_single i']
      · rw [(hE i' hlt hi').2.2.1]; ring
      · intro b hb hb'
        rw [(hE b (hT b hb).1 (hT  b hb).2).2.2.2 i' hi' (Ne.symm hb'), mul_zero]
      · intro h; exact absurd h_mem_hyp_2064 h
    · exact polynomial_rings_le_of_mvpoly_poly_lem_152 _ (by omega)

theorem coeff_sum_mem_lem_110 {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {E : ℕ → K⸨X⸩} (hE : ∀ j ∈ IsAbsExistsPred40 A, IsCoeffNeZeroPred2 A j (E j)) {v : K⸨X⸩} (core_arithmetic_eq_lem_15176 : v ∈ A)
    (N : ℕ) (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ n < -(N : ℤ), v.coeff n = 0) :
    v = ∑ j ∈ (Finset.range (N + 1)).filter (· ∈ IsAbsExistsPred40 A), v.coeff (-(j : ℤ)) • E j := by
  set F := (Finset.range (N + 1)).filter (· ∈ IsAbsExistsPred40 A)
  have hF : ∀ j ∈ F, j ≤ N ∧ j ∈ IsAbsExistsPred40 A := fun j hj => by
    simp only [F, Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨by omega, hj.2⟩
  have hcoeff : ∀ n, (v - ∑ j ∈ F, v.coeff (-(j : ℤ)) • E j).coeff n =
      v.coeff n - ∑ j ∈ F, v.coeff (-(j : ℤ)) * (E j).coeff n := by
    intro n
    simp [HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul]
  refine (sub_eq_zero.mp (matrix_linear_eq_zero_of_coeff_lem_2 hA ?_ N ?_ ?_))
  · exact A.sub_mem core_arithmetic_eq_lem_15176 (A.sum_mem fun j hj => core_arithmetic_mem_lem_1086 A _ (hE j (hF j hj).2).1)
  · intro n hn
    rw [hcoeff, polynomial_rings_le_of_mvpoly_poly_lem_152 n hn, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [(hE j (hF j hj).2).2.1 n (by have := (hF j hj).1; omega), mul_zero]
  · intro i hi h_step_hyp_3272
    have h_step_hyp_61480 : i ∈ F := by simp [F, h_step_hyp_3272]; omega
    rw [hcoeff, Finset.sum_eq_single i]
    · rw [(hE i h_step_hyp_3272).2.2.1]; ring
    · intro b hb hb'
      rw [(hE b (hF b hb).2).2.2.2 i h_step_hyp_3272 (Ne.symm hb'), mul_zero]
    · intro h; exact absurd h_step_hyp_61480 h

theorem coeff_eq_zero_lem_94 {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {v : K⸨X⸩} (core_arithmetic_eq_lem_15176 : v ∈ A) : ∃ N : ℕ, ∀ n < -(N : ℤ), v.coeff n = 0 := by
  refine ⟨(-v.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  have := hA v core_arithmetic_eq_lem_15176
  omega

theorem matrix_linear_mem_of_ncard_abs_lem {A : Subalgebra K K⸨X⸩} {g : ℕ}
    (h_step_hyp_30238 : {k : ℕ | k ∉ IsAbsExistsPred40 A}.encard = g) {k : ℕ} (hk : 2 * g ≤ k) :
    k ∈ IsAbsExistsPred40 A := by
  by_contra h_step_hyp_62032
  let φ : ℕ → ℕ := fun i => if i ∈ IsAbsExistsPred40 A then k - i else i
  have hmaps : ∀ i ∈ Finset.range (g + 1), φ i ∈ {k : ℕ | k ∉ IsAbsExistsPred40 A} := by
    intro i hi
    simp only [Finset.mem_range] at hi
    by_cases h : i ∈ IsAbsExistsPred40 A
    · have hφ : φ i = k - i := by simp [φ, h]
      rw [Set.mem_ofPred_eq, hφ]
      intro hki
      apply h_step_hyp_62032
      have := matrix_linear_mem_lem_2742 h            hki
      rwa [Nat.add_sub_cancel' (by omega)] at this
    · have hφ : φ i = i := by simp [φ, h]
      rw [Set.mem_ofPred_eq, hφ]
      exact h
  have hinj : Set.InjOn φ ↑(Finset.range (g + 1)) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_cases h1 : i ∈ IsAbsExistsPred40 A <;> by_cases h2 : j ∈ IsAbsExistsPred40 A <;>
      simp only [φ, h1, h2, ↓reduceIte] at hij
    · omega
    · have : i = j := by omega
      subst this
      exact absurd h1 h2
    · have : i = j := by omega
      subst this
      exact absurd h2 h1
    · exact hij
  have hcard : ((Finset.range (g + 1)).image φ).card = g + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : (↑((Finset.range (g + 1)).image φ) : Set ℕ) ⊆ {k : ℕ | k ∉ IsAbsExistsPred40 A} := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hmaps i hi
  have := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, hcard, h_step_hyp_30238] at this
  norm_cast at this
  omega

theorem log_eventually_lem_42 {A : Subalgebra K K⸨X⸩} {g : ℕ} (hA : ∀ f ∈ A, f.order ≤ 0)
    (h_step_hyp_30238 : {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g) :
    ∃ C : CoreArithmeticNs2430 K g, C.CoreArithmeticModelNs ∧ C.PolynomialRingsNs34 ∧ C.ring = A := by
  have h_closed_hyp_32 : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} = {k : ℕ | k ∉ IsAbsExistsPred40 A} := by
    ext k
    simp [IsAbsExistsPred40]
  rw [h_closed_hyp_32] at h_step_hyp_30238
  have h_eq_hyp_6070 : ∀ k, 2 * g ≤ k → k ∈ IsAbsExistsPred40 A := fun k hk =>
    matrix_linear_mem_of_ncard_abs_lem h_step_hyp_30238 hk
  choose! E hE using matrix_linear_exists_lem_1140 A
  let S : Finset ℕ := (Finset.range (2 * g)).filter (· ∉ IsAbsExistsPred40 A)
  have hS : ∀ j, j ∈ S ↔ j ∉ IsAbsExistsPred40 A := by
    intro j
    simp only [S, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra h'
      exact h (h_eq_hyp_6070 j (by omega))
  have h_step_hyp_26786 : (↑S : Set ℕ) = {k : ℕ | k ∉ IsAbsExistsPred40 A} := by
    ext j
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, hS]
  let C : CoreArithmeticNs2430 K g := ⟨S, fun j => if j ∈ IsAbsExistsPred40 A then E j else 0⟩
  have hfA : ∀ j, C.f j ∈ A := by
    intro j
    simp only [C]
    split_ifs with h
    exacts [(hE j h).1, A.zero_mem]
  have h_step_hyp_4904 : E 0 = 1 := by
    have h0 := hE 0 (matrix_linear_exists_lem_682 A)
    refine sub_eq_zero.mp (matrix_linear_eq_zero_of_coeff_lem_2 hA (sub_mem h0.1 A.one_mem) 0 ?_ ?_)
    · intro n hn
      have core_arithmetic_le_lem_1142 : n ≠ 0 := by omega
      rw [HahnSeries.coeff_sub, h0.2.1 n hn, HahnSeries.coeff_one]
      simp [core_arithmetic_le_lem_1142]
    · intro i hi _
      have : i = 0 := by omega
      subst this
      rw [HahnSeries.coeff_sub, h0.2.2.1, HahnSeries.coeff_one]
      simp
  have h_mem_hyp_2074 : ∀ v ∈ A, v ∈ Submodule.span K (Set.range C.f) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨N, hN⟩ := coeff_eq_zero_lem_94 hA core_arithmetic_eq_lem_15176
    rw [coeff_sum_mem_lem_110 hA hE core_arithmetic_eq_lem_15176 N hN]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_⟩)
    have : j ∈ IsAbsExistsPred40 A := (Finset.mem_filter.mp hj).2
    simp [C, this]
  have h_eq_hyp_6194 : C.ring = A := by
    apply le_antisymm
    · exact Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hfA j)
    · intro v core_arithmetic_eq_lem_15176
      refine Submodule.span_induction (p := fun x _ => x ∈ C.ring) (fun x hx => ?_) ?_
        (fun x y _ _ hx hy => C.ring.add_mem hx hy)
        (fun c x _ hx => core_arithmetic_mem_lem_1086 C.ring c hx) (h_mem_hyp_2074 v core_arithmetic_eq_lem_15176)
      · exact Algebra.subset_adjoin hx
      · exact C.ring.zero_mem
  refine ⟨C, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, h_eq_hyp_6194⟩
  · have := h_step_hyp_30238
    rw [← h_step_hyp_26786, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  · intro i hi
    rw [hS] at hi
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        exact absurd (matrix_linear_exists_lem_682 A) hi
      · exact h
    · by_contra h
      exact hi (h_eq_hyp_6070 i (by omega))
  · show (if 0 ∈ IsAbsExistsPred40 A then E 0 else 0) = 1
    simp only [matrix_linear_exists_lem_682 A, ↓reduceIte, h_step_hyp_4904]
  · intro j hj
    rw [hS] at hj
    show (if j ∈ IsAbsExistsPred40 A then E j else 0) = 0
    simp only [hj, ↓reduceIte]
  · intro j hj i hi
    rw [hS, not_not] at hj hi
    show (if j ∈ IsAbsExistsPred40 A then E j else 0).coeff _ = _
    simp only [hj, ↓reduceIte]
    split_ifs with hij
    · subst hij
      exact (hE i hj).2.2.1
    · exact (hE j hj).2.2.2 i hi hij
  · intro i j
    exact h_mem_hyp_2074 _ (A.mul_mem (hfA i) (hfA j))
  · intro j w hw
    show (if j ∈ IsAbsExistsPred40 A then E j else 0).coeff (w - j) = 0
    split_ifs with h
    · exact (hE j h).2.1 _ (by omega)
    · simp

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs2088.MatrixLinearNs1140
