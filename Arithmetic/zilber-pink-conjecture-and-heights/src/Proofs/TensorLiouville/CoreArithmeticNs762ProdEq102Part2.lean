module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphNs60Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
open Flat (PolynomialRingsNs1990)

variable {a b : CoreArithmeticNs3752}

theorem prod_eq_lem_102 {𝕜 J : Type} [CommMonoid 𝕜] [Fintype J] (a b : CoreArithmeticNs3752) (q : J → EuclideanPlaneR2)
    (A : J → (∀ v, a.X v) → (∀ v, b.X v) → 𝕜)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) →
      (∀ v, b.y v = q j → x₁' v = x₂' v) → A j x₁ x₁' = A j x₂ x₂') :
    ∃ S : CoreArithmeticStruct8 𝕜 a.X b.X a.y b.y, ∀ x x', ∏ z, S.A z x x' = ∏ j, A j x x' := by
  classical
  let P : Finset EuclideanPlaneR2 := univ.image a.y ∪ univ.image b.y ∪ univ.image q
  let g : J → P := fun j => ⟨q j, by simp [P]⟩
  refine ⟨⟨P, Subtype.val, fun v => ⟨a.y v, by simp [P]⟩, fun v => ⟨b.y v, by simp [P]⟩,
    fun _ => rfl, fun _ => rfl, fun z x x' => ∏ j with g j = z, A j x x', ?_⟩,
    fun x x' => prod_fiberwise _ g _⟩
  intro z x₁ x₂ x₁' x₂' h h'
  refine prod_congr rfl fun j hj => loc j _ _ _ _ (fun v core_arithmetic_eq_lem_15176 => h v ?_) fun v core_arithmetic_eq_lem_15176 => h' v ?_ <;>
    exact (Subtype.ext core_arithmetic_eq_lem_15176).trans (mem_filter.1 hj).2

theorem tensor_liouville_prop_of_sum_prod_lem {J : Type} [Fintype J] (q : J → EuclideanPlaneR2)
    (A : J → (∀ v, a.X v) → (∀ v, b.X v) → ℚ)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) →
      (∀ v, b.y v = q j → x₁' v = x₂' v) → A j x₁ x₁' = A j x₂ x₂')
    (hT : ∀ x, a.T x = ∑ x', (∏ j, A j x x') * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → ∏ j, A j x x' ≠ 0 → a.witt_subspace_eq_lem_40 x ≤ b.witt_subspace_eq_lem_40 x') : a.CoreArithmeticNs24 b := by
  obtain ⟨S, hS⟩ := prod_eq_lem_102 a b q A loc
  exact ⟨S, fun x => by simp_rw [hS]; exact hT x,
    fun x x' hb hz => hw x x' hb (hS x x' ▸ prod_ne_zero_iff.2 fun z _ => hz z)⟩

def Loc (a b : CoreArithmeticNs3752) (r : (∀ v, a.X v) → ∀ v, b.X v) : Prop :=
  ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → r x₁ v' = r x₂ v'

open Classical in
private lemma prod_ite_eq' {V R : Type} [Fintype V] [CommMonoidWithZero R] {X : V → Type}
    (x y : ∀ v, X v) (f : V → R) :
    ∏ v, (if x v = y v then f v else 0) = if x = y then ∏ v, f v else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ v) (ite_eq_right core_arithmetic_eq_lem_15176)

open Classical in
theorem tensor_liouville_prop_lem_224 (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r)
    (hT : ∀ x, a.T x = b.T (r x)) (hw : ∀ x, a.T x ≠ 0 → a.witt_subspace_eq_lem_40 x ≤ b.witt_subspace_eq_lem_40 (r x)) : a.TensorLiouvilleNs146 b := by
  refine .single (tensor_liouville_prop_of_sum_prod_lem b.y (fun v x x' => if r x v = x' v then 1 else 0)
    (fun j _ _ _ _ h h' => by rw [hr j _ _ h, h' j rfl]) (fun x => ?_) fun x x' hb h => ?_)
  · simp [prod_ite_eq', ite_mul, hT]
  · obtain rfl : r x = x' := by_contra fun e => h (by rw [prod_ite_eq', ite_eq_right e])
    exact hw x (hT x ▸ hb)

open Classical in
theorem tensor_liouville_prop_lem_10 (m : (∀ v, b.X v) → ∀ v, a.X v) (hm : Loc b a m)
    (inj : ∀ x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → m x₁ = m x₂ → x₁ = x₂)
    (hT : ∀ x, b.T x ≠ 0 → a.T (m x) = b.T x)
    (combinatorics_graph_eq_lem_462 : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ m x' = x)
    (hw : ∀ x, b.T x ≠ 0 → a.witt_subspace_eq_lem_40 (m x) ≤ b.witt_subspace_eq_lem_40 x) : a.TensorLiouvilleNs146 b := by
  refine .single (tensor_liouville_prop_of_sum_prod_lem a.y (fun v x x' => if x v = m x' v then 1 else 0)
    (fun j _ _ _ _ h h' => by rw [h j rfl, hm j _ _ h']) (fun x => ?_) fun x x' hb h => ?_)
  · simp only [prod_ite_eq', prod_const_one, ite_mul, one_mul, zero_mul]
    by_cases ha : a.T x = 0
    · refine ha.trans (sum_eq_zero fun x' _ => ?_).symm
      split_ifs with e
      · by_contra hb; exact hb (by rw [← hT x' hb, ← e, ha])
      · rfl
    obtain ⟨x', hb, rfl⟩ := combinatorics_graph_eq_lem_462 x ha
    rw [sum_eq_single x' (fun x'' _ coeff_ne_zero_of_val_lem => ?_) (by simp), ite_eq_left rfl, hT x' hb]
    split_ifs with e
    · by_contra hb'; exact coeff_ne_zero_of_val_lem (inj _ _ hb' hb e.symm)
    · rfl
  · obtain rfl : x = m x' := by_contra fun e => h (by rw [prod_ite_eq', ite_eq_right e])
    exact hw x' hb

theorem tensor_liouville_prop_of_inj_lem (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r) (inj : Function.Injective r)
    (hT : ∀ x, a.T x = b.T (r x)) (combinatorics_graph_eq_lem_462 : ∀ x', b.T x' ≠ 0 → ∃ x, r x = x')
    (hw : ∀ x, a.T x ≠ 0 → a.witt_subspace_eq_lem_40 x = b.witt_subspace_eq_lem_40 (r x)) : a.TensorLiouvilleNs146 b ∧ b.TensorLiouvilleNs146 a :=
  ⟨tensor_liouville_prop_lem_224 r hr hT fun x h => (hw x h).le,
    tensor_liouville_prop_lem_10 r hr (fun _ _ _ _ e => inj e) (fun x h => (hT x).symm)
      (fun x' h => (combinatorics_graph_eq_lem_462 x' h).imp fun x e => ⟨by rw [hT, e]; exact h, e⟩)
      fun x h => (hw x h).ge⟩

open Classical in
theorem sum_eq_lem_2388 (a : CoreArithmeticNs3752) (g : ∀ v, a.X v → ℕ) (e : ℕ)
    (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.IsCoreArithmeticEqPred1516 fun x => if ∑ v, g v (x v) = e then a.T x else 0).PolynomialRingsLemmasNs a := by
  obtain ⟨S, hS⟩ := prod_eq_lem_102 (a.IsCoreArithmeticEqPred1516 fun x => if ∑ v, g v (x v) = e then a.T x else 0) a a.y
    (fun v x x' => if x' v = x v then (Polynomial.X : Polynomial ℚ) ^ g v (x v) else 0)
    fun j _ _ _ _ h h' => by rw [h j rfl, h' j rfl]
  refine ⟨S, e, fun (x : ∀ v, a.X v) i hi => ?_, fun (x x' : ∀ v, a.X v) hb hz => ?_⟩
  · simp only [hS x, prod_ite_eq', CoreArithmeticNs3752.IsCoreArithmeticEqPred1516, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      prod_pow_eq_pow_sum, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases ha : a.T x = 0
    · simp [ha]
    have := h x ha
    split_ifs <;> first | rfl | (exfalso; omega) | simp
  · have := hS x x' ▸ prod_ne_zero_iff.2 fun z _ => hz z
    simp only [prod_ite_eq'] at this
    obtain rfl : x' = x := by_contra fun e => this (ite_eq_right e)
    exact le_rfl

section coreArithmeticDef_350
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ}
  {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem core_arithmetic_eq_lem_21938 {x : ∀ l, X i l} (h : ∀ j l, j ≠ i → z ⟨j, l⟩ = none)
    (hx : ∀ l, z ⟨i, l⟩ = some (x l)) : CoreArithmeticNs3752.coreArithmeticDef_350 i T z = T x := by
  classical
  rw [CoreArithmeticNs3752.coreArithmeticDef_350, ite_eq_left h,
    sum_eq_single x (fun x' _ coeff_ne_zero_of_val_lem => ite_eq_right fun h' => coeff_ne_zero_of_val_lem ?_) (by simp), ite_eq_left hx]
  exact funext fun l => Option.some_injective _ ((h' l).symm.trans (hx l))

theorem tensor_liouville_exists_lem_68 (h : CoreArithmeticNs3752.coreArithmeticDef_350 i T z ≠ 0) :
    (∀ j l, j ≠ i → z ⟨j, l⟩ = none) ∧ ∃ x, (∀ l, z ⟨i, l⟩ = some (x l)) ∧ T x ≠ 0 := by
  classical
  rw [CoreArithmeticNs3752.coreArithmeticDef_350] at h
  split_ifs at h with h0
  · obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨h0, x, ite_ne_right_iff.1 hx⟩
  · exact absurd rfl h

end coreArithmeticDef_350

section core_arithmetic_le_lem_5164
variable {V : Type} [Fintype V]

theorem tensor_liouville_le_lem_280 (y : V → EuclideanPlaneR2) (u v : V) : dist (y u) (y v) ≤ PolynomialRingsNs1990 y := by
  rw [convex_measure_eq_lem_5086]
  exact convex_measure_le_lem_4282 (Set.finite_range y).isBounded ⟨u, rfl⟩ ⟨v, rfl⟩

theorem euclid_sqrt_eq_zero_lem {s t : ℝ} (h : s ≤ t) : dist (!₂[0, s] : EuclideanPlaneR2) !₂[0, t] = t - s := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 h)]

theorem tensor_liouville_eq_lem_944 : (!₂[0, 0] : EuclideanPlaneR2) = 0 := by
  simp

theorem norm_exists_lem_60 {t : ℝ} (h : 0 ≤ t) : dist (0 : EuclideanPlaneR2) !₂[0, t] = t := by
  rw [← tensor_liouville_eq_lem_944, euclid_sqrt_eq_zero_lem h, sub_zero]

theorem tensor_liouville_le_of_norm_lem_2 (y : V → EuclideanPlaneR2) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R ∨ ∃ τ ∈ Set.Icc 0 s, y v = !₂[0, τ]) : PolynomialRingsNs1990 y ≤ s + Real.pi * R := by
  have hb : Bornology.IsBounded ({0, !₂[0, s]} : Set EuclideanPlaneR2) := (Set.toFinite _).isBounded
  have h0 : (0 : EuclideanPlaneR2) ∈ convexHull ℝ {0, !₂[0, s]} := subset_convexHull ℝ _ (by simp)
  have hK : integralDef_36 (convexHull ℝ {0, !₂[0, s]}) = s := by
    rw [convex_measure_eq_lem_2460 hb, ← Matrix.range_cons_cons_empty (0 : EuclideanPlaneR2) !₂[0, s] ![], ← convex_measure_eq_lem_5086,
      convex_measure_eq_lem_4960, norm_exists_lem_60 hs]
  rw [convex_measure_eq_lem_5086, ← hK]
  refine convex_measure_le_lem_1208 (isBounded_convexHull.2 hb) hR ?_
  rintro _ ⟨v, rfl⟩
  rcases h v with hn | ⟨τ, ⟨h_eq_hyp_1002, h_mem_hyp_4058⟩, he⟩
  · exact ⟨0, h0, by rwa [dist_zero_right]⟩
  refine ⟨y v, ?_, by rwa [dist_self]⟩
  rcases hs.eq_or_lt with rfl | hpos
  · rw [he, le_antisymm h_mem_hyp_4058 h_eq_hyp_1002]; exact subset_convexHull ℝ _ (by simp)
  have : y v = (τ / s) • !₂[0, s] := by
    rw [he]; ext i; fin_cases i <;> simp [hpos.ne']
  rw [this]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem h0 (subset_convexHull ℝ _ (by simp))
    ⟨div_nonneg h_eq_hyp_1002 hs, (div_le_one hpos).2 h_mem_hyp_4058⟩

end core_arithmetic_le_lem_5164
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
