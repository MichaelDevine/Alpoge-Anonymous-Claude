module

public import Proofs.Topology.FilterExpLog10

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1448
open Flat (aux_sym_9435)

variable {a b : aux_sym_10314}

theorem prod_eq_lem_23 {𝕜 J : Type} [CommMonoid 𝕜] [Fintype J] (a b : aux_sym_10314) (q : J → AuxNs119)
    (A : J → (∀ v, a.X v) → (∀ v, b.X v) → 𝕜)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) →
      (∀ v, b.y v = q j → x₁' v = x₂' v) → A j x₁ x₁' = A j x₂ x₂') :
    ∃ S : AuxStruct15 𝕜 a.X b.X a.y b.y, ∀ x x', ∏ z, S.A z x x' = ∏ j, A j x x' := by
  classical
  let P : Finset AuxNs119 := univ.image a.y ∪ univ.image b.y ∪ univ.image q
  let g : J → P := fun j => ⟨q j, by simp [P]⟩
  refine ⟨⟨P, Subtype.val, fun v => ⟨a.y v, by simp [P]⟩, fun v => ⟨b.y v, by simp [P]⟩,
    fun _ => rfl, fun _ => rfl, fun z x x' => ∏ j with g j = z, A j x x', ?_⟩,
    fun x x' => prod_fiberwise _ g _⟩
  intro z x₁ x₂ x₁' x₂' h h'
  refine prod_congr rfl fun j hj => loc j _ _ _ _ (fun v aux_sym_6589 => h v ?_) fun v aux_sym_6589 => h' v ?_ <;>
    exact (Subtype.ext aux_sym_6589).trans (mem_filter.1 hj).2

theorem of_sum_prod_lem_2 {J : Type} [Fintype J] (q : J → AuxNs119)
    (A : J → (∀ v, a.X v) → (∀ v, b.X v) → ℚ)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) →
      (∀ v, b.y v = q j → x₁' v = x₂' v) → A j x₁ x₁' = A j x₂ x₂')
    (hT : ∀ x, a.T x = ∑ x', (∏ j, A j x x') * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → ∏ j, A j x x' ≠ 0 → a.aux_decl_350 x ≤ b.aux_decl_350 x') : a.AuxNs57 b := by
  obtain ⟨S, hS⟩ := prod_eq_lem_23 a b q A loc
  exact ⟨S, fun x => by simp_rw [hS]; exact hT x,
    fun x x' hb hz => hw x x' hb (hS x x' ▸ prod_ne_zero_iff.2 fun z _ => hz z)⟩

def Loc (a b : aux_sym_10314) (r : (∀ v, a.X v) → ∀ v, b.X v) : Prop :=
  ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → r x₁ v' = r x₂ v'

open Classical in
private lemma prod_ite_eq' {V R : Type} [Fintype V] [CommMonoidWithZero R] {X : V → Type}
    (x y : ∀ v, X v) (f : V → R) :
    ∏ v, (if x v = y v then f v else 0) = if x = y then ∏ v, f v else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨v, aux_sym_6589⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ v) (ite_eq_right aux_sym_6589)

open Classical in
theorem aux_lem_31326 (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r)
    (hT : ∀ x, a.T x = b.T (r x)) (hw : ∀ x, a.T x ≠ 0 → a.aux_decl_350 x ≤ b.aux_decl_350 (r x)) : a.aux_sym_7606 b := by
  refine .single (of_sum_prod_lem_2 b.y (fun v x x' => if r x v = x' v then 1 else 0)
    (fun j _ _ _ _ h h' => by rw [hr j _ _ h, h' j rfl]) (fun x => ?_) fun x x' hb h => ?_)
  · simp [prod_ite_eq', ite_mul, hT]
  · obtain rfl : r x = x' := by_contra fun e => h (by rw [prod_ite_eq', ite_eq_right e])
    exact hw x (hT x ▸ hb)

open Classical in
theorem aux_lem_1794 (m : (∀ v, b.X v) → ∀ v, a.X v) (hm : Loc b a m)
    (inj : ∀ x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → m x₁ = m x₂ → x₁ = x₂)
    (hT : ∀ x, b.T x ≠ 0 → a.T (m x) = b.T x)
    (aux_sym_1139 : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ m x' = x)
    (hw : ∀ x, b.T x ≠ 0 → a.aux_decl_350 (m x) ≤ b.aux_decl_350 x) : a.aux_sym_7606 b := by
  refine .single (of_sum_prod_lem_2 a.y (fun v x x' => if x v = m x' v then 1 else 0)
    (fun j _ _ _ _ h h' => by rw [h j rfl, hm j _ _ h']) (fun x => ?_) fun x x' hb h => ?_)
  · simp only [prod_ite_eq', prod_const_one, ite_mul, one_mul, zero_mul]
    by_cases ha : a.T x = 0
    · refine ha.trans (sum_eq_zero fun x' _ => ?_).symm
      split_ifs with e
      · by_contra hb; exact hb (by rw [← hT x' hb, ← e, ha])
      · rfl
    obtain ⟨x', hb, rfl⟩ := aux_sym_1139 x ha
    rw [sum_eq_single x' (fun x'' _ aux_sym_8036 => ?_) (by simp), ite_eq_left rfl, hT x' hb]
    split_ifs with e
    · by_contra hb'; exact aux_sym_8036 (inj _ _ hb' hb e.symm)
    · rfl
  · obtain rfl : x = m x' := by_contra fun e => h (by rw [prod_ite_eq', ite_eq_right e])
    exact hw x' hb

theorem aux_lem_5508 (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r) (inj : Function.Injective r)
    (hT : ∀ x, a.T x = b.T (r x)) (aux_sym_1139 : ∀ x', b.T x' ≠ 0 → ∃ x, r x = x')
    (hw : ∀ x, a.T x ≠ 0 → a.aux_decl_350 x = b.aux_decl_350 (r x)) : a.aux_sym_7606 b ∧ b.aux_sym_7606 a :=
  ⟨aux_lem_31326 r hr hT fun x h => (hw x h).le,
    aux_lem_1794 r hr (fun _ _ _ _ e => inj e) (fun x h => (hT x).symm)
      (fun x' h => (aux_sym_1139 x' h).imp fun x e => ⟨by rw [hT, e]; exact h, e⟩)
      fun x h => (hw x h).ge⟩

open Classical in
theorem sum_eq_lem_850 (a : aux_sym_10314) (g : ∀ v, a.X v → ℕ) (e : ℕ)
    (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.auxDef_7188 fun x => if ∑ v, g v (x v) = e then a.T x else 0).AuxNs6552 a := by
  obtain ⟨S, hS⟩ := prod_eq_lem_23 (a.auxDef_7188 fun x => if ∑ v, g v (x v) = e then a.T x else 0) a a.y
    (fun v x x' => if x' v = x v then (Polynomial.X : Polynomial ℚ) ^ g v (x v) else 0)
    fun j _ _ _ _ h h' => by rw [h j rfl, h' j rfl]
  refine ⟨S, e, fun (x : ∀ v, a.X v) i hi => ?_, fun (x x' : ∀ v, a.X v) hb hz => ?_⟩
  · simp only [hS x, prod_ite_eq', aux_sym_10314.auxDef_7188, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      prod_pow_eq_pow_sum, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases ha : a.T x = 0
    · simp [ha]
    have := h x ha
    split_ifs <;> first | rfl | (exfalso; omega) | simp
  · have := hS x x' ▸ prod_ne_zero_iff.2 fun z _ => hz z
    simp only [prod_ite_eq'] at this
    obtain rfl : x' = x := by_contra fun e => this (ite_eq_right e)
    exact le_rfl

section aux_sym_1333
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ}
  {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem aux_eq_lem_14139 {x : ∀ l, X i l} (h : ∀ j l, j ≠ i → z ⟨j, l⟩ = none)
    (hx : ∀ l, z ⟨i, l⟩ = some (x l)) : aux_sym_10314.aux_sym_1333 i T z = T x := by
  classical
  rw [aux_sym_10314.aux_sym_1333, ite_eq_left h,
    sum_eq_single x (fun x' _ aux_sym_8036 => ite_eq_right fun h' => aux_sym_8036 ?_) (by simp), ite_eq_left hx]
  exact funext fun l => Option.some_injective _ ((h' l).symm.trans (hx l))

theorem aux_ne_zero_lem_757 (h : aux_sym_10314.aux_sym_1333 i T z ≠ 0) :
    (∀ j l, j ≠ i → z ⟨j, l⟩ = none) ∧ ∃ x, (∀ l, z ⟨i, l⟩ = some (x l)) ∧ T x ≠ 0 := by
  classical
  rw [aux_sym_10314.aux_sym_1333] at h
  split_ifs at h with h0
  · obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨h0, x, ite_ne_right_iff.1 hx⟩
  · exact absurd rfl h

end aux_sym_1333

section aux_sym_8350
variable {V : Type} [Fintype V]

theorem dist_le_lem_380 (y : V → AuxNs119) (u v : V) : dist (y u) (y v) ≤ aux_sym_9435 y := by
  rw [aux_eq_lem_11216]
  exact dist_le_lem_373 (Set.finite_range y).isBounded ⟨u, rfl⟩ ⟨v, rfl⟩

theorem dist_eq_lem_74 {s t : ℝ} (h : s ≤ t) : dist (!₂[0, s] : AuxNs119) !₂[0, t] = t - s := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 h)]

theorem aux_lem_32589 : (!₂[0, 0] : AuxNs119) = 0 := by
  simp

theorem dist_eq_lem_47 {t : ℝ} (h : 0 ≤ t) : dist (0 : AuxNs119) !₂[0, t] = t := by
  rw [← aux_lem_32589, dist_eq_lem_74 h, sub_zero]

theorem le_of_norm_lem_10 (y : V → AuxNs119) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R ∨ ∃ τ ∈ Set.Icc 0 s, y v = !₂[0, τ]) : aux_sym_9435 y ≤ s + Real.pi * R := by
  have hb : Bornology.IsBounded ({0, !₂[0, s]} : Set AuxNs119) := (Set.toFinite _).isBounded
  have h0 : (0 : AuxNs119) ∈ convexHull ℝ {0, !₂[0, s]} := subset_convexHull ℝ _ (by simp)
  have hK : aux_sym_8658 (convexHull ℝ {0, !₂[0, s]}) = s := by
    rw [convex_eq_lem_2 hb, ← Matrix.range_cons_cons_empty (0 : AuxNs119) !₂[0, s] ![], ← aux_eq_lem_11216,
      dist_eq_lem_102, dist_eq_lem_47 hs]
  rw [aux_eq_lem_11216, ← hK]
  refine le_of_dist_lem_14 (isBounded_convexHull.2 hb) hR ?_
  rintro _ ⟨v, rfl⟩
  rcases h v with hn | ⟨τ, ⟨h_step_5880, h_step_52148⟩, he⟩
  · exact ⟨0, h0, by rwa [dist_zero_right]⟩
  refine ⟨y v, ?_, by rwa [dist_self]⟩
  rcases hs.eq_or_lt with rfl | hpos
  · rw [he, le_antisymm h_step_52148 h_step_5880]; exact subset_convexHull ℝ _ (by simp)
  have : y v = (τ / s) • !₂[0, s] := by
    rw [he]; ext i; fin_cases i <;> simp [hpos.ne']
  rw [this]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem h0 (subset_convexHull ℝ _ (by simp))
    ⟨div_nonneg h_step_5880 hs, (div_le_one hpos).2 h_step_52148⟩

end aux_sym_8350
end aux_sym_4249.AuxNs65.AuxNs1448
