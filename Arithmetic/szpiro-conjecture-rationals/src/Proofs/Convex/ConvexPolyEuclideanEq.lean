module

public import Proofs.Topology.FilterExpLog

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1448
open Flat (aux_sym_9435)

variable {a b : aux_sym_10314}

theorem prod_eq_lem_23 {𝕜 J : Type} [CommMonoid 𝕜] [Fintype J] (a b : aux_sym_10314) (q : J → AuxNs119)
    (A : J → (∀ v, a.X v) → (∀ v, b.X v) → 𝕜)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) → (∀ v, b.y v = q j → x₁' v = x₂' v) →
      A j x₁ x₁' = A j x₂ x₂') :
    ∃ S : AuxStruct15 𝕜 a.X b.X a.y b.y, ∀ x x', ∏ z, S.A z x x' = ∏ j, A j x x' := by
  classical
  let P : Finset AuxNs119 := univ.image a.y ∪ univ.image b.y ∪ univ.image q
  let q' : J → P := fun j => ⟨q j, by simp [P]⟩
  refine ⟨{ Z := P
            place := Subtype.val
            p := fun v => ⟨a.y v, by simp [P]⟩
            p' := fun v => ⟨b.y v, by simp [P]⟩
            hp := fun _ => rfl
            hp' := fun _ => rfl
            A := fun z x x' => ∏ j with q' j = z, A j x x'
            loc := fun z x₁ x₂ x₁' x₂' h h' => prod_congr rfl fun j hj => ?_ }, fun x x' => ?_⟩
  · have hj' : q' j = z := (mem_filter.1 hj).2
    exact loc j _ _ _ _ (fun v aux_sym_6589 => h v (hj' ▸ Subtype.ext aux_sym_6589)) fun v aux_sym_6589 => h' v (hj' ▸ Subtype.ext aux_sym_6589)
  · exact prod_fiberwise univ q' _

theorem of_sum_prod_lem_2 {J : Type} [Fintype J] (q : J → AuxNs119) (A : J → (∀ v, a.X v) → (∀ v, b.X v) → ℚ)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) → (∀ v, b.y v = q j → x₁' v = x₂' v) →
      A j x₁ x₁' = A j x₂ x₂')
    (hT : ∀ x, a.T x = ∑ x', (∏ j, A j x x') * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → ∏ j, A j x x' ≠ 0 → a.aux_decl_350 x ≤ b.aux_decl_350 x') : a.AuxNs57 b := by
  obtain ⟨S, hS⟩ := prod_eq_lem_23 a b q A loc
  refine ⟨S, fun x => by simp only [hS, hT x], fun x x' h h' => hw x x' h ?_⟩
  rw [← hS]
  exact prod_ne_zero_iff.2 fun z _ => h' z

def Loc (a b : aux_sym_10314) (r : (∀ v, a.X v) → ∀ v, b.X v) : Prop :=
  ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → r x₁ v' = r x₂ v'

theorem aux_lem_31326 (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r) (hT : ∀ x, a.T x = b.T (r x))
    (hw : ∀ x, a.T x ≠ 0 → a.aux_decl_350 x ≤ b.aux_decl_350 (r x)) : a.aux_sym_7606 b := by
  classical
  have key : ∀ x x', (∏ v, if x' v = r x v then (1 : ℚ) else 0) = if x' = r x then 1 else 0 := fun x x' => by
    rw [prod_ite_zero]; simp [funext_iff]
  refine aux_sym_10314.AuxNs57.aux_sym_4418 (of_sum_prod_lem_2 b.y (fun v x x' => if x' v = r x v then 1 else 0) ?_ ?_ ?_)
  · intro v x₁ x₂ x₁' x₂' h h'
    rw [hr v x₁ x₂ h, h' v rfl]
  · intro x
    simp [key, hT]
  · intro x x' h h'
    obtain rfl : x' = r x := by simpa [key] using h'
    exact hw x (hT x ▸ h)

theorem aux_lem_1794 (m : (∀ v, b.X v) → ∀ v, a.X v) (hm : Loc b a m)
    (inj : ∀ x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → m x₁ = m x₂ → x₁ = x₂) (hT : ∀ x, b.T x ≠ 0 → a.T (m x) = b.T x)
    (aux_sym_1139 : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ m x' = x) (hw : ∀ x, b.T x ≠ 0 → a.aux_decl_350 (m x) ≤ b.aux_decl_350 x) :
    a.aux_sym_7606 b := by
  classical
  have key : ∀ x x', (∏ v, if x v = m x' v then (1 : ℚ) else 0) = if x = m x' then 1 else 0 := fun x x' => by
    rw [prod_ite_zero]; simp [funext_iff]
  refine aux_sym_10314.AuxNs57.aux_sym_4418 (of_sum_prod_lem_2 a.y (fun v x x' => if x v = m x' v then 1 else 0) ?_ ?_ ?_)
  · intro v x₁ x₂ x₁' x₂' h h'
    rw [hm v x₁' x₂' h', h v rfl]
  · intro x
    simp only [key]
    by_cases hx : ∃ x', b.T x' ≠ 0 ∧ m x' = x
    · obtain ⟨x', hx', rfl⟩ := hx
      rw [sum_eq_single x', ite_eq_left rfl, one_mul, hT x' hx']
      · intro x'' _ aux_sym_8036
        by_cases h0 : b.T x'' = 0
        · rw [h0, mul_zero]
        · rw [ite_eq_right fun e => aux_sym_8036 (inj _ _ h0 hx' e.symm), zero_mul]
      · simp
    · rw [not_not.1 fun h => hx (aux_sym_1139 x h)]
      refine (sum_eq_zero fun x' _ => ?_).symm
      by_cases h0 : b.T x' = 0
      · rw [h0, mul_zero]
      · rw [ite_eq_right fun e => hx ⟨x', h0, e.symm⟩, zero_mul]
  · intro x x' h h'
    obtain rfl : x = m x' := by simpa [key] using h'
    exact hw x' h

theorem aux_lem_5508 (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r) (inj : Function.Injective r)
    (hT : ∀ x, a.T x = b.T (r x)) (aux_sym_1139 : ∀ x', b.T x' ≠ 0 → ∃ x, r x = x')
    (hw : ∀ x, a.T x ≠ 0 → a.aux_decl_350 x = b.aux_decl_350 (r x)) : a.aux_sym_7606 b ∧ b.aux_sym_7606 a := by
  refine ⟨aux_lem_31326 r hr hT fun x h => (hw x h).le, aux_lem_1794 r hr (fun _ _ _ _ e => inj e)
    (fun x _ => (hT x).symm) (fun x' h => ?_) fun x h => (hw x h).ge⟩
  obtain ⟨x, rfl⟩ := aux_sym_1139 x' h
  exact ⟨x, hT x ▸ h, rfl⟩

theorem sum_eq_lem_850 (a : aux_sym_10314) (g : ∀ v, a.X v → ℕ) (e : ℕ) (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.auxDef_7188 fun x => if ∑ v, g v (x v) = e then a.T x else 0).AuxNs6552 a := by
  classical
  have key : ∀ x x' : ∀ v, a.X v, (∏ v, if x' v = x v then (Polynomial.X : Polynomial ℚ) ^ g v (x v) else 0) =
      if x' = x then Polynomial.X ^ ∑ v, g v (x v) else 0 := fun x x' => by
    rw [prod_ite_zero, prod_pow_eq_pow_sum]; simp [funext_iff]
  obtain ⟨S, hS⟩ := prod_eq_lem_23 a a a.y
    (fun v x x' => if x' v = x v then (Polynomial.X : Polynomial ℚ) ^ g v (x v) else 0)
    fun v x₁ x₂ x₁' x₂' h h' => by rw [h v rfl, h' v rfl]
  simp only [key] at hS
  refine ⟨S, e, fun (x : ∀ v, a.X v) i hi => ?_, fun (x : ∀ v, a.X v) x' _ h' => ?_⟩
  · change (∑ x', (∏ z, S.A z x x') * Polynomial.C (a.T x')).coeff i =
      if i = e then (if ∑ v, g v (x v) = e then a.T x else 0) else 0
    simp only [hS, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases h0 : a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | omega | simp
  · have h1 : ∏ z, S.A z x x' ≠ 0 := prod_ne_zero_iff.2 fun z (_ : z ∈ univ) => h' z
    rw [hS] at h1
    obtain rfl : x' = x := (ite_ne_right_iff.1 h1).1
    exact le_rfl

section aux_sym_1333
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
  [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ} {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem aux_eq_lem_14139 {x : ∀ l, X i l} (h : ∀ j l, j ≠ i → z ⟨j, l⟩ = none) (hx : ∀ l, z ⟨i, l⟩ = some (x l)) :
    aux_sym_10314.aux_sym_1333 i T z = T x := by
  classical
  rw [aux_sym_10314.aux_sym_1333, ite_eq_left h, sum_eq_single x, ite_eq_left hx]
  · intro x' _ aux_sym_8036
    exact ite_eq_right fun h' => aux_sym_8036 (funext fun l => Option.some_injective _ ((h' l).symm.trans (hx l)))
  · simp

theorem aux_ne_zero_lem_757 (h : aux_sym_10314.aux_sym_1333 i T z ≠ 0) :
    (∀ j l, j ≠ i → z ⟨j, l⟩ = none) ∧ ∃ x, (∀ l, z ⟨i, l⟩ = some (x l)) ∧ T x ≠ 0 := by
  classical
  rw [aux_sym_10314.aux_sym_1333] at h
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact ⟨h1, x, ite_ne_right_iff.1 hx⟩

end aux_sym_1333

section aux_sym_8350
variable {V : Type} [Fintype V]

theorem dist_le_lem_380 (y : V → AuxNs119) (u v : V) : dist (y u) (y v) ≤ aux_sym_9435 y := by
  rw [aux_eq_lem_11216]
  exact dist_le_lem_373 (Set.finite_range y).isBounded ⟨u, rfl⟩ ⟨v, rfl⟩

theorem dist_eq_lem_74 {s t : ℝ} (h : s ≤ t) : dist (!₂[0, s] : AuxNs119) !₂[0, t] = t - s := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 h)]

theorem aux_lem_32589 : (!₂[0, 0] : AuxNs119) = 0 := by
  ext i
  fin_cases i <;> rfl

theorem dist_eq_lem_47 {t : ℝ} (h : 0 ≤ t) : dist (0 : AuxNs119) !₂[0, t] = t := by
  rw [← aux_lem_32589, dist_eq_lem_74 h, sub_zero]

theorem le_of_norm_lem_10 (y : V → AuxNs119) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R ∨ ∃ τ ∈ Set.Icc 0 s, y v = !₂[0, τ]) : aux_sym_9435 y ≤ s + Real.pi * R := by
  have hb : Bornology.IsBounded (Set.range ![(0 : AuxNs119), !₂[0, s]]) := (Set.finite_range _).isBounded
  have h1 : aux_sym_8658 (convexHull ℝ (Set.range ![(0 : AuxNs119), !₂[0, s]])) = s := by
    rw [convex_eq_lem_2 hb, ← aux_eq_lem_11216, dist_eq_lem_102, dist_eq_lem_47 hs]
  have h0 : (0 : AuxNs119) ∈ convexHull ℝ (Set.range ![(0 : AuxNs119), !₂[0, s]]) := subset_convexHull _ _ ⟨0, rfl⟩
  have ht : (!₂[0, s] : AuxNs119) ∈ convexHull ℝ (Set.range ![(0 : AuxNs119), !₂[0, s]]) := subset_convexHull _ _ ⟨1, rfl⟩
  rw [aux_eq_lem_11216]
  refine (le_of_dist_lem_14 (isBounded_convexHull.2 hb) hR ?_).trans_eq (by rw [h1])
  rintro _ ⟨v, rfl⟩
  rcases h v with aux_sym_6589 | ⟨τ, hτ, aux_sym_6589⟩
  · exact ⟨0, h0, by rwa [dist_zero_right]⟩
  · refine ⟨y v, ?_, by rwa [dist_self]⟩
    rcases hs.eq_or_lt with rfl | hs'
    · rw [aux_sym_6589, le_antisymm hτ.2 hτ.1]
      exact ht
    · have := (convex_convexHull ℝ _).smul_mem_of_zero_mem h0 ht (t := τ / s)
        ⟨div_nonneg hτ.1 hs, div_le_one_of_le₀ hτ.2 hs⟩
      convert this using 1
      rw [aux_sym_6589]
      ext i
      fin_cases i <;> simp [hs'.ne']

end aux_sym_8350
end aux_sym_4249.AuxNs65.AuxNs1448
