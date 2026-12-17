import Proofs.Valuation.ValuationDerivation

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564
open Classical aux_sym_5167.AuxNs899 Equiv

namespace AuxNs4756

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_lem_9629 {u : Fin 4 → F} (h : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  aux_sym_8187 := by
    obtain ⟨i, j, hij⟩ := h.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem prod_eq_of_valuation_lem_8 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    aux_sym_344 w (u ∘ σ) E = w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ^ 7 := by
  unfold aux_sym_344
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u]

theorem aux_sym_4219 (w : Valuation F Γ) (v : Fin 4 → F) (E E' : F)
    (h : aux_sym_344 w v (E - E') < aux_sym_344 w v E) : aux_sym_344 w v E' = aux_sym_344 w v E := by
  have key : ∀ X, aux_sym_344 w v X = (w ((∏ i, v i) ^ 2 / v 0) * w X ^ 7) ^ 7 := by
    intro X
    unfold aux_sym_344
    simp only [map_pow, map_mul, div_eq_mul_inv, mul_pow]
    ac_rfl
  have hlt : w (E - E') < w E := by
    by_contra hc
    push Not at hc
    rw [key, key] at h
    exact absurd h (not_lt.2 (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hc 7)) 7))
  have hE : w E' = w E := by
    have := Valuation.map_sub_eq_of_lt_left w hlt
    rwa [sub_sub_cancel] at this
  rw [key, key, hE]

theorem eq_of_valuation_derivation_lem_104 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hF : AuxStruct248 w δ q) (hN : auxDef_8159) (hS : auxDef_180)
    (k : Fin 4) (hr : aux_sym_5257 D w δ q u k) (σ : Equiv.Perm (Fin 4)) (E : F) (hσ : σ 0 = k)
    (hE : auxDef_4460 D w δ q (u ∘ σ) E) : aux_sym_344 w (u ∘ σ) E = aux_sym_5734 D w δ u := by
  obtain ⟨τ, aux_sym_5432, hτ, h_step_4308, h_step_13830⟩ := hr
  have aux_sym_6589 := aux_lem_9629 hu τ
  obtain ⟨-, hN2⟩ := hN K F D (u ∘ τ) aux_sym_6589 w δ q h2 hA hF
  obtain ⟨h_step_12408, h_step_16608, -⟩ := hS K F D u hu w δ q h2 hA hF
  have hcomp : (u ∘ τ) ∘ (τ⁻¹ * σ) = u ∘ σ := by
    funext i
    simp
  have h0 : (τ⁻¹ * σ) 0 = 0 := by
    simp [Equiv.Perm.mul_apply, hσ, ← hτ]
  have hle := (hN2 aux_sym_5432 h_step_4308).2 (τ⁻¹ * σ) E h0 (by rwa [hcomp])
  rw [h_step_16608 τ] at hle
  have h_step_8789 : 0 < aux_sym_5734 D w δ u := zero_lt_iff.2 h_step_12408
  have aux_sym_4595 : w 2 ^ 49 * aux_sym_5734 D w δ u < aux_sym_5734 D w δ u :=
    mul_lt_of_lt_one_left h_step_8789 (pow_lt_one₀ zero_le h2 (by norm_num))
  have heq := aux_sym_4219 w (u ∘ τ) aux_sym_5432 E (lt_of_le_of_lt hle (by rw [h_step_13830]; exact aux_sym_4595))
  calc aux_sym_344 w (u ∘ σ) E = aux_sym_344 w (u ∘ τ) E := by rw [prod_eq_of_valuation_lem_8, prod_eq_of_valuation_lem_8, hσ, hτ]
    _ = aux_sym_5734 D w δ u := heq.trans h_step_13830

theorem eq_of_derivation_lem_279 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_165 D (a / b) = D a / a - D b / b := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem aux_le_lem_2221 {N X Y m c m' : Γ} (hN : N ≠ 0) (h : N * X ≤ c * Y)
    (hm : m * c ^ 7 ≤ m' * N ^ 7) : m * X ^ 7 ≤ m' * Y ^ 7 := by
  have h7 : (N * X) ^ 7 ≤ (c * Y) ^ 7 := pow_le_pow_left' h 7
  have key : m * X ^ 7 * N ^ 7 ≤ m' * Y ^ 7 * N ^ 7 := by
    calc m * X ^ 7 * N ^ 7 = m * (N * X) ^ 7 := by rw [mul_pow]; ac_rfl
      _ ≤ m * (c * Y) ^ 7 := mul_le_mul_right h7 m
      _ = m * c ^ 7 * Y ^ 7 := by rw [mul_pow, mul_assoc]
      _ ≤ m' * N ^ 7 * Y ^ 7 := mul_le_mul_left hm _
      _ = m' * Y ^ 7 * N ^ 7 := by rw [mul_right_comm]
  have aux_sym_8366 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have := mul_le_mul_left key (N ^ 7)⁻¹
  rwa [mul_inv_cancel_right₀ aux_sym_8366, mul_inv_cancel_right₀ aux_sym_8366] at this

theorem aux_le_lem_742 {N X aux_sym_6754 aux_sym_10151 m c1 c2 m1 aux_sym_1112 : Γ} (hN : N ≠ 0)
    (h : N * X ≤ max (c1 * aux_sym_6754) (c2 * aux_sym_10151)) (hm1 : m * c1 ^ 7 ≤ m1 * N ^ 7)
    (aux_sym_3668 : m * c2 ^ 7 ≤ aux_sym_1112 * N ^ 7) : m * X ^ 7 ≤ max (m1 * aux_sym_6754 ^ 7) (aux_sym_1112 * aux_sym_10151 ^ 7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (aux_le_lem_2221 hN h hm1)
  · exact le_max_of_le_right (aux_le_lem_2221 hN h aux_sym_3668)

theorem aux_le_lem_3360 {p a c N : Γ} (ha : a ≤ N) (hc : c ≤ N) :
    p * a * c ^ 7 ≤ p * c * N ^ 7 := by
  calc p * a * c ^ 7 = p * c * (a * c ^ 6) := by
        rw [show (7 : ℕ) = 6 + 1 from rfl, pow_succ]; ac_rfl
    _ ≤ p * c * (N * N ^ 6) := mul_le_mul_right (mul_le_mul' ha (pow_le_pow_left' hc 6)) _
    _ = p * c * N ^ 7 := by rw [← pow_succ']

theorem le_of_valuation_lem_355 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {s aux_sym_6996 aux_sym_2324 aux_sym_692 ub X P Q : F} (e : s * X = -(aux_sym_692 * P + ub * Q)) (hs : N ≤ w s)
    (hi : w aux_sym_6996 ≤ N) (hj : w aux_sym_2324 ≤ N) (ha : w aux_sym_692 ≤ N) (hb : w ub ≤ N) :
    w aux_sym_6996 * w aux_sym_2324 * w X ^ 7 ≤ max (w aux_sym_6996 * w aux_sym_692 * w P ^ 7) (w aux_sym_2324 * w ub * w Q ^ 7) := by
  have h1 : N * w X ≤ max (w aux_sym_692 * w P) (w ub * w Q) := by
    calc N * w X ≤ w s * w X := mul_le_mul_left hs _
      _ = w (aux_sym_692 * P + ub * Q) := by rw [← map_mul, e, Valuation.map_neg]
      _ ≤ max (w (aux_sym_692 * P)) (w (ub * Q)) := Valuation.map_add _ _ _
      _ = max (w aux_sym_692 * w P) (w ub * w Q) := by rw [map_mul, map_mul]
  exact aux_le_lem_742 hN h1 (aux_le_lem_3360 hj ha)
    (by rw [mul_comm (w aux_sym_6996) (w aux_sym_2324)]; exact aux_le_lem_3360 hi hb)

theorem lt_of_valuation_derivation_lem_35 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ)
    (hn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) (h0 : w (u 0) = aux_sym_4 w u) :
    w (u 0 + u 1) < aux_sym_4 w u := by
  by_contra hc
  rw [not_lt] at hc
  have hW : ∀ k, w (u k) ≤ aux_sym_4 w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have hN : aux_sym_4 w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → F, ∀ i, x i = D (u i) / u i := ⟨_, fun _ => rfl⟩
  have hom : ∀ i j, aux_sym_165 D (u i / u j) = x i - x j := fun i j => by
    rw [hx, hx]
    exact eq_of_derivation_lem_279 D (hu.ne i) (hu.ne j)
  have h_step_54074 : ∀ i, u i * x i = D (u i) := fun i => by
    rw [hx]
    exact mul_div_cancel₀ _ (hu.ne i)
  have h_step_41339 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hsum : u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 = 0 := by
    rw [h_step_54074 0, h_step_54074 1, h_step_54074 2, h_step_54074 3]
    simpa using congrArg D h_step_41339
  obtain ⟨T, hT⟩ : ∃ T : Fin 4 → Fin 4 → Γ,
      ∀ i j, T i j = w (u i) * w (u j) * w (x i - x j) ^ 7 := ⟨_, fun _ _ => rfl⟩
  have hTs : ∀ i j, T j i = T i j := fun i j => by
    rw [hT, hT, mul_comm (w (u j)), Valuation.map_sub_swap]
  have hpp : ∀ i j, aux_sym_5167.aux_sym_6426.pp D w u i j = T i j / aux_sym_4 w u ^ 2 := fun i j => by
    rw [aux_sym_5167.aux_sym_6426.pp, hom, map_mul, map_mul, map_pow, hT]
  have h_step_46467 : (u 0 + u 1) * (x 1 - x 2) = -(u 0 * (x 0 - x 1) + u 3 * (x 3 - x 2)) := by
    linear_combination hsum - x 2 * h_step_41339
  have h_step_28134 : (u 0 + u 1) * (x 1 - x 3) = -(u 0 * (x 0 - x 1) + u 2 * (x 2 - x 3)) := by
    linear_combination hsum - x 3 * h_step_41339
  have h_step_15640 : (u 0 + u 1) * (x 0 - x 2) = -(u 1 * (x 1 - x 0) + u 3 * (x 3 - x 2)) := by
    linear_combination hsum - x 2 * h_step_41339
  have h_step_54770 : (u 0 + u 1) * (x 0 - x 3) = -(u 1 * (x 1 - x 0) + u 2 * (x 2 - x 3)) := by
    linear_combination hsum - x 3 * h_step_41339
  have h12 : T 1 2 ≤ max (T 0 1) (T 2 3) := by
    have := le_of_valuation_lem_355 w hN h_step_46467 hc (hW 1) (hW 2) (hW 0) (hW 3)
    rw [mul_comm (w (u 1)) (w (u 0)), Valuation.map_sub_swap w (x 3) (x 2)] at this
    simpa only [hT] using this
  have h13 : T 1 3 ≤ max (T 0 1) (T 2 3) := by
    have := le_of_valuation_lem_355 w hN h_step_28134 hc (hW 1) (hW 3) (hW 0) (hW 2)
    rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
    simpa only [hT] using this
  have h_step_32407 : T 0 2 ≤ max (T 0 1) (T 2 3) := by
    have := le_of_valuation_lem_355 w hN h_step_15640 hc (hW 0) (hW 2) (hW 1) (hW 3)
    rw [Valuation.map_sub_swap w (x 1) (x 0), Valuation.map_sub_swap w (x 3) (x 2)] at this
    simpa only [hT] using this
  have h_step_12017 : T 0 3 ≤ max (T 0 1) (T 2 3) := by
    have := le_of_valuation_lem_355 w hN h_step_54770 hc (hW 0) (hW 3) (hW 1) (hW 2)
    rw [Valuation.map_sub_swap w (x 1) (x 0), mul_comm (w (u 3)) (w (u 2))] at this
    simpa only [hT] using this
  have hd : ∀ i, T i i ≤ max (T 0 1) (T 2 3) := fun i => by simp [hT]
  have key : ∀ i j, T i j ≤ max (T 0 1) (T 2 3) := by
    intro i j
    have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    all_goals first
      | exact hd _
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact h12 | exact h13 | exact h_step_32407 | exact h_step_12017
      | (rw [hTs 0 1]; exact le_max_left _ _)
      | (rw [hTs 2 3]; exact le_max_right _ _)
      | (rw [hTs 1 2]; exact h12) | (rw [hTs 1 3]; exact h13)
      | (rw [hTs 0 2]; exact h_step_32407) | (rw [hTs 0 3]; exact h_step_12017)
  have aux_sym_2075 : ∀ a b : Γ, a ≤ b → a / aux_sym_4 w u ^ 2 ≤ b / aux_sym_4 w u ^ 2 := fun a b h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left h _
  have hle : aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
    refine Finset.sup_le fun c _ => ?_
    simp only [aux_sym_5167.aux_sym_6426.aux_sym_6, hpp]
    rcases le_max_iff.1 (key c.1 c.2) with h | h
    · exact le_max_of_le_left (aux_sym_2075 _ _ h)
    · exact le_max_of_le_right (aux_sym_2075 _ _ h)
  exact absurd hn (not_lt.2 hle)

theorem eq_of_valuation_lem_479 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem eq_of_derivation_lem_22 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) (hx : x ≠ 0) : aux_sym_165 D x⁻¹ = -aux_sym_165 D x := by
  unfold aux_sym_165
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem eq_of_valuation_derivation_lem_54 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    aux_sym_5167.aux_sym_6426.pp D w u j i = aux_sym_5167.aux_sym_6426.pp D w u i j := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [show u j / u i = (u i / u j)⁻¹ from (inv_div _ _).symm,
    eq_of_derivation_lem_22 D _ (div_ne_zero hi hj), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem eq_of_valuation_derivation_lem_72 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    aux_sym_5167.aux_sym_6426.pp D w (u ∘ σ) i j = aux_sym_5167.aux_sym_6426.pp D w u (σ i) (σ j) := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [eq_of_valuation_lem_479]
  rfl

theorem eq_of_valuation_derivation_lem_242 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_72]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [eq_of_valuation_derivation_lem_72] using this

theorem of_valuation_derivation_lem_55 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (h : w (v 1) < w (v 0)) : ¬ aux_sym_7087 D w v := by
  intro hN
  have := hN.2.1
  rw [Valuation.map_add_eq_of_lt_left w h] at this
  exact absurd h (not_lt.2 this.le)

theorem of_valuation_derivation_lem_63 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hN : ¬ aux_sym_7087 D w v) (h2 : w (v 2) < w (v 0))
    (h3 : w (v 3) < w (v 0)) : ∀ i, ¬ aux_sym_7087 D w (aux_sym_7863 i v) := by
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · have e : aux_sym_7863 0 v = v := by
      funext k
      simp [aux_sym_7863]
    rwa [e]
  · exact of_valuation_derivation_lem_55 D w _ (by simpa [aux_sym_7863, Equiv.swap_apply_of_ne_of_ne] using h2)
  · exact of_valuation_derivation_lem_55 D w _ (by simpa [aux_sym_7863, Equiv.swap_apply_of_ne_of_ne] using h3)

theorem lt_of_valuation_derivation_lem_53 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ)
    (hn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) (h0 : w (u 0) = aux_sym_4 w u)
    (aux_sym_3145 : w (u 0 + u 1) < aux_sym_4 w u) (δ q : F → F) :
    w (u 1) = aux_sym_4 w u ∧
    ((aux_sym_7087 D w u ∧ w (u 2) = w (u 3) ∧ auxDef_4460 D w δ q u (aux_sym_1012 D δ q u / u 0) ∧
        auxDef_4460 D w δ q (u ∘ swap 0 1) (aux_sym_1012 D δ q (u ∘ swap 0 1) / u 1)) ∨
      (¬ aux_sym_7087 D w u ∧ w (u 2) < aux_sym_4 w u ∧ w (u 3) < aux_sym_4 w u ∧ w (u 0 + u 1) = aux_sym_43 w u * aux_sym_4 w u ∧
        auxDef_4460 D w δ q u (aux_sym_260 D δ q u / u 0) ∧
        auxDef_4460 D w δ q (u ∘ swap 0 1) (aux_sym_260 D δ q (u ∘ swap 0 1) / u 1))) := by
  have aux_sym_8036 := hu.ne
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have h_step_37854 : aux_sym_4 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 (aux_sym_8036 0)
  have h1 : w (u 1) = aux_sym_4 w u := by
    refine le_antisymm (hle 1) ?_
    by_contra hc
    push Not at hc
    have e := Valuation.map_add_eq_of_lt_left w (show w (u 1) < w (u 0) by rwa [h0])
    rw [e, h0] at aux_sym_3145
    exact lt_irrefl _ aux_sym_3145
  have hsum : u 2 = -(u 0 + u 1) - u 3 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    linear_combination e
  have hsum' : u 0 + u 1 = -(u 2 + u 3) := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    linear_combination e
  have aux_sym_10642 : (u ∘ swap 0 1) 0 = u 1 := by simp
  have hv1 : (u ∘ swap 0 1) 1 = u 0 := by simp
  have aux_sym_3543 : (u ∘ swap 0 1) 2 = u 2 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have h_step_38136 : (u ∘ swap 0 1) 3 = u 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have hnA : aux_sym_4 w (u ∘ swap 0 1) = aux_sym_4 w u := eq_of_valuation_lem_479 w u _
  have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ swap 0 1) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := eq_of_valuation_derivation_lem_242 D w u _
  have hnn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (u ∘ swap 0 1) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    have e2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
    have aux_sym_7858 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
    rw [eq_of_valuation_derivation_lem_72, eq_of_valuation_derivation_lem_72, swap_apply_left, swap_apply_right, e2, aux_sym_7858,
      eq_of_valuation_derivation_lem_54 D w u 0 1 (aux_sym_8036 0) (aux_sym_8036 1)]
  refine ⟨h1, ?_⟩
  rcases lt_or_ge (w (u 0 + u 1)) (w (u 3)) with h3 | h3
  · left
    have hN : aux_sym_7087 D w u := ⟨hn, by rwa [h1], h3⟩
    have h_step_34140 : aux_sym_7087 D w (u ∘ swap 0 1) := by
      refine ⟨by rw [hnn, hep]; exact hn, ?_, ?_⟩
      · rw [aux_sym_10642, hv1, add_comm, h0]; exact aux_sym_3145
      · rw [aux_sym_10642, hv1, h_step_38136, add_comm]; exact h3
    refine ⟨hN, ?_, Or.inl ⟨hN, rfl⟩, Or.inl ⟨h_step_34140, by rw [aux_sym_10642]⟩⟩
    rw [hsum, sub_eq_add_neg, Valuation.map_add_eq_of_lt_right w
      (by rwa [Valuation.map_neg, Valuation.map_neg]), Valuation.map_neg]
  · right
    have hN : ¬ aux_sym_7087 D w u := fun h => absurd h.2.2 (not_lt.2 h3)
    have h_step_54981 : w (u 3) < aux_sym_4 w u := lt_of_le_of_lt h3 aux_sym_3145
    have h_step_31538 : w (u 2) ≤ w (u 0 + u 1) := by
      rw [hsum]
      refine (Valuation.map_sub w _ _).trans ?_
      rw [Valuation.map_neg]
      exact max_le le_rfl h3
    have h2' : w (u 2) < aux_sym_4 w u := lt_of_le_of_lt h_step_31538 aux_sym_3145
    have hM : w (u 0 + u 1) = max (w (u 2)) (w (u 3)) := by
      refine le_antisymm ?_ (max_le h_step_31538 h3)
      rw [hsum', Valuation.map_neg]
      exact Valuation.map_add w _ _
    have aux_sym_9897 : aux_sym_43 w u * aux_sym_4 w u = max (w (u 2)) (w (u 3)) := by
      unfold aux_sym_43
      rw [h0, h1, max_self, min_eq_right (max_le h2'.le h_step_54981.le), div_mul_cancel₀ _ h_step_37854]
    have h_step_34140 : ¬ aux_sym_7087 D w (u ∘ swap 0 1) := fun h => by
      have := h.2.2
      rw [aux_sym_10642, hv1, h_step_38136, add_comm] at this
      exact absurd this (not_lt.2 h3)
    refine ⟨hN, h2', h_step_54981, by rw [aux_sym_9897, hM], Or.inr ⟨?_, Or.inl ⟨h0, rfl⟩⟩,
      Or.inr ⟨?_, Or.inl ⟨by rw [aux_sym_10642, hnA, h1], by rw [aux_sym_10642]⟩⟩⟩
    · exact of_valuation_derivation_lem_63 D w u hN (by rwa [h0]) (by rwa [h0])
    · exact of_valuation_derivation_lem_63 D w _ h_step_34140 (by rwa [aux_sym_10642, aux_sym_3543, h1]) (by rwa [aux_sym_10642, h_step_38136, h1])

theorem le_of_valuation_lem_352 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (y : Γ)
    (h : w x ≤ w 2 * y) : w (x / 2) ≤ y := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, div_zero, map_zero]
    exact zero_le
  · have hw : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
    rw [map_div₀, div_le_iff₀ hw, mul_comm]
    exact h

theorem eq_zero_of_valuation_lem_18 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have h := hA.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem le_of_valuation_lem_187 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hA.mul 1 1
  simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, Nat.cast_ofNat] at h
  exact h

theorem le_of_valuation_lem_44 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, eq_zero_of_valuation_lem_18 hA, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (le_of_valuation_lem_187 hA)

theorem eq_of_derivation_lem_422 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : symbol D δ g h = δ g / g * aux_sym_165 D h - δ h / h * aux_sym_165 D g := by
  simp only [symbol, aux_sym_165]
  ring

theorem ne_zero_of_valuation_derivation_lem_19 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) :
    (∀ g g' h : F, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h) ≤ w (aux_sym_165 D h)) ∧
    (∀ g h : F, aux_sym_4775 D δ g h = -aux_sym_4775 D δ h g) ∧
    (∀ g : F, w (aux_sym_4775 D δ g 1) ≤ w (aux_sym_165 D g) ∧ w (aux_sym_4775 D δ g (-1)) ≤ w (aux_sym_165 D g)) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 → 1 + h ≠ 0 →
      w ((1 + h) * aux_sym_4775 D δ g (1 + h) - h * aux_sym_4775 D δ g h) ≤ max 1 (w h) * w (aux_sym_165 D g)) ∧
    (∀ g : F, g ≠ 0 → g ≠ 1 → w (g - 1) * w (aux_sym_4775 D δ g (g - 1)) ≤ max (w g) 1 * w (aux_sym_165 D g)) := by
  have aux_sym_5848 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g g' h hg hg' hh
    have e : aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h =
        ((δ (g * g') - g * δ g' - g' * δ g) / (g * g') * aux_sym_165 D h) / 2 := by
      simp only [aux_sym_4775, eq_of_derivation_lem_422, aux_sym_165, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    apply le_of_valuation_lem_352
    have hm := hA.mul g g'
    rw [aux_sym_5848] at hm
    have hpos : (0 : Γ) < w (g * g') :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    rw [map_mul]
    refine mul_le_mul_left ?_ _
    rw [map_div₀, div_le_iff₀ hpos, map_mul]
    exact hm
  · intro g h
    simp only [aux_sym_4775, symbol]
    ring
  · intro g
    constructor
    · have e : aux_sym_4775 D δ g 1 = (-(δ 1) * aux_sym_165 D g) / 2 := by
        simp only [aux_sym_4775, symbol, aux_sym_165, Derivation.map_one_eq_zero, mul_zero, zero_sub, mul_one]
        ring
      rw [e]
      apply le_of_valuation_lem_352
      rw [map_mul, Valuation.map_neg]
      exact mul_le_mul_left (le_of_valuation_lem_187 hA) _
    · have e : aux_sym_4775 D δ g (-1) = (δ (-1) * aux_sym_165 D g) / 2 := by
        simp only [aux_sym_4775, symbol, aux_sym_165, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
          zero_sub, mul_neg, mul_one]
        ring
      rw [e]
      apply le_of_valuation_lem_352
      rw [map_mul]
      exact mul_le_mul_left (le_of_valuation_lem_44 hA) _
  · intro g h hg hh h1
    have e : (1 + h) * aux_sym_4775 D δ g (1 + h) - h * aux_sym_4775 D δ g h = (-(δ (1 + h) - δ h) * aux_sym_165 D g) / 2 := by
      simp only [aux_sym_4775, symbol, aux_sym_165, map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    apply le_of_valuation_lem_352
    have ha := hA.add 1 h
    rw [aux_sym_5848, map_one] at ha
    have hb : w (δ (1 + h) - δ h) ≤ w 2 * max 1 (w h) := by
      have e2 : δ (1 + h) - δ h = (δ (1 + h) - δ 1 - δ h) + δ 1 := by ring
      rw [e2]
      exact Valuation.map_add_le w ha
        ((le_of_valuation_lem_187 hA).trans (le_mul_of_one_le_right zero_le (le_max_left _ _)))
    rw [map_mul, Valuation.map_neg, ← mul_assoc]
    exact mul_le_mul_left hb _
  · intro g hg hg1
    have h_step_14340 : g - 1 ≠ 0 := sub_ne_zero.2 hg1
    have e : (g - 1) * aux_sym_4775 D δ g (g - 1) = ((δ g - δ (g - 1)) * aux_sym_165 D g) / 2 := by
      simp only [aux_sym_4775, symbol, aux_sym_165, map_sub, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [← map_mul, e]
    apply le_of_valuation_lem_352
    have ha := hA.add (g - 1) 1
    rw [aux_sym_5848, map_one, sub_add_cancel] at ha
    have hm : max (w (g - 1)) 1 ≤ max (w g) 1 := by
      refine max_le ?_ (le_max_right _ _)
      have := Valuation.map_sub w g 1
      rwa [map_one] at this
    have hb : w (δ g - δ (g - 1)) ≤ w 2 * max (w g) 1 := by
      have e2 : δ g - δ (g - 1) = (δ g - δ (g - 1) - δ 1) + δ 1 := by ring
      rw [e2]
      exact Valuation.map_add_le w (ha.trans (mul_le_mul_right hm _))
        ((le_of_valuation_lem_187 hA).trans (le_mul_of_one_le_right zero_le (le_max_right _ _)))
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left hb _

theorem le_of_valuation_derivation_lem_299 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (h0 : w (u 0) = aux_sym_4 w u) :
    aux_sym_344 w u (aux_sym_165 D (u 2 / u 3) ^ 2 / u 0) ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u ^ 14 := by
  unfold aux_sym_344
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  apply pow_le_pow_left' _ 7
  by_cases hu0 : u 0 = 0
  · simp [hu0]
  have hX : (∏ i, u i) ^ 2 * (aux_sym_165 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
      (u 1 / u 0) ^ 2 * ((u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7) ^ 2 / u 0 ^ 4) := by
    rw [Fin.prod_univ_four]
    field_simp
  have hb : w (u 1) ≤ aux_sym_4 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  have hA : aux_sym_4 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 hu0
  have h23 : aux_sym_5167.aux_sym_6426.pp D w u 2 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := le_max_right _ _
  rw [hX]
  simp only [map_mul, map_div₀, map_pow, h0]
  calc (w (u 1) / aux_sym_4 w u) ^ 2 * ((w (u 2) * w (u 3) * w (aux_sym_165 D (u 2 / u 3)) ^ 7) ^ 2 / aux_sym_4 w u ^ 4)
      ≤ 1 * ((w (u 2) * w (u 3) * w (aux_sym_165 D (u 2 / u 3)) ^ 7) ^ 2 / aux_sym_4 w u ^ 4) := by
        gcongr ?_ * _
        exact pow_le_one' ((div_le_one₀ (zero_lt_iff.2 hA)).2 hb) 2
    _ = aux_sym_5167.aux_sym_6426.pp D w u 2 3 ^ 2 := by
        unfold aux_sym_5167.aux_sym_6426.pp
        rw [one_mul, div_pow, ← pow_mul, map_mul, map_mul, map_pow]
    _ ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u ^ 2 := pow_le_pow_left' h23 2

theorem lt_of_valuation_derivation_lem_52 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F)
    (hn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) (h0 : w (u 0) = aux_sym_4 w u)
    (aux_sym_5944 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u = aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u) (hR : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u ≠ 0) :
    aux_sym_344 w u (aux_sym_165 D (u 2 / u 3) ^ 2 / u 0) < aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
  have hle := le_of_valuation_derivation_lem_299 D u w h0
  rw [aux_sym_5944] at hR ⊢
  by_cases aux_sym_1930 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w u = 0
  · rw [aux_sym_1930, zero_pow (by norm_num)] at hle
    exact lt_of_le_of_lt hle (zero_lt_iff.2 hR)
  · refine lt_of_le_of_lt hle (lt_of_lt_of_le ?_ (le_max_of_le_left (le_max_left _ _)))
    rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul, sq]
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hn (zero_lt_iff.2 aux_sym_1930)) zero_le
      (by norm_num)

theorem aux_lem_3566 {F : Type} [Field F]
    (b h h_step_38648 fU aux_sym_5055 f1 h_step_47331 h_step_46648 j aux_sym_1670 h_step_37086 aux_sym_6407 h_step_13632 h_step_23632 : F) (hb1 : 1 + b ≠ 0) (h_step_23650 : 1 + h ≠ 0)
    (ho : h_step_23632 ^ 2 = b ^ 2 * aux_sym_6407 ^ 2 / (1 + b) ^ 2) :
    (b ^ 2 * h_step_38648 + b * (aux_sym_1670 + h_step_37086) * (aux_sym_6407 - (aux_sym_1670 + h_step_37086))) / (1 + b) ^ 2
        - (b ^ 2 * fU + b * aux_sym_1670 * (aux_sym_6407 - aux_sym_1670)) / (1 + b) ^ 2 - h_step_23632 ^ 2
        - (b * h_step_37086 * (aux_sym_6407 - 2 * aux_sym_1670 - h_step_37086)
          + b ^ 2 * (h ^ 2 * (h_step_46648 - j ^ 2) + h * aux_sym_6407 * (h_step_13632 - aux_sym_6407)) / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * j ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      b ^ 2 / (1 + b) ^ 2 * ((h_step_38648 - fU - aux_sym_5055) + (aux_sym_5055 - f1 - h_step_47331) + (f1 - aux_sym_6407 ^ 2)
        + ((1 + h) ^ 2 * h_step_47331 - h ^ 2 * h_step_46648 - h * aux_sym_6407 * (h_step_13632 - aux_sym_6407)) / (1 + h) ^ 2) := by
  rw [ho]
  field_simp
  ring

theorem eq_of_derivation_lem_795 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : aux_sym_198 D δ q g h = aux_sym_198 D δ q h g := by
  unfold aux_sym_198 aux_sym_4775 symbol
  ring

theorem eq_of_derivation_lem_98 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : aux_sym_165 D (g * g') = aux_sym_165 D g + aux_sym_165 D g' := by
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_411 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_184 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b : F) (hx : x ≠ 0) (hb : b ≠ 0) (hbx : 1 + b = -x) :
    aux_sym_165 D x ^ 2 = b ^ 2 * aux_sym_165 D b ^ 2 / (1 + b) ^ 2 := by
  have hb' : b = -x - 1 := by linear_combination hbx
  have hD : D b = -D x := by rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  unfold aux_sym_165
  rw [hbx, hD]
  field_simp


theorem le_of_valuation_derivation_lem_114 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hF : AuxStruct248 w δ q) (hL : AuxNs263)
    (hN : aux_sym_7087 D w u) (h0 : w (u 0) = aux_sym_4 w u) (h1 : w (u 1) = aux_sym_4 w u)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    w (aux_sym_1012 D δ q (u ∘ swap 0 1) - aux_sym_1012 D δ q u - aux_sym_165 D (u 2 / u 3) ^ 2
        - (b * aux_sym_165 D (u 0 / u 1) * (aux_sym_165 D b - 2 * aux_sym_165 D U - aux_sym_165 D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (aux_sym_198 D δ q b h - aux_sym_4775 D δ b h ^ 2) + h * aux_sym_165 D b * (aux_sym_165 D h - aux_sym_165 D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * aux_sym_4775 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) ≤
      w 2 * w b ^ 2 * max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
        (max (size D w δ (-1) b) (max (w (aux_sym_4775 D δ b (1 + h))) (w (aux_sym_165 D b)))) ^ 2 := by
  obtain ⟨-, hN1, aux_sym_4271⟩ := hN
  have aux_sym_8036 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have aux_sym_3145 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := aux_sym_8036 0
  have hu1 := aux_sym_8036 1
  have hu2 := aux_sym_8036 2
  have hu3 := aux_sym_8036 3
  have hp : ∀ i, 0 < w (u i) := fun i => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (aux_sym_8036 i))
  set A := u 0 / u 1 with h_step_53407
  have h_step_37854 : A ≠ 0 := div_ne_zero (aux_sym_8036 0) (aux_sym_8036 1)
  have h_step_23455 : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 (aux_sym_8036 1)) (aux_sym_8036 3)
  have aux_sym_989 : b ≠ 0 := by rw [hb]; exact div_ne_zero aux_sym_3145 (aux_sym_8036 3)
  have aux_sym_8602 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 aux_sym_3145) (aux_sym_8036 1)
  have hA1 : 1 + h = -A := by rw [hH, h_step_53407]; field_simp; ring
  have h_step_3140 : w A = 1 := by
    rw [h_step_53407, map_div₀, h0, h1]; exact div_self (by rw [← h1]; exact (hp 1).ne')
  have h_step_36772 : w (1 + h) = 1 := by rw [hA1, Valuation.map_neg, h_step_3140]
  have h_step_16362 : w h < 1 := by
    rw [hH, map_div₀, Valuation.map_neg, div_lt_one₀ (hp 1)]; exact hN1
  have hwb : w b < 1 := by
    rw [hb, map_div₀, div_lt_one₀ (hp 3)]; exact aux_sym_4271
  have h_step_15767 : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hwb
  have hb1 : 1 + b ≠ 0 := fun e => by rw [e, map_zero] at h_step_15767; exact zero_ne_one h_step_15767
  have h_step_23650 : 1 + h ≠ 0 := fun e => by rw [e, map_zero] at h_step_36772; exact zero_ne_one h_step_36772
  have hbx : 1 + b = -(u 2 / u 3) := by
    have e : u 0 + u 1 = -u 2 - u 3 := by linear_combination hsum
    rw [hb, e]; field_simp; ring
  have h_step_43301 : -u 0 / u 3 = U * A := by
    rw [hU, h_step_53407]; field_simp
  have hAn : (-1) * (1 + h) = A := by rw [hA1]; ring
  have h_step_1155 := eq_of_derivation_lem_184 D (u 2 / u 3) b (div_ne_zero (aux_sym_8036 2) (aux_sym_8036 3)) aux_sym_989 hbx
  have hom := eq_of_derivation_lem_98 D U A h_step_23455 h_step_37854
  have h_step_4308 : aux_sym_1012 D δ q u =
      (b ^ 2 * aux_sym_198 D δ q U b + b * aux_sym_165 D U * (aux_sym_165 D b - aux_sym_165 D U)) / (1 + b) ^ 2 := by
    rw [hb, hU]; rfl
  have aux_sym_4735 : aux_sym_1012 D δ q (u ∘ swap 0 1) =
      (b ^ 2 * aux_sym_198 D δ q (U * A) b + b * aux_sym_165 D (U * A) * (aux_sym_165 D b - aux_sym_165 D (U * A)))
        / (1 + b) ^ 2 := by
    rw [← h_step_43301, hb, add_comm (u 0)]; rfl
  obtain h_step_43374 := hL K F D u hu w δ q h2 hA hF
  have L1 := (h_step_43374 U b A h_step_23455 aux_sym_989 h_step_37854).1
  have L2 := (h_step_43374 (-1) b (1 + h) (by norm_num) aux_sym_989 h_step_23650).1
  rw [hAn] at L2
  have aux_sym_6390 := (h_step_43374 U b U h_step_23455 aux_sym_989 h_step_23455).2.1
  have aux_sym_1764 := (h_step_43374 b h b aux_sym_989 aux_sym_8602 aux_sym_989).2.2.2 h_step_16362.le h_step_36772
  have key : aux_sym_1012 D δ q (u ∘ swap 0 1) - aux_sym_1012 D δ q u - aux_sym_165 D (u 2 / u 3) ^ 2
        - (b * aux_sym_165 D (u 0 / u 1) * (aux_sym_165 D b - 2 * aux_sym_165 D U - aux_sym_165 D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (aux_sym_198 D δ q b h - aux_sym_4775 D δ b h ^ 2) + h * aux_sym_165 D b * (aux_sym_165 D h - aux_sym_165 D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * aux_sym_4775 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      b ^ 2 / (1 + b) ^ 2 * ((aux_sym_198 D δ q (U * A) b - aux_sym_198 D δ q U b - aux_sym_198 D δ q A b)
        + (aux_sym_198 D δ q A b - aux_sym_198 D δ q (-1) b - aux_sym_198 D δ q (1 + h) b)
        + (aux_sym_198 D δ q (-1) b - aux_sym_165 D b ^ 2)
        + ((1 + h) ^ 2 * aux_sym_198 D δ q b (1 + h) - h ^ 2 * aux_sym_198 D δ q b h
          - h * aux_sym_165 D b * (aux_sym_165 D h - aux_sym_165 D b)) / (1 + h) ^ 2) := by
    rw [aux_sym_4735, h_step_4308, hom, eq_of_derivation_lem_795 D δ q (1 + h) b]
    exact aux_lem_3566 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb1 h_step_23650 h_step_1155
  set M := max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
    (max (size D w δ (-1) b) (max (w (aux_sym_4775 D δ b (1 + h))) (w (aux_sym_165 D b)))) with hM
  have sU : size D w δ U b ≤ M := le_max_of_le_left (le_max_left _ _)
  have aux_sym_10768 : size D w δ A b ≤ M := le_max_of_le_left (le_max_right _ _)
  have s1 : size D w δ (-1) b ≤ M := le_max_of_le_right (le_max_left _ _)
  have sj : w (aux_sym_4775 D δ b (1 + h)) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have aux_sym_4919 : w (aux_sym_165 D b) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h_step_36313 : size D w δ (1 + h) b ≤ M := by
    have hj : aux_sym_4775 D δ (1 + h) b = -aux_sym_4775 D δ b (1 + h) := by unfold aux_sym_4775 symbol; ring
    have ho : aux_sym_165 D (1 + h) = aux_sym_165 D A := by rw [hA1, eq_of_derivation_lem_411]
    unfold size
    rw [hj, Valuation.map_neg, ho]
    refine max_le sj (max_le ?_ aux_sym_4919)
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) aux_sym_10768
  have aux_sym_10280 : w (aux_sym_198 D δ q (U * A) b - aux_sym_198 D δ q U b - aux_sym_198 D δ q A b) ≤ w 2 * M ^ 2 :=
    L1.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le sU aux_sym_10768) 2))
  have E2 : w (aux_sym_198 D δ q A b - aux_sym_198 D δ q (-1) b - aux_sym_198 D δ q (1 + h) b) ≤ w 2 * M ^ 2 :=
    L2.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le s1 h_step_36313) 2))
  have aux_sym_2639 : w (aux_sym_198 D δ q (-1) b - aux_sym_165 D b ^ 2) ≤ w 2 * M ^ 2 :=
    aux_sym_6390.trans (mul_le_mul' le_rfl (pow_le_pow_left' aux_sym_4919 2))
  have aux_sym_6929 : w (((1 + h) ^ 2 * aux_sym_198 D δ q b (1 + h) - h ^ 2 * aux_sym_198 D δ q b h
      - h * aux_sym_165 D b * (aux_sym_165 D h - aux_sym_165 D b)) / (1 + h) ^ 2) ≤ w 2 * M ^ 2 := by
    rw [map_div₀, map_pow, h_step_36772, one_pow, div_one]
    refine aux_sym_1764.trans ?_
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl (max_le sj aux_sym_4919)) aux_sym_4919
  rw [key, map_mul, map_div₀, map_pow, map_pow, h_step_15767, one_pow, div_one]
  have hS := Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w aux_sym_10280 E2) aux_sym_2639) aux_sym_6929
  calc w b ^ 2 * _ ≤ w b ^ 2 * (w 2 * M ^ 2) := mul_le_mul' le_rfl hS
    _ = w 2 * w b ^ 2 * M ^ 2 := by rw [mul_left_comm, mul_assoc]

theorem prod_eq_of_valuation_lem_5 (w : Valuation F Γ) (u : Fin 4 → F) (X : F) :
    aux_sym_344 w u (X / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w X ^ 7) ^ 7 := by
  unfold aux_sym_344
  congr 1
  rw [← map_pow, ← map_mul]
  congr 1
  ring

theorem le_of_valuation_derivation_lem_326 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) (g b h : F) (hg : g ≠ 0) (hb : b ≠ 0)
    (hh : h ≠ 0) (e : g * h = -1 * b) :
    w (aux_sym_4775 D δ b h) ≤ max (w (aux_sym_4775 D δ g b)) (w (aux_sym_165 D b)) := by
  obtain ⟨C1, aux_sym_2246, aux_sym_6164, -, -⟩ := ne_zero_of_valuation_derivation_lem_19 D w δ hA
  have e1 := C1 g h b hg hh hb
  have e2 := C1 (-1) b b (neg_ne_zero.2 one_ne_zero) hb hb
  have aux_sym_7858 := (aux_sym_6164 b).2
  have h_step_51704 : aux_sym_4775 D δ b b = 0 := by
    unfold aux_sym_4775 symbol
    simp
  rw [e] at e1
  have key : aux_sym_4775 D δ b h = -(-aux_sym_4775 D δ g b + (aux_sym_4775 D δ (-1 * b) b - aux_sym_4775 D δ (-1) b - aux_sym_4775 D δ b b)
      + aux_sym_4775 D δ (-1) b + aux_sym_4775 D δ b b - (aux_sym_4775 D δ (-1 * b) b - aux_sym_4775 D δ g b - aux_sym_4775 D δ h b)) := by
    rw [aux_sym_2246 b h]
    ring
  have hm : w (aux_sym_165 D b) ≤ max (w (aux_sym_4775 D δ g b)) (w (aux_sym_165 D b)) := le_max_right _ _
  rw [key, Valuation.map_neg]
  refine w.map_sub_le (w.map_add_le (w.map_add_le
    (w.map_add_le ?_ (e2.trans hm)) ?_) ?_) (e1.trans hm)
  · rw [Valuation.map_neg]
    exact le_max_left _ _
  · rw [aux_sym_2246 (-1) b, Valuation.map_neg]
    exact aux_sym_7858.trans hm
  · rw [h_step_51704, Valuation.map_zero]
    exact zero_le

theorem of_valuation_derivation_lem_59 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (δ : F → F)
    (hA : aux_sym_49 2 w δ) (hN : aux_sym_7087 D w u) (h0 : w (u 0) = aux_sym_4 w u) (h1 : w (u 1) = aux_sym_4 w u)
    (aux_sym_5944 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u = aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u) (hR : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    aux_sym_344 w u (b ^ 2 * h ^ 2 * aux_sym_4775 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) / u 0) <
      aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
  obtain ⟨hn, aux_sym_2961, h_step_27671⟩ := hN
  have h_step_55853 : aux_sym_7087 D w u := ⟨hn, aux_sym_2961, h_step_27671⟩
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have aux_sym_3145 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 = -(u 2 + u 3) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hw0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hw1 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hu1
  have h_step_26305 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have aux_sym_989 : b ≠ 0 := by rw [hb]; exact div_ne_zero aux_sym_3145 hu3
  have aux_sym_8602 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 aux_sym_3145) hu1
  have he : u 1 / u 3 * h = -1 * b := by
    rw [hH, hb]
    field_simp
  have aux_sym_5952 := le_of_valuation_derivation_lem_326 D w δ hA (u 1 / u 3) b h (div_ne_zero hu1 hu3) aux_sym_989 aux_sym_8602 he
  have h23 : w (u 2) = w (u 3) := by
    have hlt : w (u 2 + u 3) < w (u 3) := by
      rw [← Valuation.map_neg, ← hsum]
      exact h_step_27671
    have := Valuation.map_sub_eq_of_lt_left w hlt
    rwa [show u 3 - (u 2 + u 3) = -u 2 by ring, Valuation.map_neg] at this
  have h_step_36772 : w (1 + h) = 1 := by
    rw [show 1 + h = -(u 0 / u 1) by rw [hH]; field_simp; ring, Valuation.map_neg, map_div₀,
      h0, h1, div_self (by rw [← h1]; exact hw1)]
  have h_step_15767 : w (1 + b) = 1 := by
    rw [show 1 + b = -(u 2 / u 3) by rw [hb, hsum]; field_simp; ring, Valuation.map_neg,
      map_div₀, h23, div_self h_step_26305]
  have h_step_9326 : w (b ^ 2 * h ^ 2 * aux_sym_4775 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) =
      w (b * h * aux_sym_4775 D δ b h) ^ 2 := by
    rw [show b ^ 2 * h ^ 2 * aux_sym_4775 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      (b * h * aux_sym_4775 D δ b h) ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) by ring, map_div₀, map_mul,
      map_pow, map_pow, map_pow, h_step_36772, h_step_15767, one_pow, one_mul, div_one]
  rw [prod_eq_of_valuation_lem_5]
  rcases le_max_iff.1 aux_sym_5952 with aux_sym_5952 | aux_sym_5952
  ·
    have h_step_17899 : w (b * h * aux_sym_4775 D δ (u 1 / u 3) b) = w ((u 0 + u 1) * aux_sym_8883 D δ u) := by
      have e : ∀ J : F, (u 0 + u 1) / u 3 * (-(u 0 + u 1) / u 1) * J =
          -((u 0 + u 1) * ((u 0 + u 1) * J / (u 1 * u 3))) := by
        intro J
        field_simp
      unfold aux_sym_8883
      rw [hb, hH, e, Valuation.map_neg]
    have hX : w (b * h * aux_sym_4775 D δ b h) ^ 2 ≤ w ((u 0 + u 1) * aux_sym_8883 D δ u) ^ 2 := by
      refine pow_le_pow_left' ?_ 2
      rw [← h_step_17899, map_mul, map_mul (w) (b * h)]
      exact mul_le_mul' le_rfl aux_sym_5952
    have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u = w ((∏ i, u i) * aux_sym_8883 D δ u ^ 7) * aux_sym_4 w u ^ 3 := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
      rw [if_pos h_step_55853]
    have aux_sym_5024 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w (b * h * aux_sym_4775 D δ b h) ^ 2) ^ 7 ≤
        aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u ^ 2 * w ((u 0 + u 1) / u 0) ^ 14 := by
      calc _ ≤ w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w ((u 0 + u 1) * aux_sym_8883 D δ u) ^ 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hX 7)
        _ = _ := by
          rw [hjs, ← h0]
          simp only [← map_pow, ← map_mul]
          congr 1
          field_simp
    have ht : w ((u 0 + u 1) / u 0) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hw0), h0, ← h1]
      exact aux_sym_2961
    have h_step_51786 : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u ^ 14 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
      rw [aux_sym_5944]
      unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
      exact le_max_of_le_right (le_max_right _ _)
    rw [h_step_9326]
    refine lt_of_le_of_lt (pow_le_pow_left' aux_sym_5024 7) ?_
    by_cases hj : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u = 0
    · rw [hj, zero_pow two_ne_zero, zero_mul, zero_pow (by norm_num)]
      exact zero_lt_iff.2 hR
    · rw [mul_pow, ← pow_mul, ← pow_mul]
      refine lt_of_lt_of_le (mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.2 hj) _)
        (pow_lt_one₀ zero_le ht (by norm_num))) ?_
      exact h_step_51786
  ·
    have hbe : b = -(u 2 / u 3) - 1 := by
      rw [hb, hsum]
      field_simp
      ring
    have h_step_46571 : D b = -D (u 2 / u 3) := by
      rw [hbe, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    have h_step_16362 : w h ≤ 1 := by
      rw [hH, map_div₀, Valuation.map_neg, div_le_one₀ (zero_lt_iff.2 hw1)]
      exact aux_sym_2961.le
    have h_step_45294 : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self h_step_26305]
    have hom : w (b * h * aux_sym_165 D b) ≤ w (aux_sym_165 D (u 2 / u 3)) := by
      have e : b * h * aux_sym_165 D b = -(h * (u 2 / u 3) * aux_sym_165 D (u 2 / u 3)) := by
        unfold aux_sym_165
        rw [h_step_46571]
        field_simp
      rw [e, Valuation.map_neg, map_mul, map_mul, h_step_45294, mul_one]
      exact mul_le_of_le_one_left zero_le h_step_16362
    have hX : w (b ^ 2 * h ^ 2 * aux_sym_4775 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) ≤
        w (aux_sym_165 D (u 2 / u 3) ^ 2) := by
      rw [h_step_9326, map_pow]
      refine pow_le_pow_left' (le_trans ?_ hom) 2
      rw [map_mul, map_mul (w) (b * h)]
      exact mul_le_mul' le_rfl aux_sym_5952
    refine lt_of_le_of_lt ?_ (lt_of_valuation_derivation_lem_52 D u w δ hn h0 aux_sym_5944 hR)
    rw [prod_eq_of_valuation_lem_5]
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hX 7)) 7

theorem eq_of_valuation_lem_355 (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) :
    aux_sym_344 w u (Y / u 0) = w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) ^ 7 := by
  unfold aux_sym_344
  rw [Fin.prod_univ_four]
  congr 2
  ring

theorem lt_of_valuation_lem_46 (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) (R : Γ)
    (hX : aux_sym_344 w u (X / u 0) < R) (hY : aux_sym_344 w u (Y / u 0) < R) : aux_sym_344 w u ((X + Y) / u 0) < R := by
  have key : ∀ Z, aux_sym_344 w u (Z / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w Z ^ 7) ^ 7 := by
    intro Z
    unfold aux_sym_344
    congr 1
    rw [← map_pow, ← map_mul]
    congr 1
    ring
  rw [key] at hX hY ⊢
  rcases le_total (w X) (w Y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' ((w.map_add X Y).trans (max_le h le_rfl)) 7)) 7) hY
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' ((w.map_add X Y).trans (max_le le_rfl h)) 7)) 7) hX

theorem lt_of_valuation_lem_34 (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) (c R : Γ)
    (hY : w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) ≤ c) (hc : c ^ 7 < R) :
    aux_sym_344 w u (Y / u 0) < R := by
  rw [eq_of_valuation_lem_355]
  exact lt_of_le_of_lt (pow_le_pow_left' hY 7) hc

theorem lt_of_valuation_lem_12 (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) (c R : Γ)
    (hY : w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) < c) (hc : c ^ 7 ≤ R) :
    aux_sym_344 w u (Y / u 0) < R := by
  rw [eq_of_valuation_lem_355]
  exact lt_of_lt_of_le (pow_lt_pow_left₀ hY zero_le (by norm_num)) hc

theorem le_of_valuation_lem_193 (w : Valuation F Γ) (V W M : F) (c : Γ) (e : V = W * M) (hW : w W ≤ 1)
    (hM : w M ≤ c) : w V ≤ c := by
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' hW).trans hM

theorem lt_of_valuation_lem_168 (w : Valuation F Γ) (V W M K : F) (c : Γ) (e : V = W * M * K)
    (hW : w W ≤ 1) (hM : w M < c) (hK : 0 < w K) : w V < c * w K := by
  rw [e, map_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (mul_le_of_le_one_left' hW) le_rfl)
    (mul_lt_mul_of_pos_right hM hK)

theorem le_of_valuation_lem_227 (w : Valuation F Γ) (q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2) (V g N : F)
    (e : V = q g ^ 7 * N) : w V ≤ w (g ^ 14 * N) := by
  rw [e, map_mul, map_mul, map_pow, map_pow, show 14 = 2 * 7 from rfl, pow_mul]
  exact mul_le_mul' (pow_le_pow_left' (hq g) 7) le_rfl

theorem lt_of_valuation_derivation_lem_37 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (hF : AuxStruct248 w δ q) (hN : aux_sym_7087 D w u) (h0 : w (u 0) = aux_sym_4 w u) (h1 : w (u 1) = aux_sym_4 w u)
    (aux_sym_5944 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u = aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u) (hR : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    aux_sym_344 w u ((b * aux_sym_165 D (u 0 / u 1) * (aux_sym_165 D b - 2 * aux_sym_165 D U - aux_sym_165 D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (aux_sym_198 D δ q b h - aux_sym_4775 D δ b h ^ 2) + h * aux_sym_165 D b * (aux_sym_165 D h - aux_sym_165 D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2 / u 0) < aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have aux_sym_6544 := hu.ne 2
  have aux_sym_1186 := hu.ne 3
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  obtain ⟨h_step_13426, hb1, h_step_52102⟩ := hN
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.2 (hw hx)
  have h_step_43518 : w (u 3) ≤ w (u 0) :=
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)).trans_eq h0.symm
  have h_step_4884 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) + -u 3 := by linear_combination hsum
    have h' : w (-(u 0 + u 1)) < w (-u 3) := by
      rw [Valuation.map_neg, Valuation.map_neg]
      exact h_step_52102
    rw [e, Valuation.map_add_eq_of_lt_right w h', Valuation.map_neg]
  have h_step_10713 : w (u 2 / u 3) = 1 := by rw [map_div₀, h_step_4884, div_self (hw aux_sym_1186)]
  have h_step_15037 : w (u 0 / u 1) = 1 := by rw [map_div₀, h0, ← h1, div_self (hw n1)]
  have aux_sym_570 : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, ← h1, div_self (hw n1)]
  have h_step_54459 : w (u 3 / u 0) ≤ 1 := by
    rw [map_div₀]
    exact (div_le_one₀ (hpos n0)).2 h_step_43518
  have h_step_45780 : w ((u 0 + u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (hpos aux_sym_1186)).2 h_step_52102
  have h_step_33758 : w ((u 0 + u 1) / u 0) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (hpos n0)).2 (hb1.trans_eq (h1.trans h0.symm))
  have aux_sym_9191 : w b < 1 := hb ▸ h_step_45780
  have aux_sym_1808 : w h < 1 := by
    rw [hH, neg_div, Valuation.map_neg, map_div₀]
    exact (div_lt_one₀ (hpos n1)).2 hb1
  have h_step_36949 : w ((1 + b)⁻¹) = 1 := by rw [map_inv₀, Valuation.map_one_add_of_lt w aux_sym_9191, inv_one]
  have h_step_49955 : w ((1 + h)⁻¹) = 1 := by rw [map_inv₀, Valuation.map_one_add_of_lt w aux_sym_1808, inv_one]
  have aux_sym_2416 : w (2 : F) ≤ 1 := by
    have := w.map_add 1 1
    rwa [map_one, max_self, one_add_one_eq_two] at this
  have aux_sym_989 : b ≠ 0 := by
    rw [hb]
    exact div_ne_zero hs0 aux_sym_1186
  have h_step_23455 : U ≠ 0 := by
    rw [hU]
    exact div_ne_zero (neg_ne_zero.2 n1) aux_sym_1186
  have aux_sym_8602 : h ≠ 0 := by
    rw [hH]
    exact div_ne_zero (neg_ne_zero.2 hs0) n1
  have h1b : 1 + b ≠ 0 := fun e => by
    have := h_step_36949
    rw [e, inv_zero, map_zero] at this
    exact zero_ne_one this
  have h_step_13140 : 1 + h ≠ 0 := fun e => by
    have := h_step_49955
    rw [e, inv_zero, map_zero] at this
    exact zero_ne_one this
  have h_step_46571 : D b = -(u 2 / u 3) * aux_sym_165 D (u 2 / u 3) := by
    have e : b = -(u 2 / u 3) - 1 := by
      rw [hb]
      field_simp
      linear_combination hsum
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold aux_sym_165
    field_simp
  have h_step_39816 : D h = -(u 0 / u 1) * aux_sym_165 D (u 0 / u 1) := by
    have e : h = -(u 0 / u 1) - 1 := by
      rw [hH]
      field_simp
      ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold aux_sym_165
    field_simp
  have hUo : aux_sym_165 D U = aux_sym_165 D (u 1 / u 3) := by
    simp only [aux_sym_165, hU, neg_div, map_neg, div_neg, neg_neg]
  have h_step_53628 : ∀ g k : F, g ≠ 0 → k ≠ 0 → aux_sym_165 D (g / k) = aux_sym_165 D g - aux_sym_165 D k := by
    intro g k hg hk
    simp only [aux_sym_165, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have h_step_28942 : aux_sym_165 D h - aux_sym_165 D b = -aux_sym_165 D (u 1 / u 3) := by
    have e : h = b / U := by
      rw [hH, hb, hU]
      field_simp
    rw [e, h_step_53628 b U aux_sym_989 h_step_23455, hUo]
    ring
  have aux_sym_4336 : aux_sym_198 D δ q b h - aux_sym_4775 D δ b h ^ 2 =
      q b / b ^ 2 * aux_sym_165 D h ^ 2 + q h / h ^ 2 * aux_sym_165 D b ^ 2 + aux_sym_165 D b * aux_sym_165 D h := by
    unfold aux_sym_198
    ring
  have h_step_55938 : aux_sym_165 D b = -(u 2 / u 3) * aux_sym_165 D (u 2 / u 3) / b := by
    rw [show aux_sym_165 D b = D b / b from rfl, h_step_46571]
  have h_step_35954 : aux_sym_165 D h = -(u 0 / u 1) * aux_sym_165 D (u 0 / u 1) / h := by
    rw [show aux_sym_165 D h = D h / h from rfl, h_step_39816]
  rw [aux_sym_4336, h_step_28942, hUo, h_step_55938, h_step_35954]
  have h_step_4317 : w (u 2 / u 0) ≤ 1 := by
    rw [map_div₀, h_step_4884]
    exact (div_le_one₀ (hpos n0)).2 h_step_43518
  have hp : ∀ i j, aux_sym_5167.aux_sym_6426.pp D w u i j = w (u i * u j * aux_sym_165 D (u i / u j) ^ 7 / u 0 ^ 2) := by
    intro i j
    unfold aux_sym_5167.aux_sym_6426.pp
    rw [← h0, map_div₀, map_pow]
  have h_step_40697 : w (u 0 * u 1 * aux_sym_165 D (u 0 / u 1) ^ 7 / u 0 ^ 2) ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
    rw [← hp]
    exact le_max_left _ _
  have h_step_19831 : w (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
    rw [← hp]
    exact le_max_right _ _
  have h_step_3481 : w (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
    rw [← hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have h_step_54135 := h_step_40697.trans_lt h_step_13426
  have h_step_39960 := h_step_19831.trans_lt h_step_13426
  have h_step_20981 : 0 < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := lt_of_le_of_lt zero_le h_step_13426
  have aux_sym_10234 : (aux_sym_5167.aux_sym_6426.aux_sym_6 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u) ^ 7 < aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
    have hle : (aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
      rw [aux_sym_5944]
      exact le_max_of_le_left (le_max_left _ _)
    rcases eq_or_ne (aux_sym_5167.aux_sym_6426.aux_sym_6 D w u) 0 with e | e
    · rw [e, mul_zero, zero_pow (by norm_num)]
      exact zero_lt_iff.2 hR
    · exact lt_of_lt_of_le (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right h_step_13426 (zero_lt_iff.2 e))
        zero_le (by norm_num)) hle
  have aux_sym_9897 : aux_sym_43 w u = w (u 3) / w (u 0) := by
    unfold aux_sym_43
    rw [h1, ← h0, max_self, h_step_4884, max_self, min_eq_right h_step_43518]
  obtain ⟨aux_sym_5105, h_step_47465⟩ : ∃ aux_sym_5105 : F, aux_sym_5105 = ((u 0 + u 1) / u 0) ^ 7 / (u 3 / u 0) ^ 5 := ⟨_, rfl⟩
  have hz2 : (aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * w aux_sym_5105) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
    have hle : ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7 ≤
        aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
      rw [aux_sym_5944]
      exact le_max_of_le_left (le_max_right _ _)
    have e : (w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5 =
        aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * w aux_sym_5105 := by
      rw [aux_sym_9897, ← h0, h_step_47465, sq]
      simp only [div_eq_mul_inv, map_mul, map_pow, map_inv₀]
      ac_rfl
    rwa [e] at hle
  have hK1 : w aux_sym_5105 ≤ 1 := by
    rw [h_step_47465, show ((u 0 + u 1) / u 0) ^ 7 / (u 3 / u 0) ^ 5 =
      ((u 0 + u 1) / u 3) ^ 5 * ((u 0 + u 1) / u 0) ^ 2 by field_simp, map_mul, map_pow,
      map_pow]
    exact mul_le_one' (pow_le_one₀ zero_le h_step_45780.le) (pow_le_one₀ zero_le h_step_33758.le)
  have hK0 : 0 < w aux_sym_5105 := by
    rw [h_step_47465]
    exact hpos (div_ne_zero (pow_ne_zero _ (div_ne_zero hs0 n0))
      (pow_ne_zero _ (div_ne_zero aux_sym_1186 n0)))
  suffices hS : aux_sym_344 w u ((-(u 2 / u 3) * aux_sym_165 D (u 2 / u 3) * aux_sym_165 D (u 0 / u 1) * (1 + b)⁻¹ ^ 2
      + -(2 * b * aux_sym_165 D (u 0 / u 1) * aux_sym_165 D (u 1 / u 3)) * (1 + b)⁻¹ ^ 2
      + -(b * aux_sym_165 D (u 0 / u 1) ^ 2) * (1 + b)⁻¹ ^ 2
      + q b * (u 0 / u 1) ^ 2 * aux_sym_165 D (u 0 / u 1) ^ 2 * (1 + h)⁻¹ ^ 2 * (1 + b)⁻¹ ^ 2
      + q h * (u 2 / u 3) ^ 2 * aux_sym_165 D (u 2 / u 3) ^ 2 * (1 + h)⁻¹ ^ 2 * (1 + b)⁻¹ ^ 2
      + b * h * (u 2 / u 3) * (u 0 / u 1) * aux_sym_165 D (u 2 / u 3) * aux_sym_165 D (u 0 / u 1) * (1 + h)⁻¹ ^ 2
        * (1 + b)⁻¹ ^ 2
      + b * h * (u 2 / u 3) * aux_sym_165 D (u 2 / u 3) * aux_sym_165 D (u 1 / u 3) * (1 + h)⁻¹ ^ 2
        * (1 + b)⁻¹ ^ 2) / u 0) < aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u by
    convert hS using 3
    field_simp
    ring
  generalize (1 + b)⁻¹ = aux_sym_3044 at h_step_36949 ⊢
  generalize (1 + h)⁻¹ = ch at h_step_49955 ⊢
  generalize aux_sym_165 D (u 0 / u 1) = h_step_10718 at h_step_40697 h_step_54135 ⊢
  generalize aux_sym_165 D (u 2 / u 3) = h_step_23632 at h_step_19831 h_step_39960 ⊢
  generalize aux_sym_165 D (u 1 / u 3) = aux_sym_10586 at h_step_3481 ⊢
  subst hb hH
  refine lt_of_valuation_lem_46 w u _ _ _ (lt_of_valuation_lem_46 w u _ _ _ (lt_of_valuation_lem_46 w u _ _ _
    (lt_of_valuation_lem_46 w u _ _ _ (lt_of_valuation_lem_46 w u _ _ _
      (lt_of_valuation_lem_46 w u _ _ _ ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · refine lt_of_valuation_lem_34 w u _ _ _ (le_of_valuation_lem_193 w _
      (-((u 2 / u 3) ^ 7 * aux_sym_3044 ^ 14 * (u 1 / u 0) * (u 2 / u 0) * (u 3 / u 0)))
      (u 0 * u 1 * h_step_10718 ^ 7 / u 0 ^ 2 * (u 2 * u 3 * h_step_23632 ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_) aux_sym_10234
    · field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_step_10713, h_step_36949, aux_sym_570, one_pow, one_mul, mul_one]
      exact mul_le_one' h_step_4317 h_step_54459
    · rw [map_mul]
      exact mul_le_mul' h_step_40697 h_step_19831
  · refine lt_of_valuation_lem_12 w u _ _ _ (lt_of_valuation_lem_168 w _
      (-(2 ^ 7 * aux_sym_3044 ^ 14 * (u 2 / u 3) ^ 2 * (u 3 / u 0)))
      (u 0 * u 1 * h_step_10718 ^ 7 / u 0 ^ 2 * (u 1 * u 3 * aux_sym_10586 ^ 7 / u 0 ^ 2)) aux_sym_5105 _ ?_ ?_ ?_ hK0) hz2
    · rw [h_step_47465]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_step_10713, h_step_36949, one_pow, mul_one]
      exact mul_le_one' (pow_le_one₀ zero_le aux_sym_2416) h_step_54459
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_step_3481) (mul_lt_mul_of_pos_right h_step_54135 h_step_20981)
  · refine lt_of_valuation_lem_12 w u _ _ _ (lt_of_valuation_lem_168 w _
      (-(aux_sym_3044 ^ 14 * (u 2 / u 3) ^ 2 * (u 3 / u 0) ^ 2))
      (u 0 * u 1 * h_step_10718 ^ 7 / u 0 ^ 2 * (u 0 * u 1 * h_step_10718 ^ 7 / u 0 ^ 2)) aux_sym_5105 _ ?_ ?_ ?_ hK0) hz2
    · rw [h_step_47465]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_step_10713, h_step_36949, one_pow, one_mul, mul_one]
      exact pow_le_one₀ zero_le h_step_54459
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_step_54135.le) (mul_lt_mul_of_pos_right h_step_54135 h_step_20981)
  · refine lt_of_valuation_lem_12 w u _ _ _ (lt_of_le_of_lt (le_of_valuation_lem_227 w q hF.bound _ ((u 0 + u 1) / u 3)
      ((u 0 / u 1) ^ 14 * h_step_10718 ^ 14 * ch ^ 14 * aux_sym_3044 ^ 14 * (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) ?_)
      (lt_of_valuation_lem_168 w _ ((u 0 / u 1) ^ 14 * ch ^ 14 * aux_sym_3044 ^ 14 * (u 2 / u 3) ^ 2 * aux_sym_5105)
      (u 0 * u 1 * h_step_10718 ^ 7 / u 0 ^ 2 * (u 0 * u 1 * h_step_10718 ^ 7 / u 0 ^ 2)) aux_sym_5105 _ ?_ ?_ ?_ hK0)) hz2
    · ring
    · rw [h_step_47465]
      field_simp
    · simp only [map_mul, map_pow, h_step_15037, h_step_10713, h_step_36949, h_step_49955, one_pow, one_mul]
      exact hK1
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_step_54135.le) (mul_lt_mul_of_pos_right h_step_54135 h_step_20981)
  · refine lt_of_valuation_lem_34 w u _ _ _ (le_trans (le_of_valuation_lem_227 w q hF.bound _ (-(u 0 + u 1) / u 1)
      ((u 2 / u 3) ^ 14 * h_step_23632 ^ 14 * ch ^ 14 * aux_sym_3044 ^ 14 * (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) ?_)
      (le_of_valuation_lem_193 w _ ((u 2 / u 3) ^ 14 * ch ^ 14 * aux_sym_3044 ^ 14 * ((u 0 + u 1) / u 0) ^ 14
        * (u 0 / u 1) ^ 12)
      (u 2 * u 3 * h_step_23632 ^ 7 / u 0 ^ 2 * (u 2 * u 3 * h_step_23632 ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_)) aux_sym_10234
    · ring
    · field_simp
    · simp only [map_mul, map_pow, h_step_15037, h_step_10713, h_step_36949, h_step_49955, one_pow, one_mul, mul_one]
      exact pow_le_one₀ zero_le h_step_33758.le
    · rw [map_mul]
      exact mul_le_mul' h_step_19831 h_step_19831
  · refine lt_of_valuation_lem_34 w u _ _ _ (le_of_valuation_lem_193 w _
      (-((u 2 / u 3) ^ 8 * (u 0 / u 1) ^ 13 * ch ^ 14 * aux_sym_3044 ^ 14 * ((u 0 + u 1) / u 3) ^ 5
        * ((u 0 + u 1) / u 0) ^ 9))
      (u 0 * u 1 * h_step_10718 ^ 7 / u 0 ^ 2 * (u 2 * u 3 * h_step_23632 ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_) aux_sym_10234
    · field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_step_15037, h_step_10713, h_step_36949, h_step_49955, one_pow, one_mul]
      exact mul_le_one' (pow_le_one₀ zero_le h_step_45780.le) (pow_le_one₀ zero_le h_step_33758.le)
    · rw [map_mul]
      exact mul_le_mul' h_step_40697 h_step_19831
  · refine lt_of_valuation_lem_12 w u _ _ _ (lt_of_valuation_lem_168 w _
      (-((u 2 / u 3) ^ 8 * (u 0 / u 1) ^ 6 * ch ^ 14 * aux_sym_3044 ^ 14 * ((u 0 + u 1) / u 3)
        * ((u 0 + u 1) / u 0) ^ 6))
      (u 2 * u 3 * h_step_23632 ^ 7 / u 0 ^ 2 * (u 1 * u 3 * aux_sym_10586 ^ 7 / u 0 ^ 2)) aux_sym_5105 _ ?_ ?_ ?_ hK0) hz2
    · rw [h_step_47465]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_step_15037, h_step_10713, h_step_36949, h_step_49955, one_pow, one_mul]
      exact mul_le_one' h_step_45780.le (pow_le_one₀ zero_le h_step_33758.le)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_step_3481) (mul_lt_mul_of_pos_right h_step_39960 h_step_20981)

theorem lt_of_valuation_lem_144 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (c x R : Γ)
    (hR : R ≠ 0) (hx : (c * x ^ 14) ^ 7 ≤ R) : (c * (w 2 * x ^ 2) ^ 7) ^ 7 < R := by
  have e : (c * (w 2 * x ^ 2) ^ 7) ^ 7 = w 2 ^ 49 * (c * x ^ 14) ^ 7 := by
    rw [mul_pow (w 2), ← pow_mul, mul_left_comm, mul_pow (w 2 ^ 7), ← pow_mul]
  rw [e]
  by_cases hy : (c * x ^ 14) ^ 7 = 0
  · rw [hy, mul_zero]
    exact zero_lt_iff.2 hR
  · exact lt_of_lt_of_le
      (mul_lt_of_lt_one_left (zero_lt_iff.2 hy) (pow_lt_one₀ zero_le h2 (by norm_num))) hx

theorem le_of_valuation_lem_277 {F : Type} [Field F] (w : Valuation F Γ) (a x y z : F) (m : Γ)
    (e : a = x + y + z) (hx : w x ≤ m) (hy : w y ≤ m) (hz : w z ≤ m) : w a ≤ m := by
  rw [e]
  exact w.map_add_le (w.map_add_le hx hy) hz

theorem eq_of_valuation_lem_161 {F : Type} [Field F] (w : Valuation F Γ) (X Y Z : F) (n : ℕ)
    (aux_sym_5944 : w Z = 1) (e : X = Y * Z ^ n) : w X = w Y := by
  rw [e, map_mul, map_pow, aux_sym_5944, one_pow, mul_one]

theorem prod_of_valuation_derivation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hN : aux_sym_7087 D w u) (h0 : w (u 0) = aux_sym_4 w u)
    (h1 : w (u 1) = aux_sym_4 w u)
    (aux_sym_5944 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u = aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u) (hR : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    (w ((∏ i, u i) ^ 2 / u 0 ^ 8) *
      (w 2 * w b ^ 2 * max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
        (max (size D w δ (-1) b) (max (w (aux_sym_4775 D δ b (1 + h))) (w (aux_sym_165 D b)))) ^ 2) ^ 7) ^ 7 <
      aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
  obtain ⟨hmul, hanti, aux_sym_3753, hshift, -⟩ := ne_zero_of_valuation_derivation_lem_19 D w δ hA
  have hN' := hN
  obtain ⟨hnn, h_step_11885, h_step_16930⟩ := hN'
  have hu0 : u 0 ≠ 0 := hu.ne 0
  have hu1 : u 1 ≠ 0 := hu.ne 1
  have hu2 : u 2 ≠ 0 := hu.ne 2
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have hs : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hpos : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) - u 3 := by linear_combination hsum
    rw [e, Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])]
  have hle : ∀ i, w (u i / u 0) ≤ 1 := by
    intro i
    rw [map_div₀, div_le_one₀ (hpos _ hu0), h0]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have h_step_42554 : w (u 1 / u 0) = 1 := by
    rw [map_div₀, h0, h1, div_self (h0 ▸ (Valuation.ne_zero_iff w).2 hu0)]
  have h32 : w (u 2 / u 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 hu3)]
  have hb1 : w b < 1 := by
    rw [hb, map_div₀, div_lt_one₀ (hpos _ hu3)]
    exact h_step_16930
  have h_step_23650 : w h < 1 := by
    rw [hH, map_div₀, Valuation.map_neg, div_lt_one₀ (hpos _ hu1)]
    exact h_step_11885
  have h_step_8747 : b ≠ 0 := by rw [hb]; exact div_ne_zero hs hu3
  have hUne : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 hu1) hu3
  have h_step_34578 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hs) hu1
  have h_step_24460 : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; try ring
  have h_step_13140 : 1 + h ≠ 0 := by rw [h_step_24460]; exact neg_ne_zero.2 (div_ne_zero hu0 hu1)
  have h_step_5851 : b = h * U := by rw [hb, hH, hU]; field_simp; try ring
  set j := aux_sym_4775 D δ (u 1 / u 3) b with hj
  set m := max (w j) (w (aux_sym_165 D b)) with hm
  have h_step_51704 : aux_sym_4775 D δ b b = 0 := by simp [aux_sym_5167.aux_sym_6426.aux_sym_4775, aux_sym_5167.AuxNs3564.symbol]
  have hm1 : w (aux_sym_4775 D δ (-1) b) ≤ w (aux_sym_165 D b) := by
    rw [hanti, Valuation.map_neg]
    exact (aux_sym_3753 b).2
  have h_step_18426 : w (aux_sym_4775 D δ U b) ≤ m := by
    have e : U = u 1 / u 3 * (-1) := by rw [hU]; ring
    have hx := hmul (u 1 / u 3) (-1) b (div_ne_zero hu1 hu3) (by norm_num) h_step_8747
    rw [← e] at hx
    exact le_of_valuation_lem_277 w _ j (aux_sym_4775 D δ (-1) b) _ m (by ring) (le_max_left _ _)
      (hm1.trans (le_max_right _ _)) (hx.trans (le_max_right _ _))
  have h_step_52762 : w (aux_sym_4775 D δ b h) ≤ m := by
    have hx := hmul h U b h_step_34578 hUne h_step_8747
    rw [← h_step_5851] at hx
    rw [hanti, Valuation.map_neg]
    refine le_of_valuation_lem_277 w _ (aux_sym_4775 D δ b b) (-aux_sym_4775 D δ U b)
      (-(aux_sym_4775 D δ b b - aux_sym_4775 D δ h b - aux_sym_4775 D δ U b))
      m (by ring) (by rw [h_step_51704, map_zero]; exact zero_le) (by rw [Valuation.map_neg]; exact h_step_18426)
      (by rw [Valuation.map_neg]; exact hx.trans (le_max_right _ _))
  have h_step_28054 : w (aux_sym_4775 D δ b (1 + h)) ≤ m := by
    have hx := hshift b h h_step_8747 h_step_34578 h_step_13140
    rw [max_eq_left h_step_23650.le, one_mul] at hx
    have e : w (aux_sym_4775 D δ b (1 + h)) = w ((1 + h) * aux_sym_4775 D δ b (1 + h)) := by
      rw [map_mul, Valuation.map_one_add_of_lt w h_step_23650, one_mul]
    rw [e]
    refine le_of_valuation_lem_277 w _ (h * aux_sym_4775 D δ b h) ((1 + h) * aux_sym_4775 D δ b (1 + h) - h * aux_sym_4775 D δ b h) 0 m
      (by ring) ?_ (hx.trans (le_max_right _ _)) (by rw [map_zero]; exact zero_le)
    rw [map_mul]
    exact (mul_le_of_le_one_left' h_step_23650.le).trans h_step_52762
  have h_step_55547 : w (aux_sym_4775 D δ (u 0 / u 1) b) ≤ m := by
    have e : u 0 / u 1 = -1 * (1 + h) := by rw [h_step_24460]; ring
    have hx := hmul (-1) (1 + h) b (by norm_num) h_step_13140 h_step_8747
    rw [← e] at hx
    refine le_of_valuation_lem_277 w _ (aux_sym_4775 D δ (-1) b) (aux_sym_4775 D δ (1 + h) b) _ m (by ring)
      (hm1.trans (le_max_right _ _)) ?_ (hx.trans (le_max_right _ _))
    rw [hanti, Valuation.map_neg]
    exact h_step_28054
  set Y := max (max (w (b * j)) (w (aux_sym_165 D (u 2 / u 3))))
    (max (w (b * aux_sym_165 D U)) (w (aux_sym_165 D (u 0 / u 1)))) with hY
  have h_step_46001 : b = -(u 2 / u 3) - 1 := by rw [hb]; field_simp; linear_combination hsum
  have h_step_27228 : w (b * aux_sym_165 D b) = w (aux_sym_165 D (u 2 / u 3)) := by
    have e1 : b * aux_sym_165 D b = -D (u 2 / u 3) := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_165
      rw [mul_div_cancel₀ _ h_step_8747]
      rw [h_step_46001, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero]
    have e2 : aux_sym_165 D (u 2 / u 3) * (u 2 / u 3) = D (u 2 / u 3) := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_165
      field_simp
    rw [e1, Valuation.map_neg, ← e2, map_mul, h32, mul_one]
  have h_step_50965 : ∀ x, x ≤ m → w b * x ≤ Y := by
    intro x hx
    refine (mul_le_mul_right hx (w b)).trans ?_
    rw [hm, Monotone.map_max (fun _ _ h => mul_le_mul_right h (w b)), ← map_mul, ← map_mul,
      h_step_27228]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
  have h_step_30176 : w b * w (aux_sym_165 D U) ≤ Y := by
    rw [← map_mul]
    exact le_max_of_le_right (le_max_left _ _)
  have h_step_9647 : w b * w (aux_sym_165 D (u 0 / u 1)) ≤ Y :=
    (mul_le_of_le_one_left' hb1.le).trans (le_max_of_le_right (le_max_right _ _))
  have h_step_19359 : w b * w (aux_sym_165 D (-1 : F)) ≤ Y := by
    have : aux_sym_165 D (-1 : F) = 0 := by simp [aux_sym_5167.aux_sym_6426.aux_sym_165]
    rw [this, map_zero, mul_zero]
    exact zero_le
  have h_step_54988 : ∀ x y : Γ, w b * max x y = max (w b * x) (w b * y) :=
    fun x y => Monotone.map_max (fun _ _ h => mul_le_mul_right h (w b))
  set M := max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
    (max (size D w δ (-1) b) (max (w (aux_sym_4775 D δ b (1 + h))) (w (aux_sym_165 D b)))) with h_step_20107
  have hM : w b * M ≤ Y := by
    rw [h_step_20107]
    simp only [aux_sym_5167.aux_sym_6426.size, h_step_54988, max_le_iff]
    and_intros
    all_goals first
      | exact h_step_50965 _ ‹_›
      | exact h_step_30176
      | exact h_step_9647
      | exact h_step_19359
      | exact h_step_50965 _ (le_max_right _ _)
      | exact h_step_50965 _ (hm1.trans (le_max_right _ _))
  set c := w ((∏ i, u i) ^ 2 / u 0 ^ 8) with hc
  have hpp : ∀ i k, aux_sym_5167.aux_sym_6426.pp D w u i k = w (u i * u k * aux_sym_165 D (u i / u k) ^ 7 / u 0 ^ 2) := by
    intro i k
    rw [aux_sym_5167.aux_sym_6426.pp, map_div₀, map_pow, h0]
  have hpn : ∀ i k, aux_sym_5167.aux_sym_6426.pp D w u i k ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := fun i k =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2)
      (Finset.mem_univ (i, k))
  have hA' : (c * w (b * j) ^ 14) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
    have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u =
        w ((∏ i, u i) * aux_sym_5167.aux_sym_6426.aux_sym_8883 D δ u ^ 7 * u 0 ^ 3) := by
      rw [aux_sym_5167.aux_sym_6426.aux_sym_6248, ite_cond_eq_true _ _ (eq_true hN), ← h0]
      simp only [map_mul, map_pow]
    have e : c * w (b * j) ^ 14 = aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u ^ 2 := by
      rw [hjs, hc, ← map_pow, ← map_mul, ← map_pow]
      refine eq_of_valuation_lem_161 w _ _ (u 1 / u 0) 14 h_step_42554 ?_
      rw [aux_sym_5167.aux_sym_6426.aux_sym_8883, ← hb, ← hj, hb]
      field_simp
      try ring
    rw [e, ← pow_mul, aux_sym_5944, aux_sym_5167.aux_sym_6426.aux_sym_5278]
    exact le_max_of_le_right (le_max_right _ _)
  have hB' : (c * w (aux_sym_165 D (u 2 / u 3)) ^ 14) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
    have e : c * w (aux_sym_165 D (u 2 / u 3)) ^ 14 = aux_sym_5167.aux_sym_6426.pp D w u 2 3 ^ 2 := by
      rw [hpp, hc, ← map_pow, ← map_mul, ← map_pow]
      refine eq_of_valuation_lem_161 w _ _ (u 1 / u 0) 2 h_step_42554 ?_
      rw [Fin.prod_univ_four]
      field_simp
      try ring
    have hp : aux_sym_5167.aux_sym_6426.pp D w u 2 3 ^ 2 ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
      have h_step_48525 : aux_sym_5167.aux_sym_6426.pp D w u 2 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := le_max_right _ _
      rw [sq]
      exact mul_le_mul' (h_step_48525.trans hnn.le) h_step_48525
    rw [e, aux_sym_5944, aux_sym_5167.aux_sym_6426.aux_sym_5278]
    exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left' hp 7))
  have hD' : (c * w (aux_sym_165 D (u 0 / u 1)) ^ 14) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
    have e : c * w (aux_sym_165 D (u 0 / u 1)) ^ 14 ≤ aux_sym_5167.aux_sym_6426.pp D w u 0 1 ^ 2 := by
      rw [hpp, hc, ← map_pow, ← map_mul, ← map_pow]
      have e' : (∏ i, u i) ^ 2 / u 0 ^ 8 * aux_sym_165 D (u 0 / u 1) ^ 14 =
          (u 0 * u 1 * aux_sym_165 D (u 0 / u 1) ^ 7 / u 0 ^ 2) ^ 2 *
            ((u 2 / u 0) ^ 2 * (u 3 / u 0) ^ 2) := by
        rw [Fin.prod_univ_four]
        field_simp
        try ring
      rw [e', map_mul]
      refine mul_le_of_le_one_right' ?_
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_right' (pow_le_one' (hle 3) 2)).trans (pow_le_one' (hle 2) 2)
    have hp : aux_sym_5167.aux_sym_6426.pp D w u 0 1 ^ 2 ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
      have h_step_48525 : aux_sym_5167.aux_sym_6426.pp D w u 0 1 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := le_max_left _ _
      rw [sq]
      exact mul_le_mul' (h_step_48525.trans hnn.le) h_step_48525
    rw [aux_sym_5944, aux_sym_5167.aux_sym_6426.aux_sym_5278]
    exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left' (e.trans hp) 7))
  have aux_sym_9897 : aux_sym_43 w u = w (u 3 / u 0) := by
    have hmax : max (w (u 0)) (w (u 1)) = aux_sym_4 w u := by rw [h0, h1, max_self]
    have h_step_5069 : w (u 3) ≤ aux_sym_4 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
    rw [aux_sym_5167.AuxNs3564.aux_sym_43, hmax, h23, max_self, min_eq_right h_step_5069, map_div₀, h0]
  have hC' : (c * w (b * aux_sym_165 D U) ^ 14) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
    have h_step_54317 : aux_sym_165 D U = aux_sym_165 D (u 1 / u 3) := by
      rw [hU, neg_div]
      unfold aux_sym_5167.aux_sym_6426.aux_sym_165
      rw [Derivation.map_neg, neg_div_neg_eq]
    have e1 : c * w (b * aux_sym_165 D U) ^ 14 ≤ w (((u 0 + u 1) / u 0) ^ 7 *
        (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 / (u 3 / u 0) ^ 5) := by
      rw [hc, ← map_pow, ← map_mul, h_step_54317]
      have e' : (∏ i, u i) ^ 2 / u 0 ^ 8 * (b * aux_sym_165 D (u 1 / u 3)) ^ 14 =
          ((u 0 + u 1) / u 0) ^ 7 * (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 /
            (u 3 / u 0) ^ 5 * ((u 2 / u 3) ^ 2 * b ^ 7) := by
        rw [Fin.prod_univ_four, hb]
        field_simp
        try ring
      rw [e', map_mul w _ ((u 2 / u 3) ^ 2 * b ^ 7), map_mul w ((u 2 / u 3) ^ 2),
        map_pow w (u 2 / u 3),
        h32, one_pow, one_mul, map_pow w b]
      exact mul_le_of_le_one_right' (pow_le_one' hb1.le 7)
    have e2 : w (((u 0 + u 1) / u 0) ^ 7 * (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 /
        (u 3 / u 0) ^ 5) ≤
          (w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5 := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_pow, ← hpp, aux_sym_9897, map_div₀ w (u 0 + u 1),
        h0]
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hpn 1 3) 2) _) _
    rw [aux_sym_5944, aux_sym_5167.aux_sym_6426.aux_sym_5278]
    exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' (e1.trans e2) 7))
  have hlt : ∀ x y : Γ, (c * (w 2 * x ^ 2) ^ 7) ^ 7 < aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u →
      (c * (w 2 * y ^ 2) ^ 7) ^ 7 < aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u →
      (c * (w 2 * max x y ^ 2) ^ 7) ^ 7 < aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
    intro x y hx hy
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy]; exact hy
    · rw [max_eq_left hxy]; exact hx
  calc (c * (w 2 * w b ^ 2 * M ^ 2) ^ 7) ^ 7 = (c * (w 2 * (w b * M) ^ 2) ^ 7) ^ 7 := by
        rw [mul_pow (w b) M, ← mul_assoc]
    _ ≤ (c * (w 2 * Y ^ 2) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
          (mul_le_mul_right (pow_le_pow_left' hM 2) _) 7) _) 7
    _ < aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
      rw [hY]
      exact hlt _ _ (hlt _ _ (lt_of_valuation_lem_144 w h2 c _ _ hR hA') (lt_of_valuation_lem_144 w h2 c _ _ hR hB'))
        (hlt _ _ (lt_of_valuation_lem_144 w h2 c _ _ hR hC') (lt_of_valuation_lem_144 w h2 c _ _ hR hD'))

theorem eq_of_derivation_lem_293 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : aux_sym_165 D (-x) = aux_sym_165 D x := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_774 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : aux_sym_198 D δ q g h = aux_sym_198 D δ q h g := by
  unfold aux_sym_198 aux_sym_4775 symbol
  ring

theorem eq_of_valuation_derivation_lem_210 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (aux_sym_4775 D δ g h) = w (aux_sym_4775 D δ h g) := by
  rw [show aux_sym_4775 D δ g h = -aux_sym_4775 D δ h g by unfold aux_sym_4775 symbol; ring, Valuation.map_neg]

theorem le_of_valuation_derivation_lem_423 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hF : AuxStruct248 w δ q) (hL : AuxNs263)
    (h0 : w (u 0) = aux_sym_4 w u) (h1 : w (u 1) = aux_sym_4 w u) (aux_sym_3145 : w (u 0 + u 1) < aux_sym_4 w u)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    w (aux_sym_260 D δ q (u ∘ swap 0 1) - aux_sym_260 D δ q u - aux_sym_165 D (u 2 / u 3) ^ 2
        - (h ^ 2 * (aux_sym_198 D δ q B h - aux_sym_4775 D δ B h ^ 2) + h * aux_sym_165 D B * (aux_sym_165 D h - aux_sym_165 D B)) / (1 + h) ^ 2
        - h ^ 2 * aux_sym_4775 D δ B h ^ 2 / (1 + h) ^ 2) ≤
      w 2 * max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (aux_sym_4775 D δ B (1 + h))) (w (aux_sym_165 D B)))) ^ 2 := by
  have hL' := hL K F D u hu w δ q h2 hA hF
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hoff : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hUne : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 hu1) hu3
  have h_step_3820 : B ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.2 hu2) hu3
  have h_step_34578 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hoff) hu1
  have h_step_19507 : u 0 / u 1 ≠ 0 := div_ne_zero hu0 hu1
  have h_step_13140 : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
  have h_step_2806 : 1 + h ≠ 0 := by rw [h_step_13140]; exact neg_ne_zero.2 h_step_19507
  have hA1 : u 0 / u 1 = -1 * (1 + h) := by rw [h_step_13140]; ring
  have h_step_43301 : -u 0 / u 3 = U * (u 0 / u 1) := by rw [hU]; field_simp
  have hw1 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hu1
  have h_step_36772 : w (1 + h) = 1 := by
    rw [h_step_13140, Valuation.map_neg, Valuation.map_div, h0, ← h1, div_self hw1]
  have h_step_16362 : w h ≤ 1 := by
    rw [hH, Valuation.map_div, Valuation.map_neg]
    exact div_le_one_of_le₀ (aux_sym_3145.trans_eq h1.symm).le zero_le
  have hom : aux_sym_165 D (u 2 / u 3) = aux_sym_165 D B := by rw [hB, neg_div, eq_of_derivation_lem_293]
  have h_step_703 : aux_sym_165 D (1 + h) = aux_sym_165 D (u 0 / u 1) := by rw [h_step_13140, eq_of_derivation_lem_293]
  have h_step_7629 : aux_sym_260 D δ q (u ∘ swap 0 1) = aux_sym_198 D δ q (-u 0 / u 3) B := by
    rw [hB]; unfold aux_sym_260; simp [Equiv.swap_apply_def]
  have h_step_21538 : aux_sym_260 D δ q u = aux_sym_198 D δ q U B := by rw [hU, hB]; rfl
  obtain ⟨e1, -, -, -⟩ := hL' U B (u 0 / u 1) hUne h_step_3820 h_step_19507
  obtain ⟨e2, aux_sym_7858, -, -⟩ := hL' (-1) B (1 + h) (neg_ne_zero.2 one_ne_zero) h_step_3820 h_step_2806
  obtain ⟨-, -, -, aux_sym_755⟩ := hL' B h 1 h_step_3820 h_step_34578 one_ne_zero
  have h_step_26975 := aux_sym_755 h_step_16362 h_step_36772
  set M := max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
    (max (size D w δ (-1) B) (max (w (aux_sym_4775 D δ B (1 + h))) (w (aux_sym_165 D B)))) with hM
  have hMU : size D w δ U B ≤ M := le_max_of_le_left (le_max_left _ _)
  have h_step_5088 : size D w δ (u 0 / u 1) B ≤ M := le_max_of_le_left (le_max_right _ _)
  have h_step_24035 : size D w δ (-1) B ≤ M := le_max_of_le_right (le_max_left _ _)
  have h_step_38990 : w (aux_sym_4775 D δ B (1 + h)) ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h_step_455 : w (aux_sym_165 D B) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h_step_4485 : size D w δ (1 + h) B ≤ M := by
    have h_step_6825 : w (aux_sym_165 D (u 0 / u 1)) ≤ M :=
      le_trans (by unfold size; exact le_max_of_le_right (le_max_left _ _)) h_step_5088
    unfold size
    rw [eq_of_valuation_derivation_lem_210, h_step_703]
    exact max_le h_step_38990 (max_le h_step_6825 h_step_455)
  have aux_sym_8407 : w (aux_sym_198 D δ q (U * (u 0 / u 1)) B - aux_sym_198 D δ q U B - aux_sym_198 D δ q (u 0 / u 1) B) ≤
      w 2 * M ^ 2 :=
    e1.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hMU h_step_5088) 2))
  have aux_sym_6691 : w (aux_sym_198 D δ q (-1 * (1 + h)) B - aux_sym_198 D δ q (-1) B - aux_sym_198 D δ q (1 + h) B) ≤
      w 2 * M ^ 2 :=
    e2.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le h_step_24035 h_step_4485) 2))
  have aux_sym_5404 : w (aux_sym_198 D δ q (-1) B - aux_sym_165 D B ^ 2) ≤ w 2 * M ^ 2 :=
    aux_sym_7858.trans (mul_le_mul' le_rfl (pow_le_pow_left' h_step_455 2))
  have aux_sym_9087 : w (((1 + h) ^ 2 * aux_sym_198 D δ q B (1 + h) - h ^ 2 * aux_sym_198 D δ q B h
      - h * aux_sym_165 D B * (aux_sym_165 D h - aux_sym_165 D B)) / (1 + h) ^ 2) ≤ w 2 * M ^ 2 := by
    rw [Valuation.map_div, map_pow, h_step_36772, one_pow, div_one]
    refine h_step_26975.trans ?_
    rw [mul_assoc, sq]
    exact mul_le_mul' le_rfl (mul_le_mul' (max_le h_step_38990 h_step_455) h_step_455)
  have hc : (1 + h) ^ 2 * aux_sym_198 D δ q B (1 + h) / (1 + h) ^ 2 = aux_sym_198 D δ q B (1 + h) := by
    field_simp
  rw [h_step_7629, h_step_43301, h_step_21538, hom]
  refine le_trans (le_of_eq (congrArg w ?_))
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w aux_sym_8407 aux_sym_6691) aux_sym_5404) aux_sym_9087)
  rw [← hA1, eq_of_derivation_lem_774 D δ q (1 + h) B]
  linear_combination (-1 : F) * hc

theorem aux_lt_lem_605 (a b c z : Γ) (hab : a ≤ c * b) (hc : c < 1) (hb : b ^ 7 ≤ z) (hz : z ≠ 0) :
    a ^ 7 < z := by
  by_cases aux_sym_989 : b = 0
  · have ha : a = 0 := le_antisymm (by simpa [aux_sym_989] using hab) zero_le
    rw [ha, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hz
  · have hlt : a < b := lt_of_le_of_lt hab (mul_lt_of_lt_one_left (zero_lt_iff.2 aux_sym_989) hc)
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hb

theorem le_of_valuation_lem_181 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (hy : y ≠ 0)
    (h : w x ≤ w y) : w (x / y) ≤ 1 := by
  rw [map_div₀]
  by_contra hc
  have hc' := not_le.1 hc
  have hy' : 0 < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  have := mul_lt_mul_of_pos_right hc' hy'
  rw [one_mul, div_mul_cancel₀ _ hy'.ne'] at this
  exact absurd h (not_le.2 this)

theorem le_of_valuation_derivation_lem_101 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hbc : b + c ≠ 0) (hB1 : w (-b / c - 1) = max (w (-b / c)) 1) :
    w (aux_sym_4775 D δ (-b / c) ((-b / c - 1) * (-a / c)⁻¹)) ≤
      max (w (aux_sym_4775 D δ (a / c) (b / c))) (max (w (aux_sym_165 D (a / c))) (w (aux_sym_165 D (b / c)))) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := ne_zero_of_valuation_derivation_lem_19 D w δ hA
  have hB0 : -b / c ≠ 0 := div_ne_zero (neg_ne_zero.2 hb) hc
  have h_step_23455 : -a / c ≠ 0 := div_ne_zero (neg_ne_zero.2 ha) hc
  have h_step_876 : -b / c - 1 ≠ 0 := by
    rw [div_sub_one hc]
    exact div_ne_zero (fun e => hbc (by linear_combination -e)) hc
  have h_step_46224 : -b / c ≠ 1 := fun e => h_step_876 (by rw [e, sub_self])
  have hac : a / c ≠ 0 := div_ne_zero ha hc
  have hbc' : b / c ≠ 0 := div_ne_zero hb hc
  have hom : aux_sym_165 D (-b / c) = aux_sym_165 D (b / c) := by
    rw [neg_div]
    unfold aux_sym_165
    rw [map_neg, neg_div_neg_eq]
  have aux_sym_9596 : w (aux_sym_165 D (-b / c)) ≤
      max (w (aux_sym_4775 D δ (a / c) (b / c))) (max (w (aux_sym_165 D (a / c))) (w (aux_sym_165 D (b / c)))) := by
    rw [hom]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h_step_7443 : w (aux_sym_165 D (a / c)) ≤
      max (w (aux_sym_4775 D δ (a / c) (b / c))) (max (w (aux_sym_165 D (a / c))) (w (aux_sym_165 D (b / c)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_19980 : w (aux_sym_4775 D δ (a / c) (b / c)) ≤
      max (w (aux_sym_4775 D δ (a / c) (b / c))) (max (w (aux_sym_165 D (a / c))) (w (aux_sym_165 D (b / c)))) :=
    le_max_left _ _
  have aux_sym_4153 : w (aux_sym_4775 D δ (-b / c - 1) (-b / c)) ≤
      max (w (aux_sym_4775 D δ (a / c) (b / c))) (max (w (aux_sym_165 D (a / c))) (w (aux_sym_165 D (b / c)))) := by
    have h_step_5302 := h5 (-b / c) hB0 h_step_46224
    rw [hB1] at h_step_5302
    have hpos : (0 : Γ) < max (w (-b / c)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [h2, Valuation.map_neg]
    exact (le_of_mul_le_mul_left h_step_5302 hpos).trans aux_sym_9596
  have aux_sym_2090 : w (aux_sym_4775 D δ 1 (-b / c)) ≤
      max (w (aux_sym_4775 D δ (a / c) (b / c))) (max (w (aux_sym_165 D (a / c))) (w (aux_sym_165 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).1.trans aux_sym_9596
  have aux_sym_8664 : w (aux_sym_4775 D δ (-1) (-b / c)) ≤
      max (w (aux_sym_4775 D δ (a / c) (b / c))) (max (w (aux_sym_165 D (a / c))) (w (aux_sym_165 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).2.trans aux_sym_9596
  have ha4 : w (aux_sym_4775 D δ (-1) (a / c)) ≤
      max (w (aux_sym_4775 D δ (a / c) (b / c))) (max (w (aux_sym_165 D (a / c))) (w (aux_sym_165 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).2.trans h_step_7443
  have h_step_47245 : w (aux_sym_4775 D δ (b / c) (a / c)) ≤
      max (w (aux_sym_4775 D δ (a / c) (b / c))) (max (w (aux_sym_165 D (a / c))) (w (aux_sym_165 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact h_step_19980
  have e1 := (h1 (-b / c - 1) (-a / c)⁻¹ (-b / c) h_step_876 (inv_ne_zero h_step_23455) hB0).trans aux_sym_9596
  have e2 := (h1 (-a / c)⁻¹ (-a / c) (-b / c) (inv_ne_zero h_step_23455) h_step_23455 hB0).trans aux_sym_9596
  have aux_sym_7858 := (h1 (-1) (a / c) (-b / c) (by norm_num) hac hB0).trans aux_sym_9596
  have aux_sym_755 := (h1 (-1) (b / c) (a / c) (by norm_num) hbc' hac).trans h_step_7443
  rw [inv_mul_cancel₀ h_step_23455] at e2
  rw [show -1 * (a / c) = -a / c by ring] at aux_sym_7858
  rw [show -1 * (b / c) = -b / c by ring] at aux_sym_755
  have key : aux_sym_4775 D δ (-b / c) ((-b / c - 1) * (-a / c)⁻¹) =
      -((aux_sym_4775 D δ ((-b / c - 1) * (-a / c)⁻¹) (-b / c) - aux_sym_4775 D δ (-b / c - 1) (-b / c)
          - aux_sym_4775 D δ (-a / c)⁻¹ (-b / c)) + aux_sym_4775 D δ (-b / c - 1) (-b / c)
        + (aux_sym_4775 D δ 1 (-b / c) - (aux_sym_4775 D δ 1 (-b / c) - aux_sym_4775 D δ (-a / c)⁻¹ (-b / c)
            - aux_sym_4775 D δ (-a / c) (-b / c))
          - ((aux_sym_4775 D δ (-a / c) (-b / c) - aux_sym_4775 D δ (-1) (-b / c) - aux_sym_4775 D δ (a / c) (-b / c))
            + aux_sym_4775 D δ (-1) (-b / c)
            - ((aux_sym_4775 D δ (-b / c) (a / c) - aux_sym_4775 D δ (-1) (a / c) - aux_sym_4775 D δ (b / c) (a / c))
              + aux_sym_4775 D δ (-1) (a / c) + aux_sym_4775 D δ (b / c) (a / c))))) := by
    rw [h2 (-b / c) ((-b / c - 1) * (-a / c)⁻¹), h2 (a / c) (-b / c)]
    ring
  rw [key, Valuation.map_neg]
  exact w.map_add_le (w.map_add_le e1 aux_sym_4153) (w.map_sub_le (w.map_sub_le aux_sym_2090 e2)
    (w.map_sub_le (w.map_add_le aux_sym_7858 aux_sym_8664) (w.map_add_le (w.map_add_le aux_sym_755 ha4) h_step_47245)))


theorem lt_of_valuation_derivation_lem_91 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (δ : F → F)
    (hA : aux_sym_49 2 w δ) (hn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) (hN : ¬ aux_sym_7087 D w u)
    (h0 : w (u 0) = aux_sym_4 w u) (h1 : w (u 1) = aux_sym_4 w u) (h2' : w (u 2) < aux_sym_4 w u)
    (h_step_54981 : w (u 3) < aux_sym_4 w u) (aux_sym_9897 : w (u 0 + u 1) = aux_sym_43 w u * aux_sym_4 w u)
    (aux_sym_5944 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u = aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u) (hR : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    aux_sym_344 w u (h ^ 2 * aux_sym_4775 D δ B h ^ 2 / (1 + h) ^ 2 / u 0) < aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have aux_sym_3145 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_step_55697 : aux_sym_4 w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 hu0
  have hm : max (w (u 2)) (w (u 3)) < aux_sym_4 w u := max_lt h2' h_step_54981
  have hsN : aux_sym_43 w u * aux_sym_4 w u = max (w (u 2)) (w (u 3)) := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_43
    rw [h0, h1, max_self, min_eq_right hm.le, div_mul_cancel₀ _ h_step_55697]
  have h_step_16362 : w h = aux_sym_43 w u := by
    rw [hH, map_div₀, Valuation.map_neg, aux_sym_9897, h1, mul_div_cancel_right₀ _ h_step_55697]
  have aux_sym_8602 : h ≠ 0 := by
    rw [hH]
    exact div_ne_zero (neg_ne_zero.2 aux_sym_3145) hu1
  have hs1 : w h < 1 := by
    rw [h_step_16362]
    by_contra hc
    have := mul_le_mul' (not_lt.1 hc) (le_refl (aux_sym_4 w u))
    rw [one_mul, hsN] at this
    exact absurd hm (not_lt.2 this)
  have h_step_13140 : w (1 + h) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rw [map_one]; exact hs1), map_one]
  have aux_sym_6184 : B - 1 = (u 0 + u 1) / u 3 := by
    rw [hB, div_sub_one hu3]
    congr 1
    linear_combination -hsum
  have hB1 : w (B - 1) = max (w B) 1 := by
    have h_step_26305 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
    apply mul_right_cancel₀ h_step_26305
    rw [aux_sym_6184, map_div₀, div_mul_cancel₀ _ h_step_26305, aux_sym_9897, hsN, ← max_mul_mul_right, one_mul, hB,
      map_div₀, Valuation.map_neg, div_mul_cancel₀ _ h_step_26305]
  have h_step_37174 : h = (B - 1) * U⁻¹ := by
    rw [aux_sym_6184, hH, hU, inv_div]
    field_simp
  have h_step_34372 : w (aux_sym_4775 D δ B h) ≤ max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) := by
    have := le_of_valuation_derivation_lem_101 D w δ hA (u 1) (u 2) (u 3) hu1 hu2 hu3 (hu.off 2 3 (by decide))
      (by rw [← hB]; exact hB1)
    rw [h_step_37174, hB, hU]
    exact this
  rw [aux_sym_5944]
  have h_step_18726 : aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u ≠ 0 := aux_sym_5944 ▸ hR
  have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u = aux_sym_5167.aux_sym_6426.aux_sym_7353 D w δ u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
    simp only [hN, h0, ↓reduceIte]
  have hzJ : (aux_sym_5167.aux_sym_6426.aux_sym_7353 D w δ u ^ 2) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u := by
    rw [← pow_mul, ← hjs]
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have aux_sym_10234 : (aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hs0 : aux_sym_43 w u ≠ 0 := by
    rw [← h_step_16362]
    exact (Valuation.ne_zero_iff w).2 aux_sym_8602
  have hz2 : (w h ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u := by
    have e : (w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5 =
        w h ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2 := by
      rw [aux_sym_9897, mul_div_cancel_right₀ _ h_step_55697, h_step_16362,
        show aux_sym_43 w u ^ 7 = aux_sym_43 w u ^ 2 * aux_sym_43 w u ^ 5 by rw [← pow_add],
        mul_right_comm (aux_sym_43 w u ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero 5 hs0)]
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
    rw [e]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h_step_13830 : aux_sym_344 w u (h ^ 2 * aux_sym_4775 D δ B h ^ 2 / (1 + h) ^ 2 / u 0) =
      (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w (aux_sym_4775 D δ B h) ^ 2) ^ 7) ^ 7 := by
    unfold aux_sym_344
    rw [Fin.prod_univ_four]
    congr 1
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 * (h ^ 2 * aux_sym_4775 D δ B h ^ 2 / (1 + h) ^ 2 / u 0) ^ 7 / u 0 =
      (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * aux_sym_4775 D δ B h ^ 2 / (1 + h) ^ 2) ^ 7 by ring,
      map_mul]
    congr 1
    simp only [map_pow, map_div₀, map_mul, h_step_13140, one_pow, div_one]
  rw [h_step_13830]
  have hle : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w (aux_sym_4775 D δ B h) ^ 2) ^ 7) ^ 7 ≤
      (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
        (w h ^ 2 * max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)))
        (max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) ^ 2) ^ 7) ^ 7 :=
    pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' h_step_34372 2)) 7)) 7
  refine lt_of_le_of_lt hle ?_
  have key : ∀ z : F, w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w z ^ 2) ^ 7 =
      w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * z ^ 2) ^ 7) := by
    intro z
    simp only [map_mul, map_pow]
  have aux_sym_5952 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ^ 2) ^ 7) ^ 7 < aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u := by
    rw [key]
    refine aux_lt_lem_605 _ (aux_sym_5167.aux_sym_6426.aux_sym_7353 D w δ u ^ 2) (w h ^ 14) _ (le_of_eq ?_)
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hzJ h_step_18726
    have hk : aux_sym_5167.aux_sym_6426.aux_sym_7353 D w δ u =
        w (u 0 * u 1 * u 2 * u 3 * aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_7353
      rw [Fin.prod_univ_four, map_div₀ w _ (u 0 ^ 4), map_pow w (u 0), h0]
    rw [hk, show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 *
        (h ^ 2 * aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3) ^ 2) ^ 7 =
        h ^ 14 * (u 0 * u 1 * u 2 * u 3 * aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) ^ 2 by
      ring]
    simp only [map_mul, map_pow]
  have h13 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (aux_sym_165 D (u 1 / u 3)) ^ 2) ^ 7) ^ 7 < aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u := by
    rw [key]
    have hp : aux_sym_5167.aux_sym_6426.pp D w u 1 3 = w (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 0 ^ 2) := by
      unfold aux_sym_5167.aux_sym_6426.pp
      rw [map_div₀ w _ (u 0 ^ 2), map_pow w (u 0), h0]
    have hpe : aux_sym_5167.aux_sym_6426.pp D w u 1 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have h_step_41701 : w (u 2 / u 0) ≤ 1 := le_of_valuation_lem_181 w _ _ hu0 (by rw [h0]; exact h2'.le)
    refine aux_lt_lem_605 _ (w h ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2) (w h ^ 12) _ ?_
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hz2 h_step_18726
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * aux_sym_165 D (u 1 / u 3) ^ 2) ^ 7 =
        (u 2 / u 0) ^ 2 * h ^ 12 * (h ^ 2 * (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2) by
      field_simp]
    simp only [map_mul, map_pow]
    rw [← hp]
    calc w (u 2 / u 0) ^ 2 * w h ^ 12 * (w h ^ 2 * aux_sym_5167.aux_sym_6426.pp D w u 1 3 ^ 2)
        ≤ 1 * w h ^ 12 * (w h ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2) :=
          mul_le_mul' (mul_le_mul' (pow_le_one₀ zero_le h_step_41701) le_rfl)
            (mul_le_mul' le_rfl (pow_le_pow_left' hpe 2))
      _ = w h ^ 12 * (w h ^ 2 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2) := by rw [one_mul]
  have h23 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (aux_sym_165 D (u 2 / u 3)) ^ 2) ^ 7) ^ 7 < aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u := by
    rw [key]
    have hp : aux_sym_5167.aux_sym_6426.pp D w u 2 3 = w (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7 / u 0 ^ 2) := by
      unfold aux_sym_5167.aux_sym_6426.pp
      rw [map_div₀ w _ (u 0 ^ 2), map_pow w (u 0), h0]
    have hpn : aux_sym_5167.aux_sym_6426.pp D w u 2 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := le_max_right _ _
    have h_step_42554 : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, h1, div_self h_step_55697]
    refine aux_lt_lem_605 _ (aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u) (w h ^ 14) _ ?_
      (pow_lt_one₀ zero_le hs1 (by norm_num)) aux_sym_10234 h_step_18726
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * aux_sym_165 D (u 2 / u 3) ^ 2) ^ 7 =
        (u 1 / u 0) ^ 2 * h ^ 14 * (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
      field_simp]
    simp only [map_mul, map_pow]
    rw [← hp, h_step_42554, one_pow, one_mul]
    exact mul_le_mul' le_rfl (by rw [sq]; exact mul_le_mul' (hpn.trans hn.le) hpn)
  rcases max_choice (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3)))) with e | e
  · rw [e]
    exact aux_sym_5952
  · rcases max_choice (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3))) with e' | e'
    · rw [e, e']
      exact h13
    · rw [e, e']
      exact h23

theorem eq_of_derivation_lem_553 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) : aux_sym_165 D (-x / y) = aux_sym_165 D (x / y) := by
  unfold aux_sym_165
  rw [neg_div, map_neg, neg_div_neg_eq]

theorem aux_le_lem_7624 (x y : Γ) (h : x ≤ y) : x / y ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (div_le_one₀ (zero_lt_iff.2 hy)).2 h

theorem le_of_valuation_lem_46 {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (m : Γ) (hc : w c ≤ 1)
    (hx : w x ≤ m) (hy : w y ≤ m) : w (c * (x * y)) ≤ m ^ 2 := by
  rw [map_mul, map_mul]
  calc w c * (w x * w y) ≤ 1 * (m * m) := mul_le_mul' hc (mul_le_mul' hx hy)
    _ = m ^ 2 := by rw [one_mul, sq]

theorem lt_of_valuation_derivation_lem_74 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (hF : AuxStruct248 w δ q) (hn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) (hN : ¬ aux_sym_7087 D w u)
    (h0 : w (u 0) = aux_sym_4 w u) (h1 : w (u 1) = aux_sym_4 w u) (h2' : w (u 2) < aux_sym_4 w u)
    (h_step_54981 : w (u 3) < aux_sym_4 w u) (aux_sym_9897 : w (u 0 + u 1) = aux_sym_43 w u * aux_sym_4 w u)
    (aux_sym_5944 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u = aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u) (hR : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    aux_sym_344 w u ((h ^ 2 * (aux_sym_198 D δ q B h - aux_sym_4775 D δ B h ^ 2) + h * aux_sym_165 D B * (aux_sym_165 D h - aux_sym_165 D B))
      / (1 + h) ^ 2 / u 0) < aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
  have aux_sym_8036 := hu.ne
  have hu0 := aux_sym_8036 0
  have hu1 := aux_sym_8036 1
  have hu2 := aux_sym_8036 2
  have hu3 := aux_sym_8036 3
  have hnA : aux_sym_4 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 (aux_sym_8036 0)
  have h_step_11477 : 0 < aux_sym_4 w u := zero_lt_iff.2 hnA
  have aux_sym_8602 : h ≠ 0 := by
    rw [hH]; exact div_ne_zero (neg_ne_zero.2 (hu.off 0 1 (by decide))) (aux_sym_8036 1)
  have hB0 : B ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.2 (aux_sym_8036 2)) (aux_sym_8036 3)
  have hw01 : w (u 0 * u 1) = aux_sym_4 w u ^ 2 := by rw [map_mul, h0, h1, sq]
  have hs : w h ≤ 1 := by
    rw [hH, map_div₀, Valuation.map_neg]
    exact aux_le_lem_7624 _ _ ((w.map_add _ _).trans (max_le (h0.trans h1.symm).le le_rfl))
  have h_step_13140 : w (1 + h) = 1 := by
    have e : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, h0, h1, div_self hnA]
  have h_step_39816 : w (h * aux_sym_165 D h) = w (aux_sym_165 D (u 0 / u 1)) := by
    have aux_sym_10896 : h * aux_sym_165 D h = D h := by unfold aux_sym_165; field_simp
    have hq : u 0 / u 1 ≠ 0 := div_ne_zero (aux_sym_8036 0) (aux_sym_8036 1)
    have aux_sym_4538 : aux_sym_165 D (u 0 / u 1) * (u 0 / u 1) = D (u 0 / u 1) := by unfold aux_sym_165; field_simp
    have aux_sym_8738 : D h = -(aux_sym_165 D (u 0 / u 1) * (u 0 / u 1)) := by
      have e1 : h = -(u 0 / u 1) - 1 := by rw [hH]; field_simp; ring
      rw [aux_sym_4538, e1, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    rw [aux_sym_10896, aux_sym_8738, Valuation.map_neg, map_mul, map_div₀ w (u 0), h0, h1, div_self hnA, mul_one]
  have h_step_12549 : w (aux_sym_165 D B) = w (aux_sym_165 D (u 2 / u 3)) := by rw [hB, eq_of_derivation_lem_553]
  have h_step_40234 : w (q B / B ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow]; exact aux_le_lem_7624 _ _ (hF.bound B)
  have h_step_19629 : w (q h / h ^ 2 * h ^ 2) ≤ 1 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_8602)]
    exact (hF.bound h).trans (pow_le_one' hs 2)
  have aux_sym_2971 : h ^ 2 * (aux_sym_198 D δ q B h - aux_sym_4775 D δ B h ^ 2) + h * aux_sym_165 D B * (aux_sym_165 D h - aux_sym_165 D B) =
      q B / B ^ 2 * ((h * aux_sym_165 D h) * (h * aux_sym_165 D h)) + (q h / h ^ 2 * h ^ 2) * (aux_sym_165 D B * aux_sym_165 D B)
      + h * ((h * aux_sym_165 D h) * aux_sym_165 D B) + 1 * ((h * aux_sym_165 D h) * aux_sym_165 D B)
      - h * (aux_sym_165 D B * aux_sym_165 D B) := by
    unfold aux_sym_198; ring
  have h_step_9326 : w ((h ^ 2 * (aux_sym_198 D δ q B h - aux_sym_4775 D δ B h ^ 2) + h * aux_sym_165 D B * (aux_sym_165 D h - aux_sym_165 D B))
      / (1 + h) ^ 2) ≤ max (w (aux_sym_165 D (u 0 / u 1))) (w (aux_sym_165 D (u 2 / u 3))) ^ 2 := by
    rw [map_div₀, map_pow, h_step_13140, one_pow, div_one, aux_sym_2971]
    have hx : w (h * aux_sym_165 D h) ≤ max (w (aux_sym_165 D (u 0 / u 1))) (w (aux_sym_165 D (u 2 / u 3))) := by
      rw [h_step_39816]; exact le_max_left _ _
    have hy : w (aux_sym_165 D B) ≤ max (w (aux_sym_165 D (u 0 / u 1))) (w (aux_sym_165 D (u 2 / u 3))) := by
      rw [h_step_12549]; exact le_max_right _ _
    refine w.map_sub_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
    · exact le_of_valuation_lem_46 w _ _ _ _ h_step_40234 hx hx
    · exact le_of_valuation_lem_46 w _ _ _ _ h_step_19629 hy hy
    · exact le_of_valuation_lem_46 w _ _ _ _ hs hx hy
    · exact le_of_valuation_lem_46 w _ _ _ _ (by rw [map_one]) hx hy
    · exact le_of_valuation_lem_46 w _ _ _ _ hs hy hy
  generalize (h ^ 2 * (aux_sym_198 D δ q B h - aux_sym_4775 D δ B h ^ 2) + h * aux_sym_165 D B * (aux_sym_165 D h - aux_sym_165 D B))
      / (1 + h) ^ 2 = X at h_step_9326 ⊢
  have aux_sym_7699 : (∏ i, u i) ^ 2 * (X / u 0) ^ 7 / u 0 =
      (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (u 1 / u 0) ^ 4 * X ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hρ : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, h1, div_self hnA]
  have hc : w (u 2 * u 3 / (u 0 * u 1)) ≤ 1 := by
    rw [map_div₀]
    refine aux_le_lem_7624 _ _ ?_
    rw [map_mul, map_mul, h0, h1]
    exact mul_le_mul' h2'.le h_step_54981.le
  have h_step_869 : aux_sym_5167.aux_sym_6426.pp D w u 0 1 = w (aux_sym_165 D (u 0 / u 1)) ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.pp
    rw [← hw01, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have h_step_46931 : aux_sym_5167.aux_sym_6426.pp D w u 2 3 =
      w (u 2 * u 3 / (u 0 * u 1)) * w (aux_sym_165 D (u 2 / u 3)) ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.pp
    rw [← hw01, ← map_div₀, ← map_pow, ← map_mul]
    congr 1
    ring
  have hY : w ((∏ i, u i) ^ 2 * (X / u 0) ^ 7 / u 0) ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u ^ 2 := by
    rw [aux_sym_7699, map_mul, map_mul, map_pow, map_pow, map_pow, hρ, one_pow, mul_one]
    have h_step_44957 : aux_sym_5167.aux_sym_6426.pp D w u 0 1 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := le_max_left _ _
    have h_step_54040 : aux_sym_5167.aux_sym_6426.pp D w u 2 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := le_max_right _ _
    refine (mul_le_mul' le_rfl (pow_le_pow_left' h_step_9326 7)).trans ?_
    rcases le_total (w (aux_sym_165 D (u 2 / u 3))) (w (aux_sym_165 D (u 0 / u 1))) with hab | hab
    · rw [max_eq_left hab]
      calc w (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (w (aux_sym_165 D (u 0 / u 1)) ^ 2) ^ 7
          ≤ 1 * (w (aux_sym_165 D (u 0 / u 1)) ^ 7) ^ 2 := by
            refine mul_le_mul' (pow_le_one' hc 2) (le_of_eq ?_)
            rw [← pow_mul, ← pow_mul]
        _ ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u ^ 2 := by
            rw [one_mul, ← h_step_869]; exact pow_le_pow_left' h_step_44957 2
    · rw [max_eq_right hab]
      calc w (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (w (aux_sym_165 D (u 2 / u 3)) ^ 2) ^ 7
          = aux_sym_5167.aux_sym_6426.pp D w u 2 3 ^ 2 := by
            rw [h_step_46931, mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u ^ 2 := pow_le_pow_left' h_step_54040 2
  have hz : (aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
    rw [aux_sym_5944]; unfold aux_sym_5167.aux_sym_6426.aux_sym_5278; exact le_trans (le_max_left _ _) (le_max_left _ _)
  unfold aux_sym_344
  refine lt_of_le_of_lt (pow_le_pow_left' hY 7) ?_
  rcases eq_or_ne (aux_sym_5167.aux_sym_6426.aux_sym_6 D w u) 0 with aux_sym_1930 | aux_sym_1930
  · rw [aux_sym_1930]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact zero_lt_iff.2 hR
  · have hlt : aux_sym_5167.aux_sym_6426.aux_sym_6 D w u ^ 2 < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
      rw [sq]; exact mul_lt_mul_of_pos_right hn (zero_lt_iff.2 aux_sym_1930)
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hz

theorem le_of_valuation_derivation_lem_258 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (aux_sym_4775 D δ (-x) y) ≤ max (w (aux_sym_4775 D δ x y)) (w (aux_sym_165 D y)) := by
  obtain ⟨c1, c2, aux_sym_10146, -, -⟩ := ne_zero_of_valuation_derivation_lem_19 D w δ hA
  have e1 := c1 (-1) x y (by norm_num) hx hy
  have e2 : w (aux_sym_4775 D δ (-1) y) ≤ w (aux_sym_165 D y) := by
    rw [c2 (-1) y, Valuation.map_neg]
    exact (aux_sym_10146 y).2
  rw [neg_one_mul] at e1
  have e : aux_sym_4775 D δ (-x) y =
      (aux_sym_4775 D δ (-x) y - aux_sym_4775 D δ (-1) y - aux_sym_4775 D δ x y) + aux_sym_4775 D δ (-1) y + aux_sym_4775 D δ x y := by ring
  rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact e1.trans (le_max_right _ _)
  · exact e2.trans (le_max_right _ _)
  · exact le_max_left _ _

theorem eq_of_derivation_lem_800 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : aux_sym_165 D (-x) = aux_sym_165 D x := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem le_of_valuation_derivation_lem_390 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (δ : F → F)
    (hA : aux_sym_49 2 w δ) (h0 : w (u 0) = aux_sym_4 w u) (h1 : w (u 1) = aux_sym_4 w u)
    (h2' : w (u 2) < aux_sym_4 w u) (h_step_54981 : w (u 3) < aux_sym_4 w u) (aux_sym_9897 : w (u 0 + u 1) = aux_sym_43 w u * aux_sym_4 w u)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (aux_sym_4775 D δ B (1 + h))) (w (aux_sym_165 D B)))) ≤
      max (max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3))) (w (aux_sym_165 D (u 1 / u 3))))
        (max (w (aux_sym_165 D (u 2 / u 3))) (w (aux_sym_165 D (u 0 / u 1)))) := by
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544⟩ := ne_zero_of_valuation_derivation_lem_19 D w δ hA
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have aux_sym_6544 := hu.ne 2
  have aux_sym_1186 := hu.ne 3
  have h_step_18781 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_step_51309 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have aux_sym_6804 : aux_sym_4 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 n0
  have hm : w (u 0 + u 1) = max (w (u 2)) (w (u 3)) := by
    rw [aux_sym_9897, aux_sym_5167.AuxNs3564.aux_sym_43, h0, h1, max_self, min_eq_right (max_le h2'.le h_step_54981.le),
      div_mul_cancel₀ _ aux_sym_6804]
  have eB : B = -(u 2 / u 3) := by rw [hB, neg_div]
  have aux_sym_1384 : U = -(u 1 / u 3) := by rw [hU, neg_div]
  have aux_sym_6050 : B ≠ 0 := by rw [eB]; exact neg_ne_zero.2 (div_ne_zero aux_sym_6544 aux_sym_1186)
  have h_step_27341 : u 1 / u 3 ≠ 0 := div_ne_zero n1 aux_sym_1186
  have h_step_30836 : u 2 / u 3 ≠ 0 := div_ne_zero aux_sym_6544 aux_sym_1186
  have aux_sym_10014 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 h_step_18781) n1
  have h_step_24460 : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
  have h_step_39406 : 1 + h ≠ 0 := by rw [h_step_24460]; exact neg_ne_zero.2 (div_ne_zero n0 n1)
  have h_step_49955 : w (1 + h) = 1 := by
    rw [h_step_24460, Valuation.map_neg, map_div₀, h0, h1, div_self aux_sym_6804]
  have aux_sym_1808 : w h ≤ 1 := by
    have e : h = (1 + h) - 1 := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (le_of_eq h_step_49955) (le_of_eq (map_one w)))
  have h_step_25589 : w (aux_sym_165 D B) = w (aux_sym_165 D (u 2 / u 3)) := by rw [eB, eq_of_derivation_lem_800]
  have aux_sym_1670 : w (aux_sym_165 D U) = w (aux_sym_165 D (u 1 / u 3)) := by rw [aux_sym_1384, eq_of_derivation_lem_800]
  have aux_sym_5643 : aux_sym_165 D (-1 : F) = 0 := by unfold aux_sym_165; simp
  have jx : w (aux_sym_4775 D δ (u 1 / u 3) B) ≤
      max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3))) (w (aux_sym_165 D (u 1 / u 3))) := by
    rw [c2 (u 1 / u 3) B, Valuation.map_neg, eB]
    have := le_of_valuation_derivation_lem_258 D w δ hA (u 2 / u 3) (u 1 / u 3) h_step_30836 h_step_27341
    rwa [c2 (u 2 / u 3), Valuation.map_neg] at this
  have h_step_31616 : B - 1 = (u 0 + u 1) / u 3 := by
    rw [hB, eq_div_iff aux_sym_1186, sub_mul, div_mul_cancel₀ _ aux_sym_1186]
    linear_combination -hsum
  have h_step_19266 : B ≠ 1 := by
    intro e
    have e' : B - 1 = 0 := by rw [e, sub_self]
    rw [h_step_31616] at e'
    exact div_ne_zero h_step_18781 aux_sym_1186 e'
  have h_step_26305 : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 aux_sym_1186)
  have hmax : max (w B) 1 ≤ w (B - 1) := by
    rw [h_step_31616, map_div₀, hm, eB, Valuation.map_neg, map_div₀]
    refine max_le ((div_le_div_iff_of_pos_right h_step_26305).2 (le_max_left _ _)) ?_
    rw [← div_self h_step_26305.ne']
    exact (div_le_div_iff_of_pos_right h_step_26305).2 (le_max_right _ _)
  have h_step_31808 : w (aux_sym_4775 D δ B (B - 1)) ≤ w (aux_sym_165 D B) := by
    have hpos : 0 < w (B - 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (sub_ne_zero.2 h_step_19266))
    have := (aux_sym_4544 B aux_sym_6050 h_step_19266).trans (mul_le_mul_left hmax _)
    by_contra hc
    exact absurd this (not_le.2 (mul_lt_mul_of_pos_left (not_le.1 hc) hpos))
  have h_step_4801 : w (aux_sym_4775 D δ h B) ≤ max (max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (aux_sym_165 D (u 1 / u 3)))) (w (aux_sym_165 D (u 2 / u 3))) := by
    have h_step_4586 : h * (u 1 / u 3) = -(B - 1) := by
      rw [hH, h_step_31616]
      field_simp
    have d1 := c1 h (u 1 / u 3) B aux_sym_10014 h_step_27341 aux_sym_6050
    rw [h_step_4586] at d1
    have a1 : w (aux_sym_4775 D δ (-(B - 1)) B) ≤ w (aux_sym_165 D B) := by
      refine (le_of_valuation_derivation_lem_258 D w δ hA (B - 1) B (sub_ne_zero.2 h_step_19266) aux_sym_6050).trans (max_le ?_ le_rfl)
      rw [c2, Valuation.map_neg]
      exact h_step_31808
    have e : aux_sym_4775 D δ h B = aux_sym_4775 D δ (-(B - 1)) B - aux_sym_4775 D δ (u 1 / u 3) B -
        (aux_sym_4775 D δ (-(B - 1)) B - aux_sym_4775 D δ h B - aux_sym_4775 D δ (u 1 / u 3) B) := by ring
    rw [e, ← h_step_25589]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ?_ ?_)) ?_)
    · exact a1.trans (le_max_right _ _)
    · exact jx.trans (le_max_left _ _)
    · exact d1.trans (le_max_right _ _)
  have h_step_39364 : w (aux_sym_4775 D δ B (1 + h)) ≤ max (max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (aux_sym_165 D (u 1 / u 3)))) (w (aux_sym_165 D (u 2 / u 3))) := by
    have d := aux_sym_10046 B h aux_sym_6050 aux_sym_10014 h_step_39406
    rw [max_eq_left aux_sym_1808, one_mul, h_step_25589] at d
    have h_step_52762 : w (h * aux_sym_4775 D δ B h) ≤ w (aux_sym_4775 D δ h B) := by
      rw [map_mul, c2 B h, Valuation.map_neg]
      exact mul_le_of_le_one_left zero_le aux_sym_1808
    have e : (1 + h) * aux_sym_4775 D δ B (1 + h) =
        ((1 + h) * aux_sym_4775 D δ B (1 + h) - h * aux_sym_4775 D δ B h) + h * aux_sym_4775 D δ B h := by ring
    calc w (aux_sym_4775 D δ B (1 + h)) = w ((1 + h) * aux_sym_4775 D δ B (1 + h)) := by rw [map_mul, h_step_49955, one_mul]
      _ ≤ _ := by
        rw [e]
        exact (w.map_add _ _).trans (max_le (d.trans (le_max_right _ _))        (h_step_52762.trans h_step_4801))
  have h_step_29341 : w (aux_sym_4775 D δ (u 0 / u 1) B) ≤ max (max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (aux_sym_165 D (u 1 / u 3)))) (w (aux_sym_165 D (u 2 / u 3))) := by
    have e : u 0 / u 1 = -(1 + h) := by rw [h_step_24460, neg_neg]
    rw [e]
    refine (le_of_valuation_derivation_lem_258 D w δ hA (1 + h) B h_step_39406 aux_sym_6050).trans (max_le ?_ ?_)
    · rw [c2 (1 + h) B, Valuation.map_neg]
      exact h_step_39364
    · rw [h_step_25589]
      exact le_max_right _ _
  have aux_sym_5440 : w (aux_sym_4775 D δ U B) ≤ max (max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (aux_sym_165 D (u 1 / u 3)))) (w (aux_sym_165 D (u 2 / u 3))) := by
    rw [aux_sym_1384]
    refine (le_of_valuation_derivation_lem_258 D w δ hA (u 1 / u 3) B h_step_27341 aux_sym_6050).trans
      (max_le (jx.trans (le_max_left _ _)) ?_)
    rw [h_step_25589]
    exact le_max_right _ _
  have h_step_7804 : w (aux_sym_4775 D δ (-1) B) ≤ w (aux_sym_165 D (u 2 / u 3)) := by
    rw [c2 (-1) B, Valuation.map_neg, ← h_step_25589]
    exact (aux_sym_10146 B).2
  have up : max (max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3))) (w (aux_sym_165 D (u 1 / u 3))))
      (w (aux_sym_165 D (u 2 / u 3))) ≤
      max (max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3))) (w (aux_sym_165 D (u 1 / u 3))))
        (max (w (aux_sym_165 D (u 2 / u 3))) (w (aux_sym_165 D (u 0 / u 1)))) :=
    max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _))
  unfold size
  rw [h_step_25589, aux_sym_1670, aux_sym_5643, map_zero]
  refine max_le (max_le (max_le (aux_sym_5440.trans up) (max_le ?_ ?_))
      (max_le (h_step_29341.trans up) (max_le ?_ ?_)))
    (max_le (max_le (h_step_7804.trans ?_) (max_le zero_le ?_)) (max_le (h_step_39364.trans up) ?_))
  all_goals simp only [le_max_iff, le_refl, true_or, or_true]

theorem aux_lt_lem_1304 (c x T t R : Γ) (ht : t < 1) (hR : R ≠ 0) (hT : c * x ^ 14 ≤ T)
    (hTR : T ^ 7 ≤ R) : (c * (t * x ^ 2) ^ 7) ^ 7 < R := by
  have e : c * (t * x ^ 2) ^ 7 = t ^ 7 * (c * x ^ 14) := by
    rw [mul_pow, ← pow_mul, mul_left_comm]
  rcases eq_or_ne T 0 with h0 | h0
  · have hc : c * x ^ 14 = 0 := le_antisymm (h0 ▸ hT) zero_le
    rw [e, hc, mul_zero, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hR
  · have h_step_41466 : 0 < T := zero_lt_iff.2 h0
    have hlt : c * (t * x ^ 2) ^ 7 < T := by
      rw [e]
      calc t ^ 7 * (c * x ^ 14) ≤ t ^ 7 * T := mul_le_mul_right hT _
        _ < T := mul_lt_of_lt_one_left h_step_41466 (pow_lt_one₀ zero_le ht (by norm_num))
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hTR

theorem prod_of_valuation_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hn : aux_sym_5167.aux_sym_6426.aux_sym_6 D w u < aux_sym_5167.aux_sym_6426.aux_sym_2 D w u)
    (hN : ¬ aux_sym_7087 D w u) (h0 : w (u 0) = aux_sym_4 w u) (h1 : w (u 1) = aux_sym_4 w u)
    (h2' : w (u 2) < aux_sym_4 w u) (h_step_54981 : w (u 3) < aux_sym_4 w u) (aux_sym_9897 : w (u 0 + u 1) = aux_sym_43 w u * aux_sym_4 w u)
    (aux_sym_5944 : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u = aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u) (hR : aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    (w ((∏ i, u i) ^ 2 / u 0 ^ 8) *
      (w 2 * max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (aux_sym_4775 D δ B (1 + h))) (w (aux_sym_165 D B)))) ^ 2) ^ 7) ^ 7 <
      aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u := by
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have aux_sym_6544 := hu.ne 2
  have aux_sym_1186 := hu.ne 3
  have aux_sym_6804 : aux_sym_4 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 n0
  have h_step_7190 : 0 < aux_sym_4 w u := zero_lt_iff.2 aux_sym_6804
  have hscv : aux_sym_43 w u = max (w (u 2)) (w (u 3)) / aux_sym_4 w u := by
    rw [aux_sym_5167.AuxNs3564.aux_sym_43, h0, h1, max_self, min_eq_right (max_le h2'.le h_step_54981.le)]
  have h_step_48665 : aux_sym_43 w u ≠ 0 := by
    intro e
    rw [e, zero_mul] at aux_sym_9897
    exact hu.off 0 1 (by decide) ((Valuation.zero_iff w).1 aux_sym_9897)
  have hpe : ∀ i j, aux_sym_5167.aux_sym_6426.pp D w u i j ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := fun i j => by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have hpn : ∀ x, x ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u → x ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w u →
      x ^ 2 ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := fun x a b => by
    rw [pow_two]
    exact mul_le_mul' b a
  have aux_sym_7043 : ∀ i, w (u i) ≤ aux_sym_4 w u → w (u i / u 0) ≤ 1 := fun i hi => by
    rw [map_div₀, h0, ← div_self aux_sym_6804]
    exact (div_le_div_iff_of_pos_right h_step_7190).2 hi
  have hb := le_of_valuation_derivation_lem_390 D u hu w δ hA h0 h1 h2' h_step_54981 aux_sym_9897 U B h hU hB hH
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_mul_right (pow_le_pow_left₀ zero_le
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hb 2) _) 7) _) 7) ?_
  have fin : ∀ X T : Γ, w ((∏ i, u i) ^ 2 / u 0 ^ 8) * X ^ 14 ≤ T →
      T ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u →
      (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w 2 * X ^ 2) ^ 7) ^ 7 < aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u :=
    fun X T hT hTR => aux_lt_lem_1304 _ X T _ _ h2 hR hT (by rw [aux_sym_5944]; exact hTR)
  have aux_sym_6023 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ^ 14 ≤
      aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u ^ 2 := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3) ^ 14 =
      ((∏ i, u i) * aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) ^ 2 by ring)
    simp only [aux_sym_5167.aux_sym_6426.aux_sym_6248, hN, h0, ↓reduceIte]
    rw [aux_sym_5167.aux_sym_6426.aux_sym_7353, ← h0]
    simp only [map_mul, map_pow, map_div₀] at e ⊢
    exact e.le
  have aux_sym_2387 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (aux_sym_165 D (u 2 / u 3)) ^ 14 ≤
      aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * aux_sym_165 D (u 2 / u 3) ^ 14 =
      (u 1 / u 0) ^ 2 * (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (aux_sym_165 D (u 2 / u 3)) ^ 14 =
        w (u 1 / u 0) ^ 2 * aux_sym_5167.aux_sym_6426.pp D w u 2 3 ^ 2 := by
      rw [aux_sym_5167.aux_sym_6426.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    rw [e2, map_div₀, h0, h1, div_self aux_sym_6804, one_pow, one_mul]
    exact hpn _ (le_max_right _ _) (hpe 2 3)
  have aux_sym_4933 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (aux_sym_165 D (u 0 / u 1)) ^ 14 ≤
      aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * aux_sym_165 D (u 0 / u 1) ^ 14 =
      (u 2 / u 0 * (u 3 / u 0)) ^ 2 * (u 0 * u 1 * aux_sym_165 D (u 0 / u 1) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (aux_sym_165 D (u 0 / u 1)) ^ 14 =
        w (u 2 / u 0 * (u 3 / u 0)) ^ 2 * aux_sym_5167.aux_sym_6426.pp D w u 0 1 ^ 2 := by
      rw [aux_sym_5167.aux_sym_6426.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    have hq : w (u 2 / u 0 * (u 3 / u 0)) ≤ 1 := by
      rw [map_mul]
      exact mul_le_one' (aux_sym_7043 2 h2'.le) (aux_sym_7043 3 h_step_54981.le)
    rw [e2]
    calc w (u 2 / u 0 * (u 3 / u 0)) ^ 2 * aux_sym_5167.aux_sym_6426.pp D w u 0 1 ^ 2
        ≤ 1 * aux_sym_5167.aux_sym_6426.pp D w u 0 1 ^ 2 := mul_le_mul_left (pow_le_one₀ zero_le hq) _
      _ = aux_sym_5167.aux_sym_6426.pp D w u 0 1 ^ 2 := one_mul _
      _ ≤ _ := hpn _ (le_max_left _ _) (hpe 0 1)
  have aux_sym_6889 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (aux_sym_165 D (u 1 / u 3)) ^ 14 ≤
      (aux_sym_43 w u * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) ^ 2 := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * aux_sym_165 D (u 1 / u 3) ^ 14 =
      (u 2 / u 0) ^ 2 * (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (aux_sym_165 D (u 1 / u 3)) ^ 14 =
        w (u 2 / u 0) ^ 2 * aux_sym_5167.aux_sym_6426.pp D w u 1 3 ^ 2 := by
      rw [aux_sym_5167.aux_sym_6426.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    have h_step_38351 : w (u 2 / u 0) ≤ aux_sym_43 w u := by
      rw [map_div₀, h0, hscv]
      exact (div_le_div_iff_of_pos_right h_step_7190).2 (le_max_left _ _)
    rw [e2, mul_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le h_step_38351 2) (pow_le_pow_left₀ zero_le (hpe 1 3) 2)
  have aux_sym_8928 : (aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u ^ 2) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u := by
    rw [← pow_mul]
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
    exact le_max_of_le_right (le_max_right _ _)
  have h_step_6189 : (aux_sym_5167.aux_sym_6426.aux_sym_2 D w u * aux_sym_5167.aux_sym_6426.aux_sym_6 D w u) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
    exact le_max_of_le_left (le_max_left _ _)
  have h_step_34221 : ((aux_sym_43 w u * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) ^ 2) ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u := by
    have e : (w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5 =
        (aux_sym_43 w u * aux_sym_5167.aux_sym_6426.aux_sym_2 D w u) ^ 2 := by
      rw [aux_sym_9897, mul_div_cancel_right₀ _ aux_sym_6804, div_eq_iff (pow_ne_zero 5 h_step_48665), mul_pow,
        mul_right_comm, ← pow_add]
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
    rw [← e]
    exact le_max_of_le_left (le_max_right _ _)
  rcases max_choice (max (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3))) (w (aux_sym_165 D (u 1 / u 3))))
      (max (w (aux_sym_165 D (u 2 / u 3))) (w (aux_sym_165 D (u 0 / u 1)))) with e | e <;> rw [e]
  · rcases max_choice (w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3))) (w (aux_sym_165 D (u 1 / u 3))) with e' | e' <;>
      rw [e']
    · exact fin _ _ aux_sym_6023 aux_sym_8928
    · exact fin _ _ aux_sym_6889 h_step_34221
  · rcases max_choice (w (aux_sym_165 D (u 2 / u 3))) (w (aux_sym_165 D (u 0 / u 1))) with e' | e' <;> rw [e']
    · exact fin _ _ aux_sym_2387 h_step_6189
    · exact fin _ _ aux_sym_4933 h_step_6189

theorem aux_eq_lem_6719 (w : Valuation F Γ) (u : Fin 4 → F) (X : F) :
    aux_sym_344 w u (X / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w X ^ 7) ^ 7 := by
  unfold aux_sym_344
  congr 1
  rw [← map_pow, ← map_mul]
  congr 1
  ring

theorem lt_of_valuation_lem_82 (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) (R : Γ)
    (hX : aux_sym_344 w u (X / u 0) < R) (hY : aux_sym_344 w u (Y / u 0) < R) : aux_sym_344 w u ((X + Y) / u 0) < R := by
  rw [aux_eq_lem_6719] at hX hY ⊢
  rcases le_total (w X) (w Y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' ((w.map_add X Y).trans (max_le h le_rfl)) 7)) 7) hY
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' ((w.map_add X Y).trans (max_le le_rfl h)) 7)) 7) hX

theorem lt_of_valuation_prod_lem (w : Valuation F Γ) (u : Fin 4 → F) (X : F) (x R : Γ) (hX : w X ≤ x)
    (hx : (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * x ^ 7) ^ 7 < R) : aux_sym_344 w u (X / u 0) < R := by
  rw [aux_eq_lem_6719]
  exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hX 7)) 7) hx

theorem aux_lt_lem_1143 (w : Valuation F Γ) (u : Fin 4 → F) (Δ a X J : F) (x R : Γ)
    (ha : aux_sym_344 w u (a / u 0) < R) (hX : aux_sym_344 w u (X / u 0) < R) (aux_sym_5952 : aux_sym_344 w u (J / u 0) < R)
    (hE : w (Δ - a - X - J) ≤ x) (hx : (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * x ^ 7) ^ 7 < R) :
    aux_sym_344 w u (Δ / u 0) < R := by
  have e : Δ = ((a + X) + J) + (Δ - a - X - J) := by ring
  rw [e]
  exact lt_of_valuation_lem_82 w u _ _ R (lt_of_valuation_lem_82 w u _ _ R (lt_of_valuation_lem_82 w u _ _ R ha hX) aux_sym_5952)
    (lt_of_valuation_prod_lem w u _ x R hE hx)

theorem of_valuation_derivation_lem_73 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hF : AuxStruct248 w δ q) (hN : auxDef_8159) (hS : auxDef_180)
    (hr : aux_sym_5257 D w δ q u 0) (H0 H1 : F) (aux_sym_3145 : w (u 0) = w (u 1))
    (h_step_4308 : auxDef_4460 D w δ q u (H0 / u 0)) (aux_sym_4735 : auxDef_4460 D w δ q (u ∘ swap 0 1) (H1 / u 1))
    (hlt : aux_sym_344 w u ((H1 - H0) / u 0) < aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u) : aux_sym_5257 D w δ q u 1 := by
  have h_step_12408 : aux_sym_344 w u (H0 / u 0) = aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ u :=
    eq_of_valuation_derivation_lem_104 D u hu w δ q h2 hA hF hN hS 0 hr (Equiv.refl _) (H0 / u 0) rfl h_step_4308
  have hneg : aux_sym_344 w u (H0 / u 0 - H1 / u 0) = aux_sym_344 w u ((H1 - H0) / u 0) := by
    rw [show H0 / u 0 - H1 / u 0 = -((H1 - H0) / u 0) by ring]
    unfold aux_sym_344
    rw [Odd.neg_pow ⟨3, by norm_num⟩, mul_neg, neg_div, Valuation.map_neg]
  have hR1 := aux_sym_4219 w u (H0 / u 0) (H1 / u 0) (by rw [hneg, h_step_12408]; exact hlt)
  refine ⟨swap 0 1, H1 / u 1, by simp, aux_sym_4735, ?_⟩
  rw [prod_eq_of_valuation_lem_8, ← h_step_12408, ← hR1]
  unfold aux_sym_344
  simp only [swap_apply_left, map_div₀, map_mul, map_pow, aux_sym_3145]

end AuxNs4756

theorem AuxNs4756 : auxDef_12583 := by
  intro h_step_46249 K F _ _ _ _ _ D u hu w δ q h2 hA hF hn h0 hr
  obtain ⟨⟨-, hL, -, -⟩, hS, -, h_step_10567, -, -⟩ := h_step_46249
  have hS' := hS K F D u hu w δ q h2 hA hF
  have hR := hS'.1
  have aux_sym_5944 := hS'.2.2 hn
  have aux_sym_3145 := AuxNs4756.lt_of_valuation_derivation_lem_35 D u hu w hn h0
  obtain ⟨h1, hc⟩ := AuxNs4756.lt_of_valuation_derivation_lem_53 D u hu w hn h0 aux_sym_3145 δ q
  have he : w (u 0) = w (u 1) := h0.trans h1.symm
  rcases hc with ⟨hN, -, h_step_4308, aux_sym_4735⟩ | ⟨hN, h2', h_step_54981, aux_sym_9897, h_step_4308, aux_sym_4735⟩
  · refine AuxNs4756.of_valuation_derivation_lem_73 D u hu w δ q h2 hA hF h_step_10567 hS hr _ _ he h_step_4308 aux_sym_4735 ?_
    exact AuxNs4756.aux_lt_lem_1143 w u _ _ _ _ _ _
      (AuxNs4756.lt_of_valuation_derivation_lem_52 D u w δ hn h0 aux_sym_5944 hR)
      (AuxNs4756.lt_of_valuation_derivation_lem_37 D u hu w δ q hF hN h0 h1 aux_sym_5944 hR _ _ _ rfl rfl rfl)
      (AuxNs4756.of_valuation_derivation_lem_59 D u hu w δ hA hN h0 h1 aux_sym_5944 hR _ _ _ rfl rfl rfl)
      (AuxNs4756.le_of_valuation_derivation_lem_114 D u hu w δ q h2 hA hF hL hN h0 h1 _ _ _ rfl rfl rfl)
      (AuxNs4756.prod_of_valuation_derivation_lem_6 D u hu w δ h2 hA hN h0 h1 aux_sym_5944 hR _ _ _ rfl rfl rfl)
  · refine AuxNs4756.of_valuation_derivation_lem_73 D u hu w δ q h2 hA hF h_step_10567 hS hr _ _ he h_step_4308 aux_sym_4735 ?_
    exact AuxNs4756.aux_lt_lem_1143 w u _ _ _ _ _ _
      (AuxNs4756.lt_of_valuation_derivation_lem_52 D u w δ hn h0 aux_sym_5944 hR)
      (AuxNs4756.lt_of_valuation_derivation_lem_74 D u hu w δ q hF hn hN h0 h1 h2' h_step_54981 aux_sym_9897 aux_sym_5944 hR _ _ _ rfl rfl rfl)
      (AuxNs4756.lt_of_valuation_derivation_lem_91 D u hu w δ hA hn hN h0 h1 h2' h_step_54981 aux_sym_9897 aux_sym_5944 hR _ _ _ rfl rfl rfl)
      (AuxNs4756.le_of_valuation_derivation_lem_423 D u hu w δ q h2 hA hF hL h0 h1 aux_sym_3145 _ _ _ rfl rfl rfl)
      (AuxNs4756.prod_of_valuation_derivation_lem_4 D u hu w δ h2 hA hn hN h0 h1 h2' h_step_54981 aux_sym_9897 aux_sym_5944 hR _ _ _ rfl rfl rfl)

end aux_sym_5167.aux_sym_6426
