import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs4772

def AuxNs1802 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F)
    (S : aux_sym_348 2 K F D) (q0 : F → F) (q : S.Dir → F → F) : Prop :=
  Loc ∧ aux_sym_9970 D u ∧ (∃ t, AuxNs1828 S t) ∧ AuxStruct248 S.aux_sym_6643 S.δ0 q0 ∧ (∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) ∧
    AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u ∧ ¬ auxDef_5698 D S.aux_sym_6643 u ∧ auxDef_11970 S.aux_sym_6643 u

def aux_sym_1578 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  Finset.univ.sup fun k : Fin 4 => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)

def auxDef_12660 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)
    (τ : F) (d : S.Dir) : ℤ :=
  max (max 0 (aux_sym_9748 (S.w d τ))) (max (aux_sym_9748 (S.w d (τ + 1))) (-aux_sym_9748 (S.w d τ)))

def derivationDef_35 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F)
    (S : aux_sym_348 2 K F D) (τ : F) : Prop :=
  aux_sym_165 D (u 1 / u 3) ≠ 0 ∧
    S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3) - τ ^ 2 * aux_sym_165 D (u 1 / u 3)) < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ∧
    S.aux_sym_6643 τ = 1 ∧ S.aux_sym_6643 (τ + 1) = 1

theorem eq_of_valuation_lem_310 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hO : ∀ i j, w (u i + u j) < aux_sym_5167.AuxNs3564.aux_sym_4 w u) (i : Fin 4) :
    w (u i) = aux_sym_5167.AuxNs3564.aux_sym_4 w u := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hk' : aux_sym_5167.AuxNs3564.aux_sym_4 w u = w (u k) := hk
  have hle : w (u i) ≤ aux_sym_5167.AuxNs3564.aux_sym_4 w u :=
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  rw [hk'] at hlt
  have h := hO i k
  rw [w.map_add_eq_of_lt_right hlt, hk'] at h
  exact lt_irrefl _ h

theorem eq_of_valuation_lem_111 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : aux_sym_5167.AuxNs3564.aux_sym_4 w (u ∘ σ) = aux_sym_5167.AuxNs3564.aux_sym_4 w u := by
  unfold aux_sym_5167.AuxNs3564.aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem eq_of_valuation_derivation_lem_253 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2 aux_sym_5167.aux_sym_6426.pp
  rw [eq_of_valuation_lem_111 w u σ]
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    exact Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w (u c.1 * u c.2 * aux_sym_165 D (u c.1 / u c.2) ^ 7) /
        aux_sym_5167.AuxNs3564.aux_sym_4 w u ^ 2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w ((u ∘ σ) c.1 * (u ∘ σ) c.2 *
        aux_sym_165 D ((u ∘ σ) c.1 / (u ∘ σ) c.2) ^ 7) / aux_sym_5167.AuxNs3564.aux_sym_4 w u ^ 2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

theorem aux_eq_lem_2533 (a x : Γ) (ha : a ≠ 0) : (a ^ 4) ^ 2 * (x / a) ^ 7 / a = x ^ 7 := by
  rw [div_eq_iff ha, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 7 ha), ← pow_mul,
    mul_assoc, ← pow_succ', mul_comm]

theorem lt_of_derivation_lem_99 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) :
    S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 u) ^ 7 < max (aux_sym_2 D S.aux_sym_6643 u) (aux_sym_1578 D S.aux_sym_6643 S.δ0 u) ^ 2 := by
  obtain ⟨_, hu, _, _, _, h_step_16022, aux_sym_5944, hO⟩ := hS
  have aux_sym_3246 := eq_of_valuation_lem_310 S.aux_sym_6643 u hO
  have hnot : ∀ i, ¬ aux_sym_7087 D S.aux_sym_6643 (aux_sym_7863 i u) := fun i h =>
    aux_sym_5944 ⟨i, lt_of_lt_of_eq h.1 (by exact eq_of_valuation_derivation_lem_253 D S.aux_sym_6643 u (Equiv.swap 1 i.succ))⟩
  have h1 := h_step_16022 (Equiv.refl _) (aux_sym_260 D S.δ0 q0 u / u 0)
  simp only [Equiv.coe_refl, Function.comp_id] at h1
  have h2 := h1 (Or.inr ⟨hnot, Or.inl ⟨aux_sym_3246 0, rfl⟩⟩)
  have ha : aux_sym_5167.AuxNs3564.aux_sym_4 S.aux_sym_6643 u ≠ 0 := by
    rw [← aux_sym_3246 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  have aux_sym_8200 : S.aux_sym_6643 (∏ i, u i) = aux_sym_5167.AuxNs3564.aux_sym_4 S.aux_sym_6643 u ^ 4 := by
    rw [map_prod, Fin.prod_univ_four, aux_sym_3246 0, aux_sym_3246 1, aux_sym_3246 2, aux_sym_3246 3]
    simp only [pow_succ, pow_zero, one_mul]
  have h_step_13830 : aux_sym_344 S.aux_sym_6643 u (aux_sym_260 D S.δ0 q0 u / u 0) = (S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 u) ^ 7) ^ 7 := by
    unfold aux_sym_344
    rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, aux_sym_8200, aux_sym_3246 0,
      aux_eq_lem_2533 _ _ ha]
  have hR : aux_sym_5734 D S.aux_sym_6643 S.δ0 u =
      (max (aux_sym_2 D S.aux_sym_6643 u) (aux_sym_1578 D S.aux_sym_6643 S.δ0 u) ^ 2) ^ 7 := by
    rw [aux_sym_5734, dif_neg aux_sym_5944, ← pow_mul]
    rfl
  rw [h_step_13830, hR] at h2
  refine lt_of_not_ge fun hc => ?_
  exact absurd (pow_le_pow_left' hc 7) (not_le.mpr h2)

theorem le_of_valuation_lem_376 {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (x y : F)
    (hx : w x ^ 7 ≤ M) (hy : w y ^ 7 ≤ M) : w (x + y) ^ 7 ≤ M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact (pow_le_pow_left' h 7).trans hx
  · exact (pow_le_pow_left' h 7).trans hy

theorem lt_of_valuation_lem_28 {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (x y : F)
    (hx : w x ^ 7 < M) (hy : w y ^ 7 < M) : w (x + y) ^ 7 < M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hx
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hy

theorem lt_of_valuation_lem_38 {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (k y z : F)
    (hk : w k < 1) (hy : w y ^ 7 ≤ M) (hz : w z ^ 7 ≤ M) (hM : 0 < M) :
    w (k * y * z) ^ 7 < M ^ 2 := by
  have h_step_5530 : w k ^ 7 < 1 := pow_lt_one₀ zero_le hk (by norm_num)
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
  rw [map_mul, map_mul, mul_pow, mul_pow, mul_assoc]
  calc w k ^ 7 * (w y ^ 7 * w z ^ 7) ≤ w k ^ 7 * M ^ 2 := by
        rw [sq]; exact mul_le_mul' le_rfl (mul_le_mul' hy hz)
    _ < 1 * M ^ 2 := mul_lt_mul_of_pos_right h_step_5530 (zero_lt_iff.mpr hM2)
    _ = M ^ 2 := one_mul _

theorem le_of_valuation_lem_137 {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (h_step_41701 : (2 : F) ≠ 0) (hA : aux_sym_49 2 w δ) (hF : AuxStruct248 w δ q) (g : F) (hg : w (g - 1) < 1) :
    ∃ s r : F, q g / g ^ 2 = s ^ 2 + r ∧ w s ≤ 1 ∧ w r < 1 := by
  set e := g - 1 with he
  have aux_sym_1561 : g = 1 + e := by rw [he]; ring
  have h_step_17737 : w g = 1 := by
    rw [aux_sym_1561, Valuation.map_add_eq_of_lt_left w (by rwa [w.map_one])]; exact w.map_one
  have hg0 : g ≠ 0 := by intro h; rw [h, w.map_zero] at h_step_17737; exact zero_ne_one h_step_17737
  have h_step_51817 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h_step_41701
  have hmax : max (w 1) (w e) = 1 := by rw [w.map_one]; exact max_eq_left hg.le
  have aux_sym_1538 : w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, w.map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have hΔ : w (δ (1 + e) - δ 1 - δ e) ≤ w 2 := by
    have := hA.add 1 e
    rwa [hmax, Nat.cast_ofNat, mul_one] at this
  have aux_sym_1386 : w (q 1 + (δ 1 / 2) ^ 2) ≤ w 2 := by
    have := hF.mul 1 1
    simp only [mul_one, one_mul, one_pow, w.map_one] at this
    rwa [show q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2 = -(q 1 + (δ 1 / 2) ^ 2) by ring,
      Valuation.map_neg] at this
  have hqa : w (q (1 + e) - q 1 - q e - 1 * e - ((δ (1 + e) - δ 1 - δ e) / 2) ^ 2) ≤ w 2 := by
    have := hF.add 1 e
    rwa [hmax, one_pow, mul_one] at this
  have h_step_12378 : w (q e) < 1 := lt_of_le_of_lt (hF.bound e) (pow_lt_one₀ zero_le hg (by norm_num))
  set Δ := δ (1 + e) - δ 1 - δ e with h_step_54219
  set s0 := (Δ + δ 1) / 2 with hs0
  have h_step_23173 : w s0 ≤ 1 := by
    have h : w (Δ + δ 1) ≤ w 2 := (w.map_add _ _).trans (max_le hΔ aux_sym_1538)
    have h' : s0 * 2 = Δ + δ 1 := by rw [hs0]; field_simp
    have h'' : w s0 * w 2 ≤ 1 * w 2 := by rw [← map_mul, h', one_mul]; exact h
    by_contra hc
    rw [not_le] at hc
    exact absurd h'' (not_le.mpr (mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h_step_51817)))
  set aux_sym_6612 := q g - s0 ^ 2 with hr0
  have h_step_19245 : aux_sym_6612 = (q (1 + e) - q 1 - q e - 1 * e - (Δ / 2) ^ 2) + (q 1 + (δ 1 / 2) ^ 2) +
      q e + e + (-(δ 1 * s0)) := by
    rw [hr0, hs0, aux_sym_1561]; field_simp; ring
  have hds : w (-(δ 1 * s0)) < 1 := by
    rw [Valuation.map_neg, map_mul]
    calc w (δ 1) * w s0 ≤ w 2 * 1 := mul_le_mul' aux_sym_1538 h_step_23173
      _ < 1 := by rwa [mul_one]
  have h_step_16297 : w aux_sym_6612 < 1 := by
    rw [h_step_19245]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hds)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hg)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ h_step_12378)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ (lt_of_le_of_lt aux_sym_1386 h2))
    exact lt_of_le_of_lt hqa h2
  refine ⟨s0 / g, aux_sym_6612 / g ^ 2, ?_, ?_, ?_⟩
  · rw [show q g = s0 ^ 2 + aux_sym_6612 by rw [hr0]; ring]; field_simp
  · rw [map_div₀, h_step_17737, div_one]; exact h_step_23173
  · rw [map_div₀, map_pow, h_step_17737, one_pow, div_one]; exact h_step_16297

theorem le_of_valuation_derivation_lem_344 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ q : F → F) (hL : Loc)
    (hu : aux_sym_9970 D u) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hF : AuxStruct248 w δ q) (hO : auxDef_11970 w u) :
    w (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3)) ^ 7 ≤ aux_sym_2 D w u ^ 2 ∧
    ∃ X : F, w (aux_sym_260 D δ q u - X ^ 2 - aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3)) ^ 7 <
        max (aux_sym_2 D w u) (w X ^ 7) ^ 2 ∧
      w (aux_sym_4775 D δ (-u 1 / u 3) (-u 2 / u 3)) ^ 7 ≤ max (aux_sym_2 D w u) (w X ^ 7) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_41701 : (2 : F) ≠ 0 := two_ne_zero
  have hN : ∀ i, w (u i) = aux_sym_4 w u := by
    intro i
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hle : w (u i) ≤ aux_sym_4 w u :=
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    refine le_antisymm hle ?_
    by_contra hc
    rw [not_le] at hc
    have hj' : w (u i) < w (u j) := by rw [← hj]; exact hc
    have := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hj', ← hj] at this
    exact lt_irrefl _ (this.trans_le le_rfl)
  have aux_sym_6804 : aux_sym_4 w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hpp : ∀ i j, pp D w u i j = w (aux_sym_165 D (u i / u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 aux_sym_6804)
  have hle : ∀ i j, w (aux_sym_165 D (u i / u j)) ^ 7 ≤ aux_sym_2 D w u := by
    intro i j
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have h_step_20981 : 0 < aux_sym_2 D w u := by
    obtain ⟨i, j, hij⟩ := hu.aux_sym_8187
    have hx : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
    have ho : aux_sym_165 D (u i / u j) ≠ 0 := div_ne_zero hij hx
    have : w (aux_sym_165 D (u i / u j)) ^ 7 ≠ 0 := pow_ne_zero 7 ((Valuation.ne_zero_iff w).mpr ho)
    exact lt_of_lt_of_le (zero_lt_iff.mpr this) (hle i j)
  have hom : ∀ i, aux_sym_165 D (-u i / u 3) = aux_sym_165 D (u i / u 3) := by
    intro i
    unfold aux_sym_165
    rw [neg_div, map_neg, neg_div_neg_eq]
  have h_step_26305 : ∀ i, w (-u i / u 3 - 1) < 1 := by
    intro i
    have e1 : -u i / u 3 - 1 = -((u i + u 3) / u 3) := by field_simp [hu.ne 3]; ring
    rw [e1, Valuation.map_neg, map_div₀, hN 3]
    by_contra hc
    rw [not_lt] at hc
    have h1 := mul_le_mul' hc (le_refl (aux_sym_4 w u))
    rw [one_mul, div_mul_cancel₀ _ aux_sym_6804] at h1
    exact absurd (hO i 3) (not_lt.mpr h1)
  obtain ⟨sg, aux_sym_5923, hsg, h_step_51692, h_step_41572⟩ := le_of_valuation_lem_137 w δ q h2 h_step_41701 hA hF _ (h_step_26305 1)
  obtain ⟨sh, aux_sym_2058, h_step_45126, h_step_24277, h_step_12100⟩ := le_of_valuation_lem_137 w δ q h2 h_step_41701 hA hF _ (h_step_26305 2)
  have h_step_28323 : aux_sym_260 D δ q u = aux_sym_4775 D δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 +
      (sg ^ 2 + aux_sym_5923) * aux_sym_165 D (u 2 / u 3) ^ 2 + (sh ^ 2 + aux_sym_2058) * aux_sym_165 D (u 1 / u 3) ^ 2 +
      aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3) := by
    unfold aux_sym_260 aux_sym_198
    rw [hsg, h_step_45126, hom 1, hom 2]
  set a := aux_sym_165 D (u 1 / u 3) with ha
  set c := aux_sym_165 D (u 2 / u 3) with hc
  set n := aux_sym_4775 D δ (-u 1 / u 3) (-u 2 / u 3) with hn
  have h_step_35420 : w a ^ 7 ≤ aux_sym_2 D w u := hle 1 3
  have h_step_39693 : w c ^ 7 ≤ aux_sym_2 D w u := hle 2 3
  refine ⟨?_, n + sg * c + sh * a, ?_⟩
  · rw [map_mul, mul_pow, sq]
    exact mul_le_mul' h_step_35420 h_step_39693
  set X := n + sg * c + sh * a with hX
  set M := max (aux_sym_2 D w u) (w X ^ 7) with hM
  have aux_sym_7333 : 0 < M := lt_of_lt_of_le h_step_20981 (le_max_left _ _)
  have haM : w a ^ 7 ≤ M := h_step_35420.trans (le_max_left _ _)
  have hcM : w c ^ 7 ≤ M := h_step_39693.trans (le_max_left _ _)
  have h_step_30511 : w X ^ 7 ≤ M := le_max_right _ _
  have aux_sym_4595 : ∀ s y : F, w s ≤ 1 → w y ^ 7 ≤ M → w (-(s * y)) ^ 7 ≤ M := by
    intro s y hs hy
    rw [Valuation.map_neg, map_mul]
    exact (pow_le_pow_left' (mul_le_of_le_one_left' hs) 7).trans hy
  have h_step_40366 : w n ^ 7 ≤ M := by
    have e2 : n = X + -(sg * c) + -(sh * a) := by rw [hX]; ring
    rw [e2]
    exact le_of_valuation_lem_376 w M _ _ (le_of_valuation_lem_376 w M _ _ h_step_30511 (aux_sym_4595 _ _ h_step_51692 hcM))
      (aux_sym_4595 _ _ h_step_24277 haM)
  refine ⟨?_, h_step_40366⟩
  have h2s : ∀ s : F, w s ≤ 1 → w (-(2 * s)) < 1 := by
    intro s hs
    rw [Valuation.map_neg, map_mul]
    calc w 2 * w s ≤ w 2 * 1 := mul_le_mul' le_rfl hs
      _ < 1 := by rwa [mul_one]
  have h_step_55123 : w (-(2 * sg * sh)) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul]
    calc w 2 * w sg * w sh ≤ w 2 * 1 * 1 := mul_le_mul' (mul_le_mul' le_rfl h_step_51692) h_step_24277
      _ < 1 := by rwa [mul_one, mul_one]
  have aux_sym_7858 : aux_sym_260 D δ q u - X ^ 2 - a * c = aux_sym_5923 * c * c + aux_sym_2058 * a * a + (-(2 * sg)) * n * c +
      (-(2 * sh)) * n * a + (-(2 * sg * sh)) * a * c := by
    rw [h_step_28323, hX]; ring
  rw [aux_sym_7858]
  refine lt_of_valuation_lem_28 w _ _ _ ?_ (lt_of_valuation_lem_38 w M _ _ _ h_step_55123 haM hcM aux_sym_7333)
  refine lt_of_valuation_lem_28 w _ _ _ ?_ (lt_of_valuation_lem_38 w M _ _ _ (h2s _ h_step_24277) h_step_40366 haM aux_sym_7333)
  refine lt_of_valuation_lem_28 w _ _ _ ?_ (lt_of_valuation_lem_38 w M _ _ _ (h2s _ h_step_51692) h_step_40366 hcM aux_sym_7333)
  exact lt_of_valuation_lem_28 w _ _ _ (lt_of_valuation_lem_38 w M _ _ _ h_step_41572 hcM hcM aux_sym_7333)
    (lt_of_valuation_lem_38 w M _ _ _ h_step_12100 haM haM aux_sym_7333)

theorem eq_zero_of_valuation_lem_10 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {p : ℕ}
    (hA : aux_sym_49 p w δ) : δ 0 = 0 := by
  have h := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
  simpa using h

theorem le_of_valuation_lem_64 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := eq_zero_of_valuation_lem_10 hA
  have h1 := hA.mul 1 1
  have h2 := hA.add 1 (-1)
  simp only [mul_one, one_mul, map_one, Valuation.map_neg, max_self, add_neg_cancel, h0,
    Nat.cast_ofNat] at h1 h2
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) + (δ 1 - δ 1 - δ 1) := by ring
  rw [e]
  exact Valuation.map_add_le w (by rwa [Valuation.map_neg]) h1

theorem le_of_valuation_lem_307 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (h : w (x - y) ≤ M) (hy : w y ≤ M) : w x ≤ M := by
  simpa using Valuation.map_add_le w h hy

theorem eq_of_derivation_lem_349 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : aux_sym_165 D (-x) = aux_sym_165 D x := by
  simp [aux_sym_165, neg_div_neg_eq]

theorem eq_of_derivation_lem_768 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : aux_sym_4775 D δ g h = -aux_sym_4775 D δ h g := by
  simp only [aux_sym_4775, symbol]
  ring

theorem le_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) (h_step_15702 : (2 : F) ≠ 0) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h) ≤ w (aux_sym_165 D h) := by
  have hm := hA.mul g g'
  simp only [Nat.cast_ofNat] at hm
  obtain ⟨A, h_step_53407⟩ : ∃ A, A = δ (g * g') - g * δ g' - g' * δ g := ⟨_, rfl⟩
  rw [← h_step_53407] at hm
  have e : aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h = A * aux_sym_165 D h / (g * g' * 2) := by
    have hd : δ (g * g') = A + g * δ g' + g' * δ g := by rw [h_step_53407]; ring
    simp only [aux_sym_4775, symbol, aux_sym_165, hd, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_mul, map_mul, map_mul]
  have hpos : 0 < w g * w g' * w 2 := by
    simp only [zero_lt_iff, ne_eq, mul_eq_zero, Valuation.zero_iff, not_or]
    exact ⟨⟨hg, hg'⟩, h_step_15702⟩
  rw [div_le_iff₀ hpos]
  calc w A * w (aux_sym_165 D h) ≤ w 2 * (w g * w g') * w (aux_sym_165 D h) := mul_le_mul_left hm _
    _ = w (aux_sym_165 D h) * (w g * w g' * w 2) := by ac_rfl

theorem le_of_valuation_derivation_lem_406 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) (h_step_15702 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (aux_sym_4775 D δ (-g) h - aux_sym_4775 D δ g h) ≤ w (aux_sym_165 D h) := by
  have h1 := le_of_valuation_derivation_lem D w δ hA h_step_15702 (neg_ne_zero.mpr one_ne_zero) hg hh
  rw [neg_one_mul] at h1
  have h0 : w (aux_sym_4775 D δ (-1) h) ≤ w (aux_sym_165 D h) := by
    have hn := le_of_valuation_lem_64 hA
    have e : aux_sym_4775 D δ (-1) h = -(δ (-1) * aux_sym_165 D h / 2) := by
      simp only [aux_sym_4775, symbol, aux_sym_165, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
        sub_zero]
      field_simp
    rw [e, Valuation.map_neg, map_div₀, map_mul]
    have hp : 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h_step_15702)
    rw [div_le_iff₀ hp]
    calc w (δ (-1)) * w (aux_sym_165 D h) ≤ w 2 * w (aux_sym_165 D h) := mul_le_mul_left hn _
      _ = w (aux_sym_165 D h) * w 2 := mul_comm _ _
  have e2 : aux_sym_4775 D δ (-g) h - aux_sym_4775 D δ g h =
      (aux_sym_4775 D δ (-g) h - aux_sym_4775 D δ (-1) h - aux_sym_4775 D δ g h) + aux_sym_4775 D δ (-1) h := by ring
  rw [e2]
  exact Valuation.map_add_le w h1 h0

theorem le_of_valuation_derivation_lem_100 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ)
    (h_step_15702 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (aux_sym_4775 D δ g (-h) - aux_sym_4775 D δ g h) ≤ w (aux_sym_165 D g) := by
  have e : aux_sym_4775 D δ g (-h) - aux_sym_4775 D δ g h = -(aux_sym_4775 D δ (-h) g - aux_sym_4775 D δ h g) := by
    rw [eq_of_derivation_lem_768 D δ g (-h), eq_of_derivation_lem_768 D δ g h]
    ring
  rw [e, Valuation.map_neg]
  exact le_of_valuation_derivation_lem_406 D w δ hA h_step_15702 hh hg

theorem le_of_valuation_derivation_lem_167 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ)
    (h_step_15702 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (aux_sym_4775 D δ (g / g') h - (aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h)) ≤ w (aux_sym_165 D h) := by
  have h1 := le_of_valuation_derivation_lem D w δ hA h_step_15702 (div_ne_zero hg hg') hg' hh
  rw [div_mul_cancel₀ g hg'] at h1
  have e : aux_sym_4775 D δ (g / g') h - (aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h) =
      -(aux_sym_4775 D δ g h - aux_sym_4775 D δ (g / g') h - aux_sym_4775 D δ g' h) := by ring
  rw [e, Valuation.map_neg]
  exact h1

theorem le_of_valuation_derivation_lem_236 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ)
    (h_step_15702 : (2 : F) ≠ 0) {g h h' : F} (hg : g ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0) :
    w (aux_sym_4775 D δ g (h / h') - (aux_sym_4775 D δ g h - aux_sym_4775 D δ g h')) ≤ w (aux_sym_165 D g) := by
  have e : aux_sym_4775 D δ g (h / h') - (aux_sym_4775 D δ g h - aux_sym_4775 D δ g h') =
      -(aux_sym_4775 D δ (h / h') g - (aux_sym_4775 D δ h g - aux_sym_4775 D δ h' g)) := by
    rw [eq_of_derivation_lem_768 D δ g (h / h'), eq_of_derivation_lem_768 D δ g h, eq_of_derivation_lem_768 D δ g h']
    ring
  rw [e, Valuation.map_neg]
  exact le_of_valuation_derivation_lem_167 D w δ hA h_step_15702 hh hh' hg

theorem le_of_valuation_lem_409 {F : Type} [Field F] (w : Valuation F Γ) {x y z X Y Z : F} {M : Γ}
    (hx : w x = w z) (hy : w y = w z) (hz : z ≠ 0) (hk : w (y * X + x * Y) ≤ w (z * Z))
    (hX : w X ≤ M) (aux_sym_5944 : w Z ≤ M) : w Y ≤ M := by
  have h_step_18726 : 0 < w z := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hz)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact h_step_18726.ne hx
  have e : Y = ((y * X + x * Y) - y * X) / x := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hx0]
  rw [e, map_div₀, hx, div_le_iff₀ h_step_18726]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · refine hk.trans ?_
    rw [map_mul, mul_comm]
    exact mul_le_mul_left aux_sym_5944 _
  · rw [map_mul, hy, mul_comm]
    exact mul_le_mul_left hX _

theorem of_derivation_lem_214 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_9970 D u) (σ : Equiv.Perm (Fin 4)) : aux_sym_9970 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem le_of_valuation_derivation_lem_26 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ q : F → F) (hL : Loc)
    (hu : aux_sym_9970 D u) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hF : AuxStruct248 w δ q) (hO : auxDef_11970 w u) :
    aux_sym_1578 D w δ u ≤ max (aux_sym_2 D w u) (w (aux_sym_4775 D δ (-u 1 / u 3) (-u 2 / u 3)) ^ 7) := by
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  obtain ⟨⟨-, -, h_step_22316, -⟩, -⟩ := hL
  have aux_sym_8036 : ∀ i, u i ≠ 0 := hu.ne
  have aux_sym_3246 : ∀ i, w (u i) = aux_sym_4 w u := by
    intro i
    have hle : w (u i) ≤ aux_sym_4 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    by_contra hne'
    have hlt : w (u i) < w (u j) := lt_of_lt_of_eq (lt_of_le_of_ne hle hne') hj
    have h := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hlt] at h
    exact (lt_irrefl _) (lt_of_lt_of_eq h hj)
  have aux_sym_6804 : aux_sym_4 w u ≠ 0 := by
    rw [← aux_sym_3246 0]
    exact (Valuation.ne_zero_iff w).mpr (aux_sym_8036 0)
  have hnA : ∀ v : Fin 4 → F, (∀ i, w (v i) = aux_sym_4 w u) → aux_sym_4 w v = aux_sym_4 w u := by
    intro v aux_sym_6589
    refine le_antisymm (Finset.sup_le fun i _ => (aux_sym_6589 i).le) ?_
    rw [← aux_sym_6589 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  have hjk : ∀ v : Fin 4 → F, (∀ i, w (v i) = aux_sym_4 w u) →
      aux_sym_7353 D w δ v = w (aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
    intro v aux_sym_6589
    unfold aux_sym_7353
    rw [hnA v aux_sym_6589, map_mul, map_pow, map_prod]
    simp only [aux_sym_6589, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 4 aux_sym_6804)
  obtain ⟨E, h_step_41183⟩ : ∃ E, E = Finset.univ.sup fun c : Fin 4 × Fin 4 =>
      w (aux_sym_165 D (u c.1 / u c.2)) := ⟨_, rfl⟩
  have hE : ∀ i j, w (aux_sym_165 D (u i / u j)) ≤ E := fun i j => by
    rw [h_step_41183]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (aux_sym_165 D (u c.1 / u c.2)))
      (Finset.mem_univ (i, j))
  have h_step_49655 : E ^ 7 ≤ aux_sym_2 D w u := by
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c : Fin 4 × Fin 4 => w (aux_sym_165 D (u c.1 / u c.2)))
    have hc' : E = w (aux_sym_165 D (u c.1 / u c.2)) := h_step_41183.trans hc
    have hp : pp D w u c.1 c.2 = w (aux_sym_165 D (u c.1 / u c.2)) ^ 7 := by
      unfold pp
      rw [map_mul, map_mul, map_pow, aux_sym_3246, aux_sym_3246, ← sq]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 aux_sym_6804)
    rw [hc', ← hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  obtain ⟨M, h_step_20107⟩ : ∃ M, M = max E (w (aux_sym_4775 D δ (-u 1 / u 3) (-u 2 / u 3))) := ⟨_, rfl⟩
  have hom : ∀ i j, w (aux_sym_165 D (u i / u j)) ≤ M := fun i j => by
    rw [h_step_20107]
    exact le_max_of_le_left (hE i j)
  have h3 : u 3 ≠ 0 := aux_sym_8036 3
  have hq : ∀ i j, u i / u j ≠ 0 := fun i j => div_ne_zero (aux_sym_8036 i) (aux_sym_8036 j)
  have s0 : w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ≤ M := by
    have aux_sym_5952 : w (aux_sym_4775 D δ (-(u 1 / u 3)) (-(u 2 / u 3))) ≤ M := by
      rw [h_step_20107, ← neg_div, ← neg_div]
      exact le_max_right _ _
    have hA1 := le_of_valuation_derivation_lem_406 D w δ hA h_step_15702 (hq 1 3) (neg_ne_zero.mpr (hq 2 3))
    rw [eq_of_derivation_lem_349, Valuation.map_sub_swap] at hA1
    have hB := le_of_valuation_lem_307 w (hA1.trans (hom 2 3)) aux_sym_5952
    have hA2 := le_of_valuation_derivation_lem_100 D w δ hA h_step_15702 (hq 1 3) (hq 2 3)
    rw [Valuation.map_sub_swap] at hA2
    exact le_of_valuation_lem_307 w (hA2.trans (hom 1 3)) hB
  have aux_sym_6142 := (h_step_22316 K F D u hu w δ q h2 hA hF (aux_sym_3246 3)).1
  have s1 : w (aux_sym_4775 D δ (u 0 / u 3) (u 2 / u 3)) ≤ M :=
    le_of_valuation_lem_409 w ((aux_sym_3246 0).trans (aux_sym_3246 3).symm) ((aux_sym_3246 1).trans (aux_sym_3246 3).symm) h3 aux_sym_6142
      s0 (hom 2 3)
  have h_step_30348 : ∀ i, w ((u ∘ Equiv.swap 1 2) i) = aux_sym_4 w u := fun i => aux_sym_3246 _
  have aux_sym_969 := (h_step_22316 K F D (u ∘ Equiv.swap 1 2) (of_derivation_lem_214 hu _) w δ q h2 hA hF
    (by rw [hnA _ h_step_30348]; exact h_step_30348 3)).1
  have e0 : Equiv.swap (1 : Fin 4) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have e1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := Equiv.swap_apply_left _ _
  have e2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := Equiv.swap_apply_right _ _
  have aux_sym_7858 : Equiv.swap (1 : Fin 4) 2 3 = 3 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp only [Function.comp_apply, e0, e1, e2, aux_sym_7858] at aux_sym_969
  have s2 : w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) ≤ M := by
    have hX : w (aux_sym_4775 D δ (u 2 / u 3) (u 1 / u 3)) ≤ M := by
      rw [eq_of_derivation_lem_768, Valuation.map_neg]
      exact s0
    have h' := le_of_valuation_lem_409 w ((aux_sym_3246 0).trans (aux_sym_3246 3).symm) ((aux_sym_3246 2).trans (aux_sym_3246 3).symm)
      h3 aux_sym_969 hX (hom 1 3)
    rw [eq_of_derivation_lem_768, Valuation.map_neg]
    exact h'
  have hba : (u 1 / u 3) / (u 0 / u 3) = u 1 / u 0 := by field_simp
  have hca : (u 2 / u 3) / (u 0 / u 3) = u 2 / u 0 := by field_simp
  have aux_sym_7098 : w (aux_sym_4775 D δ (u 1 / u 0) (u 2 / u 0)) ≤ M := by
    have t1 := le_of_valuation_derivation_lem_167 D w δ hA h_step_15702 (hq 1 3) (hq 0 3)
      (div_ne_zero (hq 2 3) (hq 0 3))
    rw [hba, hca] at t1
    have t2 := le_of_valuation_derivation_lem_236 D w δ hA h_step_15702 (hq 1 3) (hq 2 3) (hq 0 3)
    rw [hca] at t2
    have aux_sym_9222 := le_of_valuation_derivation_lem_236 D w δ hA h_step_15702 (hq 0 3) (hq 2 3) (hq 0 3)
    rw [hca] at aux_sym_9222
    have aux_sym_9233 : aux_sym_4775 D δ (u 0 / u 3) (u 0 / u 3) = 0 := by simp [aux_sym_4775, symbol]
    rw [aux_sym_9233, sub_zero] at aux_sym_9222
    have aux_sym_8407 : w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 0)) ≤ M :=
      le_of_valuation_lem_307 w (t2.trans (hom 1 3)) (Valuation.map_sub_le w s0 s2)
    have aux_sym_6691 : w (aux_sym_4775 D δ (u 0 / u 3) (u 2 / u 0)) ≤ M := le_of_valuation_lem_307 w (aux_sym_9222.trans (hom 0 3)) s1
    exact le_of_valuation_lem_307 w (t1.trans (hom 2 0)) (Valuation.map_sub_le w aux_sym_8407 aux_sym_6691)
  unfold aux_sym_1578
  refine Finset.sup_le fun k _ => ?_
  rw [hjk (u ∘ Equiv.swap 0 k) fun i => aux_sym_3246 _]
  have hb : w (aux_sym_4775 D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ M := by
    fin_cases k <;> simp [Equiv.swap_apply_def] <;> assumption
  rw [h_step_20107] at hb
  rcases le_max_iff.mp hb with h | h
  · exact le_max_of_le_left ((pow_le_pow_left' h 7).trans h_step_49655)
  · exact le_max_of_le_right (pow_le_pow_left' h 7)

theorem le_of_valuation_lem_224 {F : Type} [Field F] (w : Valuation F Γ) (H X P : F) (e J n : Γ)
    (hP : w P ^ 7 ≤ e ^ 2) (hX : w (H - X ^ 2 - P) ^ 7 < max e (w X ^ 7) ^ 2)
    (hn : n ≤ max e (w X ^ 7)) (aux_sym_5952 : J ≤ max e n) (hH : w H ^ 7 < max e J ^ 2) :
    J ≤ e ∧ w H ^ 7 < e ^ 2 := by
  have h_step_42711 : J ≤ e := by
    by_contra hc
    push Not at hc
    have aux_sym_9403 : e < n := by
      rcases lt_max_iff.1 (lt_of_lt_of_le hc aux_sym_5952) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    have h_step_6023 : J ≤ n := by rwa [max_eq_right aux_sym_9403.le] at aux_sym_5952
    have h_step_38403 : e < w X ^ 7 := by
      rcases lt_max_iff.1 (lt_of_lt_of_le aux_sym_9403 hn) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    rw [max_eq_right h_step_38403.le] at hX hn
    have hsq : (w X ^ 7) ^ 2 = w (X ^ 2) ^ 7 := by
      simp only [w.map_pow, ← pow_mul]
    have hP2 : w P < w (X ^ 2) := by
      apply lt_of_pow_lt_pow_left' 7
      rw [← hsq]
      exact lt_of_le_of_lt hP (pow_lt_pow_left₀ h_step_38403 zero_le two_ne_zero)
    have hR : w (H - X ^ 2 - P) < w (X ^ 2) := by
      apply lt_of_pow_lt_pow_left' 7
      rwa [← hsq]
    have h_step_41736 : w (P + (H - X ^ 2 - P)) < w (X ^ 2) := w.map_add_lt hP2 hR
    have h_step_37984 : w H = w (X ^ 2) := by
      have hsplit : H = X ^ 2 + (P + (H - X ^ 2 - P)) := by ring
      rw [hsplit, w.map_add_eq_of_lt_left h_step_41736]
    have h_step_34892 : max e J ^ 2 ≤ w H ^ 7 := by
      rw [max_eq_right hc.le, h_step_37984, ← hsq]
      exact pow_le_pow_left' (h_step_6023.trans hn) 2
    exact absurd hH (not_lt.2 h_step_34892)
  refine ⟨h_step_42711, ?_⟩
  rwa [max_eq_left h_step_42711] at hH

theorem eq_of_valuation_lem_377 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (c : Γ)
    (aux_sym_6589 : ∀ k, w (v k) = c) : aux_sym_4 w v = c := by
  apply le_antisymm
  · exact Finset.sup_le fun k _ => (aux_sym_6589 k).le
  · rw [← aux_sym_6589 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)

theorem eq_of_valuation_derivation_lem_342 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (c : Γ) (aux_sym_6589 : ∀ k, w (v k) = c) (hc : c ≠ 0)
    (i j : Fin 4) : pp D w v i j = w (aux_sym_165 D (v i / v j)) ^ 7 := by
  unfold pp
  rw [eq_of_valuation_lem_377 w v c aux_sym_6589, map_mul, map_mul, map_pow, aux_sym_6589, aux_sym_6589,
    show c * c * w (aux_sym_165 D (v i / v j)) ^ 7 = w (aux_sym_165 D (v i / v j)) ^ 7 * c ^ 2 by
      rw [sq, mul_comm]]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hc)

theorem eq_of_derivation_lem_144 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold aux_sym_165
  rw [h]
  field_simp
  ring

theorem eq_of_valuation_lem_69 {F : Type} [Field F] {w : Valuation F Γ} {u : Fin 4 → F}
    (hO : auxDef_11970 w u) (k : Fin 4) : w (u k) = aux_sym_4 w u := by
  obtain ⟨aux_sym_5270, -, aux_sym_6142⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hle : w (u k) ≤ aux_sym_4 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h1 : w (u aux_sym_5270) = aux_sym_4 w u := aux_sym_6142.symm
  have h2 := hO aux_sym_5270 k
  rw [Valuation.map_add_eq_of_lt_left w (h1 ▸ hlt), h1] at h2
  exact lt_irrefl _ h2

theorem of_derivation_lem_184 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) (X : F)
    (hX : S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 u - X ^ 2 - aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3)) ^ 7 <
      max (aux_sym_2 D S.aux_sym_6643 u) (S.aux_sym_6643 X ^ 7) ^ 2)
    (hH : S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 u) ^ 7 < aux_sym_2 D S.aux_sym_6643 u ^ 2) :
    derivationDef_35 u S (X / aux_sym_165 D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, aux_sym_5944, hO⟩ := hS
  have hN : ∀ k, S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u := eq_of_valuation_lem_69 hO
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero S.aux_sym_6643).2 (hu.ne 0)
  have hpp : ∀ i j, pp D S.aux_sym_6643 u i j = S.aux_sym_6643 (aux_sym_165 D (u i / u j)) ^ 7 :=
    eq_of_valuation_derivation_lem_342 D S.aux_sym_6643 u _ hN aux_sym_6804
  have h_step_14904 : ∀ (t : Fin 3) i j,
      pp D S.aux_sym_6643 (aux_sym_7863 t u) i j = S.aux_sym_6643 (aux_sym_165 D (aux_sym_7863 t u i / aux_sym_7863 t u j)) ^ 7 :=
    fun t => eq_of_valuation_derivation_lem_342 D S.aux_sym_6643 (aux_sym_7863 t u) _ (fun k => hN _) aux_sym_6804
  have hx : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hu.ne k) (hu.ne 3)
  have hdiff : ∀ i j, aux_sym_165 D (u i / u j) = aux_sym_165 D (u i / u 3) - aux_sym_165 D (u j / u 3) := by
    intro i j
    rw [← eq_of_derivation_lem_144 D (hx i) (hx j)]
    congr 1
    field_simp [hu.ne i, hu.ne j, hu.ne 3]
  have h_step_32283 : aux_sym_165 D (u 3 / u 3) = 0 := by
    rw [div_self (hu.ne 3)]
    simp [aux_sym_165]
  obtain ⟨M, hM⟩ : ∃ M, M = max (max (S.aux_sym_6643 (aux_sym_165 D (u 0 / u 3))) (S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))))
      (S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3))) := ⟨_, rfl⟩
  have haM : ∀ k, S.aux_sym_6643 (aux_sym_165 D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k <;> simp [hM, h_step_32283]
  have hom : ∀ i j, S.aux_sym_6643 (aux_sym_165 D (u i / u j)) ≤ M := fun i j => by
    rw [hdiff]
    exact (S.aux_sym_6643.map_sub _ _).trans (max_le (haM i) (haM j))
  have h_step_18258 : aux_sym_2 D S.aux_sym_6643 u ≤ M ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    exact Finset.sup_le fun c _ => by
      rw [hpp]
      exact pow_le_pow_left₀ zero_le (hom _ _) 7
  have h_step_50730 : ∀ k, S.aux_sym_6643 (aux_sym_165 D (u k / u 3)) ^ 7 ≤ aux_sym_2 D S.aux_sym_6643 u := fun k => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2)
      (Finset.mem_univ (k, 3))
  have hMk : ∃ k, S.aux_sym_6643 (aux_sym_165 D (u k / u 3)) = M := by
    rcases le_total (max (S.aux_sym_6643 (aux_sym_165 D (u 0 / u 3))) (S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))))
      (S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3))) with h | h
    · exact ⟨2, by rw [hM, max_eq_right h]⟩
    · rcases le_total (S.aux_sym_6643 (aux_sym_165 D (u 0 / u 3))) (S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) with h' | h'
      · exact ⟨1, by rw [hM, max_eq_left h, max_eq_right h']⟩
      · exact ⟨0, by rw [hM, max_eq_left h, max_eq_left h']⟩
  have h_step_22610 : M ^ 7 ≤ aux_sym_2 D S.aux_sym_6643 u := by
    obtain ⟨k, hk⟩ := hMk
    rw [← hk]
    exact h_step_50730 k
  have aux_sym_7333 : M ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hu.aux_sym_8187
    intro h0
    have h1 := hom i j
    rw [h0] at h1
    have h2 := (map_eq_zero S.aux_sym_6643).1 (le_antisymm h1 zero_le)
    exact div_ne_zero hij (div_ne_zero (hu.ne i) (hu.ne j)) h2
  have h_step_47355 : 0 < M := zero_lt_iff.2 aux_sym_7333
  have hsum : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = -1 := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    field_simp [hu.ne 3]
    linear_combination h
  have hDs : D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3) = 0 := by
    rw [← map_add, ← map_add, hsum]
    simp
  have hR : aux_sym_165 D (u 0 / u 3) + aux_sym_165 D (u 1 / u 3) + aux_sym_165 D (u 2 / u 3) =
      aux_sym_165 D (u 0 / u 3) * (u 0 / u 3 + 1) + aux_sym_165 D (u 1 / u 3) * (u 1 / u 3 + 1) +
        aux_sym_165 D (u 2 / u 3) * (u 2 / u 3 + 1) := by
    have e : ∀ k, aux_sym_165 D (u k / u 3) * (u k / u 3) = D (u k / u 3) :=
      fun k => div_mul_cancel₀ _ (hx k)
    linear_combination -(e 0) - e 1 - e 2 - hDs
  have hη : ∀ k, S.aux_sym_6643 (u k / u 3 + 1) < 1 := fun k => by
    rw [show u k / u 3 + 1 = (u k + u 3) / u 3 by field_simp [hu.ne 3], map_div₀, hN 3]
    exact (div_lt_one₀ (zero_lt_iff.2 aux_sym_6804)).2 (hO k 3)
  have h_step_12338 : ∀ k, S.aux_sym_6643 (aux_sym_165 D (u k / u 3) * (u k / u 3 + 1)) < M := fun k => by
    rw [map_mul]
    calc _ ≤ M * S.aux_sym_6643 (u k / u 3 + 1) := by gcongr; exact haM k
      _ < M * 1 := mul_lt_mul_of_pos_left (hη     k) h_step_47355
      _ = M := mul_one M
  have h_step_14193 : S.aux_sym_6643 (aux_sym_165 D (u 0 / u 3) + aux_sym_165 D (u 1 / u 3) + aux_sym_165 D (u 2 / u 3)) < M := by
    rw [hR]
    exact S.aux_sym_6643.map_add_lt (S.aux_sym_6643.map_add_lt (h_step_12338 0) (h_step_12338 1)) (h_step_12338 2)
  have h2 : S.aux_sym_6643 2 < 1 := by
    have h := S.small
    simpa using h
  have h_step_50112 : ∀ y, S.aux_sym_6643 y ≤ M → S.aux_sym_6643 (2 * y) < M := fun y hy => by
    rw [map_mul]
    calc S.aux_sym_6643 2 * S.aux_sym_6643 y ≤ S.aux_sym_6643 2 * M := by gcongr
      _ < 1 * M := mul_lt_mul_of_pos_right h2               h_step_47355
      _ = M := one_mul M
  have hz : ∀ t, aux_sym_2 D S.aux_sym_6643 u ≤ aux_sym_6 D S.aux_sym_6643 (aux_sym_7863 t u) := fun t => not_lt.1 fun h => aux_sym_5944 ⟨t, h⟩
  have key : ∀ y z : F, S.aux_sym_6643 y < M → S.aux_sym_6643 z < M →
      ¬ aux_sym_2 D S.aux_sym_6643 u ≤ max (S.aux_sym_6643 y ^ 7) (S.aux_sym_6643 z ^ 7) := by
    intro y z hy hz' h
    have h7 := h.trans_lt (max_lt (pow_lt_pow_left₀ hy zero_le (by norm_num))
      (pow_lt_pow_left₀ hz' zero_le (by norm_num)))
    exact lt_irrefl _ (h_step_22610.trans_lt h7)
  have n0 : aux_sym_6 D S.aux_sym_6643 (aux_sym_7863 0 u) =
      max (S.aux_sym_6643 (aux_sym_165 D (u 0 / u 1)) ^ 7) (S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3)) ^ 7) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    rw [h_step_14904, h_step_14904]
    rfl
  have n1 : aux_sym_6 D S.aux_sym_6643 (aux_sym_7863 1 u) =
      max (S.aux_sym_6643 (aux_sym_165 D (u 0 / u 2)) ^ 7) (S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 7) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    rw [h_step_14904, h_step_14904]
    rfl
  have aux_sym_6544 : aux_sym_6 D S.aux_sym_6643 (aux_sym_7863 2 u) =
      max (S.aux_sym_6643 (aux_sym_165 D (u 0 / u 3)) ^ 7) (S.aux_sym_6643 (aux_sym_165 D (u 2 / u 1)) ^ 7) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    rw [h_step_14904, h_step_14904]
    rfl
  have hc' : S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3)) = M := by
    by_contra aux_sym_8036
    have hlt := lt_of_le_of_ne (haM 2) aux_sym_8036
    refine key (aux_sym_165 D (u 0 / u 1)) (aux_sym_165 D (u 2 / u 3)) ?_ hlt (n0 ▸ hz 0)
    rw [show aux_sym_165 D (u 0 / u 1) = (aux_sym_165 D (u 0 / u 3) + aux_sym_165 D (u 1 / u 3) + aux_sym_165 D (u 2 / u 3)) -
      2 * aux_sym_165 D (u 1 / u 3) - aux_sym_165 D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.aux_sym_6643.map_sub_lt (S.aux_sym_6643.map_sub_lt h_step_14193 (h_step_50112 _ (haM 1))) hlt
  have ha' : S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) = M := by
    by_contra aux_sym_8036
    have hlt := lt_of_le_of_ne (haM 1) aux_sym_8036
    refine key (aux_sym_165 D (u 0 / u 2)) (aux_sym_165 D (u 1 / u 3)) ?_ hlt (n1 ▸ hz 1)
    rw [show aux_sym_165 D (u 0 / u 2) = (aux_sym_165 D (u 0 / u 3) + aux_sym_165 D (u 1 / u 3) + aux_sym_165 D (u 2 / u 3)) -
      aux_sym_165 D (u 1 / u 3) - 2 * aux_sym_165 D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.aux_sym_6643.map_sub_lt (S.aux_sym_6643.map_sub_lt h_step_14193 hlt) (h_step_50112 _ (haM 2))
  have ha0 : S.aux_sym_6643 (aux_sym_165 D (u 0 / u 3)) = M := by
    by_contra aux_sym_8036
    have hlt := lt_of_le_of_ne (haM 0) aux_sym_8036
    refine key (aux_sym_165 D (u 0 / u 3)) (aux_sym_165 D (u 2 / u 1)) hlt ?_ (aux_sym_6544 ▸ hz 2)
    rw [show aux_sym_165 D (u 2 / u 1) = (aux_sym_165 D (u 0 / u 3) + aux_sym_165 D (u 1 / u 3) + aux_sym_165 D (u 2 / u 3)) -
      aux_sym_165 D (u 0 / u 3) - 2 * aux_sym_165 D (u 1 / u 3) by rw [hdiff]; ring]
    exact S.aux_sym_6643.map_sub_lt (S.aux_sym_6643.map_sub_lt h_step_14193 hlt) (h_step_50112 _ (haM 1))
  have hac : S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3) + aux_sym_165 D (u 2 / u 3)) = M := by
    rw [show aux_sym_165 D (u 1 / u 3) + aux_sym_165 D (u 2 / u 3) = -aux_sym_165 D (u 0 / u 3) +
      (aux_sym_165 D (u 0 / u 3) + aux_sym_165 D (u 1 / u 3) + aux_sym_165 D (u 2 / u 3)) by ring,
      S.aux_sym_6643.map_add_eq_of_lt_left, S.aux_sym_6643.map_neg, ha0]
    rw [S.aux_sym_6643.map_neg, ha0]
    exact h_step_14193
  have hP : S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3)) = M ^ 2 := by
    rw [map_mul, ha', hc', sq]
  have h_step_22240 : S.aux_sym_6643 X ^ 7 ≤ aux_sym_2 D S.aux_sym_6643 u := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le, show (S.aux_sym_6643 X ^ 7) ^ 2 = (S.aux_sym_6643 X ^ 2) ^ 7 by
      rw [← pow_mul, ← pow_mul]] at hX
    have hE := lt_of_pow_lt_pow_left₀ 7 zero_le hX
    have h_step_47210 : S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 u) < S.aux_sym_6643 X ^ 2 := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans ?_)
      rw [show (S.aux_sym_6643 X ^ 2) ^ 7 = (S.aux_sym_6643 X ^ 7) ^ 2 by rw [← pow_mul, ← pow_mul]]
      exact pow_lt_pow_left₀ hgt zero_le two_ne_zero
    have hP' : S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3)) < S.aux_sym_6643 X ^ 2 := by
      rw [hP]
      exact pow_lt_pow_left₀ (lt_of_pow_lt_pow_left₀ 7 zero_le (h_step_22610.trans_lt hgt)) zero_le
        two_ne_zero
    have h3 : S.aux_sym_6643 (X ^ 2) < S.aux_sym_6643 X ^ 2 := by
      rw [show X ^ 2 = aux_sym_260 D S.δ0 q0 u - (aux_sym_260 D S.δ0 q0 u - X ^ 2 -
        aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3)) - aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3) by ring]
      exact S.aux_sym_6643.map_sub_lt (S.aux_sym_6643.map_sub_lt h_step_47210 hE) hP'
    rw [map_pow] at h3
    exact lt_irrefl _ h3
  have hmax : max (aux_sym_2 D S.aux_sym_6643 u) (S.aux_sym_6643 X ^ 7) ≤ M ^ 7 := max_le h_step_18258 (h_step_22240.trans h_step_18258)
  have h_step_20359 : (M ^ 7) ^ 2 = (M ^ 2) ^ 7 := by rw [← pow_mul, ← pow_mul]
  have hE : S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 u - X ^ 2 - aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3)) < M ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hX.trans_le ?_)
    rw [← h_step_20359]
    exact pow_le_pow_left₀ zero_le hmax 2
  have h_step_43708 : S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 u) < M ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans_le ?_)
    rw [← h_step_20359]
    exact pow_le_pow_left₀ zero_le h_step_18258 2
  have hY : S.aux_sym_6643 (X ^ 2 - aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3)) < M ^ 2 := by
    rw [show X ^ 2 - aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3) = aux_sym_260 D S.δ0 q0 u -
      (aux_sym_260 D S.δ0 q0 u - X ^ 2 - aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3)) -
      2 * (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3)) by ring]
    refine S.aux_sym_6643.map_sub_lt (S.aux_sym_6643.map_sub_lt h_step_43708 hE) ?_
    rw [map_mul, hP]
    exact mul_lt_of_lt_one_left (pow_pos h_step_47355 2) h2
  have hX2 : S.aux_sym_6643 X ^ 2 = M ^ 2 := by
    rw [← map_pow, ← hP]
    exact S.aux_sym_6643.map_eq_of_sub_lt (by rw [hP]; exact hY)
  have h_step_9326 : S.aux_sym_6643 X = M :=
    le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.ge)
  have aux_sym_4153 : aux_sym_165 D (u 1 / u 3) ≠ 0 := fun h => aux_sym_7333 (by rw [← ha', h, map_zero])
  have hτ : S.aux_sym_6643 (X / aux_sym_165 D (u 1 / u 3)) = 1 := by
    rw [map_div₀, h_step_9326, ha', div_self aux_sym_7333]
  refine ⟨aux_sym_4153, ?_, hτ, ?_⟩
  · rw [show aux_sym_165 D (u 2 / u 3) - (X / aux_sym_165 D (u 1 / u 3)) ^ 2 * aux_sym_165 D (u 1 / u 3) =
      -(X ^ 2 - aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3)) / aux_sym_165 D (u 1 / u 3) by
        field_simp
        ring, map_div₀, Valuation.map_neg, ha']
    exact (div_lt_iff₀ h_step_47355).2 (by rw [← sq]; exact hY)
  · have e : (X / aux_sym_165 D (u 1 / u 3) + 1) ^ 2 =
        (aux_sym_165 D (u 1 / u 3) + aux_sym_165 D (u 2 / u 3)) / aux_sym_165 D (u 1 / u 3) +
          ((X ^ 2 - aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3)) / aux_sym_165 D (u 1 / u 3) ^ 2 +
            2 * (X / aux_sym_165 D (u 1 / u 3))) := by
      field_simp
      ring
    have h1 : S.aux_sym_6643 ((aux_sym_165 D (u 1 / u 3) + aux_sym_165 D (u 2 / u 3)) / aux_sym_165 D (u 1 / u 3)) = 1 := by
      rw [map_div₀, hac, ha', div_self aux_sym_7333]
    have hsq : S.aux_sym_6643 ((X / aux_sym_165 D (u 1 / u 3) + 1) ^ 2) = 1 := by
      rw [e, S.aux_sym_6643.map_add_eq_of_lt_left, h1]
      rw [h1]
      refine S.aux_sym_6643.map_add_lt ?_ ?_
      · rw [map_div₀, map_pow, ha']
        exact (div_lt_one₀ (pow_pos h_step_47355 2)).2 hY
      · rw [map_mul, hτ, mul_one]
        exact h2
    rw [map_pow] at hsq
    exact le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))

theorem aux_eq_lem_12391 {a : Γ} (ha : a ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ, a = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ∧
      aux_sym_6360 a = r ∧ aux_sym_9748 a = -n := by
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  refine ⟨(ofLex (Multiplicative.toAdd b)).1, (ofLex (Multiplicative.toAdd b)).2, ?_, ?_, ?_⟩
  · rfl
  · simp [aux_sym_6360, ha]
  · simp [aux_sym_9748, ha]

theorem aux_iff_lem_983 (r s : ℝ) (n m : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ n < m := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem aux_eq_lem_14345 :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem aux_eq_zero_lem_437 : aux_sym_9748 (1 : Γ) = 0 := by
  have h1 := aux_eq_lem_14345
  rw [h1]; simp [aux_sym_9748]

theorem aux_eq_lem_12596 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨r, n, rfl, -, hn⟩ := aux_eq_lem_12391 ha
  obtain ⟨s, m, rfl, -, hm⟩ := aux_eq_lem_12391 hb
  rw [hn, hm, ← WithZero.coe_mul, ← ofAdd_add]
  have h : ((Multiplicative.ofAdd (toLex (r, n) + toLex (s, m)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≠ 0 :=
    WithZero.coe_ne_zero
  simp only [aux_sym_9748, h, dite_false, WithZero.unzero_coe, toAdd_ofAdd]
  show -(n + m) = -n + -m
  ring

theorem aux_eq_lem_14497 {a : Γ} (ha : a ≠ 0) (k : ℕ) : aux_sym_9748 (a ^ k) = k * aux_sym_9748 a := by
  induction k with
  | zero => rw [pow_zero, aux_eq_zero_lem_437]; simp
  | succ k ih =>
    rw [pow_succ, aux_eq_lem_12596 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem aux_eq_lem_4922 (x : Γ) (hx : aux_sym_6360 x = 0) : aux_sym_9748 (max 1 x) = min 0 (aux_sym_9748 x) := by
  by_cases h0 : x = 0
  · subst h0; rw [max_eq_left zero_le, aux_eq_zero_lem_437]; simp [aux_sym_9748]
  obtain ⟨r, n, rfl, hr, hn⟩ := aux_eq_lem_12391 h0
  have hr0 : r = 0 := by rw [← hr, hx]
  subst hr0
  have h1 := aux_eq_lem_14345
  rw [hn]
  rcases le_or_gt n 0 with aux_sym_1930 | aux_sym_1930
  · have : ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤ 1 := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, aux_sym_1930⟩
    rw [max_eq_left this, aux_eq_zero_lem_437]; omega
  · have : (1 : Γ) ≤
        ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, aux_sym_1930.le⟩
    rw [max_eq_right this, ← hn]; omega

theorem aux_lt_lem_71 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ha0 : aux_sym_9748 a = 0) (aux_sym_989 : aux_sym_9748 b = 0)
    (h : a < b) : aux_sym_6360 a < aux_sym_6360 b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := aux_eq_lem_12391 ha
  obtain ⟨s, m, rfl, hs, hm⟩ := aux_eq_lem_12391 hb
  rw [aux_iff_lem_983] at h
  rw [hr, hs]
  rcases h with h | ⟨-, h⟩
  · exact h
  · omega

theorem aux_lt_lem_223 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : aux_sym_6360 a < aux_sym_6360 b) : a < b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := aux_eq_lem_12391 ha
  obtain ⟨s, m, rfl, hs, hm⟩ := aux_eq_lem_12391 hb
  rw [aux_iff_lem_983]; left; rwa [← hr, ← hs]

theorem aux_eq_zero_lem_446 : aux_sym_6360 (1 : Γ) = 0 := by
  have h1 := aux_eq_lem_14345
  rw [h1]; simp [aux_sym_6360]

theorem eq_of_derivation_lem_779 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_123 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : aux_sym_348 p K F D) (d : S.Dir) {x y : F} (h : S.aux_sym_6643 (x - y) < S.aux_sym_6643 y) :
    S.w d x = S.w d y := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hy : y ≠ 0 := by
    intro hy; rw [hy, map_zero] at h; exact absurd h (not_lt.mpr zero_le)
  have h1 := aux_lt_lem_71 ((S.aux_sym_6643.ne_zero_iff).mpr hxy) ((S.aux_sym_6643.ne_zero_iff).mpr hy)
    (S.aux_sym_4058 _) (S.aux_sym_4058 _) h
  rw [← S.size d (x - y), ← S.size d y] at h1
  have h2 := aux_lt_lem_223 (((S.w d).ne_zero_iff).mpr hxy) (((S.w d).ne_zero_iff).mpr hy) h1
  have : x = y + (x - y) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ h2]

theorem lt_of_valuation_lem_18 {F : Type} [Field F] (v : Valuation F Γ) {s x : F} {N α : Γ}
    (hs : v s < N) (hx : v x ≤ α) (hα : α ≠ 0) : v (s * x) < N * α := by
  rw [map_mul]
  calc v s * v x ≤ v s * α := mul_le_mul_right hx _
    _ < N * α := (mul_lt_mul_iff_left₀ (zero_lt_iff.mpr hα)).mpr hs

theorem eq_of_derivation_lem_53 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ) (d : S.Dir) :
    aux_sym_9748 (aux_sym_2 D (S.w d) u) = 7 * (aux_sym_9748 (S.w d (aux_sym_165 D (u 1 / u 3))) + 2 * min 0 (aux_sym_9748 (S.w d τ))) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨h_step_37854, hCA, hτ1, h_step_28538⟩ := hτ
  have aux_sym_8036 := hu.ne
  have h2 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
  have hN : ∀ j, S.aux_sym_6643 (u j) = aux_sym_4 S.aux_sym_6643 u := by
    intro j
    apply le_antisymm (Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ j))
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.aux_sym_6643 (u i))
    have hk' : aux_sym_4 S.aux_sym_6643 u = S.aux_sym_6643 (u k) := hk
    by_contra hlt
    rw [not_le, hk] at hlt
    have := hO k j
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hk'] at this
    exact lt_irrefl _ this
  have hU : ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    rw [← Valuation.map_neg (S.w d) (u 3)]
    apply eq_of_derivation_lem_123
    rw [Valuation.map_neg, sub_neg_eq_add, hN 3]
    exact hO i 3
  have h_step_3918 : aux_sym_4 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hU i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3 : S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (aux_sym_8036 3)
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = fun i => aux_sym_165 D (u i) := ⟨_, rfl⟩
  have hom : ∀ i j, aux_sym_165 D (u i / u j) = E i - E j := fun i j => by
    rw [hE]; exact eq_of_derivation_lem_779 D (aux_sym_8036 i) (aux_sym_8036 j)
  have he : ∀ i, u i * E i = D (u i) := fun i => by
    rw [hE]; simp only [aux_sym_165]; field_simp [aux_sym_8036 i]
  rw [hom] at h_step_37854 hCA
  rw [hom] at hCA
  rw [hom]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    have := congrArg D hsum; simpa [map_add] using this
  have hrel : u 0 * (E 0 - E 3) + u 1 * (E 1 - E 3) + u 2 * (E 2 - E 3) = 0 := by
    linear_combination he 0 + he 1 + he 2 + he 3 + hD - E 3 * hsum
  set A := E 1 - E 3 with h_step_53407
  set B := E 0 - E 3 with h_step_18648
  set C := E 2 - E 3 with h_step_29206
  set α := S.aux_sym_6643 A with hα
  have hα0 : α ≠ 0 := (S.aux_sym_6643.ne_zero_iff).mpr h_step_37854
  have h_step_56037 : (0 : Γ) < α := zero_lt_iff.mpr hα0
  have h_step_55697 : S.aux_sym_6643 (u 3) ≠ 0 := (S.aux_sym_6643.ne_zero_iff).mpr (aux_sym_8036 3)
  have hQ : S.aux_sym_6643 (τ ^ 2 * A) = α := by rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hP : S.aux_sym_6643 ((τ + 1) ^ 2 * A) = α := by rw [map_mul, map_pow, h_step_28538, one_pow, one_mul]
  have h_step_18860 : S.aux_sym_6643 (τ * A) = α := by rw [map_mul, hτ1, one_mul]
  have hC : S.aux_sym_6643 C = α := by
    rw [← hQ]; apply Valuation.map_eq_of_sub_lt; rw [hQ]; exact hCA
  have hB : S.aux_sym_6643 B ≤ α := by
    have e1 : u 0 * B = -(u 1 * A + u 2 * C) := by linear_combination hrel
    have e2 : S.aux_sym_6643 (u 0 * B) ≤ S.aux_sym_6643 (u 3) * α := by
      rw [e1, Valuation.map_neg]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, hN 1, hN 3]
      · rw [map_mul, hN 2, hN 3, hC]
    rw [map_mul, hN 0, ← hN 3] at e2
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr h_step_55697)).mp e2
  have h_step_53569 : ∀ x : F, S.aux_sym_6643 x ≤ α → S.aux_sym_6643 (2 * x) < α := fun x hx => by
    rw [map_mul]
    calc S.aux_sym_6643 2 * S.aux_sym_6643 x ≤ S.aux_sym_6643 2 * α := mul_le_mul_right hx _
      _ < α := mul_lt_of_lt_one_left h_step_56037 h2
  have aux_sym_4595 : ∀ i x, S.aux_sym_6643 x ≤ α → S.aux_sym_6643 ((u i + u 3) * x) < S.aux_sym_6643 (u 3) * α := fun i x hx =>
    lt_of_valuation_lem_18 _ (by rw [hN 3]; exact hO i 3) hx hα0
  have h_step_14362 : S.aux_sym_6643 (B + A + C) < α := by
    have e1 : u 3 * (B + A + C) = (u 0 + u 3) * B + (u 1 + u 3) * A + (u 2 + u 3) * C := by
      linear_combination -hrel
    have e2 : S.aux_sym_6643 (u 3 * (B + A + C)) < S.aux_sym_6643 (u 3) * α := by
      rw [e1]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (aux_sym_4595 0 B hB) (aux_sym_4595 1 A le_rfl))
        (aux_sym_4595 2 C hC.le)
    rw [map_mul] at e2
    exact (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr h_step_55697)).mp e2
  have aux_sym_2812 : S.w d C = S.w d (τ ^ 2 * A) := by
    apply eq_of_derivation_lem_123; rw [hQ]; exact hCA
  have aux_sym_1948 : S.w d B = S.w d ((τ + 1) ^ 2 * A) := by
    rw [← Valuation.map_neg (S.w d) B]
    apply eq_of_derivation_lem_123
    rw [hP, show -B - (τ + 1) ^ 2 * A = -(B + A + C) + (C - τ ^ 2 * A) + -(2 * (τ * A)) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ hCA) ?_
    · rw [Valuation.map_neg]; exact h_step_14362
    · rw [Valuation.map_neg]; exact h_step_53569 _ h_step_18860.le
  have h_step_53013 : S.w d (A - C) = S.w d ((τ + 1) ^ 2 * A) := by
    apply eq_of_derivation_lem_123
    rw [hP, show A - C - (τ + 1) ^ 2 * A = -(C - τ ^ 2 * A) + -(2 * (τ * A)) + -(2 * (τ ^ 2 * A))
      by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [Valuation.map_neg]; exact hCA
    · rw [Valuation.map_neg]; exact h_step_53569 _ h_step_18860.le
    · rw [Valuation.map_neg]; exact h_step_53569 _ hQ.le
  have h_step_33738 : S.w d (B - A) = S.w d (τ ^ 2 * A) := by
    rw [← Valuation.map_neg (S.w d) (B - A)]
    apply eq_of_derivation_lem_123
    rw [hQ, show -(B - A) - τ ^ 2 * A = -(B + A + C) + 2 * A + (C - τ ^ 2 * A) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ (h_step_53569 _ le_rfl)) hCA
    rw [Valuation.map_neg]; exact h_step_14362
  have h_step_25368 : S.w d (B - C) = S.w d A := by
    rw [← Valuation.map_neg (S.w d) (B - C)]
    apply eq_of_derivation_lem_123
    rw [show -(B - C) - A = -(B + A + C) + 2 * C by ring]
    refine Valuation.map_add_lt _ ?_ (h_step_53569 _ hC.le)
    rw [Valuation.map_neg]; exact h_step_14362
  set M := max 1 (S.w d τ) with hM
  set T := M ^ 2 * S.w d A with hT
  have hM1 : 1 ≤ M := le_max_left _ _
  have aux_sym_5053 : S.w d A ≤ T := by
    calc S.w d A = 1 * S.w d A := (one_mul _).symm
      _ ≤ T := mul_le_mul_left (one_le_pow_of_one_le' hM1 2) _
  have bQ : S.w d (τ ^ 2 * A) ≤ T := by
    rw [map_mul, map_pow]
    exact mul_le_mul_left (pow_le_pow_left' (le_max_right _ _) 2) _
  have aux_sym_9583 : S.w d ((τ + 1) ^ 2 * A) ≤ T := by
    rw [map_mul, map_pow]
    refine mul_le_mul_left (pow_le_pow_left' ?_ 2) _
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_max_right _ _) ?_)
    rw [map_one]; exact le_max_left _ _

  have h_step_55453 : S.w d (E 0 - E 1) ≤ T := by
    rw [show E 0 - E 1 = B - A by rw [h_step_18648, h_step_53407]; ring, h_step_33738]; exact bQ
  have h_step_3269 : S.w d (E 0 - E 2) ≤ T := by
    rw [show E 0 - E 2 = B - C by rw [h_step_18648, h_step_29206]; ring, h_step_25368]; exact aux_sym_5053
  have h_step_9971 : S.w d (E 0 - E 3) ≤ T := aux_sym_1948.le.trans aux_sym_9583
  have h_step_50904 : S.w d (E 1 - E 2) ≤ T := by
    rw [show E 1 - E 2 = A - C by rw [h_step_53407, h_step_29206]; ring, h_step_53013]; exact aux_sym_9583
  have h_step_12742 : S.w d (E 1 - E 3) ≤ T := aux_sym_5053
  have h_step_27012 : S.w d (E 2 - E 3) ≤ T := aux_sym_2812.le.trans bQ
  have aux_sym_6475 : S.w d (E 1 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact h_step_55453
  have h_step_47305 : S.w d (E 2 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact h_step_3269
  have h_step_21646 : S.w d (E 3 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact h_step_9971
  have h_step_38433 : S.w d (E 2 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact h_step_50904
  have h_step_34104 : S.w d (E 3 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact h_step_12742
  have h_step_13375 : S.w d (E 3 - E 2) ≤ T := by rw [Valuation.map_sub_swap]; exact h_step_27012
  have hV : ∀ i j, S.w d (E i - E j) ≤ T := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | (rw [sub_self, map_zero]; exact zero_le)
      | exact h_step_55453 | exact h_step_3269 | exact h_step_9971 | exact aux_sym_6475 | exact h_step_50904 | exact h_step_12742
      | exact h_step_47305 | exact h_step_38433 | exact h_step_27012 | exact h_step_21646 | exact h_step_34104 | exact h_step_13375
  have hpp : ∀ i j, pp D (S.w d) u i j = S.w d (E i - E j) ^ 7 := by
    intro i j
    show S.w d (u i * u j * aux_sym_165 D (u i / u j) ^ 7) / aux_sym_4 (S.w d) u ^ 2 = _
    rw [map_mul, map_mul, map_pow, hU i, hU j, h_step_3918, hom, pow_two]
    exact mul_div_cancel_left₀ _ (mul_ne_zero hu3 hu3)
  have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D (S.w d) u = T ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by rw [hpp]; exact pow_le_pow_left' (hV c.1 c.2) 7
    · rcases le_total (S.w d τ) 1 with h | h
      · have h_step_39840 : T = S.w d (E 1 - E 3) := by
          show M ^ 2 * S.w d A = S.w d A
          rw [show M = 1 from max_eq_left h, one_pow, one_mul]
        rw [h_step_39840, ← hpp 1 3]
        exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (1, 3))
      · have h_step_39840 : T = S.w d (E 2 - E 3) := by
          show M ^ 2 * S.w d A = S.w d C
          rw [show M = S.w d τ from max_eq_right h, aux_sym_2812, map_mul, map_pow]
        rw [h_step_39840, ← hpp 2 3]
        exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (2, 3))
  have aux_sym_7333 : M ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM1)
  have h_step_22852 : S.w d A ≠ 0 := ((S.w d).ne_zero_iff).mpr h_step_37854
  have aux_sym_4786 : T ≠ 0 := mul_ne_zero (pow_ne_zero 2 aux_sym_7333) h_step_22852
  have hlg : aux_sym_6360 (S.w d τ) = 0 := by rw [S.size d τ, hτ1, aux_eq_zero_lem_446]
  rw [hep, aux_eq_lem_14497 aux_sym_4786 7, hT, aux_eq_lem_12596 (pow_ne_zero 2 aux_sym_7333) h_step_22852,
    aux_eq_lem_14497 aux_sym_7333 2, hM, aux_eq_lem_4922 _ hlg]
  push_cast
  ring

theorem aux_eq_lem_494 {γ : Γ} (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl

theorem aux_eq_lem_8168 (r : ℝ) (n : ℤ) :
    aux_sym_6360 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [aux_sym_6360]

theorem aux_eq_lem_10456 (r : ℝ) (n : ℤ) :
    aux_sym_9748 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [aux_sym_9748]

theorem aux_lem_27766 (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (r + r', n + n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem aux_eq_lem_434 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : aux_sym_9748 (γ * η) = aux_sym_9748 γ + aux_sym_9748 η := by
  obtain ⟨r, n, rfl⟩ := aux_eq_lem_494 hγ
  obtain ⟨r', n', rfl⟩ := aux_eq_lem_494 hη
  rw [aux_lem_27766, aux_eq_lem_10456, aux_eq_lem_10456, aux_eq_lem_10456]
  ring

theorem aux_eq_lem_11039 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : aux_sym_6360 (γ * η) = aux_sym_6360 γ + aux_sym_6360 η := by
  obtain ⟨r, n, rfl⟩ := aux_eq_lem_494 hγ
  obtain ⟨r', n', rfl⟩ := aux_eq_lem_494 hη
  rw [aux_lem_27766, aux_eq_lem_8168, aux_eq_lem_8168, aux_eq_lem_8168]

theorem aux_iff_lem_1838 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) (h : aux_sym_6360 γ = aux_sym_6360 η) :
    γ ≤ η ↔ aux_sym_9748 η ≤ aux_sym_9748 γ := by
  obtain ⟨r, n, rfl⟩ := aux_eq_lem_494 hγ
  obtain ⟨r', n', rfl⟩ := aux_eq_lem_494 hη
  rw [aux_eq_lem_8168, aux_eq_lem_8168] at h
  subst h
  rw [aux_eq_lem_10456, aux_eq_lem_10456, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem aux_lt_lem_1070 {γ η : Γ} (hη : η ≠ 0) (h : aux_sym_6360 γ < aux_sym_6360 η) : γ < η := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact pos_iff_ne_zero.2 hη
  obtain ⟨r, n, rfl⟩ := aux_eq_lem_494 hγ
  obtain ⟨r', n', rfl⟩ := aux_eq_lem_494 hη
  rw [aux_eq_lem_8168, aux_eq_lem_8168] at h
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem aux_eq_zero_lem_974 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  have h : (1 : Γ) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, aux_eq_lem_8168, aux_eq_lem_10456]
  simp

theorem aux_le_lem_7852 {γ η : Γ} (hγ : γ ≠ 0) (h : γ ≤ η) : aux_sym_6360 γ ≤ aux_sym_6360 η := by
  by_contra hlt
  exact absurd h (not_le.mpr (aux_lt_lem_1070 hγ (lt_of_not_ge hlt)))

theorem aux_eq_lem_13695 {γ : Γ} (h : γ ≠ 0) : aux_sym_6360 γ⁻¹ = -aux_sym_6360 γ := by
  have e := aux_eq_lem_11039 h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, aux_eq_zero_lem_974.1] at e
  linarith

theorem aux_eq_lem_9061 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : aux_sym_9748 (γ ^ n) = n * aux_sym_9748 γ := by
  induction n with
  | zero => simp [aux_eq_zero_lem_974.2]
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_434 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem aux_eq_lem_929 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_6360 (max a b) = max (aux_sym_6360 a) (aux_sym_6360 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (aux_le_lem_7852 ha h)]
  · rw [max_eq_left h, max_eq_left (aux_le_lem_7852 hb h)]


def auxDef_1863 (a b : Γ) : Prop := (a = 0 ↔ b = 0) ∧ aux_sym_6360 a = aux_sym_6360 b

theorem aux_lem_30397 {a a' b b' : Γ} (ha : auxDef_1863 a a')
    (hb : auxDef_1863 b b') : auxDef_1863 (a * b) (a' * b') := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    simp [auxDef_1863, h0, e]
  by_cases h1 : b = 0
  · have e : b' = 0 := hb.1.1 h1
    simp [auxDef_1863, h1, e]
  have h_step_51736 : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have h_step_48525 : b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨by simp [h0, h1, h_step_51736, h_step_48525], ?_⟩
  rw [aux_eq_lem_11039 h0 h1, aux_eq_lem_11039 h_step_51736 h_step_48525, ha.2, hb.2]

theorem aux_lem_23314 {a a' : Γ} (ha : auxDef_1863 a a') :
    auxDef_1863 a⁻¹ a'⁻¹ := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    simp [auxDef_1863, h0, e]
  have h_step_51736 : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  refine ⟨by simp [h0, h_step_51736], ?_⟩
  rw [aux_eq_lem_13695 h0, aux_eq_lem_13695 h_step_51736, ha.2]

theorem aux_lem_4347 {a a' b b' : Γ} (ha : auxDef_1863 a a')
    (hb : auxDef_1863 b b') : auxDef_1863 (a / b) (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact aux_lem_30397 ha (aux_lem_23314 hb)

theorem aux_lem_23679 {a a' : Γ} (ha : auxDef_1863 a a') (n : ℕ) :
    auxDef_1863 (a ^ n) (a' ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact aux_lem_30397 ih ha

theorem aux_lem_3383 {a a' b b' : Γ} (ha : auxDef_1863 a a')
    (hb : auxDef_1863 b b') : auxDef_1863 (max a b) (max a' b') := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    rw [h0, e, max_eq_right zero_le, max_eq_right zero_le]
    exact hb
  by_cases h1 : b = 0
  · have e : b' = 0 := hb.1.1 h1
    rw [h1, e, max_eq_left zero_le, max_eq_left zero_le]
    exact ha
  have h_step_51736 : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have h_step_48525 : b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨⟨fun h => absurd h ?_, fun h => absurd h ?_⟩, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_step_51736) (le_max_left _ _))
  · rw [aux_eq_lem_929 h0 h1, aux_eq_lem_929 h_step_51736 h_step_48525, ha.2, hb.2]

theorem of_finset_lem_183 {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, auxDef_1863 (f i) (g i)) : auxDef_1863 (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact aux_lem_3383 (h i) ih

theorem of_derivation_lem_55 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) : auxDef_1863 (S.w d g) (S.aux_sym_6643 g) :=
  ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩

theorem of_derivation_lem_156 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    auxDef_1863 (aux_sym_4 (S.w d) v) (aux_sym_4 S.aux_sym_6643 v) :=
  of_finset_lem_183 _ _ _ fun i => of_derivation_lem_55 S d (v i)

theorem of_derivation_lem_179 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    auxDef_1863 (aux_sym_2 D (S.w d) v) (aux_sym_2 D S.aux_sym_6643 v) :=
  of_finset_lem_183 _ _ _ fun _ =>
    aux_lem_4347 (of_derivation_lem_55 S d _)
      (aux_lem_23679 (of_derivation_lem_156 S d v) 2)

theorem prod_of_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F) :
    auxDef_1863 (aux_sym_7353 D (S.w d) δ v)
      (S.aux_sym_6643 ((∏ i, v i) * aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3) ^ 7) / aux_sym_4 S.aux_sym_6643 v ^ 4) :=
  aux_lem_4347 (of_derivation_lem_55 S d _)
    (aux_lem_23679 (of_derivation_lem_156 S d v) 4)

theorem aux_le_lem_5563 {a a0 b aux_sym_3389 : Γ} (ha : auxDef_1863 a a0)
    (hb : auxDef_1863 b aux_sym_3389) (hba : aux_sym_3389 ≤ a0) (ha0 : a0 ≠ 0) :
    aux_sym_9748 (max a b ^ 14) ≤ 14 * aux_sym_9748 a := by
  have ha' : a ≠ 0 := fun h => ha0 (ha.1.1 h)
  rcases le_total b a with h | h
  · rw [max_eq_left h, aux_eq_lem_9061 ha']
    norm_num
  · have hb' : b ≠ 0 := by
      rintro rfl
      exact ha' (le_antisymm h zero_le)
    have aux_sym_989 : aux_sym_3389 ≠ 0 := fun h' => hb' (hb.1.2 h')
    have h1 : aux_sym_6360 b ≤ aux_sym_6360 a := by
      rw [hb.2, ha.2]
      exact aux_le_lem_7852 aux_sym_989 hba
    have h2 : aux_sym_6360 a ≤ aux_sym_6360 b := aux_le_lem_7852 ha' h
    have h3 := (aux_iff_lem_1838 ha' hb' (le_antisymm h2 h1)).1 h
    rw [max_eq_right h, aux_eq_lem_9061 hb']
    push_cast
    omega


theorem le_of_valuation_derivation_lem_202 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (aux_sym_4775 D δ' g h) ≤ max (w (aux_sym_4775 D δ g h)) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D h))) := by
  have h_step_15702 : (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).1 h2
  have hx : w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hg))]
    exact hc g
  have hy : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hh))]
    exact hc h
  have he : aux_sym_4775 D δ' g h = aux_sym_4775 D δ g h + ((δ' g - δ g - φ * D g) / g * aux_sym_165 D h -
      (δ' h - δ h - φ * D h) / h * aux_sym_165 D g) / 2 := by
    simp only [aux_sym_4775, symbol, aux_sym_165]
    field_simp
    ring
  have hb : w (((δ' g - δ g - φ * D g) / g * aux_sym_165 D h -
      (δ' h - δ h - φ * D h) / h * aux_sym_165 D g) / 2) ≤ max (w (aux_sym_165 D g)) (w (aux_sym_165 D h)) := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 h2)]
    refine le_trans (Valuation.map_sub _ _ _) ?_
    rw [map_mul, map_mul]
    refine max_le ?_ ?_
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hx _) (mul_le_mul_right (le_max_right _ _) _)
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hy _) (mul_le_mul_right (le_max_left _ _) _)
  rw [he]
  exact le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl hb)

theorem aux_le_lem_6091 {a b Q N : Γ} (ha : a ≤ N) (hb : b ≤ N) (hN : N ≠ 0) :
    a * b * Q / N ^ 4 ≤ Q / N ^ 2 := by
  calc a * b * Q / N ^ 4 ≤ N * N * Q / N ^ 4 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (mul_le_mul_left (mul_le_mul' ha hb) Q) _
    _ = Q / N ^ 2 := by
        rw [← sq, show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add],
          mul_div_mul_left _ _ (pow_ne_zero 2 hN)]

theorem aux_le_lem_1203 {a x y N : Γ} (h : x ≤ y) : a * x ^ 7 / N ≤ a * y ^ 7 / N := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) a) _

theorem eq_of_valuation_lem_206 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have e : u i = (u ∘ σ) (σ.symm i) := by simp
    rw [e]
    exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))

theorem prod_le_of_valuation_derivation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0)
    (σ : Equiv.Perm (Fin 4)) (hk : aux_sym_7353 D w δ (u ∘ σ) ≤ aux_sym_2 D w u) :
    w ((∏ i, (u ∘ σ) i) * aux_sym_4775 D δ' ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ^ 7) /
      aux_sym_4 w (u ∘ σ) ^ 4 ≤ aux_sym_2 D w u := by
  set v := u ∘ σ with aux_sym_6589
  have aux_sym_10642 : ∀ i, v i ≠ 0 := fun i => aux_sym_8036 (σ i)
  have hle : ∀ i, w (v i) ≤ aux_sym_4 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hN : aux_sym_4 w v ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (aux_sym_10642 0))) (hle 0))
  have hpp : ∀ i j, pp D w v i j ≤ aux_sym_2 D w u := fun i j => by
    show w (v i * v j * aux_sym_165 D (v i / v j) ^ 7) / aux_sym_4 w v ^ 2 ≤ _
    rw [aux_sym_6589, eq_of_valuation_lem_206]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ i, σ j))
  have h_step_34372 := le_of_valuation_derivation_lem_202 D w δ δ' φ h2 hc (div_ne_zero (aux_sym_10642 1) (aux_sym_10642 3))
    (div_ne_zero (aux_sym_10642 2) (aux_sym_10642 3))
  have hom : ∀ i, w (∏ i, v i) * w (aux_sym_165 D (v i / v 3)) ^ 7 / aux_sym_4 w v ^ 4 ≤ pp D w v i 3 →
      w (∏ i, v i) * w (aux_sym_165 D (v i / v 3)) ^ 7 / aux_sym_4 w v ^ 4 ≤ aux_sym_2 D w u :=
    fun i h => le_trans h (hpp i 3)
  rw [map_mul, map_pow]
  rcases le_max_iff.1 h_step_34372 with h | h
  · refine le_trans (aux_le_lem_1203 h) (le_trans (le_of_eq ?_) hk)
    show _ = w ((∏ i, v i) * aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3) ^ 7) / aux_sym_4 w v ^ 4
    rw [map_mul, map_pow]
  rcases le_max_iff.1 h with h | h
  · refine le_trans (aux_le_lem_1203 h) (hom 1 ?_)
    show _ ≤ w (v 1 * v 3 * aux_sym_165 D (v 1 / v 3) ^ 7) / aux_sym_4 w v ^ 2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (aux_sym_165 D (v 1 / v 3)) ^ 7 / aux_sym_4 w v ^ 4
        = w (v 0) * w (v 2) * (w (v 1) * w (v 3) * w (aux_sym_165 D (v 1 / v 3)) ^ 7) / aux_sym_4 w v ^ 4 := by
          congr 1
          ac_rfl
      _ ≤ _ := aux_le_lem_6091 (hle 0) (hle 2) hN
  · refine le_trans (aux_le_lem_1203 h) (hom 2 ?_)
    show _ ≤ w (v 2 * v 3 * aux_sym_165 D (v 2 / v 3) ^ 7) / aux_sym_4 w v ^ 2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (aux_sym_165 D (v 2 / v 3)) ^ 7 / aux_sym_4 w v ^ 4
        = w (v 0) * w (v 1) * (w (v 2) * w (v 3) * w (aux_sym_165 D (v 2 / v 3)) ^ 7) / aux_sym_4 w v ^ 4 := by
          congr 1
          ac_rfl
      _ ≤ _ := aux_le_lem_6091 (hle 0) (hle 1) hN

theorem ne_zero_of_valuation_derivation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_9970 D u) : aux_sym_2 D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.aux_sym_8187
  have hq : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hN : aux_sym_4 w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu.ne 0)))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  have hp : pp D w u i j ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ (div_ne_zero h hq))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hp)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))))


theorem le_of_derivation_lem_60 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir)
    (hd : ¬ auxDef_5698 D (S.w d) u) :
    AuxNs336 u S d ≤ 14 * aux_sym_9748 (aux_sym_2 D (S.w d) u) := by
  have hu : aux_sym_9970 D u := hS.2.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_step_15702 : (2 : F) ≠ 0 := by
    have e := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at e
  have h2 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_15702
  have hc : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := by
    intro g
    simpa using hφ g
  show aux_sym_9748 (aux_sym_5734 D (S.w d) (S.δ d) u) ≤ _
  rw [aux_sym_5167.aux_sym_6426.aux_sym_5734, dif_neg hd]
  refine aux_le_lem_5563 (of_derivation_lem_179 S d u)
    (of_finset_lem_183 _ _ _ fun k => prod_of_derivation_lem_2 S d (S.δ d) (u ∘ Equiv.swap 0 k))
    (Finset.sup_le fun k _ => prod_le_of_valuation_derivation_lem_5 D S.aux_sym_6643 S.δ0 (S.δ d) φ h2 hc u hu.ne
      (Equiv.swap 0 k) (le_trans ?_ aux_sym_5952)) (ne_zero_of_valuation_derivation_lem_15 D S.aux_sym_6643 u hu)
  exact Finset.le_sup (f := fun k => aux_sym_7353 D S.aux_sym_6643 S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)

namespace ValuationDerivationNs12

theorem aux_lt_lem_76 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem aux_lt_lem_999 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : aux_sym_9748 γ = aux_sym_9748 γ')
    (hlt : γ < γ') : aux_sym_6360 γ < aux_sym_6360 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe] at ho ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hl | ⟨_, h2⟩
  · exact hl
  · omega

theorem aux_eq_lem_16488 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_6360 (γ * γ') = aux_sym_6360 γ + aux_sym_6360 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    toAdd_mul]
  rfl

theorem lt_of_derivation_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {x y z : F} (h : S.aux_sym_6643 x < S.aux_sym_6643 y) (hz : z ≠ 0)
    (h_step_18726 : aux_sym_6360 (S.w d z) = 0) :
    S.w d x < S.w d (y * z) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := by
      rintro rfl
      exact lt_irrefl _ h
    rw [map_zero, map_mul]
    exact zero_lt_iff.mpr (mul_ne_zero ((S.w d).ne_zero_iff.mpr hy) ((S.w d).ne_zero_iff.mpr hz))
  · have hy : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    have h_step_33282 : S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
    have h_step_43703 : S.w d z ≠ 0 := (S.w d).ne_zero_iff.mpr hz
    apply aux_lt_lem_76 ((S.w d).ne_zero_iff.mpr hx)
      (by rw [map_mul]; exact mul_ne_zero h_step_33282 h_step_43703)
    rw [map_mul, aux_eq_lem_16488 h_step_33282 h_step_43703, h_step_18726, add_zero, S.size, S.size]
    exact aux_lt_lem_999 ((S.aux_sym_6643).ne_zero_iff.mpr hx) ((S.aux_sym_6643).ne_zero_iff.mpr hy)
      (by rw [S.aux_sym_4058, S.aux_sym_4058]) h

theorem aux_sym_8194 (γ : Γ) (h : γ ≠ 0) : γ < 1 ↔ aux_sym_6360 γ < 0 ∨ (aux_sym_6360 γ = 0 ∧ 0 < aux_sym_9748 γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h1 : ((x : Γ) < 1) ↔ x < 1 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  rw [h1]
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, neg_pos]

theorem eq_of_derivation_lem_468 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : aux_sym_348 2 K F D} (hO : auxDef_11970 S.aux_sym_6643 u) (i : Fin 4) :
    S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.aux_sym_6643 (u k))
  have hm' : aux_sym_4 S.aux_sym_6643 u = S.aux_sym_6643 (u m) := hm
  apply le_antisymm (Finset.le_sup (f := fun k => S.aux_sym_6643 (u k)) (Finset.mem_univ i))
  by_contra hle
  have hlt : S.aux_sym_6643 (u i) < S.aux_sym_6643 (u m) := hm ▸ not_le.mp hle
  have h := hO i m
  rw [S.aux_sym_6643.map_add_eq_of_lt_right hlt, hm'] at h
  exact lt_irrefl _ h

theorem ne_zero_of_derivation_lem_30 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} (hu : aux_sym_9970 D u) (hO : auxDef_11970 S.aux_sym_6643 u)
    (i j k : Fin 4) :
    (u i + u j) / u k ≠ 0 ∧ aux_sym_6360 (S.aux_sym_6643 ((u i + u j) / u k)) < 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : u i + u j ≠ 0 := by
    by_cases hij : i = j
    · subst hij
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero (hu.ne i)
    · exact hu.off i j hij
  have aux_sym_8036 : (u i + u j) / u k ≠ 0 := div_ne_zero hs (hu.ne k)
  refine ⟨aux_sym_8036, ?_⟩
  have hk : 0 < S.aux_sym_6643 (u k) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hu.ne k))
  have h3 : S.aux_sym_6643 ((u i + u j) / u k) < 1 := by
    rw [map_div₀, div_lt_one₀ hk, eq_of_derivation_lem_468 hO k]
    exact hO i j
  rcases (aux_sym_8194 _ ((Valuation.ne_zero_iff _).mpr aux_sym_8036)).mp h3 with h | h
  · exact h
  · exact absurd h.2 (by rw [S.aux_sym_4058]; exact lt_irrefl 0)

theorem lt_of_derivation_lem_39 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) (d : S.Dir) (i j : Fin 4) :
    S.w d (u i / u j) = 1 ∧ aux_sym_6360 (S.w d ((u i + u j) / u 3)) < 0 := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  refine ⟨?_, ?_⟩
  · obtain ⟨aux_sym_8036, hlg⟩ := ne_zero_of_derivation_lem_30 hu hO i j j
    have h1 : S.w d ((u i + u j) / u j) < 1 := by
      refine (aux_sym_8194 _ ((Valuation.ne_zero_iff _).mpr aux_sym_8036)).mpr (Or.inl ?_)
      rw [S.size]
      exact hlg
    have he : (u i + u j) / u j = u i / u j + 1 := by
      rw [add_div, div_self (hu.ne j)]
    rw [he, ← (S.w d).map_one] at h1
    have h2 := Valuation.map_sub_eq_of_lt_right (S.w d) h1
    rwa [add_sub_cancel_right, (S.w d).map_one] at h2
  · rw [S.size]
    exact (ne_zero_of_derivation_lem_30 hu hO i j 3).2

theorem aux_eq_lem_13087 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [aux_sym_6360]

theorem aux_eq_lem_15740 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, aux_eq_lem_13087, aux_eq_lem_13087, aux_eq_lem_13087,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem aux_eq_lem_9365 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul,
      show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, aux_eq_lem_13087]
    rfl
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_15740 (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem aux_le_lem_1512 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) :
    aux_sym_6360 a ≤ aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [aux_eq_lem_13087, aux_eq_lem_13087]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem eq_of_derivation_lem_126 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem eq_of_valuation_derivation_lem_181 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {x : F} (h1 : w x = 1) :
    w (D x) = w (aux_sym_165 D x) := by
  unfold aux_sym_165
  rw [map_div₀, h1, div_one]

theorem eq_of_valuation_derivation_lem_321 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i, w (u i) = c) (i j : Fin 4) :
    pp D w u i j = w (aux_sym_165 D (u i / u j)) ^ 7 := by
  have hn : aux_sym_4 w u = c := by
    unfold aux_sym_4
    simp only [h]
    exact Finset.sup_const Finset.univ_nonempty c
  unfold pp
  rw [map_mul, map_mul, map_pow, h, h, hn, sq, mul_comm (c * c)]
  exact mul_div_cancel_right₀ _ (mul_ne_zero hc hc)

theorem ne_zero_of_derivation_lem_11 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ) :
    aux_sym_2 D S.aux_sym_6643 u = S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 7 ∧ ∀ d, aux_sym_2 D (S.w d) u ≠ 0 ∧
      aux_sym_6360 (aux_sym_2 D (S.w d) u) = 7 * aux_sym_6360 (S.w d (aux_sym_165 D (u 1 / u 3))) := by
  have hS' := hS
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS'
  have aux_sym_8036 : ∀ i, u i ≠ 0 := hu.ne
  obtain ⟨i0, -, aux_sym_8999⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.aux_sym_6643 (u i))
  have h_step_3861 : aux_sym_4 S.aux_sym_6643 u = S.aux_sym_6643 (u i0) := by
    unfold aux_sym_4
    exact aux_sym_8999
  have hw : ∀ i, S.aux_sym_6643 (u i) = S.aux_sym_6643 (u i0) := by
    intro i
    have hlt : S.aux_sym_6643 (u i + u i0) < S.aux_sym_6643 (-u i0) := by
      rw [Valuation.map_neg, ← h_step_3861]
      exact hO i i0
    have e : u i = -u i0 + (u i + u i0) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg]
  have h0 : S.aux_sym_6643 (u i0) ≠ 0 := (_root_.map_ne_zero _).mpr (aux_sym_8036 i0)
  have hq : ∀ i, S.aux_sym_6643 (u i / u 3) = 1 := fun i => by rw [map_div₀, hw i, hw 3, div_self h0]
  have h_step_16226 := eq_of_valuation_derivation_lem_321 D S.aux_sym_6643 u h0 hw
  have hom : ∀ i j, aux_sym_165 D (u i / u j) = aux_sym_165 D (u i / u 3) - aux_sym_165 D (u j / u 3) := by
    intro i j
    rw [← eq_of_derivation_lem_126 D (div_ne_zero (aux_sym_8036 i) (aux_sym_8036 3)) (div_ne_zero (aux_sym_8036 j) (aux_sym_8036 3))]
    congr 1
    exact (div_div_div_cancel_right₀ (aux_sym_8036 3) _ _).symm
  obtain ⟨ha0, hlt, hτ1, -⟩ := hτ
  have aux_sym_7163 : S.aux_sym_6643 (τ ^ 2 * aux_sym_165 D (u 1 / u 3)) = S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hc : S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3)) = S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    have e : aux_sym_165 D (u 2 / u 3) =
        τ ^ 2 * aux_sym_165 D (u 1 / u 3) + (aux_sym_165 D (u 2 / u 3) - τ ^ 2 * aux_sym_165 D (u 1 / u 3)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [aux_sym_7163]), aux_sym_7163]
  have h3 : aux_sym_165 D (u 3 / u 3) = 0 := by
    rw [div_self (aux_sym_8036 3)]
    unfold aux_sym_165
    simp
  have hsum : u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    have h_step_54981 := aux_sym_8036 3
    field_simp
    linear_combination e
  have hw0 : S.aux_sym_6643 (aux_sym_165 D (u 0 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    have aux_sym_1682 : D (-(u 1 / u 3) - u 2 / u 3 - 1) = -D (u 1 / u 3) - D (u 2 / u 3) := by
      rw [map_sub D, map_sub D, map_neg D, Derivation.map_one_eq_zero, sub_zero]
    rw [← eq_of_valuation_derivation_lem_181 D S.aux_sym_6643 (hq 0), hsum, aux_sym_1682]
    calc S.aux_sym_6643 (-D (u 1 / u 3) - D (u 2 / u 3))
        ≤ max (S.aux_sym_6643 (-D (u 1 / u 3))) (S.aux_sym_6643 (D (u 2 / u 3))) := Valuation.map_sub _ _ _
      _ = S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
        rw [Valuation.map_neg, eq_of_valuation_derivation_lem_181 D S.aux_sym_6643 (hq 1),
          eq_of_valuation_derivation_lem_181 D S.aux_sym_6643 (hq 2), hc, max_self]
  have hk : ∀ k, S.aux_sym_6643 (aux_sym_165 D (u k / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · exact hw0
    · exact le_rfl
    · exact hc.le
    · show S.aux_sym_6643 (aux_sym_165 D (u 3 / u 3)) ≤ _
      rw [h3, map_zero]
      exact zero_le
  have hb : ∀ i j, S.aux_sym_6643 (aux_sym_165 D (u i / u j)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    intro i j
    rw [hom]
    exact (Valuation.map_sub _ _ _).trans (max_le (hk i) (hk j))
  have h_step_20981 : aux_sym_2 D S.aux_sym_6643 u = S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 7 := by
    unfold aux_sym_2
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by
        show pp D S.aux_sym_6643 u c.1 c.2 ≤ _
        rw [h_step_16226]
        exact pow_le_pow_left' (hb _ _) 7
    · rw [← h_step_16226 1 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2)
        (Finset.mem_univ (1, 3))
  refine ⟨h_step_20981, fun d => ?_⟩
  have h_step_37123 : S.w d (u 3) ≠ 0 := (_root_.map_ne_zero _).mpr (aux_sym_8036 3)
  have aux_sym_6589 : ∀ i, S.w d (u i) = S.w d (u 3) := fun i => by
    have e := (lt_of_derivation_lem_39 hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq h_step_37123] at e
    exact e
  have h_step_51336 := eq_of_valuation_derivation_lem_321 D (S.w d) u h_step_37123 aux_sym_6589
  have h_step_19777 : S.w d (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have hle : S.w d (aux_sym_165 D (u 1 / u 3)) ^ 7 ≤ aux_sym_2 D (S.w d) u := by
    rw [← h_step_51336 1 3]
    unfold aux_sym_2
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have h_step_31859 : S.w d (aux_sym_165 D (u 1 / u 3)) ^ 7 ≠ 0 := pow_ne_zero 7 h_step_19777
  have h_step_20457 : aux_sym_2 D (S.w d) u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_step_31859) hle)
  refine ⟨h_step_20457, ?_⟩
  obtain ⟨c, -, h_step_9736⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  have h_step_45864 : aux_sym_2 D (S.w d) u = S.w d (aux_sym_165 D (u c.1 / u c.2)) ^ 7 := by
    rw [← h_step_51336]
    exact h_step_9736
  have h_step_11822 : S.w d (aux_sym_165 D (u c.1 / u c.2)) ≠ 0 := fun h =>
    h_step_20457 (by rw [h_step_45864, h, zero_pow (by norm_num)])
  have hm0 : S.aux_sym_6643 (aux_sym_165 D (u c.1 / u c.2)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero (S.w d)).mp h_step_11822)
  have h_step_499 : S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have h1 : aux_sym_6360 (S.w d (aux_sym_165 D (u c.1 / u c.2))) ≤ aux_sym_6360 (S.w d (aux_sym_165 D (u 1 / u 3))) := by
    rw [S.size, S.size]
    exact aux_le_lem_1512 hm0 h_step_499 (hb _ _)
  have h2 : aux_sym_6360 (S.w d (aux_sym_165 D (u 1 / u 3)) ^ 7) ≤ aux_sym_6360 (S.w d (aux_sym_165 D (u c.1 / u c.2)) ^ 7) := by
    rw [← h_step_45864]
    exact aux_le_lem_1512 h_step_31859 h_step_20457 hle
  rw [aux_eq_lem_9365 h_step_19777, aux_eq_lem_9365 h_step_11822] at h2
  rw [h_step_45864, aux_eq_lem_9365 h_step_11822]
  push_cast at h2 ⊢
  linarith

theorem aux_eq_lem_5403 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [aux_sym_6360]

theorem aux_eq_lem_10354 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, aux_eq_lem_5403, aux_eq_lem_5403, aux_eq_lem_5403,
    toAdd_mul]
  rfl

theorem aux_eq_lem_3353 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x / y) = aux_sym_6360 x - aux_sym_6360 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_div, aux_eq_lem_5403, aux_eq_lem_5403, aux_eq_lem_5403,
    toAdd_div]
  rfl

theorem aux_eq_lem_9074 (x : Γ) (n : ℕ) : aux_sym_6360 (x ^ n) = n * aux_sym_6360 x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, aux_eq_lem_5403]
    rfl
  | succ n ih =>
    by_cases hx : x = 0
    · subst hx
      simp [aux_sym_6360]
    · rw [pow_succ, aux_eq_lem_10354 (pow_ne_zero n hx) hx, ih]
      push_cast
      ring

theorem aux_le_lem_5053 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 hx) h).ne'
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [aux_eq_lem_5403, aux_eq_lem_5403]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := WithZero.coe_le_coe.1 h
  rcases Prod.Lex.le_iff.1 h' with h1 | h1
  · exact h1.le
  · exact h1.1.le

theorem aux_eq_lem_4921 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (max x y) = max (aux_sym_6360 x) (aux_sym_6360 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (aux_le_lem_5053 hx h)]
  · rw [max_eq_left h, max_eq_left (aux_le_lem_5053 hy h)]

theorem aux_iff_lem_850 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ aux_sym_6360 x = aux_sym_6360 x')
    (hy : (y = 0 ↔ y' = 0) ∧ aux_sym_6360 y = aux_sym_6360 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ aux_sym_6360 (max x y) = aux_sym_6360 (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have h_step_51736 : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h_step_48525 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.2 h_step_51736) (le_max_left _ _)).ne'
  · rw [aux_eq_lem_4921 h0 h1, aux_eq_lem_4921 h_step_51736 h_step_48525, hx.2, hy.2]

theorem iff_of_finset_lem_52 {ι : Type} (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ aux_sym_6360 (f i) = aux_sym_6360 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ aux_sym_6360 (s.sup f) = aux_sym_6360 (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact aux_iff_lem_850 (h a) ih

theorem aux_iff_lem_1569 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ aux_sym_6360 x = aux_sym_6360 x')
    (hy : (y = 0 ↔ y' = 0) ∧ aux_sym_6360 y = aux_sym_6360 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ aux_sym_6360 (x * y) = aux_sym_6360 (x' * y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, zero_mul, zero_mul]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, mul_zero, mul_zero]
    exact ⟨Iff.rfl, rfl⟩
  have h_step_51736 : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h_step_48525 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero h_step_51736 h_step_48525), ?_⟩
  rw [aux_eq_lem_10354 h0 h1, aux_eq_lem_10354 h_step_51736 h_step_48525, hx.2, hy.2]

theorem aux_iff_lem_1795 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ aux_sym_6360 x = aux_sym_6360 x')
    (hy : (y = 0 ↔ y' = 0) ∧ aux_sym_6360 y = aux_sym_6360 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ aux_sym_6360 (x / y) = aux_sym_6360 (x' / y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, zero_div, zero_div]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, div_zero, div_zero]
    exact ⟨Iff.rfl, rfl⟩
  have h_step_51736 : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h_step_48525 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (div_ne_zero h0 h1) (div_ne_zero h_step_51736 h_step_48525), ?_⟩
  rw [aux_eq_lem_3353 h0 h1, aux_eq_lem_3353 h_step_51736 h_step_48525, hx.2, hy.2]

theorem aux_iff_lem_1980 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ aux_sym_6360 x = aux_sym_6360 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ aux_sym_6360 (x ^ n) = aux_sym_6360 (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact aux_iff_lem_1569 ih hx

theorem iff_of_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (u : Fin 4 → F) (d : S.Dir) :
    (aux_sym_2 D (S.w d) u = 0 ↔ aux_sym_2 D S.aux_sym_6643 u = 0) ∧ aux_sym_6360 (aux_sym_2 D (S.w d) u) = aux_sym_6360 (aux_sym_2 D S.aux_sym_6643 u) := by
  have hw : ∀ g, (S.w d g = 0 ↔ S.aux_sym_6643 g = 0) ∧ aux_sym_6360 (S.w d g) = aux_sym_6360 (S.aux_sym_6643 g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩
  have hA : (aux_sym_4 (S.w d) u = 0 ↔ aux_sym_4 S.aux_sym_6643 u = 0) ∧ aux_sym_6360 (aux_sym_4 (S.w d) u) = aux_sym_6360 (aux_sym_4 S.aux_sym_6643 u) :=
    iff_of_finset_lem_52 _ _ _ fun i => hw (u i)
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2 aux_sym_5167.aux_sym_6426.pp
  exact iff_of_finset_lem_52 _ _ _ fun c =>
    aux_iff_lem_1795 (hw _) (aux_iff_lem_1980 hA 2)

theorem eq_of_derivation_lem_421 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q)
    (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir) :
    aux_sym_6360 (aux_sym_5734 D (S.w d) (S.δ d) u) = 14 * aux_sym_6360 (aux_sym_2 D (S.w d) u) := by
  obtain ⟨hL, hu, hB, hF0, hF, -, aux_sym_5944, -⟩ := hS
  have h1 := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have h0 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u = aux_sym_2 D S.aux_sym_6643 u ^ 14 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5734
    rw [dite_cond_eq_false (eq_false aux_sym_5944)]
    show max (aux_sym_2 D S.aux_sym_6643 u) (aux_sym_1578 D S.aux_sym_6643 S.δ0 u) ^ 14 = _
    rw [max_eq_left aux_sym_5952]
  rw [h1, h0, aux_eq_lem_9074, (iff_of_derivation_lem S u d).2]
  push_cast
  ring

theorem aux_lt_lem_572 {γ : Γ} (h : aux_sym_6360 γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
    unfold aux_sym_6360 at h
    rw [dif_neg h0, WithZero.unzero_coe] at h
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
    exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem aux_lt_lem_638 {γ : Γ} (h0 : γ ≠ 0) (h : γ < 1) (ho : aux_sym_9748 γ = 0) : aux_sym_6360 γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold aux_sym_6360
  unfold aux_sym_9748 at ho
  rw [dif_neg h0, WithZero.unzero_coe] at ho ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h
  rcases Prod.Lex.lt_iff.mp h with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    simp at h2
    omega

theorem le_of_derivation_lem_104 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) (d : S.Dir)
    (hd : aux_sym_6 D (S.w d) (aux_sym_7863 0 u) < aux_sym_2 D (S.w d) u) :
    aux_sym_2 D (S.w d) u ^ 6 *
        S.w d ((u 0 + u 1) / u 3 * aux_sym_4775 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 56 ≤
      aux_sym_5734 D (S.w d) (S.δ d) u := by
  have aux_sym_8036 : ∀ i, u i ≠ 0 := hS.2.1.ne
  have h_step_28093 : aux_sym_7863 0 u = u := by
    funext i
    simp [aux_sym_7863]
  rw [h_step_28093] at hd
  have hw0 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h2 : S.w d 2 < 1 := by
    apply aux_lt_lem_572
    rw [S.size]
    have h_step_41701 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (_root_.map_ne_zero _).mpr two_ne_zero
    exact aux_lt_lem_638 ((_root_.map_ne_zero _).mpr h_step_41701) hw0 (S.aux_sym_4058 2)
  have h_step_2653 := hS.1.2.1 K F D u hS.2.1 (S.w d) (S.δ d) (q d) h2 (S.ap d) (hS.2.2.2.2.1 d)
  rw [h_step_2653.2.2 hd]
  have hw1 : S.w d (u 1) ≠ 0 := (_root_.map_ne_zero _).mpr (aux_sym_8036 1)
  have heq : ∀ i, S.w d (u i) = S.w d (u 1) := fun i => by
    have h := (lt_of_derivation_lem_39 hS d i 1).1
    rwa [map_div₀, div_eq_one_iff_eq hw1] at h
  have hnA : aux_sym_5167.AuxNs3564.aux_sym_4 (S.w d) u = S.w d (u 1) := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_4
    simp_rw [heq]
    exact Finset.sup_const Finset.univ_nonempty _
  have aux_sym_9897 : aux_sym_5167.AuxNs3564.aux_sym_43 (S.w d) u = 1 := by
    unfold aux_sym_5167.AuxNs3564.aux_sym_43
    rw [heq 0, heq 2, heq 3, max_self, min_self, hnA, div_self hw1]
  have hlt : S.w d ((u 0 + u 1) / u 3) < 1 :=
    aux_lt_lem_572 (lt_of_derivation_lem_39 hS d 0 1).2
  have h3 : S.w d (u 0 + u 1) < S.w d (u 3) := by
    have e : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := (div_mul_cancel₀ _ (aux_sym_8036 3)).symm
    rw [e, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (aux_sym_8036 3))) hlt
  have h_step_55853 : aux_sym_5167.aux_sym_6426.aux_sym_7087 D (S.w d) u := ⟨hd, heq 3 ▸ h3, h3⟩
  have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D (S.w d) (S.δ d) u =
      S.w d ((u 0 + u 1) / u 3 * aux_sym_4775 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
    rw [if_pos h_step_55853]
    have e : (∏ i, u i) * aux_sym_5167.aux_sym_6426.aux_sym_8883 D (S.δ d) u ^ 7 =
        ((u 0 + u 1) / u 3 * aux_sym_4775 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 *
          (u 0 / u 1 * (u 2 / u 1) * (u 3 / u 1) / u 1 ^ 3) := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_8883
      rw [Fin.prod_univ_four]
      field_simp [aux_sym_8036 0, aux_sym_8036 1, aux_sym_8036 2, aux_sym_8036 3]
    rw [e, map_mul, map_div₀, map_mul, map_mul, (lt_of_derivation_lem_39 hS d 0 1).1,
      (lt_of_derivation_lem_39 hS d 2 1).1, (lt_of_derivation_lem_39 hS d 3 1).1, map_pow,
      map_pow (S.w d) (u 1) 3, hnA, one_mul, one_mul,
      mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero 3 hw1), mul_one]
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
  rw [aux_sym_9897, hjs, one_mul]
  refine le_trans (le_of_eq ?_) (le_max_of_le_right (le_max_left _ _))
  rw [← pow_mul]

theorem aux_eq_lem_13994 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      aux_sym_9748 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [aux_sym_6360, aux_sym_9748]

theorem aux_eq_lem_14050 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b ∧ aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [aux_eq_lem_13994, toAdd_mul, ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem aux_eq_zero_lem_2126 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  have h := aux_eq_lem_13994 1
  simpa using h

theorem aux_eq_lem_8200 {a : Γ} (ha : a ≠ 0) (n : ℕ) :
    aux_sym_6360 (a ^ n) = n * aux_sym_6360 a ∧ aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero => simpa using aux_eq_zero_lem_2126
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := aux_eq_lem_14050 (pow_ne_zero n ha) ha
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem aux_eq_lem_2804 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : aux_sym_6360 a = aux_sym_6360 b)
    (h2 : aux_sym_9748 a = aux_sym_9748 b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [(aux_eq_lem_13994 x).1, (aux_eq_lem_13994 y).1] at h1
  rw [(aux_eq_lem_13994 x).2, (aux_eq_lem_13994 y).2, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem lt_of_derivation_lem_22 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ) (d : S.Dir)
    (hd : aux_sym_6 D (S.w d) (aux_sym_7863 0 u) < aux_sym_2 D (S.w d) u)
    (hF : aux_sym_9748 (aux_sym_2 D (S.w d) u) = 7 * (aux_sym_9748 (S.w d (aux_sym_165 D (u 1 / u 3))) + 2 * min 0 (aux_sym_9748 (S.w d τ)))) :
    0 < aux_sym_9748 (S.w d τ) := by
  by_contra h_step_25078
  have hneg := not_lt.mp h_step_25078
  have hu : aux_sym_9970 D u := hS.2.1
  obtain ⟨hom, hlt, hτ1, hτ2⟩ := hτ
  have h_step_31128 : τ ≠ 0 := by
    intro h
    rw [h, map_zero] at hτ1
    exact zero_ne_one hτ1
  have h_step_23207 : aux_sym_6360 (S.w d τ) = 0 := by rw [S.size, hτ1]; exact aux_eq_zero_lem_2126.1
  have h_step_3369 : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_31128
  have h_step_33282 : S.w d (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have h_step_18726 : aux_sym_6360 (S.w d (τ ^ 2)) = 0 := by
    rw [map_pow, (aux_eq_lem_8200 h_step_3369 2).1, h_step_23207, mul_zero]
  have hA := lt_of_derivation_lem_8 S d hlt (pow_ne_zero 2 h_step_31128) h_step_18726
  have hc : S.w d (aux_sym_165 D (u 2 / u 3)) = S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d τ ^ 2 := by
    have e : aux_sym_165 D (u 2 / u 3) =
        (aux_sym_165 D (u 2 / u 3) - τ ^ 2 * aux_sym_165 D (u 1 / u 3)) + aux_sym_165 D (u 1 / u 3) * τ ^ 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ hA, map_mul, map_pow]
  have hc0 : S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d τ ^ 2 ≠ 0 := mul_ne_zero h_step_33282 (pow_ne_zero 2 h_step_3369)
  obtain ⟨-, hC⟩ := ne_zero_of_derivation_lem_11 hS ⟨hom, hlt, hτ1, hτ2⟩
  obtain ⟨h_step_4308, h_step_16756⟩ := hC d
  have aux_sym_2099 : min 0 (aux_sym_9748 (S.w d τ)) = aux_sym_9748 (S.w d τ) := min_eq_right hneg
  rw [aux_sym_2099] at hF
  have hE : aux_sym_2 D (S.w d) u = S.w d (aux_sym_165 D (u 2 / u 3)) ^ 7 := by
    rw [hc]
    apply aux_eq_lem_2804 h_step_4308 (pow_ne_zero 7 hc0)
    · rw [h_step_16756, (aux_eq_lem_8200 hc0 7).1, (aux_eq_lem_14050 h_step_33282 (pow_ne_zero 2 h_step_3369)).1,
        (aux_eq_lem_8200 h_step_3369 2).1, h_step_23207]
      push_cast
      ring
    · rw [hF, (aux_eq_lem_8200 hc0 7).2, (aux_eq_lem_14050 h_step_33282 (pow_ne_zero 2 h_step_3369)).2,
        (aux_eq_lem_8200 h_step_3369 2).2]
      push_cast
      ring
  have hu3 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hui : ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    have h1 := (lt_of_derivation_lem_39 hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq hu3] at h1
    exact h1
  have hnA : aux_sym_4 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hui i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hpp : pp D (S.w d) u 2 3 = aux_sym_2 D (S.w d) u := by
    rw [hE, pp, hnA, map_mul, map_mul, map_pow, hui 2, div_eq_iff (pow_ne_zero 2 hu3), sq]
    exact mul_comm _ _
  have h_step_28093 : aux_sym_7863 0 u = u := by
    funext i
    simp [aux_sym_7863]
  rw [h_step_28093] at hd
  have hle : aux_sym_2 D (S.w d) u ≤ aux_sym_6 D (S.w d) u := by
    rw [← hpp]
    exact le_max_right _ _
  exact absurd hd (not_lt.mpr hle)

theorem le_of_valuation_derivation_lem_220 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ g h : F) (h2 : (2 : F) ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hbg : w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h_step_29025 : w (δ' h - δ h - φ * D h) ≤ w 2 * w h) :
    w (aux_sym_4775 D δ' g h - aux_sym_4775 D δ g h) ≤ max (w (aux_sym_165 D g)) (w (aux_sym_165 D h)) := by
  have key : aux_sym_4775 D δ' g h - aux_sym_4775 D δ g h =
      (δ' g - δ g - φ * D g) / (2 * g) * aux_sym_165 D h - (δ' h - δ h - φ * D h) / (2 * h) * aux_sym_165 D g := by
    simp only [aux_sym_4775, symbol, aux_sym_165]
    field_simp
    ring
  have hA : w ((δ' g - δ g - φ * D g) / (2 * g)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' g - δ g - φ * D g) * w ((2 * g)⁻¹) ≤ w (2 * g) * w ((2 * g)⁻¹) := by
          rw [map_mul w (2 : F) g]
          exact mul_le_mul_of_nonneg_right hbg zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hg), map_one]
  have hB : w ((δ' h - δ h - φ * D h) / (2 * h)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' h - δ h - φ * D h) * w ((2 * h)⁻¹) ≤ w (2 * h) * w ((2 * h)⁻¹) := by
          rw [map_mul w (2 : F) h]
          exact mul_le_mul_of_nonneg_right h_step_29025 zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hh), map_one]
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hA).trans (le_max_right _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hB).trans (le_max_left _ _)

theorem eq_of_derivation_lem_347 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : aux_sym_4775 D δ (-g) (-h) = aux_sym_4775 D (fun x => -δ (-x)) g h := by
  simp only [aux_sym_4775, symbol, map_neg, neg_mul_neg]
  ring

theorem le_of_valuation_lem_27 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : aux_sym_49 2 w δ) (g : F) :
    w (-δ (-g) - δ g - 0 * g) ≤ w 2 * w g := by
  have h0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have := hA.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  have e : -δ (-g) - δ g - 0 * g = 0 - δ g - δ (-g) := by ring
  rw [e]
  simpa using this

theorem le_of_derivation_lem_41 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {τ : F} (hτ : derivationDef_35 u S τ) :
    S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
  have e : aux_sym_165 D (u 2 / u 3) =
      (aux_sym_165 D (u 2 / u 3) - τ ^ 2 * aux_sym_165 D (u 1 / u 3)) + τ ^ 2 * aux_sym_165 D (u 1 / u 3) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le hτ.2.1.le ?_)
  rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]

theorem eq_of_valuation_lem_431 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hO : auxDef_11970 w u) (j : Fin 4) : w (u j) = aux_sym_4 w u := by
  obtain ⟨i0, -, aux_sym_8999⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have e : aux_sym_4 w u = w (u i0) := aux_sym_8999
  have hlt : w (u j + u i0) < w (u i0) := e ▸ hO j i0
  have : u j = -u i0 + (u j + u i0) := by ring
  rw [e, this, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]),
    Valuation.map_neg]

theorem le_of_derivation_lem_144 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ)
    (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) :
    S.aux_sym_6643 (aux_sym_4775 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ∧
      ∀ d, S.aux_sym_6643 (aux_sym_4775 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := id hS
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have ha : u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have hb : u 2 / u 3 ≠ 0 := div_ne_zero (hu.ne 2) (hu.ne 3)
  have h_step_53852 : S.aux_sym_6643 ((2 : ℕ) : F) = S.aux_sym_6643 2 := by norm_num
  have hba := le_of_derivation_lem_41 hτ
  have hnA := eq_of_valuation_lem_431 S.aux_sym_6643 u hO
  have hjk : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 7 := by
    have h1 : aux_sym_7353 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_1578 D S.aux_sym_6643 S.δ0 u := by
      unfold aux_sym_1578
      have := Finset.le_sup (f := fun k : Fin 4 => aux_sym_7353 D S.aux_sym_6643 S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ 0)
      simpa using this
    have h3 := h1.trans aux_sym_5952
    rw [(ne_zero_of_derivation_lem_11 hS hτ).1] at h3
    have hn : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by
      rw [← hnA 0]
      exact (_root_.map_ne_zero _).mpr (hu.ne 0)
    have e : aux_sym_7353 D S.aux_sym_6643 S.δ0 u = S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
      unfold aux_sym_7353
      rw [map_mul, map_prod, Fin.prod_univ_four, hnA 0, hnA 1, hnA 2, hnA 3, map_pow,
        show aux_sym_4 S.aux_sym_6643 u * aux_sym_4 S.aux_sym_6643 u * aux_sym_4 S.aux_sym_6643 u * aux_sym_4 S.aux_sym_6643 u = aux_sym_4 S.aux_sym_6643 u ^ 4 by
          simp only [pow_succ, pow_zero, one_mul]]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hn)
    rwa [e] at h3
  have hj1 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) :=
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hjk
  have hmax : max (S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) (S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3))) =
      S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := max_eq_left hba
  have h_step_37854 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    rw [neg_div, neg_div, eq_of_derivation_lem_347]
    have hd := le_of_valuation_derivation_lem_220 D S.aux_sym_6643 S.δ0 (fun x => -S.δ0 (-x)) 0 (u 1 / u 3) (u 2 / u 3)
      h2 ha hb (by have := le_of_valuation_lem_27 S.aux_sym_6643 S.δ0 S.aux_sym_1668 (u 1 / u 3); simpa using this)
      (by have := le_of_valuation_lem_27 S.aux_sym_6643 S.δ0 S.aux_sym_1668 (u 2 / u 3); simpa using this)
    rw [hmax] at hd
    have e : aux_sym_4775 D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) =
        (aux_sym_4775 D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) - aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) +
          aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hd hj1)
  refine ⟨h_step_37854, fun d => ?_⟩
  obtain ⟨φ, hφ⟩ := S.compat d
  have hd := le_of_valuation_derivation_lem_220 D S.aux_sym_6643 S.δ0 (S.δ d) φ (-u 1 / u 3) (-u 2 / u 3) h2
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3))
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3))
    (by rw [← h_step_53852]; exact hφ _) (by rw [← h_step_53852]; exact hφ _)
  have hom : ∀ i, aux_sym_165 D (-u i / u 3) = aux_sym_165 D (u i / u 3) := by
    intro i
    simp only [aux_sym_165, neg_div, map_neg, div_neg, neg_neg]
  rw [hom, hom, hmax] at hd
  have e : aux_sym_4775 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) =
      (aux_sym_4775 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) - aux_sym_4775 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) +
        aux_sym_4775 D S.δ0 (-u 1 / u 3) (-u 2 / u 3) := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hd h_step_37854)


theorem lt_of_derivation_lem_103 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ)
    (hA : S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 u) ^ 7 < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 14)
    (hj : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) (d : S.Dir) :
    S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) u) < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
  obtain ⟨hL, hu, hB, hF0, h_step_55963, -⟩ := hS
  have hU := hL.1.2.2.2
  have h3 : u 3 ≠ 0 := hu.ne 3
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have hg' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) h3
  have key := hU K F D u hu S q0 q hB hF0 h_step_55963 d _ _ hg hg'
  have hom : ∀ x : F, aux_sym_165 D (-x) = aux_sym_165 D x := by
    intro x
    simp only [aux_sym_165, map_neg, neg_div_neg_eq]
  set A := S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) with h_step_53407
  have h_step_37854 : A ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have h_step_51935 : 0 < A ^ 2 := pow_pos (zero_lt_iff.mpr h_step_37854) 2
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_1968 : S.aux_sym_6643 (τ ^ 2 * aux_sym_165 D (u 1 / u 3)) = A := by
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hc : S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3)) = A := by
    rw [← h_step_1968]
    exact Valuation.map_eq_of_sub_lt _ (by rw [h_step_1968]; exact hτ.2.1)
  have hsize : size D S.aux_sym_6643 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ A := by
    unfold size
    refine max_le hj (max_le ?_ ?_)
    · rw [neg_div, hom]
    · rw [neg_div, hom, hc]
  have hdiff : S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) u - aux_sym_260 D S.δ0 q0 u) < A ^ 2 := by
    refine lt_of_le_of_lt key ?_
    calc S.aux_sym_6643 2 * size D S.aux_sym_6643 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 ≤ S.aux_sym_6643 2 * A ^ 2 :=
          by gcongr
      _ < A ^ 2 := mul_lt_of_lt_one_left h_step_51935 h2
  have hA2 : S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 u) < A ^ 2 := by
    by_contra h_step_30065
    have hcon := not_lt.mp h_step_30065
    have h7 : A ^ 14 ≤ S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 u) ^ 7 := by
      calc A ^ 14 = (A ^ 2) ^ 7 := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_left' hcon 7
    exact absurd hA (not_lt.mpr h7)
  have hsplit : aux_sym_260 D (S.δ d) (q d) u =
      (aux_sym_260 D (S.δ d) (q d) u - aux_sym_260 D S.δ0 q0 u) + aux_sym_260 D S.δ0 q0 u := by ring
  rw [hsplit]
  exact Valuation.map_add_lt _ hdiff hA2

theorem aux_lt_lem_1335 (γ : Γ) (h0 : γ ≠ 0) (hl : aux_sym_6360 γ < 0) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    left
    exact hl
  exact key

theorem aux_lt_lem_639 (γ : Γ) (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) (ho : 0 < aux_sym_9748 γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0 : ℤ); omega⟩
  exact key

theorem aux_eq_lem_3729 (x y : Γ) (h : x ^ 2 = y ^ 2) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))

theorem of_derivation_lem_244 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ) (d : S.Dir)
    (h_step_3369 : 0 < aux_sym_9748 (S.w d τ)) (hH : S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) u) < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2)
    (hj : S.aux_sym_6643 (aux_sym_4775 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) :
    S.w d ((u 0 + u 1) / u 3 * aux_sym_4775 D (S.δ d) (-u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * aux_sym_165 D (u 1 / u 3)) := by
  have hu := hS.2.1
  have h_step_4500 := hS.1.1.2.1
  have h_step_55963 := hS.2.2.2.2.1 d
  have hCF : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h3 : u 3 ≠ 0 := hu.ne 3
  have h_step_8354 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have h_step_269 : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp
    linear_combination h_step_8354
  have h_step_13140 : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
    rw [h_step_269, neg_div]
    ring
  have hom : ∀ x : F, aux_sym_165 D (-x) = aux_sym_165 D x := by
    intro x
    simp only [aux_sym_165, map_neg, neg_div_neg_eq]
  have h_step_31128 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have h_step_18726 : aux_sym_6360 (S.w d (τ ^ 2)) = 0 := by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [aux_sym_6360]
    rfl
  have h_step_20341 : D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * aux_sym_165 D (u 2 / u 3) := by
    have h2' : u 2 ≠ 0 := hu.ne 2
    rw [h_step_269, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, aux_sym_165]
    field_simp
  set v := S.w d with aux_sym_6589
  set δ := S.δ d with hδ
  set Q := q d with hQ
  set g := -u 1 / u 3 with h_step_45057
  set h := (u 0 + u 1) / u 3 with h_step_41166
  set a := aux_sym_165 D (u 1 / u 3) with h_step_39045
  set c := aux_sym_165 D (u 2 / u 3) with h_step_47321
  have hga : aux_sym_165 D g = a := by rw [h_step_45057, neg_div, hom]
  have hg0 : g ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have aux_sym_8602 : h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have ha0 : a ≠ 0 := hτ.1
  have h_step_4997 : v a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have h_step_11140 : S.aux_sym_6643 a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have h_step_20300 : v τ ≠ 0 := (_root_.map_ne_zero _).mpr h_step_31128
  have tr : ∀ x : F, S.aux_sym_6643 x < S.aux_sym_6643 (a ^ 2) → v x < v (a ^ 2 * τ ^ 2) :=
    fun x hx => lt_of_derivation_lem_8 S d hx (pow_ne_zero 2 h_step_31128) h_step_18726
  have h_step_14473 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have aux_sym_3142 : v 2 < 1 := by
    have := lt_of_derivation_lem_8 S d (x := 2) (y := 1) (z := 1) (by rw [map_one]; exact h_step_14473)
      one_ne_zero (by rw [map_one]; simp [aux_sym_6360]; rfl)
    rwa [mul_one, map_one] at this
  have h_step_49132 := (lt_of_derivation_lem_39 hS d 0 1).2
  have h_step_21273 : v (u 2 / u 3) = 1 := (lt_of_derivation_lem_39 hS d 2 3).1
  have h_step_41484 : v h < 1 := aux_lt_lem_1335 _ ((_root_.map_ne_zero _).mpr aux_sym_8602) h_step_49132
  have h_step_16362 : S.aux_sym_6643 h < 1 := aux_lt_lem_1335 _ ((_root_.map_ne_zero _).mpr aux_sym_8602)
    (by rw [← S.size d]; exact h_step_49132)
  have h_step_13035 : v (1 + h) = 1 := by rw [h_step_13140, neg_div, Valuation.map_neg, h_step_21273]
  have h_step_4463 : v τ < 1 :=
    aux_lt_lem_639 _ h_step_20300 (by rw [aux_sym_6589, S.size, hτ.2.2.1]; simp [aux_sym_6360]; rfl) h_step_3369
  have hlt := lt_of_derivation_lem_8 S d hτ.2.1 (pow_ne_zero 2 h_step_31128) h_step_18726
  have hc : v c = v (a * τ ^ 2) := by
    apply Valuation.map_eq_of_sub_lt
    rw [show c - a * τ ^ 2 = c - τ ^ 2 * a by ring]
    exact hlt
  have h_step_39816 : D h = -(u 2 / u 3) * c := h_step_20341
  have h_step_32017 : v (D h) = v (a * τ ^ 2) := by
    rw [h_step_39816, map_mul, Valuation.map_neg, h_step_21273, one_mul, hc]
  have L := (h_step_4500 K F D u hu v δ Q aux_sym_3142 (S.ap d) h_step_55963 g h g hg0 aux_sym_8602 hg0).2.2.2 h_step_41484.le h_step_13035
  rw [hga] at L
  set E := (1 + h) ^ 2 * aux_sym_198 D δ Q g (1 + h) - h ^ 2 * aux_sym_198 D δ Q g h - h * a * (aux_sym_165 D h - a)
    with h_step_41183
  have aux_sym_4336 : aux_sym_198 D δ Q g (1 + h) = aux_sym_260 D δ Q u := by
    rw [h_step_13140]
    rfl
  have key : (h * aux_sym_4775 D δ g h) ^ 2 = -(a * D h) + ((1 + h) ^ 2 * aux_sym_260 D δ Q u + -E + h * a ^ 2 +
      -(Q g / g ^ 2 * D h ^ 2) + -(Q h * a ^ 2) + -(a * h * D h)) := by
    rw [h_step_41183, aux_sym_4336]
    have h_step_7968 : aux_sym_165 D h = D h / h := rfl
    simp only [aux_sym_198, hga, h_step_7968]
    field_simp
    ring
  set T := v (a ^ 2 * τ ^ 2) with hT
  have hM : v (-(a * D h)) = T := by
    rw [Valuation.map_neg, map_mul, h_step_32017, hT, map_mul, map_mul, map_pow, map_pow, pow_two (v a),
      mul_assoc]
  have h_step_39571 : 0 < S.aux_sym_6643 (a ^ 2) := by
    rw [map_pow]
    exact pow_pos (zero_lt_iff.mpr h_step_11140) 2
  have aux_sym_8407 : v ((1 + h) ^ 2 * aux_sym_260 D δ Q u) < T := by
    rw [map_mul, map_pow, h_step_13035, one_pow, one_mul]
    exact tr _ (by rw [map_pow]; exact hH)
  have aux_sym_6691 : v (-E) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt L ?_
    rcases max_choice (v (aux_sym_4775 D δ g (1 + h))) (v a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two]
      have hj' : S.aux_sym_6643 (aux_sym_4775 D δ g (1 + h)) ≤ S.aux_sym_6643 a := by rw [h_step_13140]; exact hj
      calc S.aux_sym_6643 2 * S.aux_sym_6643 (aux_sym_4775 D δ g (1 + h)) * S.aux_sym_6643 a ≤ S.aux_sym_6643 2 * S.aux_sym_6643 a * S.aux_sym_6643 a := by gcongr
        _ = S.aux_sym_6643 2 * (S.aux_sym_6643 a * S.aux_sym_6643 a) := mul_assoc _ _ _
        _ < S.aux_sym_6643 a * S.aux_sym_6643 a :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero h_step_11140 h_step_11140)) h_step_14473
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two, mul_assoc]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero h_step_11140 h_step_11140)) h_step_14473
  have aux_sym_5404 : v (h * a ^ 2) < T := by
    apply tr
    rw [map_mul]
    exact mul_lt_of_lt_one_left h_step_39571 h_step_16362
  have aux_sym_9087 : v (-(Q g / g ^ 2 * D h ^ 2)) < T := by
    rw [Valuation.map_neg, map_mul, map_div₀, map_pow, map_pow, h_step_32017]
    have hq : v (Q g) / v g ^ 2 ≤ 1 := by
      have hg2 : 0 < v g ^ 2 := pow_pos (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr hg0)) 2
      rw [div_le_one₀ hg2]
      exact h_step_55963.bound g
    have aux_sym_4595 : v (a * τ ^ 2) ^ 2 < T := by
      rw [hT, map_mul, map_mul, map_pow, map_pow, mul_pow, ← pow_mul]
      have hpos : 0 < v a ^ 2 * v τ ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 h_step_4997) (pow_ne_zero 2 h_step_20300))
      have aux_sym_4050 : v τ ^ 2 < 1 := pow_lt_one₀ zero_le h_step_4463 two_ne_zero
      calc v a ^ 2 * v τ ^ (2 * 2) = v τ ^ 2 * (v a ^ 2 * v τ ^ 2) := by
            rw [pow_mul, pow_two (v τ ^ 2)]; ac_rfl
        _ < v a ^ 2 * v τ ^ 2 := mul_lt_of_lt_one_left hpos aux_sym_4050
    calc v (Q g) / v g ^ 2 * v (a * τ ^ 2) ^ 2 ≤ 1 * v (a * τ ^ 2) ^ 2 := by gcongr
      _ = v (a * τ ^ 2) ^ 2 := one_mul _
      _ < T := aux_sym_4595
  have h_step_46259 : S.aux_sym_6643 (h ^ 2 * a ^ 2) < S.aux_sym_6643 (a ^ 2) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left h_step_39571 (by rw [map_pow]; exact pow_lt_one₀ zero_le h_step_16362 two_ne_zero)
  have aux_sym_7089 : v (-(Q h * a ^ 2)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ h_step_46259)
    rw [map_mul, map_mul, map_pow]
    gcongr
    rw [map_pow]
    exact h_step_55963.bound h
  have aux_sym_4226 : v (-(a * h * D h)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ (by rw [map_mul]; exact mul_lt_of_lt_one_left h_step_39571 h_step_16362))
    rw [map_mul, map_mul, h_step_32017, map_mul, map_mul, map_pow, map_pow]
    have aux_sym_4050 : v τ ^ 2 ≤ 1 := (pow_lt_one₀ zero_le h_step_4463 two_ne_zero).le
    calc v a * v h * (v a * v τ ^ 2) ≤ v a * v h * (v a * 1) := by gcongr
      _ = v h * v a ^ 2 := by rw [mul_one, pow_two]; ac_rfl
  have hB : v ((1 + h) ^ 2 * aux_sym_260 D δ Q u + -E + h * a ^ 2 + -(Q g / g ^ 2 * D h ^ 2) +
      -(Q h * a ^ 2) + -(a * h * D h)) < T :=
    v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt aux_sym_8407 aux_sym_6691) aux_sym_5404) aux_sym_9087) aux_sym_7089) aux_sym_4226
  have hsq : v (h * aux_sym_4775 D δ g h) ^ 2 = v (τ * a) ^ 2 := by
    rw [← map_pow, key, Valuation.map_add_eq_of_lt_left _ (by rw [hM]; exact hB), hM, hT,
      ← map_pow]
    congr 1
    ring
  exact aux_eq_lem_3729 _ _ hsq

theorem aux_lt_lem_1349 (γ : Γ) (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) (ho : 0 < aux_sym_9748 γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0 : ℤ); omega⟩
  exact key

theorem of_derivation_lem_109 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ) (d : S.Dir)
    (h_step_3369 : 0 < aux_sym_9748 (S.w d τ))
    (hI : S.w d ((u 0 + u 1) / u 3 * aux_sym_4775 D (S.δ d) (-u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * aux_sym_165 D (u 1 / u 3))) :
    S.w d ((u 0 + u 1) / u 3 * aux_sym_4775 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * aux_sym_165 D (u 1 / u 3)) := by
  have hu := hS.2.1
  have hA : aux_sym_49 2 (S.w d) (S.δ d) := S.ap d
  have hCF : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h_step_21273 : S.w d (u 2 / u 3) = 1 := (lt_of_derivation_lem_39 hS d 2 3).1
  have h_step_8354 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have h_step_269 : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp [hu.ne 3]
    linear_combination h_step_8354
  rw [neg_div] at hI
  set v := S.w d with aux_sym_6589
  set δ := S.δ d with hδ
  set g := u 1 / u 3 with hg
  set h := (u 0 + u 1) / u 3 with hh
  have hg0 : g ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have aux_sym_8602 : h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have aux_sym_6035 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have hsum : v (δ g + δ (-g)) ≤ v 2 * v g := by
    have := hA.add g (-g)
    rw [add_neg_cancel, aux_sym_6035, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    calc v (δ g + δ (-g)) = v (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := this
  have aux_sym_8526 : h * aux_sym_4775 D δ g h - h * aux_sym_4775 D δ (-g) h = (δ g + δ (-g)) * D h / (2 * g) := by
    simp only [aux_sym_4775, symbol, map_neg]
    field_simp
    ring
  have h_step_39816 : v (D h) = v (aux_sym_165 D (u 2 / u 3)) := by
    rw [h_step_269, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Valuation.map_neg, aux_sym_165,
      map_div₀ v, h_step_21273, div_one]
  have hdiff : v (h * aux_sym_4775 D δ g h - h * aux_sym_4775 D δ (-g) h) ≤ v (aux_sym_165 D (u 2 / u 3)) := by
    rw [aux_sym_8526, ← h_step_39816, map_div₀, map_mul, map_mul]
    have aux_sym_8036 : v 2 * v g ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).mpr h2)
      ((_root_.map_ne_zero _).mpr hg0)
    rw [div_le_iff₀ (zero_lt_iff.mpr aux_sym_8036), mul_comm (v (D h))]
    exact mul_le_mul_of_nonneg_right hsum zero_le
  have h_step_31128 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have hlt := lt_of_derivation_lem_8 S d hτ.2.1 (pow_ne_zero 2 h_step_31128) (by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [aux_sym_6360]
    rfl)
  have hc : v (aux_sym_165 D (u 2 / u 3)) = v (aux_sym_165 D g * τ ^ 2) := by
    apply Valuation.map_eq_of_sub_lt
    calc v (aux_sym_165 D (u 2 / u 3) - aux_sym_165 D g * τ ^ 2) = v (aux_sym_165 D (u 2 / u 3) - τ ^ 2 * aux_sym_165 D g) := by
          rw [mul_comm (aux_sym_165 D g)]
      _ < _ := hlt
  have h_step_4463 : v τ < 1 := aux_lt_lem_1349 _ ((_root_.map_ne_zero _).mpr h_step_31128)
    (by rw [aux_sym_6589, S.size, hτ.2.2.1]; simp [aux_sym_6360]; rfl) h_step_3369
  have ha0 : v (aux_sym_165 D g) ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have h_step_16143 : v τ ≠ 0 := (_root_.map_ne_zero _).mpr h_step_31128
  have h_step_41736 : v (aux_sym_165 D g * τ ^ 2) < v (τ * aux_sym_165 D g) := by
    rw [map_mul, map_mul, map_pow, pow_two]
    calc v (aux_sym_165 D g) * (v τ * v τ) = v τ * (v τ * v (aux_sym_165 D g)) := by
          rw [mul_comm, mul_assoc]
      _ < 1 * (v τ * v (aux_sym_165 D g)) :=
          mul_lt_mul_of_pos_right h_step_4463 (zero_lt_iff.mpr (mul_ne_zero h_step_16143 ha0))
      _ = v τ * v (aux_sym_165 D g) := one_mul _
  rw [← hI]
  apply Valuation.map_eq_of_sub_lt
  rw [hI]
  exact lt_of_le_of_lt (hdiff.trans hc.le) h_step_41736


theorem aux_eq_lem_16092 (x : Γ) (hx : x ≠ 0) :
    ∃ (r : ℝ) (n : ℤ),
      x = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  exact ⟨(ofLex (Multiplicative.toAdd y)).1, (ofLex (Multiplicative.toAdd y)).2, rfl⟩

theorem aux_eq_lem_9439 (r : ℝ) (n : ℤ) :
    aux_sym_6360 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [aux_sym_6360]

theorem aux_eq_lem_13558 (r : ℝ) (n : ℤ) :
    aux_sym_9748 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [aux_sym_9748]

theorem aux_lem_12600 (a b : ℝ) (m k : ℤ) :
    ((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
        ((Multiplicative.ofAdd (toLex (b, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (a + b, m + k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rfl

theorem aux_eq_lem_1472 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y ∧ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨a, m, rfl⟩ := aux_eq_lem_16092 x hx
  obtain ⟨b, k, rfl⟩ := aux_eq_lem_16092 y hy
  rw [aux_lem_12600]
  constructor
  · simp only [aux_eq_lem_9439]
  · simp only [aux_eq_lem_13558]
    ring

theorem aux_eq_lem_6562 (x : Γ) (hx : x ≠ 0) (n : ℕ) :
    aux_sym_6360 (x ^ n) = n * aux_sym_6360 x ∧ aux_sym_9748 (x ^ n) = n * aux_sym_9748 x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, aux_eq_lem_9439, aux_eq_lem_13558]
    simp
  | succ n ih =>
    rw [pow_succ, (aux_eq_lem_1472 _ _ (pow_ne_zero _ hx) hx).1,
      (aux_eq_lem_1472 _ _ (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem aux_ne_zero_lem_656 (x y : Γ) (hx : x ≠ 0) (h : x ≤ y) (hl : aux_sym_6360 x = aux_sym_6360 y) :
    y ≠ 0 ∧ aux_sym_9748 y ≤ aux_sym_9748 x := by
  have hy : y ≠ 0 := ne_of_gt ((zero_lt_iff.mpr hx).trans_le h)
  refine ⟨hy, ?_⟩
  obtain ⟨a, m, rfl⟩ := aux_eq_lem_16092 x hx
  obtain ⟨b, k, rfl⟩ := aux_eq_lem_16092 y hy
  simp only [aux_eq_lem_9439] at hl
  simp only [aux_eq_lem_13558]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | h
  · exact absurd hl (ne_of_lt h)
  · simp only at h
    omega

theorem aux_le_lem_5656 (e t α R : Γ) (he : e ≠ 0) (ht : t ≠ 0) (hα : α ≠ 0)
    (hX : e ^ 6 * (t * α) ^ 56 ≤ R) (hR : aux_sym_6360 R = 14 * aux_sym_6360 e) (h_step_16731 : aux_sym_6360 e = 7 * aux_sym_6360 α)
    (aux_sym_3877 : aux_sym_6360 t = 0) (aux_sym_1338 : aux_sym_9748 e = 7 * aux_sym_9748 α) :
    aux_sym_9748 R ≤ 14 * aux_sym_9748 e + 56 * aux_sym_9748 t := by
  have aux_sym_7163 : t * α ≠ 0 := mul_ne_zero ht hα
  have h1 := aux_eq_lem_1472 t α ht hα
  have h2 := aux_eq_lem_6562 e he 6
  have h3 := aux_eq_lem_6562 (t * α) aux_sym_7163 56
  have h4 := aux_eq_lem_1472 (e ^ 6) ((t * α) ^ 56) (pow_ne_zero _ he) (pow_ne_zero _ aux_sym_7163)
  have hY : e ^ 6 * (t * α) ^ 56 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ aux_sym_7163)
  have hl : aux_sym_6360 (e ^ 6 * (t * α) ^ 56) = aux_sym_6360 R := by
    rw [h4.1, h2.1, h3.1, h1.1, hR, h_step_16731, aux_sym_3877]
    push_cast
    ring
  have h5 := (aux_ne_zero_lem_656 _ _ hY hX hl).2
  rw [h4.2, h2.2, h3.2, h1.2] at h5
  push_cast at h5
  omega

end ValuationDerivationNs12

theorem le_of_derivation_lem_36 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ)
    (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir)
    (hd : aux_sym_6 D (S.w d) (aux_sym_7863 0 u) < aux_sym_2 D (S.w d) u) :
    AuxNs336 u S d ≤ 14 * aux_sym_9748 (aux_sym_2 D (S.w d) u) + 56 * auxDef_12660 S τ d := by
  open ValuationDerivationNs12 in
  obtain ⟨aux_sym_9176, h_step_41877⟩ := ne_zero_of_derivation_lem_11 hS hτ
  have h_step_37854 := lt_of_derivation_lem_99 hS
  rw [max_eq_left aux_sym_5952, aux_sym_9176, ← pow_mul] at h_step_37854
  obtain ⟨hj0, h_step_4516⟩ := ValuationDerivationNs12.le_of_derivation_lem_144 hS hτ aux_sym_5952
  have hH := ValuationDerivationNs12.lt_of_derivation_lem_103 hS hτ h_step_37854 hj0 d
  have h_step_55963 := eq_of_derivation_lem_53 hS hτ d
  have h_step_3369 := ValuationDerivationNs12.lt_of_derivation_lem_22 hS hτ d hd h_step_55963
  have hI := ValuationDerivationNs12.of_derivation_lem_244 hS hτ d h_step_3369 hH (h_step_4516 d)
  have hJ2 := ValuationDerivationNs12.of_derivation_lem_109 hS hτ d h_step_3369 hI
  have hE := ValuationDerivationNs12.le_of_derivation_lem_104 hS d hd
  rw [hJ2, map_mul] at hE
  have hD := ValuationDerivationNs12.eq_of_derivation_lem_421 hS aux_sym_5952 d
  obtain ⟨aux_sym_8036, hlg⟩ := h_step_41877 d
  have h_step_31128 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have aux_sym_9449 : S.w d τ ≠ 0 := (_root_.map_ne_zero _).mpr h_step_31128
  have hα : S.w d (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have aux_sym_3877 : aux_sym_6360 (S.w d τ) = 0 := by
    rw [S.size, hτ.2.2.1]
    simp [aux_sym_6360]
    rfl
  have aux_sym_1338 : aux_sym_9748 (aux_sym_2 D (S.w d) u) = 7 * aux_sym_9748 (S.w d (aux_sym_165 D (u 1 / u 3))) := by
    rw [h_step_55963, min_eq_left h_step_3369.le]
    ring
  have hk := ValuationDerivationNs12.aux_le_lem_5656 _ _ _ _ aux_sym_8036 aux_sym_9449 hα hE hD hlg aux_sym_3877 aux_sym_1338
  have h_step_43452 : aux_sym_9748 (S.w d τ) ≤ auxDef_12660 S τ d := le_max_of_le_left (le_max_right _ _)
  show aux_sym_9748 (aux_sym_5734 D (S.w d) (S.δ d) u) ≤ _
  omega

theorem aux_sym_6752 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y ≤ aux_sym_9748 x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, aux_sym_9748, dif_neg hx, dif_neg hy, WithZero.unzero_coe, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff, neg_le_neg_iff]

theorem aux_lt_lem_769 {x y : Γ} (hy : y ≠ 0) (h : aux_sym_6360 x < aux_sym_6360 y) : x < y := by
  by_cases hx : x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  refine not_le.mp fun hle => ?_
  rcases (aux_sym_6752 hy hx).mp hle with h' | ⟨h', _⟩ <;> linarith

theorem aux_le_lem_9551 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hle : x ≤ y) (h : aux_sym_6360 x = aux_sym_6360 y) :
    aux_sym_9748 y ≤ aux_sym_9748 x := by
  rcases (aux_sym_6752 hx hy).mp hle with h' | ⟨_, h'⟩
  · linarith
  · exact h'

theorem aux_eq_lem_13707 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y ∧ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  have hxy : ((a : Γ) * (b : Γ)) ≠ 0 := mul_ne_zero hx hy
  rw [← WithZero.coe_mul] at hxy ⊢
  simp only [aux_sym_6360, aux_sym_9748, dif_neg hx, dif_neg hy, dif_neg hxy, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem aux_eq_zero_lem_1346 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  have h : (1 : Γ) ≠ 0 := one_ne_zero
  simp only [aux_sym_6360, aux_sym_9748, dif_neg h]
  constructor <;> rfl

theorem aux_eq_lem_7616 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    aux_sym_6360 (x ^ n) = n * aux_sym_6360 x ∧ aux_sym_9748 (x ^ n) = n * aux_sym_9748 x := by
  induction n with
  | zero => simpa using aux_eq_zero_lem_1346
  | succ n ih =>
    rw [pow_succ, (aux_eq_lem_13707 (pow_ne_zero n hx) hx).1,
      (aux_eq_lem_13707 (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast; constructor <;> ring

theorem aux_eq_lem_5261 {x : Γ} (hx : x ≠ 0) : aux_sym_6360 x⁻¹ = -aux_sym_6360 x ∧ aux_sym_9748 x⁻¹ = -aux_sym_9748 x := by
  have h := aux_eq_lem_13707 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, aux_eq_zero_lem_1346.1, aux_eq_zero_lem_1346.2] at h
  constructor <;> linarith [h.1, h.2]

theorem lt_of_derivation_lem_60 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F} (hgh : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at hgh
  have aux_sym_6653 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · subst hg; simpa [zero_lt_iff] using aux_sym_6653
  apply aux_lt_lem_769 aux_sym_6653
  rw [S.size, S.size]
  have hg0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.aux_sym_6643 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((aux_sym_6752 h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.aux_sym_4058, S.aux_sym_4058]⟩

theorem eq_of_derivation_lem_789 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F} (hgh : S.aux_sym_6643 (g - h) < S.aux_sym_6643 h) : S.w d g = S.w d h := by
  have := lt_of_derivation_lem_60 S d hgh
  have e : g = h + (g - h) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ this]

theorem lt_of_derivation_lem_21 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) :
    (∀ i, S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u) ∧ (∀ d i, S.w d (u i) = aux_sym_4 (S.w d) u) ∧
      ∀ d i j, S.w d (u i + u j) < S.w d (u j) := by
  have hO : auxDef_11970 S.aux_sym_6643 u := hS.2.2.2.2.2.2.2
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.aux_sym_6643 (u i))
  have hnA : aux_sym_4 S.aux_sym_6643 u = S.aux_sym_6643 (u k) := hk
  have h0 : ∀ i, S.aux_sym_6643 (u i) = S.aux_sym_6643 (u k) := by
    intro i
    have h1 : S.aux_sym_6643 (u i + u k) < S.aux_sym_6643 (u k) := by rw [← hnA]; exact hO i k
    have e : u i = (u i + u k) - u k := by ring
    rw [e, Valuation.map_sub_eq_of_lt_right _ h1]
  have hd : ∀ d i, S.w d (u i) = S.w d (u k) := by
    intro d i
    have h1 : S.aux_sym_6643 (u i - -u k) < S.aux_sym_6643 (-u k) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hnA]; exact hO i k
    rw [eq_of_derivation_lem_789 S d h1, Valuation.map_neg]
  have hnd : ∀ d, aux_sym_4 (S.w d) u = S.w d (u k) := by
    intro d
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hd d i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ k)
  refine ⟨fun i => (h0 i).trans hnA.symm, fun d i => (hd d i).trans (hnd d).symm, ?_⟩
  intro d i j
  apply lt_of_derivation_lem_60 S d
  rw [h0 j, ← hnA]
  exact hO i j

theorem finset_eq_lem_22 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
    (Finset.sup_le fun i _ => ?_)
  have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
  simpa using this

theorem of_derivation_lem_198 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_9970 D u) : aux_sym_9970 D (aux_sym_7863 1 u) := by
  have e : ∀ i, aux_sym_7863 1 u i = u (Equiv.swap 1 2 i) := fun i => rfl
  refine ⟨?_, fun i => by rw [e]; exact hu.ne _, fun i j hij => by
    rw [e, e]; exact hu.off _ _ ((Equiv.swap 1 2).injective.ne hij), ?_⟩
  · rw [show (∑ i, aux_sym_7863 1 u i) = ∑ i, u (Equiv.swap 1 2 i) from rfl,
      Equiv.sum_comp (Equiv.swap 1 2) u]
    exact hu.eq
  · obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    refine ⟨Equiv.swap 1 2 i, Equiv.swap 1 2 j, ?_⟩
    rw [e, e, Equiv.swap_apply_self, Equiv.swap_apply_self]
    exact h

theorem eq_of_valuation_derivation_lem_348 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) :
    aux_sym_4 w (aux_sym_7863 1 u) = aux_sym_4 w u ∧ aux_sym_2 D w (aux_sym_7863 1 u) = aux_sym_2 D w u := by
  have hA : aux_sym_4 w (aux_sym_7863 1 u) = aux_sym_4 w u :=
    finset_eq_lem_22 (fun i => w (u i)) (Equiv.swap 1 2)
  refine ⟨hA, ?_⟩
  show Finset.univ.sup (fun c : Fin 4 × Fin 4 => pp D w (aux_sym_7863 1 u) c.1 c.2) =
    Finset.univ.sup (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  rw [← finset_eq_lem_22 (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Equiv.prodCongr (Equiv.swap 1 2) (Equiv.swap 1 2))]
  congr 1
  funext c
  show pp D w (aux_sym_7863 1 u) c.1 c.2 = pp D w u (Equiv.swap 1 2 c.1) (Equiv.swap 1 2 c.2)
  unfold pp
  rw [hA]
  rfl


theorem eq_of_derivation_lem_762 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g / h) = aux_sym_165 D g - aux_sym_165 D h := by
  have e : D g = g / h * D h + h * D (g / h) := by
    have := D.leibniz (g / h) h
    rw [div_mul_cancel₀ g hh] at this
    simpa [smul_eq_mul] using this
  have e' : D (g / h) = (D g - g / h * D h) / h := by
    rw [eq_div_iff hh]
    linear_combination (-1 : F) * e
  simp only [aux_sym_165]
  rw [e']
  field_simp

theorem le_of_valuation_derivation_lem_158 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hu : aux_sym_9970 D u) (hU : ∀ i, w (u i) = aux_sym_4 w u) :
    aux_sym_2 D w u = max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3))) ^ 7 ∧
      w (aux_sym_165 D (u 1 / u 3)) ^ 7 ≤ aux_sym_6 D w (aux_sym_7863 1 u) := by
  have aux_sym_8036 := hu.ne
  have aux_sym_1930 : aux_sym_4 w u ≠ 0 := by rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (aux_sym_8036 0)
  have hpp : ∀ i j, pp D w u i j = w (aux_sym_165 D (u i / u j)) ^ 7 := by
    intro i j
    simp only [pp, Valuation.map_mul, Valuation.map_pow, hU]
    rw [div_eq_iff (pow_ne_zero 2 aux_sym_1930), sq]
    ac_rfl
  have hx : ∀ i j, aux_sym_165 D (u i / u j) = aux_sym_165 D (u i / u 3) - aux_sym_165 D (u j / u 3) := by
    intro i j
    rw [eq_of_derivation_lem_762 D (aux_sym_8036 i) (aux_sym_8036 j), eq_of_derivation_lem_762 D (aux_sym_8036 i) (aux_sym_8036 3),
      eq_of_derivation_lem_762 D (aux_sym_8036 j) (aux_sym_8036 3)]
    ring
  have hx3 : aux_sym_165 D (u 3 / u 3) = 0 := by simp [aux_sym_165, div_self (aux_sym_8036 3)]
  have hq : ∀ k, w (u k / u 3) = 1 := by
    intro k
    rw [Valuation.map_div, hU, hU, div_self aux_sym_1930]
  have h_step_26361 : ∀ k, u k / u 3 * aux_sym_165 D (u k / u 3) = D (u k / u 3) := by
    intro k
    have : u k / u 3 ≠ 0 := div_ne_zero (aux_sym_8036 k) (aux_sym_8036 3)
    simp only [aux_sym_165]
    exact mul_div_cancel₀ _ this
  have hsum : u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have h4 := hu.eq
    rw [Fin.sum_univ_four] at h4
    field_simp [aux_sym_8036 3]
    linear_combination h4
  have hD0 : u 0 / u 3 * aux_sym_165 D (u 0 / u 3) =
      -(u 1 / u 3 * aux_sym_165 D (u 1 / u 3)) - u 2 / u 3 * aux_sym_165 D (u 2 / u 3) := by
    rw [h_step_26361, h_step_26361, h_step_26361, hsum]
    simp [Derivation.map_one_eq_zero]
  set M := max (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3))) with hM
  have aux_sym_7333 : w (aux_sym_165 D (u 0 / u 3)) ≤ M := by
    have : w (aux_sym_165 D (u 0 / u 3)) = w (u 0 / u 3 * aux_sym_165 D (u 0 / u 3)) := by
      rw [Valuation.map_mul, hq, one_mul]
    rw [this, hD0]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [Valuation.map_neg, Valuation.map_mul, hq, one_mul]; exact le_max_left _ _
    · rw [Valuation.map_mul, hq, one_mul]; exact le_max_right _ _
  have hMk : ∀ k, w (aux_sym_165 D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k
    · exact aux_sym_7333
    · exact le_max_left _ _
    · exact le_max_right _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [hx3, Valuation.map_zero]; exact zero_le
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · refine Finset.sup_le fun c _ => ?_
    rw [hpp, hx]
    exact pow_le_pow_left₀ zero_le
      (le_trans (Valuation.map_sub _ _ _) (max_le (hMk _) (hMk _))) 7
  · have h13 := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
    have h23 := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
    rw [hpp] at h13 h23
    rcases le_total (w (aux_sym_165 D (u 1 / u 3))) (w (aux_sym_165 D (u 2 / u 3))) with h | h
    · rw [hM, max_eq_right h]; exact h23
    · rw [hM, max_eq_left h]; exact h13
  · have h_step_48919 : aux_sym_4 w (aux_sym_7863 1 u) = aux_sym_4 w u := (eq_of_valuation_derivation_lem_348 D u w).1
    have e2 : aux_sym_7863 1 u 2 = u 1 := by
      show u (Equiv.swap 1 (Fin.succ 1) 2) = u 1
      congr 1
    have aux_sym_7858 : aux_sym_7863 1 u 3 = u 3 := by
      show u (Equiv.swap 1 (Fin.succ 1) 3) = u 3
      congr 1
    have h_step_40064 : pp D w (aux_sym_7863 1 u) 2 3 = pp D w u 1 3 := by
      simp only [pp, e2, aux_sym_7858, h_step_48919]
    rw [← hpp, ← h_step_40064]
    exact le_max_right _ _

theorem le_of_valuation_derivation_lem_193 {F : Type} [Field F] (K : Type) [Field K] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (aux_sym_4775 D δ (-g) h - aux_sym_4775 D δ g h) ≤ w (aux_sym_165 D h) := by
  have aux_sym_6035 : δ 0 = 0 := by
    have := hA.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at this
    linear_combination -this
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have := hA.add g (-g)
    simp only [add_neg_cancel, aux_sym_6035, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    have e : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
    rw [e, Valuation.map_neg]
    exact this
  have aux_sym_5848 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have h_step_17737 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hg' : -g ≠ 0 := neg_ne_zero.mpr hg
  have key : aux_sym_4775 D δ (-g) h - aux_sym_4775 D δ g h = -((δ (-g) + δ g) * D h) / (2 * g * h) := by
    simp only [aux_sym_4775, symbol, map_neg]
    field_simp
    ring
  rw [key, Valuation.map_div, Valuation.map_neg, Valuation.map_mul, Valuation.map_mul,
    Valuation.map_mul, aux_sym_165, Valuation.map_div, div_eq_mul_inv, div_eq_mul_inv]
  calc w (δ (-g) + δ g) * w (D h) * (w 2 * w g * w h)⁻¹
      ≤ (w 2 * w g) * w (D h) * (w 2 * w g * w h)⁻¹ := by
        exact mul_le_mul_left (mul_le_mul_left he _) _
    _ = w (D h) * (w h)⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left _ _ (mul_ne_zero aux_sym_5848 h_step_17737)]

theorem le_of_derivation_lem_55 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    S.aux_sym_6643 (aux_sym_4775 D (S.δ d) g h - aux_sym_4775 D S.δ0 g h) ≤ max (S.aux_sym_6643 (aux_sym_165 D g)) (S.aux_sym_6643 (aux_sym_165 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have aux_sym_5848 : S.aux_sym_6643 (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hb : ∀ x : F, x ≠ 0 → S.aux_sym_6643 ((S.δ d x - S.δ0 x - φ * D x) / (2 * x)) ≤ 1 := by
    intro x hx
    have := hφ x
    simp only [Nat.cast_ofNat] at this
    have hx' : S.aux_sym_6643 x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    rw [Valuation.map_div, Valuation.map_mul, div_eq_mul_inv]
    calc S.aux_sym_6643 (S.δ d x - S.δ0 x - φ * D x) * (S.aux_sym_6643 2 * S.aux_sym_6643 x)⁻¹
        ≤ (S.aux_sym_6643 2 * S.aux_sym_6643 x) * (S.aux_sym_6643 2 * S.aux_sym_6643 x)⁻¹ := mul_le_mul_left this _
      _ = 1 := mul_inv_cancel₀ (mul_ne_zero aux_sym_5848 hx')
  have key : aux_sym_4775 D (S.δ d) g h - aux_sym_4775 D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / (2 * g) * aux_sym_165 D h -
        (S.δ d h - S.δ0 h - φ * D h) / (2 * h) * aux_sym_165 D g := by
    simp only [aux_sym_4775, symbol, aux_sym_165]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb g hg)).trans (le_max_right _ _)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb h hh)).trans (le_max_left _ _)


theorem eq_of_derivation_lem_563 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) :
    aux_sym_5734 D S.aux_sym_6643 S.δ0 u = aux_sym_2 D S.aux_sym_6643 u ^ 14 := by
  have aux_sym_5944 : ¬ auxDef_5698 D S.aux_sym_6643 u := hS.2.2.2.2.2.2.1
  rw [aux_sym_5167.aux_sym_6426.aux_sym_5734, dif_neg aux_sym_5944]
  have hm : max (aux_sym_2 D S.aux_sym_6643 u) (Finset.univ.sup fun k => aux_sym_7353 D S.aux_sym_6643 S.δ0 (u ∘ Equiv.swap 0 k)) =
      aux_sym_2 D S.aux_sym_6643 u := max_eq_left aux_sym_5952
  rw [hm]

theorem eq_zero_of_derivation_lem_60 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ) (d : S.Dir) :
    S.w d (aux_sym_165 D (u 2 / u 3)) = S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3)) ∧ aux_sym_6360 (S.w d τ) = 0 ∧
      S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3)) = S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
  obtain ⟨_, hlt, h1, _⟩ := hτ
  have e0 : S.aux_sym_6643 (τ ^ 2 * aux_sym_165 D (u 1 / u 3)) = S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul]
  rw [← e0] at hlt
  have e : τ ^ 2 * aux_sym_165 D (u 1 / u 3) + (aux_sym_165 D (u 2 / u 3) - τ ^ 2 * aux_sym_165 D (u 1 / u 3)) =
      aux_sym_165 D (u 2 / u 3) := by ring
  have hc0 := Valuation.map_add_eq_of_lt_left S.aux_sym_6643 hlt
  rw [e] at hc0
  refine ⟨?_, ?_, hc0.trans e0⟩
  · rw [eq_of_derivation_lem_789 S d hlt, Valuation.map_mul, Valuation.map_pow]
  · rw [S.size, h1]
    exact aux_eq_zero_lem_1346.1

theorem le_of_derivation_lem_49 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ)
    (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) :
    S.aux_sym_6643 (aux_sym_4775 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
  have hu : aux_sym_9970 D u := hS.2.1
  have hU := (lt_of_derivation_lem_21 hS).1
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h' : algebraMap K F 2 = algebraMap K F 0 := by rw [map_ofNat, map_zero]; exact h
    exact two_ne_zero ((algebraMap K F).injective h')
  have aux_sym_8036 : ∀ i, u i ≠ 0 := hu.ne
  have hg : u 1 / u 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have hh : u 2 / u 3 ≠ 0 := div_ne_zero (aux_sym_8036 2) (aux_sym_8036 3)
  have hc : S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3)) = S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    have h1 : S.aux_sym_6643 (τ ^ 2 * aux_sym_165 D (u 1 / u 3)) = S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
      rw [Valuation.map_mul, Valuation.map_pow, hτ.2.2.1, one_pow, one_mul]
    have h3 : S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3) - τ ^ 2 * aux_sym_165 D (u 1 / u 3)) <
        S.aux_sym_6643 (τ ^ 2 * aux_sym_165 D (u 1 / u 3)) := by
      rw [h1]; exact hτ.2.1
    have h4 := Valuation.map_add_eq_of_lt_left S.aux_sym_6643 h3
    have e : τ ^ 2 * aux_sym_165 D (u 1 / u 3) + (aux_sym_165 D (u 2 / u 3) - τ ^ 2 * aux_sym_165 D (u 1 / u 3)) =
        aux_sym_165 D (u 2 / u 3) := by ring
    rw [e] at h4
    rw [h4, h1]
  have hep : aux_sym_2 D S.aux_sym_6643 u = S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 7 := by
    rw [(le_of_valuation_derivation_lem_158 D u S.aux_sym_6643 hu hU).1, hc, max_self]
  have hnA : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by
    rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (aux_sym_8036 0)
  have hk : aux_sym_7353 D S.aux_sym_6643 S.δ0 (u ∘ Equiv.swap 0 0) ≤ aux_sym_1578 D S.aux_sym_6643 S.δ0 u :=
    Finset.le_sup (f := fun k : Fin 4 => aux_sym_7353 D S.aux_sym_6643 S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id] at hk
  have hjk : aux_sym_7353 D S.aux_sym_6643 S.δ0 u = S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
    unfold aux_sym_7353
    rw [Valuation.map_mul, Valuation.map_pow, map_prod]
    simp only [hU, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm, mul_div_assoc, div_self (pow_ne_zero 4 hnA), mul_one]
  have h_step_34372 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    have h7 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 7 := by
      rw [← hjk, ← hep]; exact hk.trans aux_sym_5952
    by_contra hlt
    exact absurd h7 (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le' (by norm_num)))
  have hanti : ∀ g h : F, aux_sym_4775 D S.δ0 g h = -aux_sym_4775 D S.δ0 h g := by
    intro g h; unfold aux_sym_4775 symbol; ring
  have hom_neg : ∀ g : F, aux_sym_165 D (-g) = aux_sym_165 D g := by
    intro g; unfold aux_sym_165; rw [map_neg, neg_div_neg_eq]
  rw [neg_div, neg_div]
  set g := u 1 / u 3 with h_step_45057
  set h := u 2 / u 3 with h_step_41166
  have d1 := le_of_valuation_derivation_lem_193 K D S.aux_sym_6643 S.δ0 S.aux_sym_1668 h2 hg (neg_ne_zero.mpr hh)
  have d2 := le_of_valuation_derivation_lem_193 K D S.aux_sym_6643 S.δ0 S.aux_sym_1668 h2 hh hg
  rw [hom_neg] at d1
  have aux_sym_7858 : aux_sym_4775 D S.δ0 (-g) (-h) = aux_sym_4775 D S.δ0 g h + (aux_sym_4775 D S.δ0 (-g) (-h) - aux_sym_4775 D S.δ0 g (-h)) -
      (aux_sym_4775 D S.δ0 (-h) g - aux_sym_4775 D S.δ0 h g) := by
    rw [hanti g (-h), hanti g h]; ring
  rw [aux_sym_7858, sub_eq_add_neg]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ h_step_34372 ?_) ?_
  · exact d1.trans hc.le
  · rw [Valuation.map_neg]; exact d2

theorem lt_of_derivation_lem_32 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ)
    (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir) :
    S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) u) < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
  have hA := lt_of_derivation_lem_99 hS
  have hU := (lt_of_derivation_lem_21 hS).1
  have hj := le_of_derivation_lem_49 hS hτ aux_sym_5952
  have hc := (eq_zero_of_derivation_lem_60 hS hτ d).2.2
  obtain ⟨hL, hu, hB, hF0, hF, -, -, -⟩ := id hS
  obtain ⟨⟨-, -, -, h_step_33234⟩, -⟩ := hL
  have hep := (le_of_valuation_derivation_lem_158 D u S.aux_sym_6643 hu hU).1
  rw [hc, max_self] at hep
  have ha0 : S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h0 : S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 u) < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
    rw [max_eq_left aux_sym_5952, hep] at hA
    by_contra hc'
    push_neg at hc'
    have h7 := pow_le_pow_left₀ zero_le' hc' 7
    rw [pow_right_comm] at h7
    exact absurd (lt_of_le_of_lt h7 hA) (lt_irrefl _)
  have hom : ∀ x : F, aux_sym_165 D (-x) = aux_sym_165 D x := fun x => by
    simp only [aux_sym_165, map_neg, neg_div_neg_eq]
  have e1 : aux_sym_165 D (-u 1 / u 3) = aux_sym_165 D (u 1 / u 3) := by rw [neg_div, hom]
  have e2 : aux_sym_165 D (-u 2 / u 3) = aux_sym_165 D (u 2 / u 3) := by rw [neg_div, hom]
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have h_step_3475 : S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) u - aux_sym_260 D S.δ0 q0 u) ≤
      S.aux_sym_6643 2 * size D S.aux_sym_6643 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 :=
    h_step_33234 K F D u hu S q0 q hB hF0 hF d _ _ hg hh'
  have aux_sym_2965 : size D S.aux_sym_6643 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    simp only [size, e1, e2, hc, max_self]
    exact max_le hj le_rfl
  have hdiff : S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) u - aux_sym_260 D S.δ0 q0 u) < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 :=
    calc _ ≤ S.aux_sym_6643 2 * size D S.aux_sym_6643 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 := h_step_3475
      _ ≤ S.aux_sym_6643 2 * S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' aux_sym_2965 2) _
      _ < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 :=
        mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 ha0)) h2
  have e : aux_sym_260 D (S.δ d) (q d) u = aux_sym_260 D S.δ0 q0 u + (aux_sym_260 D (S.δ d) (q d) u - aux_sym_260 D S.δ0 q0 u) := by
    ring
  rw [e]
  exact Valuation.map_add_lt _ h0 hdiff

theorem aux_eq_lem_15165 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : aux_sym_6360 x = aux_sym_6360 y)
    (ho : aux_sym_9748 x = aux_sym_9748 y) : x = y :=
  le_antisymm ((aux_sym_6752 hx hy).mpr (Or.inr ⟨hl, ho.ge⟩))
    ((aux_sym_6752 hy hx).mpr (Or.inr ⟨hl.symm, ho.le⟩))

theorem aux_lt_lem_890 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : aux_sym_6360 x = aux_sym_6360 y)
    (ho : aux_sym_9748 y < aux_sym_9748 x) : x < y :=
  not_le.mp fun h => by
    rcases (aux_sym_6752 hy hx).mp h with h | ⟨_, h⟩ <;> linarith

theorem aux_le_lem_5638 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  rcases (aux_sym_6752 hx hy).mp h with h | ⟨h, _⟩ <;> linarith

theorem lt_of_derivation_lem_48 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) {g h : F} (hg : g ≠ 0) (hgh : S.aux_sym_6643 g < S.aux_sym_6643 h) :
    aux_sym_6360 (S.aux_sym_6643 g) < aux_sym_6360 (S.aux_sym_6643 h) := by
  have hh : h ≠ 0 := by rintro rfl; simp at hgh
  have hg0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.aux_sym_6643 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((aux_sym_6752 h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.aux_sym_4058, S.aux_sym_4058]⟩

theorem of_derivation_lem_222 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ)
    (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir) (ht : 1 < S.w d τ) :
    S.w d ((u 0 + u 2) / u 3 * aux_sym_4775 D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) =
      S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d τ := by
  have hu : aux_sym_9970 D u := hS.2.1
  have hO : auxDef_11970 S.aux_sym_6643 u := hS.2.2.2.2.2.2.2
  have h_step_55963 : AuxStruct248 (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  obtain ⟨h_step_23455, aux_sym_6465, h_step_16059⟩ := lt_of_derivation_lem_21 hS
  obtain ⟨hct, hlt, hc0⟩ := eq_zero_of_derivation_lem_60 hS hτ d
  have h_step_15702 : (2 : F) ≠ 0 := by
    have : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have h_step_30656 : 0 < S.w d (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have h_step_8092 : 0 < S.aux_sym_6643 (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have h13 : S.w d (u 1 / u 3) = 1 := by
    rw [Valuation.map_div, aux_sym_6465 d 1, aux_sym_6465 d 3, div_self]
    rw [← aux_sym_6465 d 3]; exact h_step_30656.ne'
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0 + u 2) / u 3 := ⟨_, rfl⟩
  rw [← hb]
  have aux_sym_989 : b ≠ 0 := by rw [hb]; exact div_ne_zero (hu.off 0 2 (by decide)) hu3
  have h_step_8698 : b = -(u 1 / u 3) - 1 := by
    rw [hb, show u 0 + u 2 = -u 1 - u 3 by linear_combination hsum, sub_div, neg_div,
      div_self hu3]
  have h1b : 1 + b = -u 1 / u 3 := by rw [h_step_8698, neg_div]; ring
  have h_step_46571 : D b = -(u 1 / u 3 * aux_sym_165 D (u 1 / u 3)) := by
    rw [h_step_8698, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero, aux_sym_165,
      mul_div_cancel₀ _ (div_ne_zero hu1 hu3)]
  have h_step_19562 : S.w d (D b) = S.w d (aux_sym_165 D (u 1 / u 3)) := by
    rw [h_step_46571, Valuation.map_neg, Valuation.map_mul, h13, one_mul]
  have h_step_41285 : S.w d (1 + b) = 1 := by
    rw [h1b, neg_div, Valuation.map_neg, h13]
  have hbv : S.w d b < 1 := by
    rw [hb, Valuation.map_div, div_lt_one₀ h_step_30656, aux_sym_6465 d 3, ← aux_sym_6465 d 2]
    exact h_step_16059 d 0 2
  have h_step_42807 : aux_sym_6360 (S.w d b) < 0 := by
    rw [S.size]
    have h0 : S.aux_sym_6643 b < S.aux_sym_6643 1 := by
      rw [Valuation.map_one, hb, Valuation.map_div, div_lt_one₀ h_step_8092, h_step_23455 3]
      exact hO 0 2
    have := lt_of_derivation_lem_48 S aux_sym_989 h0
    rwa [Valuation.map_one, aux_eq_zero_lem_1346.1] at this
  have h_step_41701 : S.aux_sym_6643 2 < S.aux_sym_6643 1 := by
    rw [Valuation.map_one]; simpa using S.small
  have h_step_38452 : S.w d 2 < 1 := by
    simpa using lt_of_derivation_lem_60 S d h_step_41701
  have h_step_4419 : aux_sym_6360 (S.w d 2) < 0 := by
    rw [S.size]
    have := lt_of_derivation_lem_48 S h_step_15702 h_step_41701
    rwa [Valuation.map_one, aux_eq_zero_lem_1346.1] at this
  have ha0 : aux_sym_165 D (u 1 / u 3) ≠ 0 := hτ.1
  have hx0 : S.w d (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have aux_sym_9449 : S.w d τ ≠ 0 := (lt_trans zero_lt_one ht).ne'
  have h_step_36049 : aux_sym_9748 (S.w d τ) < 0 := by
    by_contra hc
    rw [not_lt] at hc
    have : S.w d τ ≤ 1 := (aux_sym_6752 aux_sym_9449 one_ne_zero).mpr
      (Or.inr ⟨by rw [hlt, aux_eq_zero_lem_1346.1], by rw [aux_eq_zero_lem_1346.2]; exact hc⟩)
    exact absurd ht (not_lt.mpr this)
  have hU : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have h_step_54317 : aux_sym_165 D (-u 2 / u 3) = aux_sym_165 D (u 2 / u 3) := by
    simp only [aux_sym_165, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have hom1 : aux_sym_165 D (-u 1 / u 3) = aux_sym_165 D (u 1 / u 3) := by
    simp only [aux_sym_165, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have h_step_55149 : S.w d (aux_sym_165 D (-u 2 / u 3)) = S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3)) := by rw [h_step_54317, hct]
  have h_step_54107 : S.w d (aux_sym_165 D (-u 2 / u 3)) ≠ 0 := by
    rw [h_step_55149]; exact mul_ne_zero (pow_ne_zero 2 aux_sym_9449) hx0
  have h_step_50655 : aux_sym_6360 (S.w d (aux_sym_165 D (-u 2 / u 3))) = aux_sym_6360 (S.w d (aux_sym_165 D (u 1 / u 3))) := by
    rw [h_step_55149, (aux_eq_lem_13707 (pow_ne_zero 2 aux_sym_9449) hx0).1, (aux_eq_lem_7616 aux_sym_9449 2).1, hlt]; ring
  have h_step_1158 : S.w d b ≠ 0 := (Valuation.ne_zero_iff _).mpr aux_sym_989
  have h_step_38554 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_15702
  have h_step_4500 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_step_38452 (S.ap d) h_step_55963 (-u 2 / u 3) b 1
    hU aux_sym_989 one_ne_zero
  have hE := h_step_4500.2.2.2 hbv.le h_step_41285
  have h_step_55938 : D b = b * aux_sym_165 D b := by rw [aux_sym_165, mul_div_cancel₀ _ aux_sym_989]
  have hX : b ^ 2 * (q d b / b ^ 2) = q d b := mul_div_cancel₀ _ (pow_ne_zero 2 aux_sym_989)
  have aux_sym_8526 : (b * aux_sym_4775 D (S.δ d) (-u 2 / u 3) b) ^ 2 =
      -(aux_sym_165 D (-u 2 / u 3) * D b) +
      ((1 + b) ^ 2 * aux_sym_198 D (S.δ d) (q d) (-u 2 / u 3) (1 + b) + -((1 + b) ^ 2
          * aux_sym_198 D (S.δ d) (q d) (-u 2 / u 3) (1 + b) -
          b ^ 2 * aux_sym_198 D (S.δ d) (q d) (-u 2 / u 3) b -
          b * aux_sym_165 D (-u 2 / u 3) * (aux_sym_165 D b - aux_sym_165 D (-u 2 / u 3))) + b * aux_sym_165 D (-u 2 / u 3) ^ 2 +
              -(q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * D b ^ 2) +
        -(q d b * aux_sym_165 D (-u 2 / u 3) ^ 2) + -(b * aux_sym_165 D (-u 2 / u 3) * D b)) := by
    simp only [aux_sym_198]
    linear_combination (aux_sym_165 D (-u 2 / u 3) + q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * (D b + b
        * aux_sym_165 D b) +
      b * aux_sym_165 D (-u 2 / u 3)) * h_step_55938 - aux_sym_165 D (-u 2 / u 3) ^ 2 * hX
  have hM : S.w d (-(aux_sym_165 D (-u 2 / u 3) * D b)) = S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3))
      * S.w d (aux_sym_165 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, h_step_55149, h_step_19562]
  have aux_sym_4786 : S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (aux_sym_165 D (u 1 / u 3))
      ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 aux_sym_9449) hx0) hx0
  have h_step_16490 : aux_sym_6360 (S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (aux_sym_165 D (u 1 / u 3))) = 2
      * aux_sym_6360 (S.w d (aux_sym_165 D (u 1 / u 3))) := by
    rw [(aux_eq_lem_13707 (mul_ne_zero (pow_ne_zero 2 aux_sym_9449) hx0) hx0).1,
      (aux_eq_lem_13707 (pow_ne_zero 2 aux_sym_9449) hx0).1, (aux_eq_lem_7616 aux_sym_9449 2).1, hlt]
    ring
  have h_step_7433 : aux_sym_9748 (S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (aux_sym_165 D (u 1 / u 3))) = 2
      * aux_sym_9748 (S.w d τ) + 2 * aux_sym_9748 (S.w d (aux_sym_165 D (u 1 / u 3))) := by
    rw [(aux_eq_lem_13707 (mul_ne_zero (pow_ne_zero 2 aux_sym_9449) hx0) hx0).2,
      (aux_eq_lem_13707 (pow_ne_zero 2 aux_sym_9449) hx0).2, (aux_eq_lem_7616 aux_sym_9449 2).2]
    push_cast; ring
  have hx2 : S.w d (aux_sym_165 D (u 1 / u 3)) ^ 2 < S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3))
      * S.w d (aux_sym_165 D (u 1 / u 3)) := by
    refine aux_lt_lem_890 (pow_ne_zero 2 hx0) aux_sym_4786 ?_ ?_
    · rw [h_step_16490, (aux_eq_lem_7616 hx0 2).1]; push_cast; ring
    · rw [h_step_7433, (aux_eq_lem_7616 hx0 2).2]; push_cast; omega
  have h_step_3438 : S.w d (aux_sym_260 D (S.δ d) (q d) u) < S.w d (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
    have h := lt_of_derivation_lem_32 hS hτ aux_sym_5952 d
    rw [← Valuation.map_pow] at h
    have h' := lt_of_derivation_lem_60 S d h
    rwa [Valuation.map_pow] at h'
  have h_step_17114 : aux_sym_198 D (S.δ d) (q d) (-u 2 / u 3) (1 + b) = aux_sym_260 D (S.δ d) (q d) u := by
    rw [h1b]; simp only [aux_sym_260, aux_sym_198, aux_sym_4775, symbol]; ring
  have ta : S.w d ((1 + b) ^ 2 * aux_sym_198 D (S.δ d) (q d) (-u 2 / u 3) (1 + b)) < S.w d τ ^ 2
      * S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (aux_sym_165 D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, h_step_41285, one_pow, one_mul, h_step_17114]
    exact lt_trans h_step_3438 hx2
  have h_step_27322 : S.w d (aux_sym_4775 D (S.δ d) (-u 2 / u 3) (1 + b)) = 0 ∨
      aux_sym_6360 (S.w d (aux_sym_4775 D (S.δ d) (-u 2 / u 3) (1 + b))) ≤ aux_sym_6360 (S.w d (aux_sym_165 D (u 1 / u 3))) := by
    by_cases hz : aux_sym_4775 D (S.δ d) (-u 2 / u 3) (1 + b) = 0
    · left; rw [hz, Valuation.map_zero]
    right
    rw [S.size, S.size]
    have hle : S.aux_sym_6643 (aux_sym_4775 D (S.δ d) (-u 2 / u 3) (1 + b)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
      rw [h1b]
      have e1 : aux_sym_4775 D (S.δ d) (-u 2 / u 3) (-u 1 / u 3) =
          -aux_sym_4775 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) := by
        simp only [aux_sym_4775, symbol]; ring
      rw [e1, Valuation.map_neg]
      have hc := le_of_derivation_lem_55 S d h_step_15702 (div_ne_zero (neg_ne_zero.mpr hu1) hu3) hU
      rw [hom1, h_step_54317, hc0, max_self] at hc
      have hj := le_of_derivation_lem_49 hS hτ aux_sym_5952
      rw [← sub_add_cancel (aux_sym_4775 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3))
        (aux_sym_4775 D S.δ0 (-u 1 / u 3) (-u 2 / u 3))]
      exact Valuation.map_add_le _ hc hj
    exact aux_le_lem_5638 ((Valuation.ne_zero_iff _).mpr hz)
      ((Valuation.ne_zero_iff _).mpr ha0) hle
  have tb : S.w d (-((1 + b) ^ 2 * aux_sym_198 D (S.δ d) (q d) (-u 2 / u 3) (1 + b) -
          b ^ 2 * aux_sym_198 D (S.δ d) (q d) (-u 2 / u 3) b -
          b * aux_sym_165 D (-u 2 / u 3) * (aux_sym_165 D b - aux_sym_165 D (-u 2 / u 3)))) < S.w d τ ^ 2
              * S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (aux_sym_165 D (u 1 / u 3)) := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt hE ?_
    have hm0 : max (S.w d (aux_sym_4775 D (S.δ d) (-u 2 / u 3) (1 + b))) (S.w d (aux_sym_165 D (-u 2 / u 3))) ≠ 0 :=
      (lt_of_lt_of_le (zero_lt_iff.mpr h_step_54107) (le_max_right _ _)).ne'
    have hlm : aux_sym_6360 (max (S.w d (aux_sym_4775 D (S.δ d) (-u 2 / u 3) (1 + b))) (S.w d (aux_sym_165 D (-u 2 / u 3))))
        ≤ aux_sym_6360 (S.w d (aux_sym_165 D (u 1 / u 3))) := by
      rcases le_total (S.w d (aux_sym_4775 D (S.δ d) (-u 2 / u 3) (1 + b)))
          (S.w d (aux_sym_165 D (-u 2 / u 3))) with h | h
      · rw [max_eq_right h, h_step_50655]
      · rw [max_eq_left h]
        rcases h_step_27322 with h' | h'
        · rw [h'] at h; exact absurd (le_antisymm h zero_le) h_step_54107
        · exact h'
    apply aux_lt_lem_769 aux_sym_4786
    rw [(aux_eq_lem_13707 (mul_ne_zero h_step_38554 hm0) h_step_54107).1, (aux_eq_lem_13707 h_step_38554 hm0).1, h_step_50655, h_step_16490]
    linarith
  have aux_sym_6077 : S.w d (b * aux_sym_165 D (-u 2 / u 3) ^ 2) < S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3))
      * S.w d (aux_sym_165 D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow]
    apply aux_lt_lem_769 aux_sym_4786
    rw [(aux_eq_lem_13707 h_step_1158 (pow_ne_zero 2 h_step_54107)).1, (aux_eq_lem_7616 h_step_54107 2).1, h_step_50655, h_step_16490]
    push_cast; linarith
  have aux_sym_7125 : S.w d (-(q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * D b ^ 2)) < S.w d τ ^ 2
      * S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (aux_sym_165 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow, h_step_19562]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) hx2
    rw [Valuation.map_div, Valuation.map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hU)))).mpr
      (h_step_55963.bound _)
  have aux_sym_7413 : S.w d (-(q d b * aux_sym_165 D (-u 2 / u 3) ^ 2)) < S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3))
      * S.w d (aux_sym_165 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow]
    refine lt_of_le_of_lt (mul_le_mul' (h_step_55963.bound b) le_rfl) ?_
    apply aux_lt_lem_769 aux_sym_4786
    rw [(aux_eq_lem_13707 (pow_ne_zero 2 h_step_1158) (pow_ne_zero 2 h_step_54107)).1, (aux_eq_lem_7616 h_step_1158 2).1,
      (aux_eq_lem_7616 h_step_54107 2).1, h_step_50655, h_step_16490]
    push_cast; linarith
  have aux_sym_6746 : S.w d (-(b * aux_sym_165 D (-u 2 / u 3) * D b)) < S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3))
      * S.w d (aux_sym_165 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, h_step_19562]
    apply aux_lt_lem_769 aux_sym_4786
    rw [(aux_eq_lem_13707 (mul_ne_zero h_step_1158 h_step_54107) hx0).1, (aux_eq_lem_13707 h_step_1158 h_step_54107).1, h_step_50655, h_step_16490]
    linarith
  have hR := Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ta tb) aux_sym_6077) aux_sym_7125) aux_sym_7413) aux_sym_6746
  rw [← hM] at hR
  have hsq : S.w d (b * aux_sym_4775 D (S.δ d) (-u 2 / u 3) b) ^ 2 = S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3))
      * S.w d (aux_sym_165 D (u 1 / u 3)) := by
    rw [← Valuation.map_pow, aux_sym_8526, Valuation.map_add_eq_of_lt_left _ hR, hM]
  have h_step_51959 : S.w d (b * aux_sym_4775 D (S.δ d) (-u 2 / u 3) b) ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; exact aux_sym_4786 hsq.symm
  have h_step_24425 : S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d τ ≠ 0 := mul_ne_zero hx0 aux_sym_9449
  have hbj : S.w d (b * aux_sym_4775 D (S.δ d) (-u 2 / u 3) b) = S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d τ := by
    have hl := congrArg aux_sym_6360 hsq
    have ho := congrArg aux_sym_9748 hsq
    rw [(aux_eq_lem_7616 h_step_51959 2).1, h_step_16490] at hl
    rw [(aux_eq_lem_7616 h_step_51959 2).2, h_step_7433] at ho
    refine aux_eq_lem_15165 h_step_51959 h_step_24425 ?_ ?_
    · rw [(aux_eq_lem_13707 hx0 aux_sym_9449).1, hlt]; push_cast at hl; linarith
    · rw [(aux_eq_lem_13707 hx0 aux_sym_9449).2]; push_cast at ho; omega
  have hneg := le_of_valuation_derivation_lem_193 K D (S.w d) (S.δ d) (S.ap d) h_step_15702 (div_ne_zero hu2 hu3) aux_sym_989
  rw [← neg_div] at hneg
  have h_step_41736 : S.w d (b * (aux_sym_4775 D (S.δ d) (-u 2 / u 3) b - aux_sym_4775 D (S.δ d) (u 2 / u 3) b)) <
      S.w d (b * aux_sym_4775 D (S.δ d) (-u 2 / u 3) b) := by
    rw [hbj, Valuation.map_mul]
    calc S.w d b * S.w d (aux_sym_4775 D (S.δ d) (-u 2 / u 3) b - aux_sym_4775 D (S.δ d) (u 2 / u 3) b)
        ≤ S.w d b * S.w d (aux_sym_165 D b) := mul_le_mul' le_rfl hneg
      _ = S.w d (aux_sym_165 D (u 1 / u 3)) := by rw [← Valuation.map_mul, ← h_step_55938, h_step_19562]
      _ < S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d τ := aux_lt_lem_890 hx0 h_step_24425
          (by rw [(aux_eq_lem_13707 hx0 aux_sym_9449).1, hlt, add_zero])
          (by rw [(aux_eq_lem_13707 hx0 aux_sym_9449).2]; omega)
  have e2 : b * aux_sym_4775 D (S.δ d) (u 2 / u 3) b = b * aux_sym_4775 D (S.δ d) (-u 2 / u 3) b -
      b * (aux_sym_4775 D (S.δ d) (-u 2 / u 3) b - aux_sym_4775 D (S.δ d) (u 2 / u 3) b) := by ring
  rw [e2, Valuation.map_sub_eq_of_lt_left _ h_step_41736, hbj]

theorem eq_of_derivation_lem_794 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) (d : S.Dir) (hd : aux_sym_6 D (S.w d) (aux_sym_7863 1 u) < aux_sym_2 D (S.w d) u) :
    aux_sym_6248 D (S.w d) (S.δ d) (aux_sym_7863 1 u) =
      S.w d ((u 0 + u 2) / u 3 * aux_sym_4775 D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) ^ 7 ∧
      aux_sym_43 (S.w d) (aux_sym_7863 1 u) = 1 := by
  have hu : aux_sym_9970 D u := hS.2.1
  obtain ⟨-, hU, hP⟩ := lt_of_derivation_lem_21 hS
  have hU' := hU d
  obtain ⟨hnA, hep⟩ := eq_of_valuation_derivation_lem_348 D u (S.w d)
  have e0 : aux_sym_7863 1 u 0 = u 0 := rfl
  have e1 : aux_sym_7863 1 u 1 = u 2 := rfl
  have e2 : aux_sym_7863 1 u 2 = u 1 := rfl
  have aux_sym_7858 : aux_sym_7863 1 u 3 = u 3 := rfl
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hN : aux_sym_4 (S.w d) u ≠ 0 := by rw [← hU' 0]; exact (Valuation.ne_zero_iff _).mpr h0
  have h_step_55853 : aux_sym_7087 D (S.w d) (aux_sym_7863 1 u) := by
    refine ⟨hep ▸ hd, ?_, ?_⟩
    · rw [e0, e1]; exact hP d 0 2
    · rw [e0, e1, aux_sym_7858, hU' 3, ← hU' 2]; exact hP d 0 2
  constructor
  · rw [aux_sym_5167.aux_sym_6426.aux_sym_6248, if_pos h_step_55853, hnA, ← hU' 3, ← Valuation.map_pow (S.w d) (u 3) 3,
      ← Valuation.map_mul (S.w d)]
    have hA : (∏ i, aux_sym_7863 1 u i) * aux_sym_8883 D (S.δ d) (aux_sym_7863 1 u) ^ 7 * u 3 ^ 3 =
        ((u 0 + u 2) / u 3 * aux_sym_4775 D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) ^ 7 *
          (u 0 * u 1 * u 3 ^ 4 / u 2 ^ 6) := by
      simp only [aux_sym_8883, Fin.prod_univ_four, e0, e1, e2, aux_sym_7858]
      field_simp
    have aux_sym_3753 : S.w d (u 0 * u 1 * u 3 ^ 4 / u 2 ^ 6) = 1 := by
      rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, hU' 0, hU' 1, hU' 3, hU' 2, ← pow_two, ← pow_add,
        div_self (pow_ne_zero _ hN)]
    rw [hA, Valuation.map_mul, aux_sym_3753, mul_one, Valuation.map_pow]
  · rw [aux_sym_43, hnA, e0, e1, e2, aux_sym_7858, hU' 0, hU' 1, hU' 2, hU' 3, max_self, min_self, div_self hN]

theorem le_of_derivation_lem_40 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ)
    (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir)
    (hd : aux_sym_6 D (S.w d) (aux_sym_7863 1 u) < aux_sym_2 D (S.w d) u) :
    AuxNs336 u S d ≤ 14 * aux_sym_9748 (aux_sym_2 D (S.w d) u) + 56 * auxDef_12660 S τ d := by
  have hu : aux_sym_9970 D u := hS.2.1
  have h_step_38452 : S.w d 2 < 1 := by
    have h := lt_of_derivation_lem_60 S d (g := (2 : F)) (h := 1) (by simpa using S.small)
    simpa using h
  have h_step_55963 : AuxStruct248 (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  have hsy := hS.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_step_38452 (S.ap d) h_step_55963
  have h_step_26844 := hS.1.2.1 K F D (aux_sym_7863 1 u) (of_derivation_lem_198 hu) (S.w d) (S.δ d) (q d) h_step_38452 (S.ap d) h_step_55963
  obtain ⟨_, h_step_46342⟩ := eq_of_valuation_derivation_lem_348 D u (S.w d)
  have h_step_10213 : aux_sym_5734 D (S.w d) (S.δ d) u = aux_sym_5278 D (S.w d) (S.δ d) (aux_sym_7863 1 u) := by
    rw [← hsy.2.1 (Equiv.swap (1 : Fin 4) 2)]
    exact h_step_26844.2.2 (by rw [h_step_46342]; exact hd)
  obtain ⟨h_step_23455, aux_sym_6465, -⟩ := lt_of_derivation_lem_21 hS
  obtain ⟨hc', hlt, hc0⟩ := eq_zero_of_derivation_lem_60 hS hτ d
  have hxd : S.w d (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have ht : 1 < S.w d τ := by
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨he, hn⟩ := le_of_valuation_derivation_lem_158 D u (S.w d) hu (aux_sym_6465 d)
    have hle : aux_sym_2 D (S.w d) u ≤ aux_sym_6 D (S.w d) (aux_sym_7863 1 u) := by
      rw [he]
      refine le_trans (le_of_eq ?_) hn
      congr 1
      apply max_eq_left
      rw [hc']
      calc S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3)) ≤ 1 * S.w d (aux_sym_165 D (u 1 / u 3)) :=
            mul_le_mul_left (pow_le_one' hc 2) _
        _ = _ := one_mul _
    exact absurd hd (not_lt.mpr hle)
  have htd : S.w d τ ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have h_step_54753 : aux_sym_2 D (S.w d) u = (S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3))) ^ 7 := by
    rw [(le_of_valuation_derivation_lem_158 D u (S.w d) hu (aux_sym_6465 d)).1, hc']
    congr 1
    exact max_eq_right (le_mul_of_one_le_left' (one_le_pow_of_one_le' ht.le 2))
  have h_step_20981 : aux_sym_2 D S.aux_sym_6643 u = S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 7 := by
    rw [(le_of_valuation_derivation_lem_158 D u S.aux_sym_6643 hu h_step_23455).1, hc0, max_self]
  have hcont := hS.1.2.2.1 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d
  have h_step_53053 := eq_of_derivation_lem_563 hS aux_sym_5952
  obtain ⟨hjs, aux_sym_9897⟩ := eq_of_derivation_lem_794 hS d hd
  have h_step_20283 := of_derivation_lem_222 hS hτ aux_sym_5952 d ht
  have hC : (aux_sym_43 (S.w d) (aux_sym_7863 1 u) * aux_sym_2 D (S.w d) (aux_sym_7863 1 u)) ^ 6 *
      aux_sym_6248 D (S.w d) (S.δ d) (aux_sym_7863 1 u) ^ 8 ≤ aux_sym_5734 D (S.w d) (S.δ d) u := by
    rw [h_step_10213]
    unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
    exact le_max_of_le_right (le_max_left _ _)
  rw [aux_sym_9897, one_mul, h_step_46342, h_step_54753, hjs, h_step_20283] at hC
  have hA : S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ htd) hxd
  have hB : S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d τ ≠ 0 := mul_ne_zero hxd htd
  have h_step_15758 : (S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3))) ^ 7 ≠ 0 := pow_ne_zero _ hA
  have h_step_6836 : (S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d τ) ^ 7 ≠ 0 := pow_ne_zero _ hB
  have aux_sym_10051 := aux_eq_lem_13707 (pow_ne_zero 6 h_step_15758) (pow_ne_zero 8 h_step_6836)
  have h_step_55556 := aux_eq_lem_7616 h_step_15758 6
  have h_step_48128 := aux_eq_lem_7616 h_step_6836 8
  have hA' := aux_eq_lem_7616 hA 7
  have hB' := aux_eq_lem_7616 hB 7
  have h_step_5902 := aux_eq_lem_13707 (pow_ne_zero 2 htd) hxd
  have aux_sym_6184 := aux_eq_lem_13707 hxd htd
  have aux_sym_4050 := aux_eq_lem_7616 htd 2
  have h_step_52994 : aux_sym_5734 D (S.w d) (S.δ d) u ≠ 0 := hsy.1
  have hx0 : S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h_step_14281 : aux_sym_6360 (aux_sym_5734 D (S.w d) (S.δ d) u) = 98 * aux_sym_6360 (S.w d (aux_sym_165 D (u 1 / u 3))) := by
    rw [hcont, h_step_53053, h_step_20981, ← pow_mul, (aux_eq_lem_7616 hx0 _).1, S.size]
    push_cast; ring
  have aux_sym_1338 := aux_le_lem_9551 (mul_ne_zero (pow_ne_zero 6 h_step_15758) (pow_ne_zero 8 h_step_6836)) h_step_52994 hC (by
    rw [h_step_14281, aux_sym_10051.1, h_step_55556.1, h_step_48128.1, hA'.1, hB'.1, h_step_5902.1, aux_sym_6184.1, aux_sym_4050.1, hlt]
    push_cast; ring)
  rw [aux_sym_10051.2, h_step_55556.2, h_step_48128.2, hA'.2, hB'.2, h_step_5902.2, aux_sym_6184.2, aux_sym_4050.2] at aux_sym_1338
  have h_step_36049 : aux_sym_9748 (S.w d τ) < 0 := by
    have h1 := aux_le_lem_9551 one_ne_zero htd ht.le (by rw [aux_eq_zero_lem_1346.1, hlt])
    rw [aux_eq_zero_lem_1346.2] at h1
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : S.w d τ ≤ 1 := (aux_sym_6752 htd one_ne_zero).mpr
        (Or.inr ⟨by rw [hlt, aux_eq_zero_lem_1346.1], by rw [aux_eq_zero_lem_1346.2, h1]⟩)
      exact absurd ht (not_lt.mpr this)
  have aux_sym_799 : S.w d (τ + 1) = S.w d τ :=
    Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact ht)
  have hk : auxDef_12660 S τ d = -aux_sym_9748 (S.w d τ) := by
    unfold auxDef_12660
    rw [aux_sym_799]
    omega
  have h_step_44231 : AuxNs336 u S d = aux_sym_9748 (aux_sym_5734 D (S.w d) (S.δ d) u) := rfl
  rw [h_step_44231, hk, h_step_54753, (aux_eq_lem_7616 hA 7).2, h_step_5902.2, aux_sym_4050.2]
  push_cast at aux_sym_1338 ⊢
  linarith

theorem aux_sym_6699 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y ≤ aux_sym_9748 x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  rw [← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff

theorem aux_eq_lem_5196 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y ∧ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  exact ⟨rfl, neg_add _ _⟩

theorem aux_eq_zero_lem_119 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  have h : (1 : Γ) ≠ 0 := one_ne_zero
  have := aux_eq_lem_5196 h h
  rw [one_mul] at this
  constructor <;> linarith [this.1, this.2]

theorem aux_eq_lem_15051 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    aux_sym_6360 (x ^ n) = n * aux_sym_6360 x ∧ aux_sym_9748 (x ^ n) = n * aux_sym_9748 x := by
  induction n with
  | zero => simpa using aux_eq_zero_lem_119
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := aux_eq_lem_5196 (pow_ne_zero n hx) hx
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem aux_lt_lem_523 {x y : Γ} (hy : y ≠ 0) (h : aux_sym_6360 x < aux_sym_6360 y) : x < y := by
  by_cases hx : x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  · refine lt_of_not_ge fun hyx => ?_
    rcases (aux_sym_6699 hy hx).mp hyx with h' | ⟨h', _⟩ <;> linarith

theorem aux_lt_lem_247 {x y : Γ} (hx : x ≠ 0) (hxo : aux_sym_9748 x = 0) (hyo : aux_sym_9748 y = 0) (h : x < y) :
    aux_sym_6360 x < aux_sym_6360 y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases (aux_sym_6699 hx hy).mp h.le with h' | ⟨h', _⟩
  · exact h'
  · exact absurd h (not_lt.mpr ((aux_sym_6699 hy hx).mpr (Or.inr ⟨h'.symm, by omega⟩)))

theorem aux_le_lem_206 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : aux_sym_6360 x = aux_sym_6360 y) (h : x ≤ y) :
    aux_sym_9748 y ≤ aux_sym_9748 x := by
  rcases (aux_sym_6699 hx hy).mp h with h' | ⟨_, h'⟩
  · linarith
  · exact h'

theorem lt_of_derivation_lem_34 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) {x y : F} (h : S.aux_sym_6643 x < S.aux_sym_6643 y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have h_step_33282 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr h_step_33282
  apply aux_lt_lem_523 h_step_33282
  rw [S.size d x, S.size d y]
  exact aux_lt_lem_247 ((Valuation.ne_zero_iff _).mpr hx) (S.aux_sym_4058 x) (S.aux_sym_4058 y) h

theorem eq_of_derivation_lem_285 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) {x y : F} (h : S.aux_sym_6643 (x - y) < S.aux_sym_6643 y) (d : S.Dir) : S.w d x = S.w d y := by
  have h' := lt_of_derivation_lem_34 S h d
  calc S.w d x = S.w d ((x - y) + y) := by rw [sub_add_cancel]
    _ = S.w d y := Valuation.map_add_eq_of_lt_right _ h'

theorem eq_of_derivation_lem_234 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) {u : Fin 4 → F} (hO : auxDef_11970 S.aux_sym_6643 u) :
    (∀ i, S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u) ∧ ∀ d i, S.w d (u i) = S.w d (u 3) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.aux_sym_6643 (u i))
  have hj' : aux_sym_4 S.aux_sym_6643 u = S.aux_sym_6643 (u j) := hj
  have h1 : ∀ i, S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u := by
    intro i
    have h : S.aux_sym_6643 (u i - -u j) < S.aux_sym_6643 (-u j) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hj']; exact hO i j
    rw [Valuation.map_eq_of_sub_lt S.aux_sym_6643 h, Valuation.map_neg, hj']
  refine ⟨h1, fun d i => ?_⟩
  have h : S.aux_sym_6643 (u i - -u 3) < S.aux_sym_6643 (-u 3) := by
    rw [sub_neg_eq_add, Valuation.map_neg, h1 3]; exact hO i 3
  rw [eq_of_derivation_lem_285 S h d, Valuation.map_neg]

theorem eq_of_valuation_lem_163 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (c : Γ)
    (h : ∀ i, w (u i) = c) : aux_sym_4 w u = c := by
  show Finset.univ.sup (fun i => w (u i)) = c
  rw [show (fun i => w (u i)) = fun _ => c from funext h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem of_derivation_lem_293 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_6426.aux_sym_9970 D u) (σ : Perm (Fin 4)) : aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem eq_of_valuation_derivation_lem_203 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (c : Γ) (hc : c ≠ 0) (h : ∀ i, w (u i) = c) (i j : Fin 4) :
    aux_sym_6426.pp D w u i j = w (aux_sym_165 D (u i / u j)) ^ 7 := by
  unfold aux_sym_6426.pp
  rw [eq_of_valuation_lem_163 w u c h, map_mul, map_mul, map_pow, h i, h j, ← sq, mul_div_right_comm,
    div_self (pow_ne_zero 2 hc), one_mul]

theorem eq_of_valuation_derivation_lem_101 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hn : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u) :
    aux_sym_6426.aux_sym_2 D w (u ∘ σ) = aux_sym_6426.aux_sym_2 D w u := by
  have hp : ∀ i j, aux_sym_6426.pp D w (u ∘ σ) i j = aux_sym_6426.pp D w u (σ i) (σ j) := by
    intro i j; unfold aux_sym_6426.pp; rw [hn]; rfl
  unfold aux_sym_6426.aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_6426.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_6426.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem eq_of_derivation_lem_480 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold aux_sym_165
  rw [h]
  field_simp
  ring

theorem eq_of_derivation_lem_100 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {τ : F} (hu : aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_6804 : ∀ i, S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u) (hτ : derivationDef_35 u S τ) :
    aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u = S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 7 := by
  have hnA : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by rw [← aux_sym_6804 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hg : ∀ k, S.aux_sym_6643 (u k / u 3) = 1 := fun k => by rw [map_div₀, aux_sym_6804 k, aux_sym_6804 3, div_self hnA]
  have hom : ∀ k, S.aux_sym_6643 (aux_sym_165 D (u k / u 3)) = S.aux_sym_6643 (D (u k / u 3)) := fun k => by
    unfold aux_sym_165; rw [map_div₀, hg k, div_one]
  have hc : S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    have h := hτ.2.1
    have e : aux_sym_165 D (u 2 / u 3) =
        (aux_sym_165 D (u 2 / u 3) - τ ^ 2 * aux_sym_165 D (u 1 / u 3)) + τ ^ 2 * aux_sym_165 D (u 1 / u 3) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le h.le ?_)
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hsum : D (u 0 / u 3) = -(D (u 1 / u 3) + D (u 2 / u 3)) := by
    have h3 := hu.ne 3
    have e : u 0 / u 3 = -1 - u 1 / u 3 - u 2 / u 3 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
    ring
  have hb : ∀ k, S.aux_sym_6643 (aux_sym_165 D (u k / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · show S.aux_sym_6643 (aux_sym_165 D (u 0 / u 3)) ≤ _
      rw [hom 0, hsum, Valuation.map_neg]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [← hom 1]
      · rw [← hom 2]; exact hc
    · exact le_rfl
    · exact hc
    · show S.aux_sym_6643 (aux_sym_165 D (u 3 / u 3)) ≤ _
      rw [div_self (hu.ne 3)]
      unfold aux_sym_165
      rw [Derivation.map_one_eq_zero, zero_div, Valuation.map_zero]
      exact zero_le
  have hle : aux_sym_6426.pp D S.aux_sym_6643 u 1 3 ≤ aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_6426.pp D S.aux_sym_6643 u c.1 c.2) (Finset.mem_univ (1, 3))
  rw [eq_of_valuation_derivation_lem_203 D S.aux_sym_6643 u _ hnA aux_sym_6804] at hle
  refine le_antisymm ?_ hle
  unfold aux_sym_6426.aux_sym_2
  refine Finset.sup_le fun c _ => ?_
  show aux_sym_6426.pp D S.aux_sym_6643 u c.1 c.2 ≤ _
  rw [eq_of_valuation_derivation_lem_203 D S.aux_sym_6643 u _ hnA aux_sym_6804]
  refine pow_le_pow_left' ?_ 7
  rw [← div_div_div_cancel_right₀ (hu.ne 3) (u c.1) (u c.2),
    eq_of_derivation_lem_480 D (div_ne_zero (hu.ne _) (hu.ne 3)) (div_ne_zero (hu.ne _) (hu.ne 3)),
    sub_eq_add_neg]
  exact (Valuation.map_add _ _ _).trans (max_le (hb _) (by rw [Valuation.map_neg]; exact hb _))

namespace AuxNs2913

theorem aux_le_lem_2553 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  rcases (aux_sym_6699 hx hy).mp h with h' | ⟨h', _⟩
  · exact h'.le
  · exact h'.le

theorem le_of_derivation_lem_127 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {τ : F} (hu : aux_sym_6426.aux_sym_9970 D u)
    (aux_sym_6804 : ∀ i, S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u) (h_step_3918 : ∀ d i, S.w d (u i) = S.w d (u 3))
    (hτ : derivationDef_35 u S τ) (d : S.Dir) (aux_sym_8036 : aux_sym_6426.aux_sym_2 D (S.w d) u ≠ 0) :
    aux_sym_6360 (aux_sym_6426.aux_sym_2 D (S.w d) u) ≤ 7 * aux_sym_6360 (S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) := by
  have h_step_10818 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hnA : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by rw [← aux_sym_6804 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c : Fin 4 × Fin 4 => aux_sym_6426.pp D (S.w d) u c.1 c.2)
  have he : aux_sym_6426.aux_sym_2 D (S.w d) u = S.w d (aux_sym_165 D (u c.1 / u c.2)) ^ 7 := by
    rw [← eq_of_valuation_derivation_lem_203 D (S.w d) u _ h_step_10818 (h_step_3918 d)]; exact hc
  have hom : aux_sym_165 D (u c.1 / u c.2) ≠ 0 := by
    intro h; rw [he, h, Valuation.map_zero, zero_pow (by norm_num)] at aux_sym_8036; exact aux_sym_8036 rfl
  have hw0 : S.aux_sym_6643 (aux_sym_165 D (u c.1 / u c.2)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have ha0 : S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hle : S.aux_sym_6643 (aux_sym_165 D (u c.1 / u c.2)) ^ 7 ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 7 := by
    rw [← eq_of_valuation_derivation_lem_203 D S.aux_sym_6643 u _ hnA aux_sym_6804, ← eq_of_derivation_lem_100 hu aux_sym_6804 hτ]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_6426.pp D S.aux_sym_6643 u c.1 c.2)
      (Finset.mem_univ c)
  have h7 := aux_le_lem_2553 (pow_ne_zero 7 hw0) (pow_ne_zero 7 ha0) hle
  rw [(aux_eq_lem_15051 hw0 7).1, (aux_eq_lem_15051 ha0 7).1] at h7
  rw [he, (aux_eq_lem_15051 ((Valuation.ne_zero_iff _).mpr hom) 7).1, S.size d]
  exact_mod_cast h7

theorem lt_of_derivation_lem_121 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ) (d : S.Dir)
    (hd : aux_sym_6 D (S.w d) (aux_sym_7863 2 u) < aux_sym_2 D (S.w d) u) :
    S.w d (τ + 1) < 1 ∧
      S.w d (aux_sym_165 D (u 2 / u 1)) = S.w d (τ + 1) ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3)) := by
  obtain ⟨aux_sym_6804, h_step_3918⟩ := eq_of_derivation_lem_234 S hS.2.2.2.2.2.2.2
  have hu : aux_sym_6426.aux_sym_9970 D u := hS.2.1
  have h_step_10818 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have h_step_28246 : S.aux_sym_6643 ((τ - 1) - (τ + 1)) < S.aux_sym_6643 (τ + 1) := by
    rw [hτ.2.2.2, show (τ - 1) - (τ + 1) = -(2 : F) by ring, Valuation.map_neg]
    have := S.small
    simpa using this
  have h_step_43447 : S.w d (τ - 1) = S.w d (τ + 1) := eq_of_derivation_lem_285 S h_step_28246 d
  have hom : aux_sym_165 D (u 2 / u 1) =
      (τ + 1) * (τ - 1) * aux_sym_165 D (u 1 / u 3) + (aux_sym_165 D (u 2 / u 3) - τ ^ 2 * aux_sym_165 D (u 1 / u 3)) := by
    rw [← div_div_div_cancel_right₀ (hu.ne 3) (u 2) (u 1),
      eq_of_derivation_lem_480 D (div_ne_zero (hu.ne 2) (hu.ne 3)) (div_ne_zero (hu.ne 1) (hu.ne 3))]
    ring
  have hE : S.w d (aux_sym_165 D (u 2 / u 3) - τ ^ 2 * aux_sym_165 D (u 1 / u 3)) <
      S.w d ((τ + 1) * (τ - 1) * aux_sym_165 D (u 1 / u 3)) := by
    have h0 : S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3) - τ ^ 2 * aux_sym_165 D (u 1 / u 3)) <
        S.aux_sym_6643 ((τ + 1) * (τ - 1) * aux_sym_165 D (u 1 / u 3)) := by
      rw [map_mul, map_mul, Valuation.map_eq_of_sub_lt _ h_step_28246, hτ.2.2.2, one_mul, one_mul]
      exact hτ.2.1
    exact lt_of_derivation_lem_34 S h0 d
  have h_step_6366 : S.w d (aux_sym_165 D (u 2 / u 1)) = S.w d (τ + 1) ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3)) := by
    rw [hom, Valuation.map_add_eq_of_lt_left _ hE, map_mul, map_mul, h_step_43447, sq]
  refine ⟨?_, h_step_6366⟩
  by_contra hlt
  rw [not_lt] at hlt
  have hτ1 : S.w d (τ + 1) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hlt)
  have ha : S.w d (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h_step_12116 : aux_sym_6360 (S.w d (τ + 1)) = 0 := by rw [S.size, hτ.2.2.2]; exact aux_eq_zero_lem_119.1
  have h_step_3834 : aux_sym_9748 (S.w d (τ + 1)) ≤ 0 := by
    have := aux_le_lem_206 one_ne_zero hτ1 (by rw [h_step_12116, aux_eq_zero_lem_119.1]) hlt
    rwa [aux_eq_zero_lem_119.2] at this
  have h_step_28920 : aux_sym_9748 (S.w d (τ + 1)) ≤ min 0 (aux_sym_9748 (S.w d τ)) := by
    refine le_min h_step_3834 ?_
    by_cases hneg : aux_sym_9748 (S.w d τ) < 0
    · have h_step_31128 : S.w d τ ≠ 0 := by intro h; rw [h] at hneg; simp [aux_sym_9748] at hneg
      have hgt : S.w d 1 < S.w d τ :=   by
        rw [Valuation.map_one]
        refine lt_of_not_ge fun hle     => ?_
        rcases (aux_sym_6699 h_step_31128         one_ne_zero).mp hle with h | ⟨_, h'⟩
        · rw [S.size, hτ.2.2.1, aux_eq_zero_lem_119.1] at h; exact lt_irrefl _ h
        · rw [aux_eq_zero_lem_119.2] at h';         omega
      exact (congrArg aux_sym_9748 (Valuation.map_add_eq_of_lt_left _ hgt)).le
    · rw [not_lt] at hneg; exact h_step_3834.trans hneg
  have h_step_54353 : S.w d (τ + 1) ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hτ1) ha
  have hnn : (S.w d (τ + 1) ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3))) ^ 7 ≤
      aux_sym_6426.aux_sym_6 D (S.w d) (aux_sym_7863 2 u) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [eq_of_valuation_derivation_lem_203 D (S.w d) (aux_sym_7863 2 u) (S.w d (u 3)) h_step_10818 (fun i => h_step_3918 d _), ← h_step_6366]
    exact le_of_eq (by simp [aux_sym_7863, Equiv.swap_apply_def])
  have aux_sym_8036 : aux_sym_6426.aux_sym_2 D (S.w d) u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have h_step_30390 := le_of_derivation_lem_127 hu aux_sym_6804 h_step_3918 hτ d aux_sym_8036
  have h_step_49475 := eq_of_derivation_lem_53 hS hτ d
  obtain ⟨hm1, aux_sym_3668⟩ := aux_eq_lem_5196 (pow_ne_zero 2 hτ1) ha
  obtain ⟨aux_sym_1386, aux_sym_5010⟩ := aux_eq_lem_15051 hτ1 2
  obtain ⟨hp1, hp2⟩ := aux_eq_lem_15051 h_step_54353 7
  have hla : aux_sym_6360 (S.w d (aux_sym_165 D (u 1 / u 3))) = aux_sym_6360 (S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) := S.size d _
  have hep : aux_sym_6426.aux_sym_2 D (S.w d) u ≤ (S.w d (τ + 1) ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3))) ^ 7 := by
    rw [aux_sym_6699 aux_sym_8036 (pow_ne_zero 7 h_step_54353), hp1, hp2, hm1, aux_sym_3668, aux_sym_1386, aux_sym_5010, h_step_12116]
    push_cast at h_step_30390 h_step_49475 ⊢
    rcases lt_or_eq_of_le h_step_30390 with h | h
    · left; linarith
    · right; constructor
      · linarith
      · rw [h_step_49475]; nlinarith [h_step_28920]
  exact absurd (lt_of_lt_of_le hd (hep.trans hnn)) (lt_irrefl _)

theorem of_derivation_lem_98 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (aux_sym_8602 : h ≠ 0) :
    symbol D δ (g * g') h - symbol D δ g h - symbol D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * aux_sym_165 D h := by
  unfold symbol aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_376 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {h : F} (aux_sym_8602 : h ≠ 0) :
    symbol D δ (-1) h = -δ (-1) * aux_sym_165 D h := by
  unfold symbol aux_sym_165
  rw [map_neg, Derivation.map_one_eq_zero]
  field_simp
  ring

theorem le_of_valuation_lem_297 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : aux_sym_49 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := hA.mul 0 0
  have h1 := hA.mul 1 1
  have hs := hA.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_zero, zero_mul, sub_zero, Valuation.map_zero,
    Valuation.map_one, mul_one, one_mul, add_neg_cancel, Valuation.map_neg, max_self] at h0 h1 hs
  have aux_sym_6653 : δ 0 = 0 := by simpa using h0
  rw [aux_sym_6653, zero_sub] at hs
  have h_step_48525 : w (δ 1) ≤ w 2 := by
    have e : δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]; exact h1
  have e : δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h_step_48525)
  rw [Valuation.map_neg]; exact hs

theorem le_of_valuation_lem_237 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (a x : F) (ha : w a ≤ w 2) : w (a * x / 2) ≤ w x := by
  have ht : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm (w x)]
  gcongr

theorem le_of_valuation_derivation_lem_207 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (aux_sym_8602 : h ≠ 0) :
    w (aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h) ≤ w (aux_sym_165 D h) ∧
      w (aux_sym_4775 D δ (-1) h) ≤ w (aux_sym_165 D h) := by
  by_cases h2 : (2 : F) = 0
  · simp [aux_sym_4775, h2]
  have e1 : aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * aux_sym_165 D h / 2 := by
    rw [← of_derivation_lem_98 D δ hg hg' aux_sym_8602]; unfold aux_sym_4775; ring
  have e2 : aux_sym_4775 D δ (-1) h = -δ (-1) * aux_sym_165 D h / 2 := by
    unfold aux_sym_4775; rw [eq_of_derivation_lem_376 D δ aux_sym_8602]
  rw [e1, e2]
  refine ⟨le_of_valuation_lem_237 w h2 _ _ ?_, le_of_valuation_lem_237 w h2 _ _ ?_⟩
  · have hm := hA.mul g g'
    rw [Nat.cast_ofNat] at hm
    have hgg : w (g * g') ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hg hg')
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr hgg), map_mul w g g']
    exact hm
  · rw [Valuation.map_neg]; exact le_of_valuation_lem_297 w δ hA

theorem le_of_derivation_lem_134 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (aux_sym_8602 : h ≠ 0) :
    S.aux_sym_6643 (aux_sym_4775 D (S.δ d) g h - aux_sym_4775 D S.δ0 g h) ≤ max (S.aux_sym_6643 (aux_sym_165 D g)) (S.aux_sym_6643 (aux_sym_165 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_step_53852 : ((2 : ℕ) : F) = 2 := by norm_num
  simp only [h_step_53852] at hφ
  have hsym : symbol D (S.δ d) g h - symbol D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / g * aux_sym_165 D h - (S.δ d h - S.δ0 h - φ * D h) / h * aux_sym_165 D g := by
    simp only [symbol, aux_sym_165]
    field_simp
    ring
  have h_step_2030 : aux_sym_4775 D (S.δ d) g h - aux_sym_4775 D S.δ0 g h =
      ((S.δ d g - S.δ0 g - φ * D g) / g * aux_sym_165 D h -
        (S.δ d h - S.δ0 h - φ * D h) / h * aux_sym_165 D g) / 2 := by
    simp only [aux_sym_4775]
    rw [← sub_div, hsym]
  rw [h_step_2030]
  by_cases h2 : (2 : F) = 0
  · rw [h2, div_zero, Valuation.map_zero]
    exact zero_le
  have aux_sym_5848 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hq : ∀ x : F, x ≠ 0 → S.aux_sym_6643 ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.aux_sym_6643 2 := by
    intro x hx
    have hwx : S.aux_sym_6643 x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 hwx)]
    exact hφ x
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 aux_sym_5848)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) (hq h aux_sym_8602)

theorem aux_le_lem_7272 {x y : Γ} (h : x ^ 7 ≤ y ^ 7) : x ≤ y :=
  le_of_pow_le_pow_left₀ (by norm_num) zero_le h

theorem eq_of_derivation_lem_222 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {s : F} (hs : s ^ 2 = 1) (x : F) : aux_sym_165 D (s * x) = aux_sym_165 D x := by
  have h : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, one_mul]
  · rw [eq_neg_of_add_eq_zero_left h]
    unfold aux_sym_165
    rw [neg_one_mul, map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_765 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : aux_sym_4775 D δ g h = -aux_sym_4775 D δ h g := by
  simp only [aux_sym_4775, symbol]
  ring

theorem eq_zero_of_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : aux_sym_4775 D δ g g = 0 := by
  simp only [aux_sym_4775, symbol, sub_self, zero_div]

theorem le_of_valuation_derivation_lem_285 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) {h : F}
    (aux_sym_8602 : h ≠ 0) : w (aux_sym_4775 D δ 1 h) ≤ w (aux_sym_165 D h) := by
  have e := (le_of_valuation_derivation_lem_207 D w δ hA one_ne_zero one_ne_zero aux_sym_8602).1
  rwa [one_mul, show aux_sym_4775 D δ 1 h - aux_sym_4775 D δ 1 h - aux_sym_4775 D δ 1 h = -aux_sym_4775 D δ 1 h by ring,
    Valuation.map_neg] at e

theorem le_of_valuation_derivation_lem_333 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (aux_sym_8602 : h ≠ 0) {A : Γ} (hom : w (aux_sym_165 D h) ≤ A)
    (h1 : w (aux_sym_4775 D δ g h) ≤ A) (h2 : w (aux_sym_4775 D δ g' h) ≤ A) : w (aux_sym_4775 D δ (g * g') h) ≤ A := by
  have e := (le_of_valuation_derivation_lem_207 D w δ hA hg hg' aux_sym_8602).1
  rw [show aux_sym_4775 D δ (g * g') h =
      (aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h) + aux_sym_4775 D δ g h + aux_sym_4775 D δ g' h by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le (e.trans hom) h1)) h2)

theorem le_of_valuation_derivation_lem_19 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) {g h : F}
    (hg : g ≠ 0) (aux_sym_8602 : h ≠ 0) {A : Γ} (hom : w (aux_sym_165 D h) ≤ A) (h1 : w (aux_sym_4775 D δ g h) ≤ A) :
    w (aux_sym_4775 D δ g⁻¹ h) ≤ A := by
  have e := (le_of_valuation_derivation_lem_207 D w δ hA hg (inv_ne_zero hg) aux_sym_8602).1
  rw [mul_inv_cancel₀ hg] at e
  have e1 := le_of_valuation_derivation_lem_285 D w δ hA aux_sym_8602
  rw [show aux_sym_4775 D δ g⁻¹ h =
      aux_sym_4775 D δ 1 h - (aux_sym_4775 D δ 1 h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g⁻¹ h) - aux_sym_4775 D δ g h by ring]
  exact (Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le (e1.trans hom) (e.trans hom))) h1)

theorem le_of_valuation_derivation_lem_347 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) {s h : F}
    (hs : s ^ 2 = 1) (aux_sym_8602 : h ≠ 0) : w (aux_sym_4775 D δ s h) ≤ w (aux_sym_165 D h) := by
  have h' : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h' with h' | h'
  · rw [sub_eq_zero.mp h']
    exact le_of_valuation_derivation_lem_285 D w δ hA aux_sym_8602
  · rw [eq_neg_of_add_eq_zero_left h']
    exact (le_of_valuation_derivation_lem_207 D w δ hA one_ne_zero one_ne_zero aux_sym_8602).2

theorem le_of_valuation_derivation_lem_221 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) {s a b h : F}
    (hs : s ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) (aux_sym_8602 : h ≠ 0) {A : Γ} (hom : w (aux_sym_165 D h) ≤ A)
    (h1 : w (aux_sym_4775 D δ a h) ≤ A) (h2 : w (aux_sym_4775 D δ b h) ≤ A) : w (aux_sym_4775 D δ (s * (a / b)) h) ≤ A := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [div_eq_mul_inv]
  refine le_of_valuation_derivation_lem_333 D w δ hA hs0 (mul_ne_zero ha (inv_ne_zero hb)) aux_sym_8602 hom
    ((le_of_valuation_derivation_lem_347 D w δ hA hs aux_sym_8602).trans hom) ?_
  exact le_of_valuation_derivation_lem_333 D w δ hA ha (inv_ne_zero hb) aux_sym_8602 hom h1
    (le_of_valuation_derivation_lem_19 D w δ hA hb aux_sym_8602 hom h2)

theorem eq_of_valuation_derivation_lem_91 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (c : Γ) (hc : c ≠ 0)
    (h : ∀ i, w (v i) = c) : aux_sym_6426.aux_sym_7353 D w δ v = w (aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
  unfold aux_sym_6426.aux_sym_7353
  rw [eq_of_valuation_lem_163 w v c h, map_mul, map_pow, map_prod]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hc)

theorem le_of_derivation_lem_59 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ)
    (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) :
    (∀ i j, S.aux_sym_6643 (aux_sym_165 D (u i / u j)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) ∧
      ∀ s t : F, s ^ 2 = 1 → t ^ 2 = 1 → ∀ i j k l,
        S.aux_sym_6643 (aux_sym_4775 D S.δ0 (s * (u i / u j)) (t * (u k / u l))) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ∧
          ∀ d, S.aux_sym_6643 (aux_sym_4775 D (S.δ d) (s * (u i / u j)) (t * (u k / u l))) ≤
            S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
  have hu : aux_sym_6426.aux_sym_9970 D u := hS.2.1
  obtain ⟨aux_sym_6804, -⟩ := eq_of_derivation_lem_234 S hS.2.2.2.2.2.2.2
  have hnA : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by rw [← aux_sym_6804 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hep := eq_of_derivation_lem_100 hu aux_sym_6804 hτ
  have hom : ∀ i j, S.aux_sym_6643 (aux_sym_165 D (u i / u j)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    intro i j
    have hle : aux_sym_6426.pp D S.aux_sym_6643 u i j ≤ aux_sym_6426.aux_sym_2 D S.aux_sym_6643 u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_6426.pp D S.aux_sym_6643 u c.1 c.2)
        (Finset.mem_univ (i, j))
    rw [eq_of_valuation_derivation_lem_203 D S.aux_sym_6643 u _ hnA aux_sym_6804, hep] at hle
    exact aux_le_lem_7272 hle
  have hk : ∀ k : Fin 4, S.aux_sym_6643 (aux_sym_4775 D S.δ0 ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    intro k
    have h1 : aux_sym_6426.aux_sym_7353 D S.aux_sym_6643 S.δ0 (u ∘ Equiv.swap 0 k) ≤ aux_sym_1578 D S.aux_sym_6643 S.δ0 u :=
      Finset.le_sup (f := fun k : Fin 4 => aux_sym_6426.aux_sym_7353 D S.aux_sym_6643 S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ k)
    rw [eq_of_valuation_derivation_lem_91 D S.aux_sym_6643 S.δ0 (u ∘ Equiv.swap 0 k) _ hnA (fun i => aux_sym_6804 _)] at h1
    exact aux_le_lem_7272 ((h1.trans aux_sym_5952).trans_eq hep)
  have aux_sym_6612 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    simpa using hk 0
  have r1 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 1
  have r2 : S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 2
  have hr : ∀ a, u a / u 3 ≠ 0 := fun a => div_ne_zero (hu.ne a) (hu.ne 3)
  have aux_sym_2220 : ∀ g h : F, S.aux_sym_6643 (aux_sym_4775 D S.δ0 g h) = S.aux_sym_6643 (aux_sym_4775 D S.δ0 h g) := fun g h => by
    rw [eq_of_derivation_lem_765, Valuation.map_neg]
  have base : ∀ a b : Fin 4, S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u a / u 3) (u b / u 3)) ≤
      S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    have h_step_32283 : u 3 / u 3 = 1 := div_self (hu.ne 3)
    have zero : ∀ g, S.aux_sym_6643 (aux_sym_4775 D S.δ0 g g) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := fun g => by
      rw [eq_zero_of_derivation_lem_7, Valuation.map_zero]; exact zero_le
    have one : ∀ b, S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u 3 / u 3) (u b / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) :=
      fun b => by
        rw [h_step_32283]; exact (le_of_valuation_derivation_lem_285 D S.aux_sym_6643 S.δ0 S.aux_sym_1668 (hr b)).trans (hom b 3)
    have one' : ∀ a, S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u a / u 3) (u 3 / u 3)) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) :=
      fun a => (aux_sym_2220 _ _).trans_le (one a)
    intro a b
    match a, b with
    | 0, 0 => exact zero _
    | 0, 1 => exact (aux_sym_2220 _ _).trans_le r2
    | 0, 2 => exact r1
    | 0, 3 => exact one' _
    | 1, 0 => exact r2
    | 1, 1 => exact zero _
    | 1, 2 => exact aux_sym_6612
    | 1, 3 => exact one' _
    | 2, 0 => exact (aux_sym_2220 _ _).trans_le r1
    | 2, 1 => exact (aux_sym_2220 _ _).trans_le aux_sym_6612
    | 2, 2 => exact zero _
    | 2, 3 => exact one' _
    | 3, 0 => exact one _
    | 3, 1 => exact one _
    | 3, 2 => exact one _
    | 3, 3 => exact zero _
  have gen : ∀ s t : F, s ^ 2 = 1 → t ^ 2 = 1 → ∀ i j k l,
      S.aux_sym_6643 (aux_sym_4775 D S.δ0 (s * (u i / u j)) (t * (u k / u l))) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    intro s t hs ht i j k l
    have q : ∀ a b, u a / u b = (u a / u 3) / (u b / u 3) := fun a b =>
      (div_div_div_cancel_right₀ (hu.ne 3) _ _).symm
    have aux_sym_9449 : t ≠ 0 := by rintro rfl; norm_num at ht
    have hh : t * (u k / u l) ≠ 0 := mul_ne_zero aux_sym_9449 (div_ne_zero (hu.ne k) (hu.ne l))
    have h_step_7968 : S.aux_sym_6643 (aux_sym_165 D (t * (u k / u l))) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
      rw [eq_of_derivation_lem_222 D ht]; exact hom k l
    have aux_sym_2577 : ∀ a, S.aux_sym_6643 (aux_sym_4775 D S.δ0 (u a / u 3) (t * (u k / u l))) ≤
        S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
      intro a
      rw [aux_sym_2220, q k l]
      exact le_of_valuation_derivation_lem_221 D S.aux_sym_6643 S.δ0 S.aux_sym_1668 ht (hr k) (hr l) (hr a) (hom a 3)
        (base k a) (base l a)
    rw [q i j]
    exact le_of_valuation_derivation_lem_221 D S.aux_sym_6643 S.δ0 S.aux_sym_1668 hs (hr i) (hr j) hh h_step_7968 (aux_sym_2577 i) (aux_sym_2577 j)
  refine ⟨hom, fun s t hs ht i j k l => ⟨gen s t hs ht i j k l, fun d => ?_⟩⟩
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have aux_sym_9449 : t ≠ 0 := by rintro rfl; norm_num at ht
  have hC := le_of_derivation_lem_134 S d (mul_ne_zero hs0 (div_ne_zero (hu.ne i) (hu.ne j)))
    (mul_ne_zero aux_sym_9449 (div_ne_zero (hu.ne k) (hu.ne l)))
  rw [eq_of_derivation_lem_222 D hs, eq_of_derivation_lem_222 D ht] at hC
  rw [show aux_sym_4775 D (S.δ d) (s * (u i / u j)) (t * (u k / u l)) =
      (aux_sym_4775 D (S.δ d) (s * (u i / u j)) (t * (u k / u l)) -
        aux_sym_4775 D S.δ0 (s * (u i / u j)) (t * (u k / u l))) +
        aux_sym_4775 D S.δ0 (s * (u i / u j)) (t * (u k / u l)) by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le (hC.trans (max_le (hom i j) (hom k l))) (gen s t hs ht i j k l))

theorem lt_of_derivation_lem_62 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ)
    (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir) :
    S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) u) < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
  have hu : aux_sym_6426.aux_sym_9970 D u := hS.2.1
  have aux_sym_6804 := (eq_of_derivation_lem_234 S hS.2.2.2.2.2.2.2).1
  have hep := eq_of_derivation_lem_100 (S := S) hu aux_sym_6804 hτ
  have ha0 : S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h0 : S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 u) < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
    have hA := lt_of_derivation_lem_99 hS
    rw [max_eq_left aux_sym_5952, hep, ← pow_mul, mul_comm 7 2, pow_mul] at hA
    exact lt_of_pow_lt_pow_left' 7 hA
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have hU := hS.1.1.2.2.2 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d _ _ hg hh'
  obtain ⟨hD1, aux_sym_8433⟩ := le_of_derivation_lem_59 hS hτ aux_sym_5952
  have hneg : ∀ x : F, -x = (-1) * x := fun x => by ring
  have hom : ∀ x : F, aux_sym_165 D (-x) = aux_sym_165 D x := by
    intro x; unfold aux_sym_165; rw [map_neg, neg_div_neg_eq]
  have hs : size D S.aux_sym_6643 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    unfold size
    refine max_le ?_ (max_le ?_ ?_)
    · rw [neg_div (u 3) (u 1), neg_div (u 3) (u 2), hneg (u 1 / u 3), hneg (u 2 / u 3)]
      exact (aux_sym_8433 (-1) (-1) (by norm_num) (by norm_num) 1 3 2 3).1
    · rw [neg_div, hom]
    · rw [neg_div, hom]; exact hD1 2 3
  have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; simpa using this
  have hpos : 0 < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 ha0)
  have hdiff : S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) u - aux_sym_260 D S.δ0 q0 u) < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
    refine lt_of_le_of_lt hU ?_
    calc S.aux_sym_6643 2 * size D S.aux_sym_6643 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2
        ≤ S.aux_sym_6643 2 * S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := mul_le_mul_right (pow_le_pow_left' hs 2) _
      _ < 1 * S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := mul_lt_mul_of_pos_right h2 hpos
      _ = S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := one_mul _
  calc S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) u)
      = S.aux_sym_6643 ((aux_sym_260 D (S.δ d) (q d) u - aux_sym_260 D S.δ0 q0 u) + aux_sym_260 D S.δ0 q0 u) := by rw [sub_add_cancel]
    _ ≤ max (S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) u - aux_sym_260 D S.δ0 q0 u)) (S.aux_sym_6643 (aux_sym_260 D S.δ0 q0 u)) :=
        Valuation.map_add _ _ _
    _ < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := max_lt hdiff h0

theorem lt_of_derivation_lem_78 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {a : Γ} (ha : a ≠ 0) {z m : F}
    (hz : S.w d z ≤ S.w d 2 * S.w d m ^ 2) (hm : S.aux_sym_6643 m ≤ a) : S.aux_sym_6643 z < a ^ 2 := by
  by_cases h_step_18726 : z = 0
  · subst h_step_18726; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (pow_ne_zero 2 ha)
  have hwz : S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_18726
  have hR : S.w d 2 * S.w d m ^ 2 ≠ 0 := fun h => hwz (le_antisymm (h ▸ hz) zero_le)
  have h2 : S.w d 2 ≠ 0 := left_ne_zero_of_mul hR
  have hm0 : S.w d m ≠ 0 := fun h => hR (by rw [h]; simp)
  have hmm : m ≠ 0 := fun h => hm0 (by rw [h, Valuation.map_zero])
  have h_step_41701 : (2 : F) ≠ 0 := fun h => h2 (by rw [h, Valuation.map_zero])
  have h_step_45999 : S.aux_sym_6643 m ≠ 0 := (Valuation.ne_zero_iff _).mpr hmm
  have aux_sym_2961 : aux_sym_6360 (S.w d z) ≤ aux_sym_6360 (S.w d 2 * S.w d m ^ 2) := by
    rcases (aux_sym_6699 hwz hR).mp hz with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hmul := aux_eq_lem_5196 h2 (pow_ne_zero 2 hm0)
  have aux_sym_5406 := aux_eq_lem_15051 hm0 2
  have hs : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
  have h_step_39173 : aux_sym_6360 (S.aux_sym_6643 2) < 0 := by
    have := aux_lt_lem_247 ((Valuation.ne_zero_iff _).mpr h_step_41701) (S.aux_sym_4058 2)
      (by rw [← Valuation.map_one S.aux_sym_6643]; exact S.aux_sym_4058 1) hs
    rwa [aux_eq_zero_lem_119.1] at this
  have hlm : aux_sym_6360 (S.aux_sym_6643 m) ≤ aux_sym_6360 a := by
    rcases (aux_sym_6699 h_step_45999 ha).mp hm with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hpa := aux_eq_lem_15051 ha 2
  apply aux_lt_lem_523 (pow_ne_zero 2 ha)
  rw [hmul.1, aux_sym_5406.1, S.size d 2, S.size d m, S.size d z] at aux_sym_2961
  rw [hpa.1]
  push_cast at aux_sym_2961 ⊢
  linarith

theorem le_of_derivation_lem_123 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {a M N : Γ} (hM : ∃ m, M = S.w d m ∧ S.aux_sym_6643 m ≤ a)
    (hN : ∃ m, N = S.w d m ∧ S.aux_sym_6643 m ≤ a) : ∃ m, max M N = S.w d m ∧ S.aux_sym_6643 m ≤ a := by
  rcases max_choice M N with e | e <;> rw [e]
  · exact hM
  · exact hN

theorem le_of_derivation_lem_56 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {a : Γ} {g h : F} (hj : S.aux_sym_6643 (aux_sym_4775 D (S.δ d) g h) ≤ a)
    (hg : S.aux_sym_6643 (aux_sym_165 D g) ≤ a) (aux_sym_8602 : S.aux_sym_6643 (aux_sym_165 D h) ≤ a) :
    ∃ m, size D (S.w d) (S.δ d) g h = S.w d m ∧ S.aux_sym_6643 m ≤ a :=
  le_of_derivation_lem_123 S d ⟨_, rfl, hj⟩ (le_of_derivation_lem_123 S d ⟨_, rfl, hg⟩ ⟨_, rfl, aux_sym_8602⟩)

theorem eq_of_derivation_lem_469 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : aux_sym_198 D δ q g h = aux_sym_198 D δ q h g := by
  simp only [aux_sym_198, aux_sym_4775, symbol]
  ring

theorem eq_of_derivation_lem_677 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem of_derivation_lem_280 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ)
    (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir) :
    S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) (aux_sym_7863 2 u) + aux_sym_260 D (S.δ d) (q d) u) <
      S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
  have hu : aux_sym_6426.aux_sym_9970 D u := hS.2.1
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have h_step_38452 : S.w d 2 < 1 := by
    have h : S.aux_sym_6643 (2 : F) < S.aux_sym_6643 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using lt_of_derivation_lem_34 S h d
  have h_step_43374 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_step_38452 (S.ap d) (hS.2.2.2.2.1 d)
  have h_step_12722 := le_of_derivation_lem_59 hS hτ aux_sym_5952
  have ha : S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hR : ∀ z z' : F, (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z = s * (u i / u j)) →
      (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z' = s * (u i / u j)) →
      z ≠ 0 ∧ S.aux_sym_6643 (aux_sym_165 D z) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ∧
        S.aux_sym_6643 (aux_sym_4775 D (S.δ d) z z') ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    rintro z z' ⟨s, i, j, hs, rfl⟩ ⟨t, k, l, ht, rfl⟩
    have aux_sym_4074 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have aux_sym_4050 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
    refine ⟨?_, ?_, ((h_step_12722.2 s t aux_sym_4074 aux_sym_4050 i j k l).2 d)⟩
    · refine mul_ne_zero ?_ (div_ne_zero (hu.ne i) (hu.ne j))
      rcases hs with rfl | rfl <;> norm_num
    · rcases hs with rfl | rfl
      · rw [one_mul]; exact h_step_12722.1 i j
      · rw [neg_one_mul, eq_of_derivation_lem_677]; exact h_step_12722.1 i j
  have aux_sym_2965 : ∀ z z' : F, (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z = s * (u i / u j)) →
      (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z' = s * (u i / u j)) →
      ∃ m, size D (S.w d) (S.δ d) z z' = S.w d m ∧ S.aux_sym_6643 m ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) :=
    fun z z' hz hz' => le_of_derivation_lem_56 S d (hR z z' hz hz').2.2 (hR z z' hz hz').2.1
      (hR z' z hz' hz).2.1
  have Rx : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 1 / u 3 = s * (u i / u j) :=
    ⟨-1, 1, 3, Or.inr rfl, by ring⟩
  have aux_sym_6256 : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 2 / u 3 = s * (u i / u j) :=
    ⟨-1, 2, 3, Or.inr rfl, by ring⟩
  have aux_sym_7723 : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 3 / u 1 = s * (u i / u j) :=
    ⟨-1, 3, 1, Or.inr rfl, by ring⟩
  have aux_sym_2776 : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -(-u 3 / u 1) = s * (u i / u j) :=
    ⟨1, 3, 1, Or.inl rfl, by ring⟩
  have aux_sym_4644 : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ (-1 : F) = s * (u i / u j) :=
    ⟨-1, 1, 1, Or.inr rfl, by rw [div_self h1]; ring⟩
  obtain ⟨x, hx⟩ : ∃ x : F, x = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : F, y = -u 2 / u 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : F, g = -u 3 / u 1 := ⟨_, rfl⟩
  rw [← hx] at Rx
  rw [← hy] at aux_sym_6256
  rw [← hg] at aux_sym_7723 aux_sym_2776
  have hx0 := (hR x x Rx Rx).1
  have hy0 := (hR y y aux_sym_6256 aux_sym_6256).1
  have hg0 := (hR g g aux_sym_7723 aux_sym_7723).1
  have h_step_47663 := (hR _ _ aux_sym_2776 aux_sym_2776).1
  have hm0 := (hR _ _ aux_sym_4644 aux_sym_4644).1
  have hxg : x * g = (-1) * (-1) := by rw [hx, hg]; field_simp
  set Q := q d with hQ
  set δ := S.δ d with hδ
  have aux_sym_4813 : aux_sym_260 D δ Q (aux_sym_7863 2 u) = aux_sym_198 D δ Q (y * -g) g := by
    rw [eq_of_derivation_lem_469]
    show aux_sym_198 D δ Q (-u 3 / u 1) (-u 2 / u 1) = _
    congr 1
    · exact hg.symm
    · rw [hy, hg]; field_simp
  have aux_sym_2697 : aux_sym_260 D δ Q u = aux_sym_198 D δ Q x y := by rw [hx, hy]; rfl
  have s1 : aux_sym_198 D δ Q ((-1) * g) g = aux_sym_198 D δ Q (-g) g := by rw [neg_one_mul]
  have s2 : aux_sym_198 D δ Q (x * g) y = aux_sym_198 D δ Q ((-1) * (-1)) y := by rw [hxg]
  have aux_sym_9858 : aux_sym_198 D δ Q y g = aux_sym_198 D δ Q g y := eq_of_derivation_lem_469 D δ Q y g
  have key : aux_sym_260 D δ Q (aux_sym_7863 2 u) + aux_sym_260 D δ Q u =
      (aux_sym_198 D δ Q (y * -g) g - aux_sym_198 D δ Q y g - aux_sym_198 D δ Q (-g) g) +
      (aux_sym_198 D δ Q ((-1) * g) g - aux_sym_198 D δ Q (-1) g - aux_sym_198 D δ Q g g) +
      (aux_sym_198 D δ Q (-1) g - aux_sym_165 D g ^ 2) + (aux_sym_198 D δ Q g g - aux_sym_165 D g ^ 2) +
      -(aux_sym_198 D δ Q (x * g) y - aux_sym_198 D δ Q x y - aux_sym_198 D δ Q g y) +
      (aux_sym_198 D δ Q ((-1) * (-1)) y - aux_sym_198 D δ Q (-1) y - aux_sym_198 D δ Q (-1) y) +
      (aux_sym_198 D δ Q (-1) y - aux_sym_165 D y ^ 2) + (aux_sym_198 D δ Q (-1) y - aux_sym_165 D y ^ 2) +
      2 * aux_sym_165 D g ^ 2 + 2 * aux_sym_165 D y ^ 2 := by
    linear_combination aux_sym_4813 + aux_sym_2697 + aux_sym_9858 - s1 + s2
  rw [key]
  have tr := fun {z m : F} (hz : S.w d z ≤ S.w d 2 * S.w d m ^ 2)
    (hm : S.aux_sym_6643 m ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) => lt_of_derivation_lem_78 S d ha hz hm
  have h_step_26031 : ∀ {z : F} {M : Γ}, S.w d z ≤ S.w d 2 * M ^ 2 →
      (∃ m, M = S.w d m ∧ S.aux_sym_6643 m ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) →
      S.aux_sym_6643 z < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
    rintro z M hz ⟨m, rfl, hm⟩
    exact tr hz hm
  have aux_sym_1410 : ∀ z : F, S.aux_sym_6643 (aux_sym_165 D z) ≤ S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) →
      S.aux_sym_6643 (2 * aux_sym_165 D z ^ 2) < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ^ 2 := by
    intro z hz
    exact tr (by rw [map_mul, map_pow]) hz
  have aux_sym_3928 := (hR g g aux_sym_7723 aux_sym_7723).2.1
  have h_step_21915 := (hR y y aux_sym_6256 aux_sym_6256).2.1
  have aux_sym_10280 := h_step_26031 (h_step_43374 y g (-g) hy0 hg0 h_step_47663).1
    (le_of_derivation_lem_123 S d (aux_sym_2965 y g aux_sym_6256 aux_sym_7723) (aux_sym_2965 _ g aux_sym_2776 aux_sym_7723))
  have E2 := h_step_26031 (h_step_43374 (-1) g g hm0 hg0 hg0).1
    (le_of_derivation_lem_123 S d (aux_sym_2965 _ g aux_sym_4644 aux_sym_7723) (aux_sym_2965 g g aux_sym_7723 aux_sym_7723))
  have aux_sym_2639 := tr (h_step_43374 g g g hg0 hg0 hg0).2.1 aux_sym_3928
  have aux_sym_6929 := tr (h_step_43374 g g g hg0 hg0 hg0).2.2.1 aux_sym_3928
  have aux_sym_3065 := h_step_26031 (h_step_43374 x y g hx0 hy0 hg0).1
    (le_of_derivation_lem_123 S d (aux_sym_2965 x y Rx aux_sym_6256) (aux_sym_2965 g y aux_sym_7723 aux_sym_6256))
  rw [← Valuation.map_neg] at aux_sym_3065
  have E6 := h_step_26031 (h_step_43374 (-1) y (-1) hm0 hy0 hm0).1
    (le_of_derivation_lem_123 S d (aux_sym_2965 _ y aux_sym_4644 aux_sym_6256) (aux_sym_2965 _ y aux_sym_4644 aux_sym_6256))
  have E7 := tr (h_step_43374 y y y hy0 hy0 hy0).2.1 h_step_21915
  have E8 := aux_sym_1410 g aux_sym_3928
  have aux_sym_7586 := aux_sym_1410 y h_step_21915
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ aux_sym_10280 E2) aux_sym_2639) aux_sym_6929) aux_sym_3065) E6)
    E7) E7) E8) aux_sym_7586

theorem of_derivation_lem_33 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) {g h : F} (hg : g ≠ 0) (aux_sym_8602 : h ≠ 0) :
    h ^ 2 * aux_sym_198 D δ q g h =
      (h * aux_sym_4775 D δ g h) ^ 2 + q g / g ^ 2 * D h ^ 2 + q h * aux_sym_165 D g ^ 2 + h * aux_sym_165 D g * D h := by
  unfold aux_sym_198
  simp only [aux_sym_165]
  field_simp

theorem lt_of_derivation_lem_89 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {x y z : F} (hz : S.aux_sym_6643 z = 1) (hy : y ≠ 0)
    (h : S.aux_sym_6643 x < S.aux_sym_6643 y) : S.w d x < S.w d y * S.w d z := by
  have h_step_18726 : z ≠ 0 := by rintro rfl; simp at hz
  have h_step_33282 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have h_step_43703 : S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_18726
  by_cases hx : x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (mul_ne_zero h_step_33282 h_step_43703)
  apply aux_lt_lem_523 (mul_ne_zero h_step_33282 h_step_43703)
  rw [(aux_eq_lem_5196 h_step_33282 h_step_43703).1, S.size d x, S.size d y, S.size d z, hz, aux_eq_zero_lem_119.1,
    add_zero]
  exact aux_lt_lem_247 ((Valuation.ne_zero_iff _).mpr hx) (S.aux_sym_4058 x) (S.aux_sym_4058 y) h

theorem lt_of_valuation_lem_149 {F : Type} [Field F] (w : Valuation F Γ) {m a : F} (h2 : w 2 < 1)
    (ha : a ≠ 0) (hm : w m ≤ w a) : w (2 * m * a) < w (a ^ 2) := by
  have hwa : 0 < w a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha)
  rw [map_mul, map_mul, map_pow, sq, mul_assoc]
  calc w 2 * (w m * w a) ≤ w 2 * (w a * w a) := by gcongr
    _ < 1 * (w a * w a) := mul_lt_mul_of_pos_right h2 (mul_pos hwa hwa)
    _ = w a * w a := one_mul _

theorem of_derivation_lem_229 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ)
    (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir)
    (hd : aux_sym_6 D (S.w d) (aux_sym_7863 2 u) < aux_sym_2 D (S.w d) u) :
    S.w d (((u 0 + u 3) / u 1 * aux_sym_4775 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) ^ 2 -
        aux_sym_165 D (u 1 / u 3) * D ((u 0 + u 3) / u 1)) <
      (S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
  have hu : aux_sym_6426.aux_sym_9970 D u := hS.2.1
  obtain ⟨aux_sym_6804, h_step_3918⟩ := eq_of_derivation_lem_234 S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have h_step_12017 : u 0 + u 3 ≠ 0 := hu.off 0 3 (by decide)
  obtain ⟨hτ1, h_step_7228⟩ := lt_of_derivation_lem_121 hS hτ d hd
  have h_step_55963 := hS.2.2.2.2.1 d
  have h_step_43374 := hS.1.1.2.1
  obtain ⟨-, h_step_12722⟩ := le_of_derivation_lem_59 hS hτ aux_sym_5952
  have h_step_4308 := lt_of_derivation_lem_62 hS hτ aux_sym_5952 d
  have hF0 := of_derivation_lem_280 hS hτ aux_sym_5952 d
  have ha0 : aux_sym_165 D (u 1 / u 3) ≠ 0 := hτ.1
  have h_step_31128 : τ + 1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have h_step_23470 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
  have h_step_1570 : S.w d (2 : F) < 1 := by
    have := lt_of_derivation_lem_34 S (x := (2 : F)) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have aux_sym_989 : (u 0 + u 3) / u 1 ≠ 0 := div_ne_zero h_step_12017 h1
  have hnA : 0 < aux_sym_4 S.aux_sym_6643 u := by
    rw [← aux_sym_6804 1]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h1)
  have h_step_28125 : S.aux_sym_6643 ((u 0 + u 3) / u 1) < 1 := by
    rw [map_div₀, aux_sym_6804 1, div_lt_one₀ hnA]
    exact hS.2.2.2.2.2.2.2 0 3
  have h_step_27081 : S.w d ((u 0 + u 3) / u 1) < 1 := by
    have := lt_of_derivation_lem_34 S (x := (u 0 + u 3) / u 1) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have hb1 : 1 + (u 0 + u 3) / u 1 = -u 2 / u 1 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    field_simp
    linear_combination this
  have h_step_15767 : S.w d (1 + (u 0 + u 3) / u 1) = 1 := by
    rw [hb1, map_div₀, Valuation.map_neg, h_step_3918 d 2, h_step_3918 d 1,
      div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hg0 : -u 3 / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h3) h1
  have h_step_17737 : S.w d (-u 3 / u 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, h_step_3918 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have h_step_41157 : aux_sym_165 D (-u 3 / u 1) = -aux_sym_165 D (u 1 / u 3) := by
    rw [eq_of_derivation_lem_480 D (neg_ne_zero.mpr h3) h1, eq_of_derivation_lem_480 D h1 h3]
    unfold aux_sym_165
    rw [map_neg, neg_div_neg_eq]
    ring
  have h_step_46571 : D ((u 0 + u 3) / u 1) = -(u 2 / u 1 * aux_sym_165 D (u 2 / u 1)) := by
    have e : (u 0 + u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold aux_sym_165
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have h_step_28833 : S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, h_step_3918 d 2, h_step_3918 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have h_step_19562 : S.w d (D ((u 0 + u 3) / u 1)) =
      S.w d (τ + 1) ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3)) := by
    rw [h_step_46571, Valuation.map_neg, map_mul, h_step_28833, one_mul, h_step_7228]
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have hσ2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := by decide
  have h_step_36236 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have h_step_28323 : aux_sym_260 D (S.δ d) (q d) (aux_sym_7863 2 u) =
      aux_sym_198 D (S.δ d) (q d) (-u 3 / u 1) (1 + (u 0 + u 3) / u 1) := by
    rw [hb1, show aux_sym_7863 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [aux_sym_260, Function.comp_apply, hσ1, hσ2, h_step_36236]
  have h_step_1291 : S.aux_sym_6643 (aux_sym_260 D (S.δ d) (q d) (aux_sym_7863 2 u)) < S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3) ^ 2) := by
    rw [map_pow]
    have e : aux_sym_260 D (S.δ d) (q d) (aux_sym_7863 2 u) =
        (aux_sym_260 D (S.δ d) (q d) (aux_sym_7863 2 u) + aux_sym_260 D (S.δ d) (q d) u) - aux_sym_260 D (S.δ d) (q d) u := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hF0 h_step_4308)
  have h_step_34372 : S.aux_sym_6643 (aux_sym_4775 D (S.δ d) (-u 3 / u 1) (1 + (u 0 + u 3) / u 1)) ≤
      S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) := by
    have := (h_step_12722 (-1) (-1) (by norm_num) (by norm_num) 3 1 2 1).2 d
    rwa [neg_one_mul, neg_one_mul, ← neg_div, ← neg_div, ← hb1] at this
  have aux_sym_2854 := (h_step_43374 K F D u hu (S.w d) (S.δ d) (q d) h_step_1570 (S.ap d) h_step_55963 (-u 3 / u 1)
    ((u 0 + u 3) / u 1) 1 hg0 aux_sym_989 one_ne_zero).2.2.2 h_step_27081.le h_step_15767
  have h_step_33590 := of_derivation_lem_33 D (S.δ d) (q d) hg0 aux_sym_989
  have h_step_55938 : (u 0 + u 3) / u 1 * aux_sym_165 D ((u 0 + u 3) / u 1) = D ((u 0 + u 3) / u 1) := by
    unfold aux_sym_165; field_simp
  rw [h_step_41157] at aux_sym_2854 h_step_33590
  set b := (u 0 + u 3) / u 1 with h_step_48490
  set g := -u 3 / u 1 with h_step_45057
  set a := aux_sym_165 D (u 1 / u 3) with h_step_39045
  set E := (1 + b) ^ 2 * aux_sym_198 D (S.δ d) (q d) g (1 + b) - b ^ 2 * aux_sym_198 D (S.δ d) (q d) g b -
    b * -a * (aux_sym_165 D b - -a) with h_step_41183
  have key : (b * aux_sym_4775 D (S.δ d) g b) ^ 2 - a * D b =
      (1 + b) ^ 2 * aux_sym_198 D (S.δ d) (q d) g (1 + b) - E + b * a ^ 2 -
        q d g / g ^ 2 * D b ^ 2 - q d b * a ^ 2 + b * a * D b := by
    rw [h_step_41183]
    linear_combination (-1 : F) * h_step_33590 + a * h_step_55938
  rw [key]
  have hT : ∀ x, S.aux_sym_6643 x < S.aux_sym_6643 (a ^ 2) →
      S.w d x < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    intro x hx
    have := lt_of_derivation_lem_89 S d (z := (τ + 1) ^ 2)
      (by rw [map_pow, hτ.2.2.2, one_pow]) (pow_ne_zero 2 ha0) hx
    rwa [map_pow, map_pow, ← mul_pow] at this
  have hwa : 0 < S.w d a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have hwt : 0 < S.w d (τ + 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h_step_31128)
  have h_step_11140 : 0 < S.aux_sym_6643 a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have t1 : S.w d ((1 + b) ^ 2 * aux_sym_198 D (S.δ d) (q d) g (1 + b)) <
      (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_pow, h_step_15767, one_pow, one_mul, ← h_step_28323]
    exact hT _ h_step_1291
  have t2 : S.w d E < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [Valuation.map_neg] at aux_sym_2854
    refine lt_of_le_of_lt aux_sym_2854 ?_
    rcases max_choice (S.w d (aux_sym_4775 D (S.δ d) g (1 + b))) (S.w d a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (lt_of_valuation_lem_149 S.aux_sym_6643 h_step_23470 ha0 h_step_34372)
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (lt_of_valuation_lem_149 S.aux_sym_6643 h_step_23470 ha0 le_rfl)
  have aux_sym_9222 : S.w d (b * a ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    refine hT _ ?_
    rw [map_mul]
    exact mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos h_step_11140 2) h_step_28125
  have aux_sym_8421 : S.w d (q d g / g ^ 2 * D b ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_div₀, map_pow, map_pow, h_step_17737, one_pow, div_one, h_step_19562]
    have hq : S.w d (q d g) ≤ 1 := by
      have := h_step_55963.bound g; rwa [h_step_17737, one_pow] at this
    refine lt_of_le_of_lt (mul_le_of_le_one_left' hq) ?_
    rw [mul_pow, mul_pow, mul_comm (S.w d a ^ 2)]
    refine mul_lt_mul_of_pos_right ?_ (pow_pos hwa 2)
    rw [← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ hwt hτ1 (by norm_num)
  have aux_sym_9739 : S.w d (q d b * a ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    refine lt_of_le_of_lt ?_ (hT (b ^ 2 * a ^ 2) ?_)
    · rw [map_mul, map_mul]
      exact mul_le_mul' (by rw [map_pow]; exact h_step_55963.bound b) le_rfl
    · rw [map_mul]
      refine mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos h_step_11140 2) ?_
      rw [map_pow]
      exact pow_lt_one₀ zero_le h_step_28125 two_ne_zero
  have aux_sym_7625 : S.w d (b * a * D b) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_mul, h_step_19562]
    have e : S.w d b * S.w d a * (S.w d (τ + 1) ^ 2 * S.w d a) =
        S.w d b * (S.w d a * S.w d (τ + 1)) ^ 2 := by
      rw [mul_pow, sq, sq]; ac_rfl
    rw [e]
    exact mul_lt_of_lt_one_left (pow_pos (mul_pos hwa hwt) 2) h_step_27081
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_sub_lt _ t1 t2) aux_sym_9222) aux_sym_8421) aux_sym_9739) aux_sym_7625

end AuxNs2913


theorem le_of_derivation_lem_101 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ)
    (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir)
    (hd : aux_sym_6 D (S.w d) (aux_sym_7863 2 u) < aux_sym_2 D (S.w d) u) :
    S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (τ + 1) ≤ S.w d (u 1 * aux_sym_8883 D (S.δ d) (aux_sym_7863 2 u)) := by
  obtain ⟨hτ1, h_step_7228⟩ := AuxNs2913.lt_of_derivation_lem_121 hS hτ d hd
  have h_step_7688 := AuxNs2913.of_derivation_lem_229 hS hτ aux_sym_5952 d hd
  have hu : aux_sym_6426.aux_sym_9970 D u := hS.2.1
  obtain ⟨-, h_step_3918⟩ := eq_of_derivation_lem_234 S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have aux_sym_989 : (u 0 + u 3) / u 1 ≠ 0 := div_ne_zero (hu.off 0 3 (by decide)) h1
  have hV : u 3 / u 1 ≠ 0 := div_ne_zero h3 h1
  have h_step_12017 : u 0 + u 3 ≠ 0 := hu.off 0 3 (by decide)
  have h_step_41279 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have h_step_36236 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have hG : u 1 * aux_sym_8883 D (S.δ d) (aux_sym_7863 2 u) =
      (u 0 + u 3) / u 1 * aux_sym_4775 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) * (u 1 / u 3) := by
    rw [show aux_sym_7863 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [aux_sym_8883, Function.comp_apply, h_step_41279, hσ1, h_step_36236]
    field_simp
  have h_step_28637 : S.w d (u 1 / u 3) = 1 := by
    rw [map_div₀, h_step_3918 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have h_step_28833 : S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, h_step_3918 d 2, h_step_3918 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have h_step_46571 : D ((u 0 + u 3) / u 1) = -(u 2 / u 1 * aux_sym_165 D (u 2 / u 1)) := by
    have e : (u 0 + u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold aux_sym_165
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have h_step_19562 : S.w d (D ((u 0 + u 3) / u 1)) =
      S.w d (τ + 1) ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3)) := by
    rw [h_step_46571, Valuation.map_neg, map_mul, h_step_28833, one_mul, h_step_7228]
  have ha0 : aux_sym_165 D (u 1 / u 3) ≠ 0 := hτ.1
  have h_step_31128 : τ + 1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have hwa : S.w d (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hwt : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_31128
  have hT : S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (τ + 1) ≠ 0 := mul_ne_zero hwa hwt
  have h_step_29295 : S.w d (D ((u 0 + u 3) / u 1)) < S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [h_step_19562, sq, mul_assoc, mul_comm (S.w d (aux_sym_165 D (u 1 / u 3))) (S.w d (τ + 1))]
    calc S.w d (τ + 1) * (S.w d (τ + 1) * S.w d (aux_sym_165 D (u 1 / u 3)))
        < 1 * (S.w d (τ + 1) * S.w d (aux_sym_165 D (u 1 / u 3))) :=
          mul_lt_mul_of_pos_right hτ1 (zero_lt_iff.mpr (mul_ne_zero hwt hwa))
      _ = S.w d (τ + 1) * S.w d (aux_sym_165 D (u 1 / u 3)) := one_mul _
  obtain ⟨hB1, aux_sym_4104⟩ := AuxNs2913.le_of_valuation_derivation_lem_207 D (S.w d) (S.δ d) (S.ap d) (g := -1)
    (g' := u 3 / u 1) (h := (u 0 + u 3) / u 1) (neg_ne_zero.mpr one_ne_zero) hV aux_sym_989
  rw [neg_one_mul, ← neg_div] at hB1
  have h_step_16957 : S.w d (aux_sym_4775 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
      aux_sym_4775 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1)) ≤ S.w d (aux_sym_165 D ((u 0 + u 3) / u 1)) := by
    have e : aux_sym_4775 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
        aux_sym_4775 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) =
        (aux_sym_4775 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) - aux_sym_4775 D (S.δ d) (-1) ((u 0 + u 3) / u 1) -
          aux_sym_4775 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1)) + aux_sym_4775 D (S.δ d) (-1) ((u 0 + u 3) / u 1) := by
      ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hB1 aux_sym_4104)
  have hdiff : S.w d ((u 0 + u 3) / u 1 * aux_sym_4775 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) -
      (u 0 + u 3) / u 1 * aux_sym_4775 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) <
      S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [← mul_sub, map_mul, Valuation.map_sub_swap]
    refine lt_of_le_of_lt ?_ h_step_29295
    calc S.w d ((u 0 + u 3) / u 1) * S.w d (aux_sym_4775 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
          aux_sym_4775 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1))
        ≤ S.w d ((u 0 + u 3) / u 1) * S.w d (aux_sym_165 D ((u 0 + u 3) / u 1)) :=
          by gcongr
      _ = S.w d (D ((u 0 + u 3) / u 1)) := by
          unfold aux_sym_165
          rw [← map_mul]
          congr 1
          field_simp [h_step_12017]
  have hsq : S.w d (((u 0 + u 3) / u 1 * aux_sym_4775 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) ^ 2) =
      (S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
    have h_step_3083 : S.w d (aux_sym_165 D (u 1 / u 3) * D ((u 0 + u 3) / u 1)) =
        (S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
      rw [map_mul, h_step_19562, mul_pow, sq, sq]; ac_rfl
    rw [← h_step_3083] at h_step_7688 ⊢
    exact Valuation.map_eq_of_sub_lt _ h_step_7688
  have aux_sym_5102 : S.w d ((u 0 + u 3) / u 1 * aux_sym_4775 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) =
      S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [map_pow] at hsq
    have key : ∀ x y : Γ, x < y → x ^ 2 < y ^ 2 := fun x y h => by
      have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
      rw [sq, sq]
      calc x * x ≤ x * y := by gcongr
        _ < y * y := mul_lt_mul_of_pos_right h (zero_lt_iff.mpr hy)
    rcases lt_trichotomy (S.w d ((u 0 + u 3) / u 1 * aux_sym_4775 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)))
      (S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (τ + 1)) with h | h | h
    · exact absurd hsq (key _ _ h).ne
    · exact h
    · exact absurd hsq (key _ _ h).ne'
  rw [hG, map_mul, h_step_28637, mul_one, Valuation.map_eq_of_sub_lt _ (hdiff.trans_eq aux_sym_5102.symm), aux_sym_5102]

theorem AuxNs2913 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ)
    (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir)
    (hd : aux_sym_6 D (S.w d) (aux_sym_7863 2 u) < aux_sym_2 D (S.w d) u) :
    AuxNs336 u S d ≤ 14 * aux_sym_9748 (aux_sym_2 D (S.w d) u) + 56 * auxDef_12660 S τ d := by
  have hL := hS.1
  have hu : aux_sym_6426.aux_sym_9970 D u := hS.2.1
  have hB := hS.2.2.1
  have hF0 := hS.2.2.2.1
  have hF := hS.2.2.2.2.1
  have aux_sym_5944 := hS.2.2.2.2.2.2.1
  have hO := hS.2.2.2.2.2.2.2
  have hF' := eq_of_derivation_lem_53 hS hτ d
  have h_step_20283 := le_of_derivation_lem_101 hS hτ aux_sym_5952 d hd
  obtain ⟨ha0, h_step_13612, h_step_31128, hτ1⟩ := hτ
  obtain ⟨aux_sym_6804, h_step_3918⟩ := eq_of_derivation_lem_234 S hO
  have hN : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have h_step_38452 : S.w d 2 < 1 := by
    have h : S.aux_sym_6643 (2 : F) < S.aux_sym_6643 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using lt_of_derivation_lem_34 S h d
  have hsym := hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_step_38452 (S.ap d) (hF d)
  have hu' := of_derivation_lem_293 hu (Equiv.swap 1 3)
  have h_step_33385 := hL.2.1 K F D _ hu' (S.w d) (S.δ d) (q d) h_step_38452 (S.ap d) (hF d)
  have h_step_17518 : ∀ i, S.w d ((u ∘ Equiv.swap 1 3) i) = S.w d (u 3) := fun i => h_step_3918 d _
  have h_step_8532 : aux_sym_4 (S.w d) (u ∘ Equiv.swap 1 3) = aux_sym_4 (S.w d) u := by
    rw [eq_of_valuation_lem_163 _ _ _ h_step_17518, eq_of_valuation_lem_163 _ _ _ (h_step_3918 d)]
  have hep := eq_of_valuation_derivation_lem_101 D (S.w d) u (Equiv.swap 1 3) h_step_8532
  have h_step_28093 : aux_sym_7863 2 u = u ∘ Equiv.swap 1 3 := rfl
  rw [h_step_28093] at hd h_step_20283
  have h_step_10213 : aux_sym_5734 D (S.w d) (S.δ d) u = aux_sym_5278 D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) := by
    rw [← hsym.2.1 (Equiv.swap 1 3)]; exact h_step_33385.2.2 (by rw [hep]; exact hd)
  have h_step_41279 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have h_step_36236 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have h_step_42453 : aux_sym_7087 D (S.w d) (u ∘ Equiv.swap 1 3) := by
    refine ⟨by rw [hep]; exact hd, ?_, ?_⟩
    · simp only [Function.comp_apply, h_step_41279, hσ1]
      exact lt_of_derivation_lem_34 S (by rw [aux_sym_6804 3]; exact hO 0 3) d
    · simp only [Function.comp_apply, h_step_41279, hσ1, h_step_36236]
      exact lt_of_derivation_lem_34 S (by rw [aux_sym_6804 1]; exact hO 0 3) d
  have hjs : aux_sym_6248 D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) =
      S.w d (u 1 * aux_sym_8883 D (S.δ d) (u ∘ Equiv.swap 1 3)) ^ 7 := by
    unfold aux_sym_6426.aux_sym_6248
    rw [if_pos h_step_42453, eq_of_valuation_lem_163 _ _ _ h_step_17518, map_mul, map_pow, map_prod]
    simp only [h_step_17518, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [map_mul, h_step_3918 d 1, mul_pow, mul_right_comm, ← pow_add]
  have aux_sym_9897 : aux_sym_43 (S.w d) (u ∘ Equiv.swap 1 3) = 1 := by
    unfold aux_sym_43
    rw [eq_of_valuation_lem_163 _ _ _ h_step_17518]
    simp only [h_step_17518, max_self, min_self]
    exact div_self hN
  have h_step_39427 : ∀ E, E ≤ aux_sym_2 D (S.w d) u →
      E ^ 6 * (S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56 ≤ aux_sym_5734 D (S.w d) (S.δ d) u := by
    intro E hE
    rw [h_step_10213]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [aux_sym_9897, one_mul, hep, hjs, ← pow_mul]
    exact mul_le_mul' (pow_le_pow_left' hE 6) (pow_le_pow_left' h_step_20283 56)
  have h_step_20981 := eq_of_derivation_lem_100 hu aux_sym_6804 ⟨ha0, h_step_13612, h_step_31128, hτ1⟩
  have h_step_47087 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u = aux_sym_2 D S.aux_sym_6643 u ^ 14 := by
    unfold aux_sym_6426.aux_sym_5734; rw [dif_neg aux_sym_5944]; exact congrArg (· ^ 14) (max_eq_left aux_sym_5952)
  have hcont := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have h_step_11140 : S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have h_step_18799 : aux_sym_6360 (aux_sym_5734 D (S.w d) (S.δ d) u) = 98 * aux_sym_6360 (S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) := by
    rw [hcont, h_step_47087, h_step_20981, ← pow_mul, (aux_eq_lem_15051 h_step_11140 _).1]
    norm_num
  have h_step_11566 : aux_sym_5734 D (S.w d) (S.δ d) u ≠ 0 := hsym.1
  have h_step_4934 : τ + 1 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hτ1; exact zero_ne_one hτ1
  have h_step_8896 : τ ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at h_step_31128; exact zero_ne_one h_step_31128
  have hwa : S.w d (aux_sym_165 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hw1 : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_4934
  have hwt : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_8896
  have h_step_30345 : aux_sym_6360 (S.w d (aux_sym_165 D (u 1 / u 3))) = aux_sym_6360 (S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3))) := S.size d _
  have h_step_12116 : aux_sym_6360 (S.w d (τ + 1)) = 0 := by rw [S.size, hτ1]; exact aux_eq_zero_lem_119.1
  have h_step_55724 : aux_sym_6360 (S.w d τ) = 0 := by rw [S.size, h_step_31128]; exact aux_eq_zero_lem_119.1
  show aux_sym_9748 (aux_sym_5734 D (S.w d) (S.δ d) u) ≤ _
  unfold auxDef_12660
  by_cases ht : 0 ≤ aux_sym_9748 (S.w d τ)
  · have hE : S.w d (aux_sym_165 D (u 1 / u 3)) ^ 7 ≤ aux_sym_2 D (S.w d) u := by
      rw [← eq_of_valuation_derivation_lem_203 D (S.w d) u _ hN (h_step_3918 d) 1 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_6426.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have hC := h_step_39427 _ hE
    have h_step_9271 : (S.w d (aux_sym_165 D (u 1 / u 3)) ^ 7) ^ 6 *
        (S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hwa)) (pow_ne_zero _ (mul_ne_zero hwa hw1))
    have hm := aux_eq_lem_5196 (pow_ne_zero 6 (pow_ne_zero 7 hwa))
      (pow_ne_zero 56 (mul_ne_zero hwa hw1))
    have p1 := aux_eq_lem_15051 (pow_ne_zero 7 hwa) 6
    have p2 := aux_eq_lem_15051 hwa 7
    have aux_sym_838 := aux_eq_lem_15051 (mul_ne_zero hwa hw1) 56
    have aux_sym_1112 := aux_eq_lem_5196 hwa hw1
    have h_step_8264 : aux_sym_6360 ((S.w d (aux_sym_165 D (u 1 / u 3)) ^ 7) ^ 6 *
        (S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56) = aux_sym_6360 (aux_sym_5734 D (S.w d) (S.δ d) u) := by
      rw [h_step_18799, hm.1, p1.1, p2.1, aux_sym_838.1, aux_sym_1112.1, h_step_12116, h_step_30345]; push_cast; ring
    have aux_sym_1338 := aux_le_lem_206 h_step_9271 h_step_11566 h_step_8264 hC
    rw [hm.2, p1.2, p2.2, aux_sym_838.2, aux_sym_1112.2] at aux_sym_1338
    push_cast at aux_sym_1338
    omega
  · rw [not_le] at ht
    have hgt : 1 < S.w d τ := by
      have h1 : (1 : Γ) ≤ S.w d τ := (aux_sym_6699 one_ne_zero hwt).mpr
        (Or.inr ⟨by rw [h_step_55724, aux_eq_zero_lem_119.1], by rw [aux_eq_zero_lem_119.2]; exact ht.le⟩)
      refine lt_of_le_of_ne h1 fun h => ?_
      rw [← h, aux_eq_zero_lem_119.2] at ht
      exact lt_irrefl _ ht
    have h_step_44617 : S.w d (τ + 1) = S.w d τ :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hgt)
    have hc : S.w d (aux_sym_165 D (u 2 / u 3)) = S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3)) := by
      rw [eq_of_derivation_lem_285 S (y := τ ^ 2 * aux_sym_165 D (u 1 / u 3)) ?_ d, map_mul, map_pow]
      rw [map_mul, map_pow, h_step_31128, one_pow, one_mul]
      exact h_step_13612
    have hE : (S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3))) ^ 7 ≤ aux_sym_2 D (S.w d) u := by
      rw [← hc, ← eq_of_valuation_derivation_lem_203 D (S.w d) u _ hN (h_step_3918 d) 2 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_6426.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (2, 3))
    have hC := h_step_39427 _ hE
    rw [h_step_44617] at hC
    have hx : S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hwt) hwa
    have h_step_9271 : ((S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3))) ^ 7) ^ 6 *
        (S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d τ) ^ 56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hx)) (pow_ne_zero _ (mul_ne_zero hwa hwt))
    have hm := aux_eq_lem_5196 (pow_ne_zero 6 (pow_ne_zero 7 hx))
      (pow_ne_zero 56 (mul_ne_zero hwa hwt))
    have p1 := aux_eq_lem_15051 (pow_ne_zero 7 hx) 6
    have p2 := aux_eq_lem_15051 hx 7
    have aux_sym_838 := aux_eq_lem_15051 (mul_ne_zero hwa hwt) 56
    have aux_sym_1112 := aux_eq_lem_5196 hwa hwt
    have aux_sym_9946 := aux_eq_lem_5196 (pow_ne_zero 2 hwt) hwa
    have aux_sym_2364 := aux_eq_lem_15051 hwt 2
    have h_step_8264 : aux_sym_6360 (((S.w d τ ^ 2 * S.w d (aux_sym_165 D (u 1 / u 3))) ^ 7) ^ 6 *
        (S.w d (aux_sym_165 D (u 1 / u 3)) * S.w d τ) ^ 56) = aux_sym_6360 (aux_sym_5734 D (S.w d) (S.δ d) u) := by
      rw [h_step_18799, hm.1, p1.1, p2.1, aux_sym_838.1, aux_sym_1112.1, aux_sym_9946.1, aux_sym_2364.1, h_step_55724, h_step_30345]; push_cast; ring
    have aux_sym_1338 := aux_le_lem_206 h_step_9271 h_step_11566 h_step_8264 hC
    rw [hm.2, p1.2, p2.2, aux_sym_838.2, aux_sym_1112.2, aux_sym_9946.2, aux_sym_2364.2] at aux_sym_1338
    push_cast at aux_sym_1338
    omega

theorem aux_lt_lem_389 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : aux_sym_6360 a < aux_sym_6360 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, WithZero.coe_ne_zero, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem aux_le_lem_1421 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : aux_sym_6360 a = aux_sym_6360 b)
    (h2 : aux_sym_9748 b ≤ aux_sym_9748 a) : a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero,
    WithZero.unzero_coe] at h1 h2
  rw [WithZero.coe_le_coe]
  rcases (neg_le_neg_iff.mp h2).lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.mpr (Or.inr ⟨h1, h⟩)).le
  · have : Multiplicative.toAdd x = Multiplicative.toAdd y := by
      apply ofLex.injective
      exact Prod.ext h1 h
    exact (Multiplicative.toAdd.injective this).le

theorem aux_eq_zero_lem_1901 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  constructor <;> rfl

theorem lt_of_derivation_lem_82 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {x y : F} (h : S.aux_sym_6643 x < S.aux_sym_6643 y) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hdy : S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
  by_cases hx : x = 0
  · subst hx
    simpa [zero_lt_iff] using hdy
  have h0x : S.aux_sym_6643 x ≠ 0 := S.aux_sym_6643.ne_zero_iff.mpr hx
  have h_step_15993 : S.aux_sym_6643 y ≠ 0 := S.aux_sym_6643.ne_zero_iff.mpr hy
  apply aux_lt_lem_389 ((S.w d).ne_zero_iff.mpr hx) hdy
  rw [S.size, S.size]
  by_contra hle'
  have hle := not_lt.mp hle'
  rcases hle.lt_or_eq with hlt | heq
  · exact absurd h (not_lt.mpr (aux_lt_lem_389 h_step_15993 h0x hlt).le)
  · exact absurd h (not_lt.mpr (aux_le_lem_1421 h_step_15993 h0x heq (by rw [S.aux_sym_4058, S.aux_sym_4058])))

theorem eq_of_valuation_lem_87 {F : Type} [Field F] (v : Valuation F Γ) {a b : F}
    (h : v (a + b) < v b) : v a = v b := by
  have := v.map_eq_of_sub_lt (y := a) (x := -b) (by rwa [sub_neg_eq_add, v.map_neg])
  rwa [v.map_neg] at this

theorem eq_of_derivation_lem_18 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem eq_of_valuation_derivation_lem_198 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) {U : Γ} (hU : U ≠ 0) (aux_sym_6589 : ∀ k, w (v k) = U)
    (a b : Fin 4) : aux_sym_5167.aux_sym_6426.pp D w v a b = w (aux_sym_165 D (v a / v b)) ^ 7 := by
  have hN : aux_sym_4 w v = U := by
    unfold aux_sym_4
    simp only [aux_sym_6589]
    exact Finset.sup_const Finset.univ_nonempty U
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [hN, map_mul, map_mul, map_pow, aux_sym_6589, aux_sym_6589, sq, mul_div_cancel_left₀ _ (mul_ne_zero hU hU)]

theorem lt_of_derivation_lem_95 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : AuxNs1802 u S q0 q) {τ : F} (hτ : derivationDef_35 u S τ) (d : S.Dir) (i : Fin 3)
    (hd : aux_sym_6 D (S.w d) (aux_sym_7863 i u) < aux_sym_2 D (S.w d) u) :
    0 < auxDef_12660 S τ d := by
  by_contra hk'
  have hk := not_lt.mp hk'
  simp only [auxDef_12660, max_le_iff] at hk
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨h_step_37854, hR, h_step_31128, hτ1⟩ := hτ
  have aux_sym_8036 : ∀ i, u i ≠ 0 := hu.ne
  set aux_sym_6643 := S.aux_sym_6643 with hw0
  set w := S.w d with hw
  set A := aux_sym_165 D (u 1 / u 3) with h_step_53407
  set B := aux_sym_165 D (u 2 / u 3) with h_step_18648
  set C := aux_sym_165 D (u 0 / u 3) with h_step_29206
  have hN : ∀ i, aux_sym_6643 (u i + u 3) < aux_sym_6643 (u 3) := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i => aux_sym_6643 (u i)
    have h3 : aux_sym_6643 (u 3) = aux_sym_6643 (u k) := eq_of_valuation_lem_87 aux_sym_6643 (by
      have := hO 3 k
      rwa [aux_sym_4, hk] at this)
    intro i
    have := hO i 3
    rwa [aux_sym_4, hk, ← h3] at this
  have aux_sym_6465 : ∀ i, w (u i) = w (u 3) := fun i =>
    eq_of_valuation_lem_87 w (lt_of_derivation_lem_82 S d (hN i))
  have hU : w (u 3) ≠ 0 := w.ne_zero_iff.mpr (aux_sym_8036 3)
  have hrel : u 0 * C + u 1 * A + u 2 * B = 0 := by
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
      have := hu.eq
      rwa [Fin.sum_univ_four] at this
    have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
    have h_step_44711 : ∀ i, D (u i) = aux_sym_165 D (u i) * u i := fun i => by
      unfold aux_sym_165
      rw [div_mul_cancel₀ _ (aux_sym_8036 i)]
    rw [h_step_53407, h_step_18648, h_step_29206, eq_of_derivation_lem_18 D (aux_sym_8036 0) (aux_sym_8036 3),
      eq_of_derivation_lem_18 D (aux_sym_8036 1) (aux_sym_8036 3), eq_of_derivation_lem_18 D (aux_sym_8036 2) (aux_sym_8036 3)]
    linear_combination hD - h_step_44711 0 - h_step_44711 1 - h_step_44711 2 - h_step_44711 3 - aux_sym_165 D (u 3) * hsum
  have hα : aux_sym_6643 A ≠ 0 := aux_sym_6643.ne_zero_iff.mpr h_step_37854
  have hτ2 : aux_sym_6643 (τ ^ 2 * A) = aux_sym_6643 A := by rw [map_mul, map_pow, h_step_31128, one_pow, one_mul]
  have hB0 : aux_sym_6643 B = aux_sym_6643 A := by
    rw [← hτ2]
    exact aux_sym_6643.map_eq_of_sub_lt (by rwa [hτ2])
  have hε : ∀ i, aux_sym_6643 ((u i + u 3) / u 3) < 1 := fun i => by
    rw [map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.mpr (aux_sym_6643.ne_zero_iff.mpr (aux_sym_8036 3)))).mpr (hN i)
  have aux_sym_6639 : A + B + C = (u 0 + u 3) / u 3 * C + (u 1 + u 3) / u 3 * A +
      (u 2 + u 3) / u 3 * B := by
    field_simp [aux_sym_8036 3]
    linear_combination -hrel
  have h_step_41736 : ∀ i X β, aux_sym_6643 X ≤ β → β ≠ 0 → aux_sym_6643 ((u i + u 3) / u 3 * X) < β := by
    intro i X β hX hβ
    rw [map_mul]
    calc aux_sym_6643 ((u i + u 3) / u 3) * aux_sym_6643 X ≤ aux_sym_6643 ((u i + u 3) / u 3) * β := mul_le_mul_right hX _
      _ < β := mul_lt_of_lt_one_left (zero_lt_iff.mpr hβ) (hε i)
  have h_step_43256 : ∀ β, aux_sym_6643 A ≤ β → aux_sym_6643 C ≤ β → aux_sym_6643 (A + B + C) < β := by
    intro β h_step_34401 h_step_51924
    have hβ : β ≠ 0 := ne_bot_of_le_ne_bot hα h_step_34401
    rw [aux_sym_6639]
    refine lt_of_le_of_lt (aux_sym_6643.map_add _ _) (max_lt (lt_of_le_of_lt (aux_sym_6643.map_add _ _)
      (max_lt (h_step_41736 0 C β h_step_51924 hβ) (h_step_41736 1 A β h_step_34401 hβ))) (h_step_41736 2 B β (hB0 ▸ h_step_34401) hβ))
  have aux_sym_9176 : aux_sym_6643 C ≤ aux_sym_6643 A := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 := h_step_43256 (aux_sym_6643 C) hlt.le le_rfl
    have h2 : aux_sym_6643 (A + B) < aux_sym_6643 C :=
      lt_of_le_of_lt (aux_sym_6643.map_add _ _) (max_lt hlt (hB0 ▸ hlt))
    have h3 : C = (A + B + C) - (A + B) := by ring
    have h4 := lt_of_le_of_lt (aux_sym_6643.map_sub (A + B + C) (A + B)) (max_lt h1 h2)
    rw [← h3] at h4
    exact lt_irrefl _ h4
  have h_step_52507 : aux_sym_6643 (C + (1 + τ ^ 2) * A) < aux_sym_6643 A := by
    have h3 : C + (1 + τ ^ 2) * A = (A + B + C) - (B - τ ^ 2 * A) := by ring
    rw [h3]
    exact lt_of_le_of_lt (aux_sym_6643.map_sub _ _) (max_lt (h_step_43256 _ le_rfl aux_sym_9176) hR)
  have h_step_3369 : w τ = 1 := by
    have h_step_8896 : τ ≠ 0 := by
      rintro rfl
      simp at h_step_31128
    apply le_antisymm
    · exact aux_le_lem_1421 (w.ne_zero_iff.mpr h_step_8896) one_ne_zero
        (by rw [hw, S.size, h_step_31128]) (by rw [aux_eq_zero_lem_1901.2]; omega)
    · exact aux_le_lem_1421 one_ne_zero (w.ne_zero_iff.mpr h_step_8896)
        (by rw [hw, S.size, h_step_31128]) (by rw [aux_eq_zero_lem_1901.2]; omega)
  have h_step_41561 : w (τ + 1) = 1 := by
    have hne1 : τ + 1 ≠ 0 := by
      intro h
      rw [h, map_zero] at hτ1
      exact zero_ne_one hτ1
    apply le_antisymm
    · calc w (τ + 1) ≤ max (w τ) (w 1) := w.map_add _ _
        _ = 1 := by rw [h_step_3369, map_one, max_self]
    · exact aux_le_lem_1421 one_ne_zero (w.ne_zero_iff.mpr hne1)
        (by rw [hw, S.size, hτ1]) (by rw [aux_eq_zero_lem_1901.2]; omega)
  have h_step_38452 : w 2 < 1 := by
    have h := lt_of_derivation_lem_82 S d (x := 2) (y := 1) (by simpa using S.small)
    rwa [map_one] at h
  have hsq : w (1 + τ ^ 2) = 1 := by
    have h4 : w ((τ + 1) ^ 2) = 1 := by rw [map_pow, h_step_41561, one_pow]
    rw [← h4]
    apply w.map_eq_of_sub_lt
    have h3 : 1 + τ ^ 2 - (τ + 1) ^ 2 = -(2 * τ) := by ring
    rw [h3, w.map_neg, map_mul, h_step_3369, mul_one, h4]
    exact h_step_38452
  have hM : w A ≠ 0 := w.ne_zero_iff.mpr h_step_37854
  have h_step_14542 : w B = w A := by
    have h5 : w (τ ^ 2 * A) = w A := by rw [map_mul, map_pow, h_step_3369, one_pow, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5]; exact lt_of_derivation_lem_82 S d hR)
  have h_step_41877 : w C = w A := by
    have h5 : w (-((1 + τ ^ 2) * A)) = w A := by rw [w.map_neg, map_mul, hsq, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5, sub_neg_eq_add]; exact lt_of_derivation_lem_82 S d h_step_52507)
  have hΔ : ∀ i, w (aux_sym_165 D (u i / u 3)) ≤ w A := by
    intro i
    fin_cases i
    · exact h_step_41877.le
    · exact le_rfl
    · exact h_step_14542.le
    · simp [aux_sym_165, div_self (aux_sym_8036 3)]
  have aux_sym_3246 : ∀ a b, w (aux_sym_165 D (u a / u b)) ≤ w A := by
    intro a b
    have aux_sym_10106 : aux_sym_165 D (u a / u b) = aux_sym_165 D (u a / u 3) - aux_sym_165 D (u b / u 3) := by
      rw [eq_of_derivation_lem_18 D (aux_sym_8036 a) (aux_sym_8036 b), eq_of_derivation_lem_18 D (aux_sym_8036 a) (aux_sym_8036 3),
        eq_of_derivation_lem_18 D (aux_sym_8036 b) (aux_sym_8036 3)]
      ring
    rw [aux_sym_10106]
    exact le_trans (w.map_sub _ _) (max_le (hΔ a) (hΔ b))
  have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ≤ w A ^ 7 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_198 D w u hU aux_sym_6465]
    exact pow_le_pow_left' (aux_sym_3246 _ _) 7
  have h_step_28093 : ∀ k, w (aux_sym_7863 i u k) = w (u 3) := fun k => aux_sym_6465 _
  have hnn : w A ^ 7 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_7863 i u) := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6
    rw [eq_of_valuation_derivation_lem_198 D w (aux_sym_7863 i u) hU h_step_28093, eq_of_valuation_derivation_lem_198 D w (aux_sym_7863 i u) hU h_step_28093]
    simp only [aux_sym_7863, Function.comp_apply]
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
    · have e2 : Equiv.swap (1 : Fin 4) (Fin.succ (0 : Fin 3)) 2 = 2 := by decide
      have aux_sym_7858 : Equiv.swap (1 : Fin 4) (Fin.succ (0 : Fin 3)) 3 = 3 := by decide
      simp only [e2, aux_sym_7858]
      exact le_max_of_le_right (pow_le_pow_left' h_step_14542.ge 7)
    · have e2 : Equiv.swap (1 : Fin 4) (Fin.succ (1 : Fin 3)) 2 = 1 := by decide
      have aux_sym_7858 : Equiv.swap (1 : Fin 4) (Fin.succ (1 : Fin 3)) 3 = 3 := by decide
      simp only [e2, aux_sym_7858]
      exact le_max_right _ _
    · have e0 : Equiv.swap (1 : Fin 4) (Fin.succ (2 : Fin 3)) 0 = 0 := by decide
      have e1 : Equiv.swap (1 : Fin 4) (Fin.succ (2 : Fin 3)) 1 = 3 := by decide
      simp only [e0, e1]
      exact le_max_of_le_left (pow_le_pow_left' h_step_41877.ge 7)
  exact absurd hd (not_lt.mpr (le_trans hep hnn))

theorem aux_eq_zero_lem_2143 : aux_sym_9748 (1 : Γ) = 0 ∧ aux_sym_6360 (1 : Γ) = 0 := by
  constructor <;> simp [aux_sym_9748, aux_sym_6360] <;> rfl

theorem aux_iff_lem_322 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 γ') :
    γ ≤ γ' ↔ aux_sym_9748 γ' ≤ aux_sym_9748 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem eq_zero_of_derivation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (τ : F) (hτ : S.aux_sym_6643 τ = 1) (hτ1 : S.aux_sym_6643 (τ + 1) = 1) (d : S.Dir) :
    (0 < aux_sym_9748 (S.w d τ) → aux_sym_9748 (S.w d (τ + 1)) = 0) ∧
    (aux_sym_9748 (S.w d τ) < 0 → aux_sym_9748 (S.w d (τ + 1)) = aux_sym_9748 (S.w d τ)) ∧
    (aux_sym_9748 (S.w d τ) = 0 → 0 ≤ aux_sym_9748 (S.w d (τ + 1))) := by
  obtain ⟨aux_sym_9003, -⟩ := aux_eq_zero_lem_2143
  have n0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have n1 : τ + 1 ≠ 0 := by
    intro h
    rw [h] at hτ1
    simp at hτ1
  have a0 : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).2 n0
  have a1 : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).2 n1
  have e1 : S.w d 1 = 1 := Valuation.map_one _
  have aux_sym_7933 : aux_sym_6360 (S.w d τ) = aux_sym_6360 1 := by rw [S.size, hτ]
  have l1 : aux_sym_6360 (S.w d (τ + 1)) = aux_sym_6360 1 := by rw [S.size, hτ1]
  have c0 := aux_iff_lem_322 a0 one_ne_zero aux_sym_7933
  have h_step_5013 := aux_iff_lem_322 one_ne_zero a0 aux_sym_7933.symm
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hlt : S.w d τ < S.w d 1 := by
      rw [e1]
      refine lt_of_le_of_ne (c0.2 (by omega)) (fun e => ?_)
      rw [e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_right _ hlt, e1, aux_sym_9003]
  · have hlt : S.w d 1 < S.w d τ := by
      rw [e1]
      refine lt_of_le_of_ne (h_step_5013.2 (by omega)) (fun e => ?_)
      rw [← e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_left _ hlt]
  · have hle : S.w d (τ + 1) ≤ 1 := Valuation.map_add_le _ (c0.2 (by omega)) e1.le
    have := (aux_iff_lem_322 a1 one_ne_zero l1).1 hle
    omega

theorem le_of_derivation_lem_75 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a τ : F) (hτ : S.aux_sym_6643 τ = 1) (hτ1 : S.aux_sym_6643 (τ + 1) = 1) (d : S.Dir) :
    98 * (aux_sym_9748 (S.w d a) + 2 * min 0 (aux_sym_9748 (S.w d τ))) + 56 * auxDef_12660 S τ d =
        98 * aux_sym_9748 (S.w d a) + 56 * aux_sym_9748 (S.w d τ) + 56 * aux_sym_9748 (S.w d (τ + 1)) -
          28 * max 0 (-aux_sym_9748 (S.w d τ)) ∧
      auxDef_12660 S τ d = aux_sym_9748 (S.w d τ) + aux_sym_9748 (S.w d (τ + 1)) + 3 * max 0 (-aux_sym_9748 (S.w d τ)) ∧
      0 ≤ auxDef_12660 S τ d := by
  obtain ⟨h1, h2, h3⟩ := eq_zero_of_derivation_lem_6 S τ hτ hτ1 d
  simp only [auxDef_12660]
  omega

theorem sum_eq_zero_of_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a τ : F) (hτ : S.aux_sym_6643 τ = 1) (hτ1 : S.aux_sym_6643 (τ + 1) = 1) :
    (Function.support fun d => 98 * (aux_sym_9748 (S.w d a) + 2 * min 0 (aux_sym_9748 (S.w d τ))) + 56 * auxDef_12660 S τ d).Finite ∧
    ∑ᶠ d, (98 * (aux_sym_9748 (S.w d a) + 2 * min 0 (aux_sym_9748 (S.w d τ))) + 56 * auxDef_12660 S τ d) ≤ 0 ∧
    (∑ᶠ d, (98 * (aux_sym_9748 (S.w d a) + 2 * min 0 (aux_sym_9748 (S.w d τ))) + 56 * auxDef_12660 S τ d) = 0 →
      ∀ d, auxDef_12660 S τ d = 0) := by
  have hT : ({d | aux_sym_9748 (S.w d a) ≠ 0} ∪ {d | aux_sym_9748 (S.w d τ) ≠ 0} ∪
      {d | aux_sym_9748 (S.w d (τ + 1)) ≠ 0}).Finite := ((S.fin a).union (S.fin τ)).union (S.fin _)
  have key := le_of_derivation_lem_75 S a τ hτ hτ1
  have out : ∀ d, d ∉ hT.toFinset → aux_sym_9748 (S.w d a) = 0 ∧ aux_sym_9748 (S.w d τ) = 0 ∧
      aux_sym_9748 (S.w d (τ + 1)) = 0 := by
    intro d hd
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  have sub : ∀ g : S.Dir → ℤ, (∀ d, aux_sym_9748 (S.w d a) = 0 → aux_sym_9748 (S.w d τ) = 0 →
      aux_sym_9748 (S.w d (τ + 1)) = 0 → g d = 0) → ∑ᶠ d, g d = ∑ d ∈ hT.toFinset, g d := by
    intro g hg
    refine finsum_eq_sum_of_support_subset g (fun d hd => ?_)
    by_contra hn
    obtain ⟨e1, e2, aux_sym_7858⟩ := out d hn
    exact hd (hg d e1 e2 aux_sym_7858)
  have aux_sym_6198 : ∑ d ∈ hT.toFinset, aux_sym_9748 (S.w d a) = 0 := by
    rw [← sub _ fun d h _ _ => h]
    exact S.sum a
  have st : ∑ d ∈ hT.toFinset, aux_sym_9748 (S.w d τ) = 0 := by
    rw [← sub _ fun d _ h _ => h]
    exact S.sum τ
  have aux_sym_1292 : ∑ d ∈ hT.toFinset, aux_sym_9748 (S.w d (τ + 1)) = 0 := by
    rw [← sub _ fun d _ _ h => h]
    exact S.sum (τ + 1)
  have hm : 0 ≤ ∑ d ∈ hT.toFinset, max 0 (-aux_sym_9748 (S.w d τ)) :=
    Finset.sum_nonneg fun d _ => le_max_left _ _
  have hf : ∑ᶠ d, (98 * (aux_sym_9748 (S.w d a) + 2 * min 0 (aux_sym_9748 (S.w d τ))) + 56 * auxDef_12660 S τ d) =
      -28 * ∑ d ∈ hT.toFinset, max 0 (-aux_sym_9748 (S.w d τ)) := by
    rw [sub]
    · rw [Finset.sum_congr rfl fun d _ => (key d).1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, aux_sym_6198, st, aux_sym_1292]
      ring
    · intro d h1 h2 h3
      have := key d
      omega
  have hk : ∑ d ∈ hT.toFinset, auxDef_12660 S τ d = 3 * ∑ d ∈ hT.toFinset, max 0 (-aux_sym_9748 (S.w d τ)) := by
    rw [Finset.sum_congr rfl fun d _ => (key d).2.1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, st, aux_sym_1292]
    ring
  refine ⟨?_, ?_, fun h0 d => ?_⟩
  · refine hT.subset fun d hd => ?_
    by_contra hn
    have hn' : d ∉ hT.toFinset := by simpa using hn
    obtain ⟨e1, e2, aux_sym_7858⟩ := out d hn'
    have := key d
    exact hd (by simp only; omega)
  · rw [hf]
    omega
  · by_cases hd : d ∈ hT.toFinset
    · have hs : ∑ d ∈ hT.toFinset, auxDef_12660 S τ d = 0 := by
        rw [hf] at h0
        omega
      exact (Finset.sum_eq_zero_iff_of_nonneg fun d _ => (key d).2.2).1 hs d hd
    · obtain ⟨e1, e2, aux_sym_7858⟩ := out d hd
      have := key d
      omega

end AuxNs4772

theorem AuxNs4772 : auxDef_3195 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF h_step_16022 aux_sym_5944 hO
  have hS : AuxNs4772.AuxNs1802 u S q0 q := ⟨hL, hu, hB, hF0, hF, h_step_16022, aux_sym_5944, hO⟩
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have hA := AuxNs4772.lt_of_derivation_lem_99 hS
  obtain ⟨hP, X, hX, hn⟩ := AuxNs4772.le_of_valuation_derivation_lem_344 D u S.aux_sym_6643 S.δ0 q0 hL hu h2 S.aux_sym_1668 hF0 hO
  have hC := AuxNs4772.le_of_valuation_derivation_lem_26 D u S.aux_sym_6643 S.δ0 q0 hL hu h2 S.aux_sym_1668 hF0 hO
  obtain ⟨aux_sym_5952, hH⟩ := AuxNs4772.le_of_valuation_lem_224 S.aux_sym_6643 _ X _ _ _ _ hP hX hn hC hA
  have hτ := AuxNs4772.of_derivation_lem_184 hS X hX hH
  obtain ⟨hfin, hsum, aux_sym_6647⟩ := AuxNs4772.sum_eq_zero_of_derivation_lem_2 S (aux_sym_165 D (u 1 / u 3)) (X / aux_sym_165 D (u 1 / u 3))
    hτ.2.2.1 hτ.2.2.2
  have aux_sym_6142 : ∀ d, 0 ≤ AuxNs4772.auxDef_12660 S (X / aux_sym_165 D (u 1 / u 3)) d :=
    fun d => le_max_of_le_left (le_max_left _ _)
  have h_step_44231 : ∀ d, AuxNs336 u S d ≤ 98 * (aux_sym_9748 (S.w d (aux_sym_165 D (u 1 / u 3))) +
      2 * min 0 (aux_sym_9748 (S.w d (X / aux_sym_165 D (u 1 / u 3))))) +
      56 * AuxNs4772.auxDef_12660 S (X / aux_sym_165 D (u 1 / u 3)) d := by
    intro d
    have e := AuxNs4772.eq_of_derivation_lem_53 hS hτ d
    have k := aux_sym_6142 d
    by_cases hz : auxDef_5698 D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      fin_cases i
      · have := AuxNs4772.le_of_derivation_lem_36 hS hτ aux_sym_5952 d hi
        omega
      · have := AuxNs4772.le_of_derivation_lem_40 hS hτ aux_sym_5952 d hi
        omega
      · have := AuxNs4772.AuxNs2913 hS hτ aux_sym_5952 d hi
        omega
    · have := AuxNs4772.le_of_derivation_lem_60 hS aux_sym_5952 d hz
      omega
  refine ⟨⟨_, hfin, h_step_44231, hsum⟩, fun aux_sym_10493 d hz => ?_⟩
  have aux_sym_706 : ∀ d, 0 ≤ 98 * (aux_sym_9748 (S.w d (aux_sym_165 D (u 1 / u 3))) +
      2 * min 0 (aux_sym_9748 (S.w d (X / aux_sym_165 D (u 1 / u 3))))) +
      56 * AuxNs4772.auxDef_12660 S (X / aux_sym_165 D (u 1 / u 3)) d :=
    fun d => (aux_sym_10493 d) ▸ h_step_44231 d
  have h0 := aux_sym_6647 (le_antisymm hsum (finsum_nonneg aux_sym_706)) d
  obtain ⟨i, hi⟩ := hz
  have := AuxNs4772.lt_of_derivation_lem_95 hS hτ d i hi
  omega

end aux_sym_5167.aux_sym_6426
