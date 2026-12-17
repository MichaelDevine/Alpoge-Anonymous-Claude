import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical


namespace ValuationDerivationNs4

theorem ne_zero_of_valuation_lem {F : Type} [Field F] (w : Valuation F Γ)
    (v : Fin 4 → F) (aux_sym_6589 : ∀ k, v k ≠ 0) : aux_sym_4 w v ≠ 0 := by
  have hle : w (v 0) ≤ aux_sym_4 w v :=
    Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 0)
  intro h0
  rw [h0] at hle
  exact (w.ne_zero_iff.mpr (aux_sym_6589 0)) (le_antisymm hle zero_le)

theorem ne_zero_of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4)
    (hi : v i ≠ 0) (hj : v j ≠ 0) (hD : D (v i / v j) ≠ 0) (hn : aux_sym_4 w v ≠ 0) :
    aux_sym_2 D w v ≠ 0 := by
  have hom : aux_sym_165 D (v i / v j) ≠ 0 := div_ne_zero hD (div_ne_zero hi hj)
  have hp : pp D w v i j ≠ 0 :=
    div_ne_zero (w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hi hj) (pow_ne_zero _ hom)))
      (pow_ne_zero _ hn)
  have hle : pp D w v i j ≤ aux_sym_2 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) hle)

theorem ne_zero_of_valuation_derivation_lem_41 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (aux_sym_6589 : ∀ k, v k ≠ 0) (aux_sym_3145 : v 0 + v 1 ≠ 0) (he : aux_sym_2 D w v ≠ 0) : aux_sym_5278 D w δ v ≠ 0 := by
  have hn := ne_zero_of_valuation_lem w v aux_sym_6589
  have hpos : ∀ k, 0 < w (v k) := fun k => zero_lt_iff.mpr (w.ne_zero_iff.mpr (aux_sym_6589 k))
  have hm : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≠ 0 :=
    ne_of_gt (lt_min (lt_of_lt_of_le (hpos 0) (le_max_left _ _))
      (lt_of_lt_of_le (hpos 2) (le_max_left _ _)))
  have aux_sym_9897 : aux_sym_43 w v ≠ 0 := div_ne_zero hm hn
  have hB : ((w (v 0 + v 1) / aux_sym_4 w v) ^ 7 * aux_sym_2 D w v ^ 2 / aux_sym_43 w v ^ 5) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
      (w.ne_zero_iff.mpr aux_sym_3145) hn)) (pow_ne_zero _ he)) (pow_ne_zero _ aux_sym_9897))
  have hle : ((w (v 0 + v 1) / aux_sym_4 w v) ^ 7 * aux_sym_2 D w v ^ 2 / aux_sym_43 w v ^ 5) ^ 7 ≤ aux_sym_5278 D w δ v :=
    le_max_of_le_left (le_max_right _ _)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hB) hle)

theorem ne_zero_of_valuation_derivation_lem_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : aux_sym_9970 D u)
    (hB : ∀ i j : Fin 3, aux_sym_6 D w (aux_sym_7863 i u) < aux_sym_2 D w u → aux_sym_6 D w (aux_sym_7863 j u) < aux_sym_2 D w u → i = j) :
    aux_sym_5734 D w δ u ≠ 0 ∧ (aux_sym_6 D w u < aux_sym_2 D w u → aux_sym_5734 D w δ u = aux_sym_5278 D w δ u) := by
  obtain ⟨i, j, hij⟩ := hu.aux_sym_8187
  have aux_sym_8036 := hu.ne
  have hu0 := ne_zero_of_valuation_lem w u aux_sym_8036
  have hep : aux_sym_2 D w u ≠ 0 := ne_zero_of_valuation_derivation_lem_3 D w u i j (aux_sym_8036 i) (aux_sym_8036 j) hij hu0
  have t0 : aux_sym_7863 0 u = u := by
    funext k
    simp [aux_sym_7863]
  refine ⟨?_, ?_⟩
  · unfold aux_sym_5734
    split_ifs with hz
    · set c := hz.choose
      set σ := Equiv.swap (1 : Fin 4) c.succ
      have hσ : ∀ k, aux_sym_7863 c u (σ k) = u k := by
        intro k
        simp [aux_sym_7863, σ]
      have aux_sym_6589 : ∀ k, aux_sym_7863 c u k ≠ 0 := fun k => by
        simp only [aux_sym_7863, Function.comp_apply]
        exact aux_sym_8036 _
      have h0 : aux_sym_7863 c u 0 = u 0 := by
        simp only [aux_sym_7863, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero c).symm]
      have h1 : aux_sym_7863 c u 1 = u c.succ := by
        simp only [aux_sym_7863, Function.comp_apply, Equiv.swap_apply_left]
      have aux_sym_3145 : aux_sym_7863 c u 0 + aux_sym_7863 c u 1 ≠ 0 := by
        rw [h0, h1]
        exact hu.off 0 c.succ (Fin.succ_ne_zero c).symm
      have aux_sym_398 : aux_sym_2 D w (aux_sym_7863 c u) ≠ 0 := by
        apply ne_zero_of_valuation_derivation_lem_3 D w (aux_sym_7863 c u) (σ i) (σ j) (aux_sym_6589 _) (aux_sym_6589 _)
        · rw [hσ, hσ]
          exact hij
        · exact ne_zero_of_valuation_lem w _ aux_sym_6589
      exact ne_zero_of_valuation_derivation_lem_41 D w δ (aux_sym_7863 c u) aux_sym_6589 aux_sym_3145 aux_sym_398
    · exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hep) (le_max_left _ _)))
  · intro hn
    have aux_sym_1930 : aux_sym_6 D w (aux_sym_7863 0 u) < aux_sym_2 D w u := by
      rw [t0]
      exact hn
    have hz : auxDef_5698 D w u := ⟨0, aux_sym_1930⟩
    have hc : hz.choose = 0 := hB _ _ hz.choose_spec aux_sym_1930
    unfold aux_sym_5734
    split_ifs
    rw [hc, t0]

theorem eq_of_derivation_lem_338 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g / h) = aux_sym_165 D g - aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem eq_of_valuation_lem_80 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  conv_rhs => rw [← Finset.map_univ_equiv σ, Finset.sup_map]
  rfl

theorem eq_of_valuation_derivation_lem_161 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [eq_of_valuation_lem_80]
  rfl

theorem eq_of_valuation_derivation_lem_166 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4)
    (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pp D w u i j = w (u i * u j * (aux_sym_165 D (u i) - aux_sym_165 D (u j)) ^ 7) / aux_sym_4 w u ^ 2 := by
  unfold pp
  rw [eq_of_derivation_lem_338 D _ _ hi hj]

theorem eq_of_valuation_derivation_lem_325 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  by_cases hi : u i = 0
  · simp [pp, hi]
  by_cases hj : u j = 0
  · simp [pp, hj]
  rw [eq_of_valuation_derivation_lem_166 D w u i j hi hj, eq_of_valuation_derivation_lem_166 D w u j i hj hi]
  congr 1
  rw [show u j * u i * (aux_sym_165 D (u j) - aux_sym_165 D (u i)) ^ 7 =
    -(u i * u j * (aux_sym_165 D (u i) - aux_sym_165 D (u j)) ^ 7) by ring, Valuation.map_neg]

theorem eq_zero_of_valuation_derivation_lem_18 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    pp D w u i i = 0 := by
  by_cases hi : u i = 0
  · simp [pp, hi]
  · simp [pp, aux_sym_165, div_self hi]

theorem aux_lem_14520 (aux_sym_5737 aux_sym_4170 aux_sym_10278 aux_sym_6529 h_step_10718 h_step_28513 h_step_29062 aux_sym_10586 h_step_23632 : Γ)
    (h0 : aux_sym_5737 ≠ 0) (h3 : aux_sym_6529 ≠ 0)
    (t1 : h_step_29062 ≤ max h_step_10718 aux_sym_10586) (t2 : h_step_29062 ≤ max h_step_28513 h_step_23632)
    (aux_sym_7098 : aux_sym_5737 * h_step_29062 ≤ max (aux_sym_4170 * aux_sym_10586) (aux_sym_10278 * h_step_23632)) (s0 : aux_sym_6529 * h_step_29062 ≤ max (aux_sym_4170 * h_step_10718) (aux_sym_10278 * h_step_28513))
    (aux_sym_3145 : aux_sym_5737 * aux_sym_4170 * h_step_10718 ^ 7 < aux_sym_5737 * aux_sym_6529 * h_step_29062 ^ 7) (h_step_32407 : aux_sym_5737 * aux_sym_10278 * h_step_28513 ^ 7 < aux_sym_5737 * aux_sym_6529 * h_step_29062 ^ 7)
    (h13 : aux_sym_4170 * aux_sym_6529 * aux_sym_10586 ^ 7 < aux_sym_5737 * aux_sym_6529 * h_step_29062 ^ 7) (h23 : aux_sym_10278 * aux_sym_6529 * h_step_23632 ^ 7 < aux_sym_5737 * aux_sym_6529 * h_step_29062 ^ 7) :
    False := by
  have p0 : 0 < aux_sym_5737 ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ h0)
  have aux_sym_838 : 0 < aux_sym_6529 ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ h3)
  have e1 : aux_sym_4170 < aux_sym_6529 ∨ aux_sym_4170 < aux_sym_5737 := by
    rcases le_max_iff.mp t1 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd aux_sym_3145 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h13 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e2 : aux_sym_10278 < aux_sym_6529 ∨ aux_sym_10278 < aux_sym_5737 := by
    rcases le_max_iff.mp t2 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd h_step_32407 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h23 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e0 : aux_sym_5737 < aux_sym_4170 ∨ aux_sym_5737 < aux_sym_10278 := by
    rcases le_max_iff.mp aux_sym_7098 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd h13 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc aux_sym_5737 ^ 6 * (aux_sym_5737 * aux_sym_6529 * h_step_29062 ^ 7) = aux_sym_6529 * (aux_sym_5737 * h_step_29062) ^ 7 := by
            rw [mul_pow, pow_succ aux_sym_5737 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ aux_sym_6529 * (aux_sym_4170 * aux_sym_10586) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = aux_sym_4170 ^ 6 * (aux_sym_4170 * aux_sym_6529 * aux_sym_10586 ^ 7) := by
            rw [mul_pow, pow_succ aux_sym_4170 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ aux_sym_5737 ^ 6 * (aux_sym_4170 * aux_sym_6529 * aux_sym_10586 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd h23 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc aux_sym_5737 ^ 6 * (aux_sym_5737 * aux_sym_6529 * h_step_29062 ^ 7) = aux_sym_6529 * (aux_sym_5737 * h_step_29062) ^ 7 := by
            rw [mul_pow, pow_succ aux_sym_5737 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ aux_sym_6529 * (aux_sym_10278 * h_step_23632) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = aux_sym_10278 ^ 6 * (aux_sym_10278 * aux_sym_6529 * h_step_23632 ^ 7) := by
            rw [mul_pow, pow_succ aux_sym_10278 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ aux_sym_5737 ^ 6 * (aux_sym_10278 * aux_sym_6529 * h_step_23632 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  have aux_sym_7858 : aux_sym_6529 < aux_sym_4170 ∨ aux_sym_6529 < aux_sym_10278 := by
    rcases le_max_iff.mp s0 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd aux_sym_3145 (not_lt.mpr ((mul_le_mul_iff_right₀ aux_sym_838).mp ?_))
      calc aux_sym_6529 ^ 6 * (aux_sym_5737 * aux_sym_6529 * h_step_29062 ^ 7) = aux_sym_5737 * (aux_sym_6529 * h_step_29062) ^ 7 := by
            rw [mul_pow, pow_succ aux_sym_6529 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ aux_sym_5737 * (aux_sym_4170 * h_step_10718) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = aux_sym_4170 ^ 6 * (aux_sym_5737 * aux_sym_4170 * h_step_10718 ^ 7) := by
            rw [mul_pow, pow_succ aux_sym_4170 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ aux_sym_6529 ^ 6 * (aux_sym_5737 * aux_sym_4170 * h_step_10718 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd h_step_32407 (not_lt.mpr ((mul_le_mul_iff_right₀ aux_sym_838).mp ?_))
      calc aux_sym_6529 ^ 6 * (aux_sym_5737 * aux_sym_6529 * h_step_29062 ^ 7) = aux_sym_5737 * (aux_sym_6529 * h_step_29062) ^ 7 := by
            rw [mul_pow, pow_succ aux_sym_6529 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ aux_sym_5737 * (aux_sym_10278 * h_step_28513) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = aux_sym_10278 ^ 6 * (aux_sym_5737 * aux_sym_10278 * h_step_28513 ^ 7) := by
            rw [mul_pow, pow_succ aux_sym_10278 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ aux_sym_6529 ^ 6 * (aux_sym_5737 * aux_sym_10278 * h_step_28513 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  rcases e0 with a | a <;> rcases e1 with b | b <;> rcases e2 with c | c <;>
    rcases aux_sym_7858 with d | d <;> order

theorem eq_of_valuation_derivation_lem_94 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (k : Fin 3) :
    aux_sym_6 D w (aux_sym_7863 k u) = max (pp D w u (swap 1 k.succ 0) (swap 1 k.succ 1))
      (pp D w u (swap 1 k.succ 2) (swap 1 k.succ 3)) := by
  unfold aux_sym_6 aux_sym_7863
  rw [eq_of_valuation_derivation_lem_161, eq_of_valuation_derivation_lem_161]

theorem of_valuation_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (a b c d : Fin 4)
    (h1 : pp D w u a b < pp D w u a d) (h2 : pp D w u a c < pp D w u a d)
    (h3 : pp D w u b d < pp D w u a d) (h4 : pp D w u c d < pp D w u a d)
    (hs : u a + u b + u c + u d = 0) : False := by
  have aux_sym_8036 := hu.ne
  have hN : 0 < aux_sym_4 w u ^ 2 := by
    refine zero_lt_iff.mpr (pow_ne_zero _ fun h => aux_sym_8036 a ?_)
    have hle : w (u a) ≤ aux_sym_4 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ a)
    rw [h] at hle
    exact (Valuation.zero_iff w).mp (le_antisymm hle zero_le)
  have q : ∀ i j, pp D w u i j =
      w (u i) * w (u j) * w (aux_sym_165 D (u i) - aux_sym_165 D (u j)) ^ 7 / aux_sym_4 w u ^ 2 := fun i j => by
    rw [eq_of_valuation_derivation_lem_166 D w u i j (aux_sym_8036 i) (aux_sym_8036 j)]
    simp only [map_mul, map_pow]
  rw [q, q, div_lt_div_iff_of_pos_right hN] at h1 h2 h3 h4
  have hx : ∀ i, D (u i) = u i * aux_sym_165 D (u i) := fun i => by
    unfold aux_sym_165
    field_simp [aux_sym_8036 i]
  have hD : u a * aux_sym_165 D (u a) + u b * aux_sym_165 D (u b) + u c * aux_sym_165 D (u c) + u d * aux_sym_165 D (u d) = 0 := by
    rw [← hx, ← hx, ← hx, ← hx, ← map_add, ← map_add, ← map_add, hs, map_zero]
  have t1 : w (aux_sym_165 D (u a) - aux_sym_165 D (u d)) ≤
      max (w (aux_sym_165 D (u a) - aux_sym_165 D (u b))) (w (aux_sym_165 D (u b) - aux_sym_165 D (u d))) := by
    rw [show aux_sym_165 D (u a) - aux_sym_165 D (u d) = (aux_sym_165 D (u a) - aux_sym_165 D (u b)) + (aux_sym_165 D (u b) - aux_sym_165 D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have t2 : w (aux_sym_165 D (u a) - aux_sym_165 D (u d)) ≤
      max (w (aux_sym_165 D (u a) - aux_sym_165 D (u c))) (w (aux_sym_165 D (u c) - aux_sym_165 D (u d))) := by
    rw [show aux_sym_165 D (u a) - aux_sym_165 D (u d) = (aux_sym_165 D (u a) - aux_sym_165 D (u c)) + (aux_sym_165 D (u c) - aux_sym_165 D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have aux_sym_7098 : w (u a) * w (aux_sym_165 D (u a) - aux_sym_165 D (u d)) ≤
      max (w (u b) * w (aux_sym_165 D (u b) - aux_sym_165 D (u d))) (w (u c) * w (aux_sym_165 D (u c) - aux_sym_165 D (u d))) := by
    have e : u a * (aux_sym_165 D (u a) - aux_sym_165 D (u d)) =
        -(u b * (aux_sym_165 D (u b) - aux_sym_165 D (u d))) + -(u c * (aux_sym_165 D (u c) - aux_sym_165 D (u d))) := by
      linear_combination hD - aux_sym_165 D (u d) * hs
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  have s0 : w (u d) * w (aux_sym_165 D (u a) - aux_sym_165 D (u d)) ≤
      max (w (u b) * w (aux_sym_165 D (u a) - aux_sym_165 D (u b))) (w (u c) * w (aux_sym_165 D (u a) - aux_sym_165 D (u c))) := by
    have e : u d * (aux_sym_165 D (u a) - aux_sym_165 D (u d)) =
        -(u b * (aux_sym_165 D (u a) - aux_sym_165 D (u b))) + -(u c * (aux_sym_165 D (u a) - aux_sym_165 D (u c))) := by
      linear_combination aux_sym_165 D (u a) * hs - hD
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  exact aux_lem_14520 (w (u a)) (w (u b)) (w (u c)) (w (u d)) _ _ _ _ _
    ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 a)) ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 d))
    t1 t2 aux_sym_7098 s0 h1 h2 h3 h4

theorem of_valuation_derivation_lem_84 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (a b c d : Fin 4)
    (aux_sym_3246 : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d) (hs : u a + u b + u c + u d = 0)
    (c1 c2 : Fin 4) (h1 : pp D w u a c < pp D w u c1 c2) (h2 : pp D w u a d < pp D w u c1 c2)
    (h3 : pp D w u b c < pp D w u c1 c2) (h4 : pp D w u b d < pp D w u c1 c2) : False := by
  rcases aux_sym_3246 c1 with e | e | e | e <;> rcases aux_sym_3246 c2 with e' | e' | e' | e' <;>
    rw [e, e'] at h1 h2 h3 h4 <;>
    first
      | (rw [eq_zero_of_valuation_derivation_lem_18] at h1; exact absurd h1 (not_lt.mpr zero_le))
      | exact absurd h1 (lt_irrefl _)
      | exact absurd h2 (lt_irrefl _)
      | exact absurd h3 (lt_irrefl _)
      | exact absurd h4 (lt_irrefl _)
      | exact absurd h1 (by rw [eq_of_valuation_derivation_lem_325 D w u]; exact lt_irrefl _)
      | exact absurd h2 (by rw [eq_of_valuation_derivation_lem_325 D w u]; exact lt_irrefl _)
      | exact absurd h3 (by rw [eq_of_valuation_derivation_lem_325 D w u]; exact lt_irrefl _)
      | exact absurd h4 (by rw [eq_of_valuation_derivation_lem_325 D w u]; exact lt_irrefl _)
      | exact of_valuation_derivation_lem_2 D w u hu a c d b h1 h2 (by rw [eq_of_valuation_derivation_lem_325 D w u c b]; exact h3)
          (by rw [eq_of_valuation_derivation_lem_325 D w u d b]; exact h4) (by linear_combination hs)
      | exact of_valuation_derivation_lem_2 D w u hu b c d a h3 h4 (by rw [eq_of_valuation_derivation_lem_325 D w u c a]; exact h1)
          (by rw [eq_of_valuation_derivation_lem_325 D w u d a]; exact h2) (by linear_combination hs)
      | exact of_valuation_derivation_lem_2 D w u hu c a b d (by rw [eq_of_valuation_derivation_lem_325 D w u c a]; exact h1)
          (by rw [eq_of_valuation_derivation_lem_325 D w u c b]; exact h3) h2 h4 (by linear_combination hs)
      | exact of_valuation_derivation_lem_2 D w u hu d a b c (by rw [eq_of_valuation_derivation_lem_325 D w u d a]; exact h2)
          (by rw [eq_of_valuation_derivation_lem_325 D w u d b]; exact h4) h1 h3 (by linear_combination hs)

theorem eq_of_valuation_derivation_lem_156 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (i j : Fin 3)
    (hi : aux_sym_6 D w (aux_sym_7863 i u) < aux_sym_2 D w u) (hj : aux_sym_6 D w (aux_sym_7863 j u) < aux_sym_2 D w u) : i = j := by
  by_contra hij
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep : aux_sym_2 D w u = pp D w u c.1 c.2 := hc
  rw [hep, eq_of_valuation_derivation_lem_94, max_lt_iff] at hi hj
  obtain ⟨hi1, aux_sym_3241⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [Equiv.swap_apply_def] at hi1 aux_sym_3241 hj1 hj2
  · exact of_valuation_derivation_lem_84 D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [eq_of_valuation_derivation_lem_325 D w u 3 2]; exact aux_sym_3241)
      (by rw [eq_of_valuation_derivation_lem_325 D w u 3 1]; exact hj2)
  · exact of_valuation_derivation_lem_84 D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      hj2
      aux_sym_3241
  · exact of_valuation_derivation_lem_84 D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [eq_of_valuation_derivation_lem_325 D w u 3 2]; exact hj2)
      (by rw [eq_of_valuation_derivation_lem_325 D w u 3 1]; exact aux_sym_3241)
  · exact of_valuation_derivation_lem_84 D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [eq_of_valuation_derivation_lem_325 D w u 1 2]; exact hj2)
      aux_sym_3241
  · exact of_valuation_derivation_lem_84 D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      aux_sym_3241
      hj2
  · exact of_valuation_derivation_lem_84 D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [eq_of_valuation_derivation_lem_325 D w u 1 2]; exact aux_sym_3241)
      hj2

theorem eq_of_derivation_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
  by_cases hg : g = 0
  · simp [aux_sym_165, hg]
  · unfold aux_sym_165
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem eq_of_valuation_derivation_lem_274 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    aux_sym_5167.aux_sym_6426.pp D w u i j = aux_sym_5167.aux_sym_6426.pp D w u j i := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], eq_of_derivation_lem_8, neg_pow,
    show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg, mul_comm (u j)]

theorem eq_of_valuation_lem_187 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : aux_sym_5167.AuxNs3564.aux_sym_4 w (u ∘ σ) = aux_sym_5167.AuxNs3564.aux_sym_4 w u := by
  unfold aux_sym_5167.AuxNs3564.aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem eq_of_valuation_derivation_lem_284 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : aux_sym_5167.aux_sym_6426.pp D w (u ∘ σ) i j = aux_sym_5167.aux_sym_6426.pp D w u (σ i) (σ j) := by
  unfold aux_sym_5167.aux_sym_6426.pp
  rw [eq_of_valuation_lem_187]
  rfl

theorem eq_of_valuation_derivation_lem_153 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w (u ∘ σ) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w u := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  simp only [eq_of_valuation_derivation_lem_284]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_5167.aux_sym_6426.pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

def auxDef_13414 (a b c d a' b' c' d' : Fin 4) : Prop :=
  (((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) ∧ ((c = c' ∧ d = d') ∨ (c = d' ∧ d = c'))) ∨
  (((a = c' ∧ b = d') ∨ (a = d' ∧ b = c')) ∧ ((c = a' ∧ d = b') ∨ (c = b' ∧ d = a')))

theorem of_valuation_derivation_lem_94 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (a b c d a' b' c' d' : Fin 4)
    (h : auxDef_13414 a b c d a' b' c' d') :
    max (aux_sym_5167.aux_sym_6426.pp D w u a b) (aux_sym_5167.aux_sym_6426.pp D w u c d) =
      max (aux_sym_5167.aux_sym_6426.pp D w u a' b') (aux_sym_5167.aux_sym_6426.pp D w u c' d') := by
  rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [eq_of_valuation_derivation_lem_274 D w u, max_comm]

theorem aux_ne_lem_115 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ i : Fin 3, ∃ j : Fin 3, auxDef_13414
      (![a, b, c, d] (Equiv.swap 1 i.succ 0)) (![a, b, c, d] (Equiv.swap 1 i.succ 1))
      (![a, b, c, d] (Equiv.swap 1 i.succ 2)) (![a, b, c, d] (Equiv.swap 1 i.succ 3))
      (Equiv.swap 1 j.succ 0) (Equiv.swap 1 j.succ 1) (Equiv.swap 1 j.succ 2)
      (Equiv.swap 1 j.succ 3) := by
  unfold auxDef_13414
  decide

theorem exists_of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i : Fin 3) : ∃ j : Fin 3,
      aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_5167.AuxNs3564.aux_sym_7863 i (u ∘ σ)) =
        aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_5167.AuxNs3564.aux_sym_7863 j u) := by
  have hf : (σ : Fin 4 → Fin 4) = ![σ 0, σ 1, σ 2, σ 3] := by
    funext k
    fin_cases k <;> rfl
  have hd : ∀ k l : Fin 4, k ≠ l → σ k ≠ σ l := fun k l h => σ.injective.ne h
  obtain ⟨j, hj⟩ := aux_ne_lem_115 (σ 0) (σ 1) (σ 2) (σ 3) (hd 0 1 (by decide))
    (hd 0 2 (by decide)) (hd 0 3 (by decide)) (hd 1 2 (by decide)) (hd 1 3 (by decide))
    (hd 2 3 (by decide)) i
  refine ⟨j, ?_⟩
  rw [← hf] at hj
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6 aux_sym_5167.AuxNs3564.aux_sym_7863
  rw [eq_of_valuation_derivation_lem_284 D w (u ∘ σ) (Equiv.swap 1 i.succ) 0 1,
    eq_of_valuation_derivation_lem_284 D w (u ∘ σ) (Equiv.swap 1 i.succ) 2 3, eq_of_valuation_derivation_lem_284 D w u σ,
    eq_of_valuation_derivation_lem_284 D w u σ, eq_of_valuation_derivation_lem_284 D w u (Equiv.swap 1 j.succ) 0 1,
    eq_of_valuation_derivation_lem_284 D w u (Equiv.swap 1 j.succ) 2 3]
  exact of_valuation_derivation_lem_94 D w u _ _ _ _ _ _ _ _ hj

theorem iff_of_valuation_derivation_lem_10 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u ∧ (auxDef_5698 D w (u ∘ σ) ↔ auxDef_5698 D w u) ∧ (aux_sym_9970 D u → aux_sym_9970 D (u ∘ σ)) := by
  refine ⟨eq_of_valuation_derivation_lem_153 D w u σ, ?_, ?_⟩
  · constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := exists_of_valuation_derivation_lem_3 D w u σ i
      refine ⟨j, ?_⟩
      rw [← hj, ← eq_of_valuation_derivation_lem_153 D w u σ]
      exact hi
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := exists_of_valuation_derivation_lem_3 D w (u ∘ σ) σ⁻¹ i
      have h_step_14939 : (u ∘ σ) ∘ ⇑σ⁻¹ = u := by
        funext k
        simp
      rw [h_step_14939] at hj
      refine ⟨j, ?_⟩
      rw [← hj, eq_of_valuation_derivation_lem_153 D w u σ]
      exact hi
  · intro hu
    refine ⟨?_, fun i => hu.ne (σ i), fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij), ?_⟩
    · rw [← hu.eq]
      exact Equiv.sum_comp σ u
    · obtain ⟨i, j, h⟩ := hu.aux_sym_8187
      exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem eq_of_derivation_lem_31 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * aux_sym_165 D h - δ h / h * aux_sym_165 D g := by
  unfold symbol aux_sym_165
  field_simp

theorem eq_of_derivation_lem_416 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem le_of_valuation_lem_85 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have key : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hw0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h

theorem le_of_valuation_lem_103 {F : Type} [Field F] (w : Valuation F Γ) (e : F) (he : w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])


theorem le_of_valuation_derivation_lem_199 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (a b c : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (aux_sym_4775 D δ (a / c) (b / c) - aux_sym_4775 D δ (b / a) (c / a)) ≤
      max (w (aux_sym_165 D (a / b))) (max (w (aux_sym_165 D (b / c))) (w (aux_sym_165 D (c / a)))) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have E : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 :=
    fun g h hg hh => le_of_valuation_lem_85 w δ hap g h hg hh
  have e1 := E (a / c) c (div_ne_zero ha hc) hc
  have e2 := E (b / c) c (div_ne_zero hb hc) hc
  have aux_sym_7858 := E (b / a) a (div_ne_zero hb ha) ha
  have aux_sym_755 := E (c / a) a (div_ne_zero hc ha) ha
  have aux_sym_1323 : a / c * c = a := by field_simp
  have aux_sym_1492 : b / c * c = b := by field_simp
  have aux_sym_4257 : b / a * a = b := by field_simp
  have aux_sym_9620 : c / a * a = c := by field_simp
  rw [aux_sym_1323] at e1
  rw [aux_sym_1492] at e2
  rw [aux_sym_4257] at aux_sym_7858
  rw [aux_sym_9620] at aux_sym_755
  obtain ⟨aux_sym_10280, aux_sym_4735, e1⟩ : ∃ x, x = δ a / a - δ (a / c) / (a / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e1⟩
  obtain ⟨E2, aux_sym_2947, e2⟩ : ∃ x, x = δ b / b - δ (b / c) / (b / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e2⟩
  obtain ⟨aux_sym_2639, aux_sym_3652, aux_sym_7858⟩ : ∃ x, x = δ b / b - δ (b / a) / (b / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, aux_sym_7858⟩
  obtain ⟨aux_sym_6929, aux_sym_4384, aux_sym_755⟩ : ∃ x, x = δ c / c - δ (c / a) / (c / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, aux_sym_755⟩
  have key : aux_sym_4775 D δ (a / c) (b / c) - aux_sym_4775 D δ (b / a) (c / a) =
      -aux_sym_10280 / 2 * aux_sym_165 D (b / c) + (aux_sym_2639 - E2) / 2 * aux_sym_165 D (c / a) + aux_sym_6929 / 2 * aux_sym_165 D (a / b) := by
    unfold aux_sym_4775
    rw [eq_of_derivation_lem_31 D δ _ _ (div_ne_zero ha hc) (div_ne_zero hb hc),
      eq_of_derivation_lem_31 D δ _ _ (div_ne_zero hb ha) (div_ne_zero hc ha),
      eq_of_derivation_lem_416 D a c ha hc, eq_of_derivation_lem_416 D b c hb hc,
      eq_of_derivation_lem_416 D b a hb ha, eq_of_derivation_lem_416 D c a hc ha,
      eq_of_derivation_lem_416 D a b ha hb, aux_sym_4735, aux_sym_2947, aux_sym_3652, aux_sym_4384]
    ring
  have hb1 : w (-aux_sym_10280 / 2) ≤ 1 := by
    rw [neg_div, Valuation.map_neg]
    exact le_of_valuation_lem_103 w aux_sym_10280 e1
  have hb2 : w ((aux_sym_2639 - E2) / 2) ≤ 1 :=
    le_of_valuation_lem_103 w _ ((Valuation.map_sub w _ _).trans (max_le aux_sym_7858 e2))
  have h_step_52102 : w (aux_sym_6929 / 2) ≤ 1 := le_of_valuation_lem_103 w aux_sym_6929 aux_sym_755
  rw [key]
  refine (Valuation.map_add w _ _).trans
    (max_le ((Valuation.map_add w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb1).trans (le_max_of_le_right (le_max_left _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb2).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' h_step_52102).trans (le_max_left _ _)

theorem aux_eq_lem_16237 (E A B X Y m : Γ) (hX : X ≤ max Y m) (hY : Y ≤ max X m)
    (hm : A * m ^ 7 / B ≤ E) : max E (A * X ^ 7 / B) = max E (A * Y ^ 7 / B) := by
  have mono : ∀ s t : Γ, s ≤ t → A * s ^ 7 / B ≤ A * t ^ 7 / B := by
    intro s t h
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl
  have key : ∀ s t : Γ, s ≤ max t m → A * s ^ 7 / B ≤ max E (A * t ^ 7 / B) := by
    intro s t h
    have h' := mono _ _ h
    rcases max_choice t m with hc | hc <;> rw [hc] at h'
    · exact le_trans h' (le_max_right _ _)
    · exact le_trans h' (le_trans hm (le_max_left _ _))
  exact le_antisymm (max_le (le_max_left _ _) (key X Y hX)) (max_le (le_max_left _ _) (key Y X hY))

theorem eq_of_derivation_lem_51 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : aux_sym_4775 D δ g h = -aux_sym_4775 D δ h g := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_4775 aux_sym_5167.AuxNs3564.symbol
  ring

theorem eq_of_valuation_lem_382 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : aux_sym_4 w (u ∘ π) = aux_sym_4 w u := by
  unfold aux_sym_5167.AuxNs3564.aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem prod_of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : aux_sym_7353 D w δ (u ∘ π) =
      w ((∏ i, u i) * aux_sym_4775 D δ (u (π 1) / u (π 3)) (u (π 2) / u (π 3)) ^ 7) / aux_sym_4 w u ^ 4 := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_7353
  rw [eq_of_valuation_lem_382]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp π u]

theorem prod_le_of_valuation_derivation_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4) (hab : a ≠ b) :
    w (∏ i, u i) * w (aux_sym_165 D (u a / u b)) ^ 7 / aux_sym_4 w u ^ 4 ≤ aux_sym_2 D w u := by
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : aux_sym_4 w u ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hu 0 ((Valuation.zero_iff w).mp (le_antisymm h0 zero_le))
  have hP : w (∏ i, u i) ≤ w (u a) * w (u b) * aux_sym_4 w u ^ 2 := by
    rw [map_prod]
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w (u i)) (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) (fun i => w (u i)) hb, ← mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hc : ((Finset.univ.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => hle i
  calc w (∏ i, u i) * w (aux_sym_165 D (u a / u b)) ^ 7 / aux_sym_4 w u ^ 4
      ≤ w (u a) * w (u b) * aux_sym_4 w u ^ 2 * w (aux_sym_165 D (u a / u b)) ^ 7 / aux_sym_4 w u ^ 4 := by
        rw [div_eq_mul_inv _ (aux_sym_4 w u ^ 4), div_eq_mul_inv _ (aux_sym_4 w u ^ 4)]
        exact mul_le_mul' (mul_le_mul' hP le_rfl) le_rfl
    _ = aux_sym_4 w u ^ 2 * (w (u a) * w (u b) * w (aux_sym_165 D (u a / u b)) ^ 7) /
        (aux_sym_4 w u ^ 2 * aux_sym_4 w u ^ 2) := by
        rw [← pow_add]
        ac_rfl
    _ = pp D w u a b := by
        rw [mul_div_mul_left _ _ (pow_ne_zero 2 hN)]
        unfold aux_sym_5167.aux_sym_6426.pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ aux_sym_2 D w u := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (a, b))

theorem aux_eq_lem_4596 {α : Type} (G : Fin 4 → Fin 4 → Fin 4 → α)
    (h1 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c)
    (h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a)
    (a b c m : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (aux_sym_10627 : m ≠ a) (hmb : m ≠ b)
    (aux_sym_2239 : m ≠ c) : G a b c = G (m + 1) (m + 2) (m + 3) := by
  have aux_sym_7098 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c a b := fun a b c x y z =>
    (h2 a b c x y z).trans (h2 b c a y (Ne.symm z) (Ne.symm x))
  have aux_sym_9858 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G a c b := fun a b c x y z =>
    (aux_sym_7098 a b c x y z).trans (h1 c a b (Ne.symm z) x (Ne.symm y))
  have aux_sym_4813 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c b a := fun a b c x y z =>
    (h2 a b c x y z).trans (h1 b c a y (Ne.symm z) (Ne.symm x))
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases m <;>
    first
    | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac
    | exact absurd rfl aux_sym_10627 | exact absurd rfl hmb | exact absurd rfl aux_sym_2239
    | rfl
    | exact h1 _ _ _ (by decide) (by decide) (by decide)
    | exact h2 _ _ _ (by decide) (by decide) (by decide)
    | exact aux_sym_7098 _ _ _ (by decide) (by decide) (by decide)
    | exact aux_sym_9858 _ _ _ (by decide) (by decide) (by decide)
    | exact aux_sym_4813 _ _ _ (by decide) (by decide) (by decide)

theorem eq_of_valuation_derivation_lem_26 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → w (aux_sym_4775 D δ (a / c) (b / c) - aux_sym_4775 D δ (b / a) (c / a)) ≤
      max (w (aux_sym_165 D (a / b))) (max (w (aux_sym_165 D (b / c))) (w (aux_sym_165 D (c / a)))))
    (hu : aux_sym_9970 D u) (σ : Equiv.Perm (Fin 4)) (hep : aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u)
    (hz : ¬ auxDef_5698 D w u) (hz' : ¬ auxDef_5698 D w (u ∘ σ)) : aux_sym_5734 D w δ (u ∘ σ) = aux_sym_5734 D w δ u := by
  have aux_sym_8036 := hu.ne
  let G : Fin 4 → Fin 4 → Fin 4 → Γ := fun a b c =>
    max (aux_sym_2 D w u) (w ((∏ i, u i) * aux_sym_4775 D δ (u a / u c) (u b / u c) ^ 7) / aux_sym_4 w u ^ 4)
  have h1 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c := by
    intro a b c _ _ _
    simp only [G]
    rw [eq_of_derivation_lem_51 D δ (u a / u c),
      show ∀ x y : F, x * (-y) ^ 7 = -(x * y ^ 7) from fun x y => by ring, Valuation.map_neg]
  have h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a := by
    intro a b c hab hbc hac
    simp only [G]
    have hd := hD (u a) (u b) (u c) (aux_sym_8036 a) (aux_sym_8036 b) (aux_sym_8036 c)
    simp only [map_mul, map_pow]
    apply aux_eq_lem_16237
    · calc w (aux_sym_4775 D δ (u a / u c) (u b / u c))
          = w (aux_sym_4775 D δ (u b / u a) (u c / u a) +
            (aux_sym_4775 D δ (u a / u c) (u b / u c) - aux_sym_4775 D δ (u b / u a) (u c / u a))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl hd
    · calc w (aux_sym_4775 D δ (u b / u a) (u c / u a))
          = w (aux_sym_4775 D δ (u a / u c) (u b / u c) +
            (aux_sym_4775 D δ (u b / u a) (u c / u a) - aux_sym_4775 D δ (u a / u c) (u b / u c))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl (by rw [Valuation.map_sub_swap]; exact hd)
    · rcases max_choice (w (aux_sym_165 D (u a / u b))) (max (w (aux_sym_165 D (u b / u c))) (w (aux_sym_165 D (u c / u a))))
        with hc | hc <;> rw [hc]
      · exact prod_le_of_valuation_derivation_lem_14 D w u aux_sym_8036 a b hab
      · rcases max_choice (w (aux_sym_165 D (u b / u c))) (w (aux_sym_165 D (u c / u a))) with hc' | hc' <;> rw [hc']
        · exact prod_le_of_valuation_derivation_lem_14 D w u aux_sym_8036 b c hbc
        · exact prod_le_of_valuation_derivation_lem_14 D w u aux_sym_8036 c a (Ne.symm hac)
  have hG : ∀ π : Equiv.Perm (Fin 4),
      max (aux_sym_2 D w u) (aux_sym_7353 D w δ (u ∘ π)) = G (π 0 + 1) (π 0 + 2) (π 0 + 3) := by
    intro π
    rw [prod_of_valuation_derivation_lem_3]
    exact aux_eq_lem_4596 G h1 h2 (π 1) (π 2) (π 3) (π 0) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
  have hK : ∀ π ρ : Equiv.Perm (Fin 4), π 0 = ρ 0 →
      max (aux_sym_2 D w u) (aux_sym_7353 D w δ (u ∘ π)) = max (aux_sym_2 D w u) (aux_sym_7353 D w δ (u ∘ ρ)) := by
    intro π ρ h
    rw [hG π, hG ρ, h]
  have hle : ∀ σ₁ σ₂ : Equiv.Perm (Fin 4),
      max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)) ≤
        max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k)) := by
    intro σ₁ σ₂
    refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    calc aux_sym_7353 D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)
        ≤ max (aux_sym_2 D w u) (aux_sym_7353 D w δ (u ∘ ⇑(σ₁ * Equiv.swap 0 k))) := le_max_right _ _
      _ = max (aux_sym_2 D w u) (aux_sym_7353 D w δ (u ∘ ⇑(σ₂ * Equiv.swap 0 (σ₂.symm (σ₁ k))))) :=
          hK _ _ (by simp [Equiv.Perm.mul_apply])
      _ ≤ _ := max_le_max le_rfl
          (Finset.le_sup (f := fun k => aux_sym_7353 D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k))
            (Finset.mem_univ (σ₂.symm (σ₁ k))))
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5734
  rw [dite_eq_right_of_eq_false (eq_false hz'), dite_eq_right_of_eq_false (eq_false hz), hep]
  congr 1
  exact le_antisymm (hle σ 1) (hle 1 σ)

theorem eq_of_valuation_derivation_lem_318 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  have hinv : v j / v i = (v i / v j)⁻¹ := by rw [inv_div]
  have hom : ∀ x : F, aux_sym_165 D x⁻¹ = -aux_sym_165 D x := by
    intro x
    by_cases hx : x = 0
    · simp [aux_sym_165, hx]
    · unfold aux_sym_165
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
  rw [hinv, hom]
  have hneg : v j * v i * (-aux_sym_165 D (v i / v j)) ^ 7 = -(v i * v j * aux_sym_165 D (v i / v j) ^ 7) := by ring
  rw [hneg, Valuation.map_neg]

theorem eq_of_valuation_lem_404 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : aux_sym_4 w (v ∘ π) = aux_sym_4 w v := by
  unfold aux_sym_4
  calc (Finset.univ.sup fun i => w ((v ∘ π) i))
      = (Finset.univ.map π.toEmbedding).sup (fun i => w (v i)) := by rw [Finset.sup_map]; rfl
    _ = Finset.univ.sup (fun i => w (v i)) := by rw [Finset.univ_map_equiv_to_embedding]

theorem eq_of_valuation_derivation_lem_55 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ π) i j = pp D w v (π i) (π j) := by
  unfold pp
  rw [eq_of_valuation_lem_404]
  rfl

theorem eq_of_valuation_derivation_lem_24 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (a b x y : Fin 4)
    (h : a = x ∧ b = y ∨ a = y ∧ b = x) : pp D w v a b = pp D w v x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact eq_of_valuation_derivation_lem_318 D w v _ _

theorem list_prod_eq_zero_lem : ∀ π : Equiv.Perm (Fin 4),
    ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ∃ l ∈ ([[], [0], [1], [0, 1], [2], [2, 0], [2, 1], [2, 0, 1]] : List (List (Fin 3))),
      (l.map ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3]).prod = π := by
  decide

theorem aux_sym_6771 : ∀ π : Equiv.Perm (Fin 4),
    ¬ ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ((π 0 = 0 ∧ π 1 = 2 ∨ π 0 = 2 ∧ π 1 = 0) ∧ (π 2 = 1 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 1)) ∨
    ((π 0 = 1 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 1) ∧ (π 2 = 0 ∧ π 3 = 2 ∨ π 2 = 2 ∧ π 3 = 0)) ∨
    ((π 0 = 0 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 0) ∧ (π 2 = 2 ∧ π 3 = 1 ∨ π 2 = 1 ∧ π 3 = 2)) ∨
    ((π 0 = 2 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 2) ∧ (π 2 = 0 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 0)) := by
  decide

theorem eq_of_valuation_derivation_lem_247 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) :
    aux_sym_6 D w (aux_sym_7863 0 v) = aux_sym_6 D w v ∧ aux_sym_6 D w (aux_sym_7863 1 v) = max (pp D w v 0 2) (pp D w v 1 3) ∧
      aux_sym_6 D w (aux_sym_7863 2 v) = max (pp D w v 0 3) (pp D w v 2 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : aux_sym_7863 0 v = v := by
      funext x
      simp [aux_sym_7863]
    rw [h]
  · show max (pp D w (v ∘ Equiv.swap 1 2) 0 1) (pp D w (v ∘ Equiv.swap 1 2) 2 3) = _
    rw [eq_of_valuation_derivation_lem_55, eq_of_valuation_derivation_lem_55]
    simp [Equiv.swap_apply_def]
  · show max (pp D w (v ∘ Equiv.swap 1 3) 0 1) (pp D w (v ∘ Equiv.swap 1 3) 2 3) = _
    rw [eq_of_valuation_derivation_lem_55, eq_of_valuation_derivation_lem_55]
    simp [Equiv.swap_apply_def]

theorem of_valuation_derivation_lem_81 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hgen : ∀ v : Fin 4 → F, aux_sym_9970 D v → aux_sym_6 D w v < aux_sym_2 D w v →
      aux_sym_5278 D w δ (v ∘ Equiv.swap 0 1) = aux_sym_5278 D w δ v ∧
      aux_sym_5278 D w δ (v ∘ Equiv.swap 2 3) = aux_sym_5278 D w δ v ∧ aux_sym_5278 D w δ (aux_sym_648 v) = aux_sym_5278 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), aux_sym_2 D w (v ∘ τ) = aux_sym_2 D w v ∧
      (auxDef_5698 D w (v ∘ τ) ↔ auxDef_5698 D w v) ∧ (aux_sym_9970 D v → aux_sym_9970 D (v ∘ τ)))
    (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v) (hn : aux_sym_6 D w v < aux_sym_2 D w v) (x : Fin 3) :
    aux_sym_9970 D (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) ∧
      aux_sym_6 D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) <
        aux_sym_2 D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) ∧
      aux_sym_5278 D w δ (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) =
        aux_sym_5278 D w δ v := by
  refine ⟨(hC v _).2.2 aux_sym_6589, ?_, ?_⟩
  · rw [(hC v _).1]
    refine lt_of_eq_of_lt ?_ hn
    unfold aux_sym_6
    rw [eq_of_valuation_derivation_lem_55, eq_of_valuation_derivation_lem_55]
    fin_cases x
    · simp [Equiv.swap_apply_def, eq_of_valuation_derivation_lem_318 D w v 1 0]
    · simp [Equiv.swap_apply_def, eq_of_valuation_derivation_lem_318 D w v 3 2]
    · simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply, max_comm]
  · obtain ⟨h1, h2, h3⟩ := hgen v aux_sym_6589 hn
    fin_cases x
    · exact h1
    · exact h2
    · have hac : v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) = aux_sym_648 v := by
        funext i
        fin_cases i <;> simp [aux_sym_648, Equiv.swap_apply_def]
      show aux_sym_5278 D w δ (v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) = aux_sym_5278 D w δ v
      rw [hac]
      exact h3

theorem list_prod_lt_of_valuation_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hgen : ∀ v : Fin 4 → F, aux_sym_9970 D v → aux_sym_6 D w v < aux_sym_2 D w v →
      aux_sym_5278 D w δ (v ∘ Equiv.swap 0 1) = aux_sym_5278 D w δ v ∧
      aux_sym_5278 D w δ (v ∘ Equiv.swap 2 3) = aux_sym_5278 D w δ v ∧ aux_sym_5278 D w δ (aux_sym_648 v) = aux_sym_5278 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), aux_sym_2 D w (v ∘ τ) = aux_sym_2 D w v ∧
      (auxDef_5698 D w (v ∘ τ) ↔ auxDef_5698 D w v) ∧ (aux_sym_9970 D v → aux_sym_9970 D (v ∘ τ))) :
    ∀ (l : List (Fin 3)) (v : Fin 4 → F), aux_sym_9970 D v → aux_sym_6 D w v < aux_sym_2 D w v →
      aux_sym_5278 D w δ (v ∘ (l.map ![Equiv.swap 0 1, Equiv.swap 2 3,
        Equiv.swap 0 2 * Equiv.swap 1 3]).prod) = aux_sym_5278 D w δ v := by
  intro l
  induction l with
  | nil => intro v _ _; simp
  | cons x l ih =>
    intro v aux_sym_6589 hn
    obtain ⟨hv', hn', hz'⟩ := of_valuation_derivation_lem_81 D w δ hgen hC v aux_sym_6589 hn x
    rw [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, ← Function.comp_assoc, ih _ hv' hn', hz']

theorem eq_of_valuation_derivation_lem_303 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hB : ∀ v : Fin 4 → F, aux_sym_9970 D v → ∀ i j : Fin 3, aux_sym_6 D w (aux_sym_7863 i v) < aux_sym_2 D w v →
      aux_sym_6 D w (aux_sym_7863 j v) < aux_sym_2 D w v → i = j)
    (hgen : ∀ v : Fin 4 → F, aux_sym_9970 D v → aux_sym_6 D w v < aux_sym_2 D w v →
      aux_sym_5278 D w δ (v ∘ Equiv.swap 0 1) = aux_sym_5278 D w δ v ∧
      aux_sym_5278 D w δ (v ∘ Equiv.swap 2 3) = aux_sym_5278 D w δ v ∧ aux_sym_5278 D w δ (aux_sym_648 v) = aux_sym_5278 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), aux_sym_2 D w (v ∘ τ) = aux_sym_2 D w v ∧
      (auxDef_5698 D w (v ∘ τ) ↔ auxDef_5698 D w v) ∧ (aux_sym_9970 D v → aux_sym_9970 D (v ∘ τ)))
    (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v) (hn : aux_sym_6 D w v < aux_sym_2 D w v) (π : Equiv.Perm (Fin 4))
    (hπ : aux_sym_6 D w (v ∘ π) < aux_sym_2 D w v) : aux_sym_5278 D w δ (v ∘ π) = aux_sym_5278 D w δ v := by
  by_cases hP : (π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)
  · obtain ⟨l, -, hl⟩ := list_prod_eq_zero_lem π hP
    rw [← hl]
    exact list_prod_lt_of_valuation_lem D w δ hgen hC l v aux_sym_6589 hn
  · exfalso
    obtain ⟨aux_sym_9449, aux_sym_799, aux_sym_4050⟩ := eq_of_valuation_derivation_lem_247 D w v
    have h0 : aux_sym_6 D w (aux_sym_7863 0 v) < aux_sym_2 D w v := by rwa [aux_sym_9449]
    have hnn : aux_sym_6 D w (v ∘ π) = max (pp D w v (π 0) (π 1)) (pp D w v (π 2) (π 3)) := by
      unfold aux_sym_6
      rw [eq_of_valuation_derivation_lem_55, eq_of_valuation_derivation_lem_55]
    rcases aux_sym_6771 π hP with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h1 : aux_sym_6 D w (aux_sym_7863 1 v) < aux_sym_2 D w v := by
        rwa [aux_sym_799, ← eq_of_valuation_derivation_lem_24 D w v _ _ _ _ ha, ← eq_of_valuation_derivation_lem_24 D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v aux_sym_6589 0 1 h0 h1) (by decide)
    · have h1 : aux_sym_6 D w (aux_sym_7863 1 v) < aux_sym_2 D w v := by
        rwa [aux_sym_799, ← eq_of_valuation_derivation_lem_24 D w v _ _ _ _ ha, ← eq_of_valuation_derivation_lem_24 D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v aux_sym_6589 0 1 h0 h1) (by decide)
    · have h2 : aux_sym_6 D w (aux_sym_7863 2 v) < aux_sym_2 D w v := by
        rwa [aux_sym_4050, ← eq_of_valuation_derivation_lem_24 D w v _ _ _ _ ha, ← eq_of_valuation_derivation_lem_24 D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v aux_sym_6589 0 2 h0 h2) (by decide)
    · have h2 : aux_sym_6 D w (aux_sym_7863 2 v) < aux_sym_2 D w v := by
        rwa [aux_sym_4050, ← eq_of_valuation_derivation_lem_24 D w v _ _ _ _ ha, ← eq_of_valuation_derivation_lem_24 D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v aux_sym_6589 0 2 h0 h2) (by decide)

theorem eq_of_valuation_derivation_lem_59 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hB : ∀ v : Fin 4 → F, aux_sym_9970 D v → ∀ i j : Fin 3, aux_sym_6 D w (aux_sym_7863 i v) < aux_sym_2 D w v →
      aux_sym_6 D w (aux_sym_7863 j v) < aux_sym_2 D w v → i = j)
    (hgen : ∀ v : Fin 4 → F, aux_sym_9970 D v → aux_sym_6 D w v < aux_sym_2 D w v →
      aux_sym_5278 D w δ (v ∘ Equiv.swap 0 1) = aux_sym_5278 D w δ v ∧ aux_sym_5278 D w δ (v ∘ Equiv.swap 2 3) = aux_sym_5278 D w δ v ∧
      aux_sym_5278 D w δ (aux_sym_648 v) = aux_sym_5278 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), aux_sym_2 D w (v ∘ τ) = aux_sym_2 D w v ∧
      (auxDef_5698 D w (v ∘ τ) ↔ auxDef_5698 D w v) ∧ (aux_sym_9970 D v → aux_sym_9970 D (v ∘ τ)))
    (hu : aux_sym_9970 D u) (σ : Equiv.Perm (Fin 4)) (hz : auxDef_5698 D w u) (hz' : auxDef_5698 D w (u ∘ σ)) :
    aux_sym_5734 D w δ (u ∘ σ) = aux_sym_5734 D w δ u := by
  rw [aux_sym_5734, aux_sym_5734, dif_pos hz', dif_pos hz]
  have hep : ∀ (a : Fin 4 → F) (i : Fin 3), aux_sym_2 D w (aux_sym_7863 i a) = aux_sym_2 D w a :=
    fun a i => (hC a (Equiv.swap 1 i.succ)).1
  have aux_sym_6589 : aux_sym_9970 D (aux_sym_7863 hz.choose u) := (hC u (Equiv.swap 1 hz.choose.succ)).2.2 hu
  have hn : aux_sym_6 D w (aux_sym_7863 hz.choose u) < aux_sym_2 D w (aux_sym_7863 hz.choose u) := by
    rw [hep]
    exact hz.choose_spec
  have heq : aux_sym_7863 hz'.choose (u ∘ σ) =
      aux_sym_7863 hz.choose u ∘ (Equiv.swap 1 hz.choose.succ * σ * Equiv.swap 1 hz'.choose.succ) := by
    funext x
    simp [aux_sym_7863]
  rw [heq]
  refine eq_of_valuation_derivation_lem_303 D w δ hB hgen hC _ aux_sym_6589 hn _ ?_
  rw [← heq, hep]
  exact lt_of_lt_of_eq hz'.choose_spec (hC u σ).1

theorem eq_of_derivation_lem_287 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : aux_sym_165 D (g / h) = aux_sym_165 D g - aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_674 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : aux_sym_165 D g⁻¹ = - aux_sym_165 D g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [aux_sym_165]
  · unfold aux_sym_165
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem eq_of_derivation_lem_41 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : aux_sym_4775 D δ g h = - aux_sym_4775 D δ h g := by
  unfold aux_sym_4775 symbol
  rw [mul_comm h g]
  ring

theorem eq_of_valuation_lem_125 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {e : Γ}
    (h : w (a + b) ≤ e) : max (w a) e = max (w b) e := by
  have key : ∀ x y : F, w (x + y) ≤ e → w x ≤ max (w y) e := by
    intro x y hxy
    calc w x = w ((x + y) + -y) := by rw [add_neg_cancel_right]
      _ ≤ max (w (x + y)) (w (-y)) := w.map_add _ _
      _ ≤ max (w y) e := by
        rw [Valuation.map_neg]; exact max_le (le_max_of_le_right hxy) (le_max_left _ _)
  have h' : w (b + a) ≤ e := by rwa [add_comm]
  exact le_antisymm (max_le (key a b h) (le_max_right _ _)) (max_le (key b a h') (le_max_right _ _))

theorem eq_of_valuation_lem_5 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {e : Γ}
    (h : w (a - b) ≤ e) : max (w a) e = max (w b) e := by
  have := eq_of_valuation_lem_125 w (a := a) (b := -b) (e := e) (by rwa [← sub_eq_add_neg])
  rwa [Valuation.map_neg] at this

theorem aux_eq_lem_9586 {x y e c : Γ} (hc : c ≠ 0)
    (h : max (c * x) (c * e) = max (c * y) (c * e)) : max x e = max y e := by
  rw [← mul_max, ← mul_max] at h
  exact mul_left_cancel₀ hc h

theorem aux_eq_lem_7929 {x y e1 e : Γ} (h : max x e1 = max y e1) (he : e1 ≤ e) :
    max x e = max y e := by
  calc max x e = max (max x e1) e := by rw [max_assoc, max_eq_right he]
    _ = max (max y e1) e := by rw [h]
    _ = max y e := by rw [max_assoc, max_eq_right he]

theorem aux_eq_lem_9770 {x y e : Γ} (f : Γ → Γ) (hf : Monotone f) (h : max x e = max y e) :
    max (f x) (f e) = max (f y) (f e) := by
  rw [← hf.map_max, ← hf.map_max, h]

theorem aux_lem_626 (T s e n J J' : Γ) (hn : n ≤ e) (hT : (s * e) ^ 14 ≤ T)
    (aux_sym_5952 : max J (max (s * e) n) = max J' (max (s * e) n)) :
    max (max ((e * n) ^ 7) T) (max ((s * e) ^ 6 * J ^ 8) (J ^ 14)) =
      max (max ((e * n) ^ 7) T) (max ((s * e) ^ 6 * J' ^ 8) (J' ^ 14)) := by
  set m := max (s * e) n with hm
  have h_step_33381 : m ^ 14 ≤ max ((e * n) ^ 7) T := by
    rcases le_total (s * e) n with h | h
    · rw [hm, max_eq_right h]
      have : n ^ 14 ≤ (e * n) ^ 7 := by
        rw [show n ^ 14 = (n * n) ^ 7 by rw [mul_pow, ← pow_add]]
        exact pow_le_pow_left' (mul_le_mul_left hn n) 7
      exact le_max_of_le_left this
    · rw [hm, max_eq_left h]; exact le_max_of_le_right hT
  have small : ∀ X : Γ, X ≤ m → max ((s * e) ^ 6 * X ^ 8) (X ^ 14) ≤ max ((e * n) ^ 7) T := by
    intro X hX
    have aux_sym_7598 : s * e ≤ m := le_max_left _ _
    refine max_le (le_trans ?_ h_step_33381) (le_trans (pow_le_pow_left' hX 14) h_step_33381)
    calc (s * e) ^ 6 * X ^ 8 ≤ m ^ 6 * m ^ 8 :=
          mul_le_mul' (pow_le_pow_left' aux_sym_7598 6) (pow_le_pow_left' hX 8)
      _ = m ^ 14 := by rw [← pow_add]
  by_cases h_step_45809 : J ≤ m
  · by_cases h_step_13749 : J' ≤ m
    · rw [max_eq_left (small J h_step_45809), max_eq_left (small J' h_step_13749)]
    · exfalso
      rw [max_eq_right h_step_45809, max_eq_left (le_of_lt (not_le.mp h_step_13749))] at aux_sym_5952
      exact h_step_13749 (le_of_eq aux_sym_5952.symm)
  · have hlt := not_le.mp h_step_45809
    rw [max_eq_left hlt.le] at aux_sym_5952
    have : J' = J := by
      by_cases h' : J' ≤ m
      · rw [max_eq_right h'] at aux_sym_5952; exact absurd aux_sym_5952 (ne_of_gt hlt)
      · rw [max_eq_left (not_le.mp h').le] at aux_sym_5952; exact aux_sym_5952.symm
    rw [this]

theorem le_of_valuation_derivation_lem_56 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {a b c d : F}
    {N : Γ} (hs : a + b + c + d = 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h_step_55367 : w a ≤ N) (h_step_16038 : w b ≤ N) (h_step_16341 : w c ≤ N) (h_step_3918 : w d ≤ N) :
    w (b * aux_sym_4775 D δ (b / d) (c / d) + a * aux_sym_4775 D δ (a / d) (c / d)) ≤ N * w (aux_sym_165 D (c / d)) := by
  have e0 : a = a / d * d := (div_mul_cancel₀ a hd).symm
  have e1 : b = b / d * d := (div_mul_cancel₀ b hd).symm
  have e2 : c = c / d * d := (div_mul_cancel₀ c hd).symm
  generalize a / d = aux_sym_3129 at e0 ⊢
  generalize b / d = aux_sym_2778 at e1 ⊢
  generalize c / d = r at e2 ⊢
  subst e0 e1 e2
  have hy0 : aux_sym_3129 ≠ 0 := left_ne_zero_of_mul ha
  have hy1 : aux_sym_2778 ≠ 0 := left_ne_zero_of_mul hb
  have hr : r ≠ 0 := left_ne_zero_of_mul hc
  have hsum : aux_sym_3129 + aux_sym_2778 + r = -1 := by
    have : (aux_sym_3129 + aux_sym_2778 + r + 1) * d = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exact absurd h hd
  have hD0 : D aux_sym_3129 + D aux_sym_2778 + D r = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have hD1 : D aux_sym_2778 = - D aux_sym_3129 - D r := by linear_combination hD0
  have aux_sym_8526 : aux_sym_2778 * d * aux_sym_4775 D δ aux_sym_2778 r + aux_sym_3129 * d * aux_sym_4775 D δ aux_sym_3129 r =
      d * ((δ aux_sym_3129 + δ aux_sym_2778 + δ r) / 2) * aux_sym_165 D r := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [hD1]
    field_simp
    ring
  rw [aux_sym_8526]
  have aux_sym_6035 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    rwa [show δ 1 - δ 1 - δ 1 = - δ 1 by ring, Valuation.map_neg] at this
  have h_step_41054 : w (δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simp only [add_neg_cancel, aux_sym_6035, map_one, Valuation.map_neg, max_self, mul_one] at this
    have h' : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [h']
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rwa [Valuation.map_neg]
  set M' : Γ := max (max 1 (w aux_sym_3129)) (max (w aux_sym_2778) (w r)) with hM'
  have hE : w (δ aux_sym_3129 + δ aux_sym_2778 + δ r) ≤ w 2 * M' := by
    have eq : δ aux_sym_3129 + δ aux_sym_2778 + δ r = δ (-1) - (δ (aux_sym_3129 + aux_sym_2778) - δ aux_sym_3129 - δ aux_sym_2778)
        - (δ (aux_sym_3129 + aux_sym_2778 + r) - δ (aux_sym_3129 + aux_sym_2778) - δ r) := by rw [hsum]; ring
    rw [eq]
    have a1 : w (δ (-1)) ≤ w 2 * M' :=
      le_trans h_step_41054 (le_mul_of_one_le_right' (le_trans (le_max_left _ _) (le_max_left _ _)))
    have a2 : w (δ (aux_sym_3129 + aux_sym_2778) - δ aux_sym_3129 - δ aux_sym_2778) ≤ w 2 * M' := by
      refine le_trans (hap.add aux_sym_3129 aux_sym_2778) (mul_le_mul_right ?_ _)
      exact max_le (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have a3 : w (δ (aux_sym_3129 + aux_sym_2778 + r) - δ (aux_sym_3129 + aux_sym_2778) - δ r) ≤ w 2 * M' := by
      refine le_trans (hap.add (aux_sym_3129 + aux_sym_2778) r) (mul_le_mul_right ?_ _)
      refine max_le (le_trans (w.map_add _ _) (max_le ?_ ?_))
        (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le a1 a2)) a3)
  have aux_sym_5848 : (0 : Γ) < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr h2
  have aux_sym_2947 : w ((δ aux_sym_3129 + δ aux_sym_2778 + δ r) / 2) ≤ M' := by
    rw [Valuation.map_div, div_le_iff₀ aux_sym_5848, mul_comm]; exact hE
  have h_step_53173 : w d * M' ≤ N := by
    rw [hM', mul_max, mul_max, mul_max, mul_one]
    refine max_le (max_le h_step_3918 ?_) (max_le ?_ ?_)
    · rw [← map_mul, mul_comm]; exact h_step_55367
    · rw [← map_mul, mul_comm]; exact h_step_16038
    · rw [← map_mul, mul_comm]; exact h_step_16341
  rw [map_mul, map_mul]
  exact mul_le_mul_left (le_trans (mul_le_mul_right aux_sym_2947 _) h_step_53173) _

theorem aux_eq_lem_6315 (x y : Γ) : (max x y) ^ 7 = max (x ^ 7) (y ^ 7) :=
  (show Monotone (fun z : Γ => z ^ 7) from fun _ _ h => pow_le_pow_left' h 7).map_max

theorem aux_lem_9428 (N a1 a2 h_step_10718 h_step_28513 h_step_29062 aux_sym_9421 aux_sym_10586 h_step_23632 : Γ) (hN : 0 < N) (h1 : a1 < N)
    (h2 : a2 ≤ N) (ha : N * h_step_28513 ≤ max (a1 * aux_sym_9421) (N * h_step_23632)) (hb : aux_sym_9421 ≤ max h_step_10718 h_step_28513)
    (hc : N * aux_sym_10586 ≤ max (N * h_step_10718) (a2 * aux_sym_9421)) (hd : N * h_step_29062 ≤ max (a1 * aux_sym_10586) (a2 * h_step_23632)) :
    let n := max (N * a1 * h_step_10718 ^ 7) (a2 * N * h_step_23632 ^ 7)
    N * a2 * h_step_28513 ^ 7 ≤ n ∧ a1 * a2 * aux_sym_9421 ^ 7 ≤ n ∧ a1 * N * aux_sym_10586 ^ 7 ≤ n ∧ N * N * h_step_29062 ^ 7 ≤ n := by
  intro n
  have h_step_32709 : 0 < N ^ 6 := pow_pos hN 6
  have h_step_17156 : a1 ^ 6 < N ^ 6 := pow_lt_pow_left₀ h1 zero_le (by norm_num)
  have h_step_27729 : a2 ^ 6 ≤ N ^ 6 := pow_le_pow_left' h2 6
  have aux_sym_6198 : N ^ 6 * (N * a2 * h_step_28513 ^ 7) ≤
      max (a1 ^ 6 * (a1 * a2 * aux_sym_9421 ^ 7)) (N ^ 6 * (a2 * N * h_step_23632 ^ 7)) := by
    calc N ^ 6 * (N * a2 * h_step_28513 ^ 7) = a2 * (N * h_step_28513) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a2 * (max (a1 * aux_sym_9421) (N * h_step_23632)) ^ 7 := mul_le_mul_right (pow_le_pow_left' ha 7) a2
      _ = max (a1 ^ 6 * (a1 * a2 * aux_sym_9421 ^ 7)) (N ^ 6 * (a2 * N * h_step_23632 ^ 7)) := by
          rw [aux_eq_lem_6315, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have aux_sym_6682 : N * (a1 * a2 * aux_sym_9421 ^ 7) ≤ max (a2 * (N * a1 * h_step_10718 ^ 7)) (a1 * (N * a2 * h_step_28513 ^ 7)) := by
    calc N * (a1 * a2 * aux_sym_9421 ^ 7) ≤ N * (a1 * a2 * (max h_step_10718 h_step_28513) ^ 7) :=
          mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hb 7) _) _
      _ = max (a2 * (N * a1 * h_step_10718 ^ 7)) (a1 * (N * a2 * h_step_28513 ^ 7)) := by
          rw [aux_eq_lem_6315, mul_max, mul_max]
          congr 1 <;> ac_rfl
  have sc : N ^ 6 * (a1 * N * aux_sym_10586 ^ 7) ≤
      max (N ^ 6 * (N * a1 * h_step_10718 ^ 7)) (a2 ^ 6 * (a1 * a2 * aux_sym_9421 ^ 7)) := by
    calc N ^ 6 * (a1 * N * aux_sym_10586 ^ 7) = a1 * (N * aux_sym_10586) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a1 * (max (N * h_step_10718) (a2 * aux_sym_9421)) ^ 7 := mul_le_mul_right (pow_le_pow_left' hc 7) a1
      _ = max (N ^ 6 * (N * a1 * h_step_10718 ^ 7)) (a2 ^ 6 * (a1 * a2 * aux_sym_9421 ^ 7)) := by
          rw [aux_eq_lem_6315, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have sd : N ^ 6 * (N * N * h_step_29062 ^ 7) ≤
      max (a1 ^ 6 * (a1 * N * aux_sym_10586 ^ 7)) (a2 ^ 6 * (a2 * N * h_step_23632 ^ 7)) := by
    calc N ^ 6 * (N * N * h_step_29062 ^ 7) = N * (N * h_step_29062) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ N * (max (a1 * aux_sym_10586) (a2 * h_step_23632)) ^ 7 := mul_le_mul_right (pow_le_pow_left' hd 7) N
      _ = max (a1 ^ 6 * (a1 * N * aux_sym_10586 ^ 7)) (a2 ^ 6 * (a2 * N * h_step_23632 ^ 7)) := by
          rw [aux_eq_lem_6315, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hn1 : N * a1 * h_step_10718 ^ 7 ≤ n := le_max_left _ _
  have hn2 : a2 * N * h_step_23632 ^ 7 ≤ n := le_max_right _ _
  have hX : max (N * a2 * h_step_28513 ^ 7) (a1 * a2 * aux_sym_9421 ^ 7) ≤ n := by
    by_contra hc'
    have hlt := not_le.mp hc'
    have hpos : 0 < max (N * a2 * h_step_28513 ^ 7) (a1 * a2 * aux_sym_9421 ^ 7) := lt_of_le_of_lt zero_le hlt
    rcases le_total (a1 * a2 * aux_sym_9421 ^ 7) (N * a2 * h_step_28513 ^ 7) with h | h
    · rw [max_eq_left h] at hlt hpos
      have e1 : a1 ^ 6 * (a1 * a2 * aux_sym_9421 ^ 7) < N ^ 6 * (N * a2 * h_step_28513 ^ 7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right h_step_17156 hpos)
      have e2 : N ^ 6 * (a2 * N * h_step_23632 ^ 7) < N ^ 6 * (N * a2 * h_step_28513 ^ 7) :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hn2 hlt) h_step_32709
      exact absurd aux_sym_6198 (not_le.mpr (max_lt e1 e2))
    · rw [max_eq_right h] at hlt hpos
      have e1 : a2 * (N * a1 * h_step_10718 ^ 7) < N * (a1 * a2 * aux_sym_9421 ^ 7) :=
        lt_of_le_of_lt (mul_le_mul' h2 hn1) (mul_lt_mul_of_pos_left hlt hN)
      have e2 : a1 * (N * a2 * h_step_28513 ^ 7) < N * (a1 * a2 * aux_sym_9421 ^ 7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right h1 hpos)
      exact absurd aux_sym_6682 (not_le.mpr (max_lt e1 e2))
  have h_step_9258 := le_trans (le_max_left _ _) hX
  have h_step_13209 := le_trans (le_max_right _ _) hX
  have h_step_44721 : a1 * N * aux_sym_10586 ^ 7 ≤ n := by
    refine not_lt.mp fun h => absurd sc (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul_right hn1 _) (mul_lt_mul_of_pos_left h h_step_32709)
    · exact lt_of_le_of_lt (mul_le_mul' h_step_27729 h_step_13209) (mul_lt_mul_of_pos_left h h_step_32709)
  have h_step_9583 : N * N * h_step_29062 ^ 7 ≤ n := by
    refine not_lt.mp fun h => absurd sd (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul' h_step_17156.le h_step_44721) (mul_lt_mul_of_pos_left h h_step_32709)
    · exact lt_of_le_of_lt (mul_le_mul' h_step_27729 hn2) (mul_lt_mul_of_pos_left h h_step_32709)
  exact ⟨h_step_9258, h_step_13209, h_step_44721, h_step_9583⟩

theorem eq_of_valuation_lem_171 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem le_of_valuation_lem_287 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ aux_sym_4 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem eq_of_valuation_lem_103 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i, w (u i) = aux_sym_4 w u := by
  obtain ⟨i, -, h⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, h.symm⟩

theorem eq_of_valuation_derivation_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = w (u i) * w (u j) * w (aux_sym_165 D (u i / u j)) ^ 7 / aux_sym_4 w u ^ 2 := by
  unfold pp; rw [map_mul, map_mul, map_pow]

theorem eq_of_valuation_derivation_lem_350 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (g h : F) : w (aux_sym_165 D (h / g)) = w (aux_sym_165 D (g / h)) := by
  rw [← inv_div g h, eq_of_derivation_lem_674, Valuation.map_neg]

theorem aux_sym_628 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u j i = pp D w u i j := by
  rw [eq_of_valuation_derivation_lem_8, eq_of_valuation_derivation_lem_8, eq_of_valuation_derivation_lem_350 D w (u i) (u j), mul_comm (w (u j))]

theorem aux_sym_2207 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) (i : Fin 4) : pp D w u i i = 0 := by
  rw [eq_of_valuation_derivation_lem_8, div_self (aux_sym_8036 i)]
  simp [aux_sym_165]

theorem le_of_valuation_derivation_lem_209 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j ≤ aux_sym_2 D w u :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))

theorem le_of_valuation_lem_40 {F : Type} [Field F] (w : Valuation F Γ) {x y z t : F}
    (h : x + y + z + t = 0) : w x ≤ max (w y) (max (w z) (w t)) := by
  have : x = -(y + (z + t)) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact le_trans (w.map_add _ _) (max_le_max le_rfl (w.map_add _ _))

theorem of_valuation_lem_26 {F : Type} [Field F] (w : Valuation F Γ) {a b c d : F}
    (hs : a + b + c + d = 0) (hb : w b < w a) (hc : w c < w a) (hd : w d < w a) : False :=
  absurd (le_of_valuation_lem_40 w hs) (not_le.mpr (max_lt hb (max_lt hc hd)))

theorem eq_of_valuation_lem_63 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w a = w b := by
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne aux_sym_8036 with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact absurd h (not_lt.mpr h'.le)
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_irrefl _ h

theorem le_of_valuation_lem_442 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w b ≤ w (a + b)) : max (w a) (w b) ≤ w (a + b) := by
  refine max_le ?_ h
  by_contra h'
  have hlt := not_le.mp h'
  have := eq_of_valuation_lem_63 w hlt
  rw [this] at hlt
  exact absurd h (not_le.mpr hlt)

theorem eq_zero_of_derivation_lem_76 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (aux_sym_8036 : ∀ i, u i ≠ 0) (b : Fin 4) :
    u 0 * aux_sym_165 D (u 0 / u b) + u 1 * aux_sym_165 D (u 1 / u b) + u 2 * aux_sym_165 D (u 2 / u b) +
      u 3 * aux_sym_165 D (u 3 / u b) = 0 := by
  have hDs : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    have := congrArg D hs; simpa [map_add] using this
  have key : ∀ i, u i * aux_sym_165 D (u i / u b) = D (u i) - u i * (D (u b) / u b) := by
    intro i
    rw [eq_of_derivation_lem_287 D (aux_sym_8036 i) (aux_sym_8036 b)]
    unfold aux_sym_165
    rw [mul_sub, mul_div_cancel₀ _ (aux_sym_8036 i)]
  rw [key, key, key, key]
  linear_combination hDs - (D (u b) / u b) * hs

theorem of_valuation_derivation_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v) (hn : aux_sym_6 D w v < aux_sym_2 D w v)
    (h0 : w (v 0) = aux_sym_4 w v) (h3 : w (v 3) = aux_sym_4 w v) (h1 : w (v 1) < aux_sym_4 w v)
    (h2 : w (v 2) < aux_sym_4 w v) : False := by
  have aux_sym_8036 := aux_sym_6589.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := aux_sym_6589.eq; rwa [Fin.sum_univ_four] at this
  set N := aux_sym_4 w v with h_step_3918
  have hN : 0 < N := by rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 0))
  have aux_sym_543 : ∀ i, w (aux_sym_165 D (v i / v i)) = 0 := by
    intro i; rw [div_self (aux_sym_8036 i)]; simp [aux_sym_165]
  have aux_sym_10673 : ∀ i j, w (v i * aux_sym_165 D (v i / v j)) = w (v i) * w (aux_sym_165 D (v i / v j)) :=
    fun i j => map_mul _ _ _
  have ia : N * w (aux_sym_165 D (v 0 / v 2)) ≤
      max (w (v 1) * w (aux_sym_165 D (v 1 / v 2))) (N * w (aux_sym_165 D (v 2 / v 3))) := by
    have := le_of_valuation_lem_40 w (eq_zero_of_derivation_lem_76 D v hs aux_sym_8036 2)
    rw [aux_sym_10673, aux_sym_10673, aux_sym_10673, aux_sym_10673, aux_sym_543, mul_zero, h0, h3, eq_of_valuation_derivation_lem_350 D w (v 2) (v 3),
      max_eq_right zero_le] at this
    exact this
  have ib : w (aux_sym_165 D (v 1 / v 2)) ≤ max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 0 / v 2))) := by
    have e : aux_sym_165 D (v 1 / v 2) = aux_sym_165 D (v 1 / v 0) + aux_sym_165 D (v 0 / v 2) := by
      rw [eq_of_derivation_lem_287 D (aux_sym_8036 1) (aux_sym_8036 2), eq_of_derivation_lem_287 D (aux_sym_8036 1) (aux_sym_8036 0),
        eq_of_derivation_lem_287 D (aux_sym_8036 0) (aux_sym_8036 2)]; ring
    rw [e, ← eq_of_valuation_derivation_lem_350 D w (v 0) (v 1)]
    exact w.map_add _ _
  have aux_sym_10120 : N * w (aux_sym_165 D (v 1 / v 3)) ≤
      max (N * w (aux_sym_165 D (v 0 / v 1))) (w (v 2) * w (aux_sym_165 D (v 1 / v 2))) := by
    have hb1 := eq_zero_of_derivation_lem_76 D v hs aux_sym_8036 1
    have := le_of_valuation_lem_40 w (x := v 3 * aux_sym_165 D (v 3 / v 1)) (y := v 0 * aux_sym_165 D (v 0 / v 1))
      (z := v 2 * aux_sym_165 D (v 2 / v 1)) (t := v 1 * aux_sym_165 D (v 1 / v 1)) (by linear_combination hb1)
    rw [aux_sym_10673, aux_sym_10673, aux_sym_10673, aux_sym_10673, aux_sym_543, mul_zero, h0, h3, eq_of_valuation_derivation_lem_350 D w (v 1) (v 3),
      eq_of_valuation_derivation_lem_350 D w (v 1) (v 2), max_eq_left zero_le] at this
    exact this
  have id : N * w (aux_sym_165 D (v 0 / v 3)) ≤
      max (w (v 1) * w (aux_sym_165 D (v 1 / v 3))) (w (v 2) * w (aux_sym_165 D (v 2 / v 3))) := by
    have := le_of_valuation_lem_40 w (eq_zero_of_derivation_lem_76 D v hs aux_sym_8036 3)
    rw [aux_sym_10673, aux_sym_10673, aux_sym_10673, aux_sym_10673, aux_sym_543, mul_zero, h0, max_eq_left zero_le] at this
    exact this
  obtain ⟨h_step_9258, h_step_13209, h_step_44721, h_step_9583⟩ := aux_lem_9428 N (w (v 1)) (w (v 2)) _ _ _ _ _ _ hN h1 h2.le
    ia ib aux_sym_10120 id
  have hnn : aux_sym_6 D w v = max (N * w (v 1) * w (aux_sym_165 D (v 0 / v 1)) ^ 7 / N ^ 2)
      (w (v 2) * N * w (aux_sym_165 D (v 2 / v 3)) ^ 7 / N ^ 2) := by
    unfold aux_sym_6; rw [eq_of_valuation_derivation_lem_8, eq_of_valuation_derivation_lem_8, h0, h3]
  have hN2 : (0 : Γ) < N ^ 2 := pow_pos hN 2
  have key : ∀ Q : Γ, Q ≤ max (N * w (v 1) * w (aux_sym_165 D (v 0 / v 1)) ^ 7)
      (w (v 2) * N * w (aux_sym_165 D (v 2 / v 3)) ^ 7) → Q / N ^ 2 ≤ aux_sym_6 D w v := by
    intro Q hQ
    rw [hnn]
    rcases le_max_iff.mp hQ with h | h
    · exact le_max_of_le_left ((div_le_div_iff_of_pos_right hN2).mpr h)
    · exact le_max_of_le_right ((div_le_div_iff_of_pos_right hN2).mpr h)
  have aux_sym_3078 : pp D w v 0 1 ≤ aux_sym_6 D w v := le_max_left _ _
  have h_step_53994 : pp D w v 2 3 ≤ aux_sym_6 D w v := le_max_right _ _
  have h_step_17267 : pp D w v 0 2 ≤ aux_sym_6 D w v := by rw [eq_of_valuation_derivation_lem_8, h0]; exact key _ h_step_9258
  have aux_sym_10698 : pp D w v 1 2 ≤ aux_sym_6 D w v := by rw [eq_of_valuation_derivation_lem_8]; exact key _ h_step_13209
  have h_step_11777 : pp D w v 1 3 ≤ aux_sym_6 D w v := by rw [eq_of_valuation_derivation_lem_8, h3]; exact key _ h_step_44721
  have aux_sym_1061 : pp D w v 0 3 ≤ aux_sym_6 D w v := by rw [eq_of_valuation_derivation_lem_8, h0, h3]; exact key _ h_step_9583
  have aux_sym_4960 : ∀ i j, pp D w v i j ≤ aux_sym_6 D w v → pp D w v j i ≤ aux_sym_6 D w v := by
    intro i j h; rw [aux_sym_628]; exact h
  have dg : ∀ i, pp D w v i i ≤ aux_sym_6 D w v := by
    intro i; rw [aux_sym_2207 D w v aux_sym_8036]; exact zero_le
  have h_step_42403 : ∀ i j, pp D w v i j ≤ aux_sym_6 D w v := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact dg _ | exact aux_sym_3078 | exact h_step_17267 | exact aux_sym_1061 | exact aux_sym_10698 | exact h_step_11777 | exact h_step_53994
      | exact aux_sym_4960 _ _ aux_sym_3078 | exact aux_sym_4960 _ _ h_step_17267 | exact aux_sym_4960 _ _ aux_sym_1061 | exact aux_sym_4960 _ _ aux_sym_10698
      | exact aux_sym_4960 _ _ h_step_11777 | exact aux_sym_4960 _ _ h_step_53994
  have hep : aux_sym_2 D w v ≤ aux_sym_6 D w v := Finset.sup_le fun c _ => h_step_42403 c.1 c.2
  exact absurd hn (not_lt.mpr hep)

theorem aux_eq_lem_15847 (x y p q o N : Γ) (hN : N ≠ 0) :
    x * y * (p * q) * o ^ 7 / N ^ 4 = (x * y / N ^ 2) * (p * q * o ^ 7 / N ^ 2) := by
  rw [div_mul_div_comm, div_eq_div_iff (pow_ne_zero _ hN)
    (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ hN))]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem aux_le_lem_9337 (x y p q o N : Γ) (hN : 0 < N) (hx : x ≤ N) (hy : y ≤ N) :
    x * y * (p * q) * o ^ 7 / N ^ 4 ≤ p * q * o ^ 7 / N ^ 2 := by
  rw [aux_eq_lem_15847 x y p q o N hN.ne']
  refine mul_le_of_le_one_left' ((div_le_one₀ (pow_pos hN 2)).mpr ?_)
  rw [sq]; exact mul_le_mul' hx hy

theorem aux_le_lem_4141 (x y p q o N : Γ) (hN : 0 < N) (hy : y ≤ N) :
    x * y * (p * q) * o ^ 7 / N ^ 4 ≤ x / N * (p * q * o ^ 7 / N ^ 2) := by
  rw [aux_eq_lem_15847 x y p q o N hN.ne']
  refine mul_le_mul_left ?_ _
  rw [sq, ← div_mul_div_comm]
  exact mul_le_of_le_one_right' ((div_le_one₀ hN).mpr hy)

theorem prod_eq_of_valuation_derivation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    aux_sym_7353 D w δ u = w (∏ i, u i) * w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 / aux_sym_4 w u ^ 4 := by
  unfold aux_sym_7353; rw [map_mul, map_pow]

theorem prod_eq_lem_151 {F : Type} [Field F] (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u

theorem eq_of_valuation_derivation_lem_23 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [eq_of_valuation_lem_171]; rfl

theorem aux_le_lem_7948 (f : Γ → Γ) (hf : Monotone f) {a b c : Γ} (ha : f a ≤ c) (hb : f b ≤ c) :
    f (max a b) ≤ c := by
  rw [hf.map_max]; exact max_le ha hb

theorem aux_eq_lem_6982 {F : Type} (u : Fin 4 → F) :
    aux_sym_648 u = u ∘ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl

theorem aux_lem_26254 {F : Type} (u : Fin 4 → F) :
    aux_sym_648 (u ∘ Equiv.swap 0 1) =
      u ∘ ((Equiv.swap 0 1 * (Equiv.swap 0 2 * Equiv.swap 1 3) : Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl

theorem of_valuation_derivation_lem_48 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v)
    (hap : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) (hn : aux_sym_6 D w v < aux_sym_2 D w v)
    (hN : ¬ aux_sym_7087 D w v) (hN' : ¬ aux_sym_7087 D w (v ∘ Equiv.swap 0 1)) (h0 : w (v 0) = aux_sym_4 w v)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (aux_sym_4775 D δ (a / c) (b / c) - aux_sym_4775 D δ (b / a) (c / a)) ≤
        max (w (aux_sym_165 D (a / b))) (max (w (aux_sym_165 D (b / c))) (w (aux_sym_165 D (c / a))))) :
    max (aux_sym_6248 D w δ (v ∘ Equiv.swap 0 1)) (max (aux_sym_43 w v * aux_sym_2 D w v) (aux_sym_6 D w v)) =
      max (aux_sym_6248 D w δ v) (max (aux_sym_43 w v * aux_sym_2 D w v) (aux_sym_6 D w v)) := by
  have aux_sym_8036 := aux_sym_6589.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := aux_sym_6589.eq; rwa [Fin.sum_univ_four] at this
  set N := aux_sym_4 w v with h_step_3918
  have aux_sym_6804 : 0 < N := by
    rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 0))
  have hle : ∀ i, w (v i) ≤ N := fun i => le_of_valuation_lem_287 w v i
  set P := w (∏ i, v i) with h_step_28935
  have hP : P = w (v 0) * w (v 1) * w (v 2) * w (v 3) := by
    rw [h_step_28935, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (aux_sym_43 w v * aux_sym_2 D w v) (aux_sym_6 D w v) with hm
  have hf : Monotone (fun x : Γ => P * x ^ 7 / N ^ 4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos aux_sym_6804 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have h_step_9721 : aux_sym_6248 D w δ v = P * w (aux_sym_4775 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
    unfold aux_sym_6248; rw [if_neg hN, if_pos h0, prod_eq_of_valuation_derivation_lem_5]
  have h_step_44291 : aux_sym_6 D w v ≤ m := le_max_right _ _
  have hpp : ∀ i j, pp D w v i j = w (v i) * w (v j) * w (aux_sym_165 D (v i / v j)) ^ 7 / N ^ 2 :=
    fun i j => eq_of_valuation_derivation_lem_8 D w v i j
  by_cases h1 : w (v 1) = N
  · have hjs : aux_sym_6248 D w δ (v ∘ Equiv.swap 0 1) =
        P * w (aux_sym_4775 D δ (v 0 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
      unfold aux_sym_6248
      rw [if_neg hN', if_pos (by rw [eq_of_valuation_lem_171]; exact h1), prod_eq_of_valuation_derivation_lem_5,
        prod_eq_lem_151, eq_of_valuation_lem_171]
      rfl
    have k := le_of_valuation_derivation_lem_56 D w δ hap h2 (a := v 0) (b := v 1) (c := v 2) (d := v 3) (N := N)
      hs (aux_sym_8036 0) (aux_sym_8036 1) (aux_sym_8036 2) (aux_sym_8036 3) (hle 0) (hle 1) (hle 2) (hle 3)
    have e1 := eq_of_valuation_lem_125 w k
    rw [map_mul, map_mul, h1, h0] at e1
    have aux_sym_7858 := aux_eq_lem_9770 _ hf (aux_eq_lem_9586 aux_sym_6804.ne' e1)
    have hb : P * w (aux_sym_165 D (v 2 / v 3)) ^ 7 / N ^ 4 ≤ m := by
      have hPa : P = w (v 0) * w (v 1) * (w (v 2) * w (v 3)) := by rw [hP]; ac_rfl
      rw [hPa]
      refine le_trans (aux_le_lem_9337 _ _ _ _ _ _ aux_sym_6804 (hle 0) (hle 1)) (le_trans ?_ h_step_44291)
      rw [← hpp]; unfold aux_sym_6; exact le_max_right _ _
    rw [hjs, h_step_9721]
    exact (aux_eq_lem_7929 aux_sym_7858 hb).symm
  · have h_step_48525 : w (v 1) < N := lt_of_le_of_ne (hle 1) h1
    have hjs : aux_sym_6248 D w δ (v ∘ Equiv.swap 0 1) =
        P * w (aux_sym_4775 D δ (v 3 / v 0) (v 1 / v 0)) ^ 7 / N ^ 4 := by
      unfold aux_sym_6248
      rw [if_neg hN', if_neg (by rw [eq_of_valuation_lem_171]; exact h1), aux_lem_26254,
        prod_eq_of_valuation_derivation_lem_5, prod_eq_lem_151, eq_of_valuation_lem_171]
      rfl
    by_cases h2' : w (v 2) = N
    · have aux_sym_9897 : aux_sym_43 w v = 1 := by
        unfold aux_sym_43
        rw [← h_step_3918, show max (w (v 0)) (w (v 1)) = N by rw [h0]; exact max_eq_left (hle 1),
          show max (w (v 2)) (w (v 3)) = N by rw [h2']; exact max_eq_left (hle 3), min_self,
          div_self aux_sym_6804.ne']
      have h_step_49320 : aux_sym_2 D w v ≤ m := by rw [hm, aux_sym_9897, one_mul]; exact le_max_left _ _
      have k := le_of_valuation_derivation_lem_56 D w δ hap h2 (a := v 2) (b := v 0) (c := v 1) (d := v 3) (N := N)
        (by linear_combination hs) (aux_sym_8036 2) (aux_sym_8036 0) (aux_sym_8036 1) (aux_sym_8036 3) (hle 2) (hle 0) (hle 1) (hle 3)
      rw [eq_of_derivation_lem_41 D δ (v 2 / v 3) (v 1 / v 3)] at k
      have e1 := eq_of_valuation_lem_125 w k
      rw [map_mul, map_mul, Valuation.map_neg, h0, h2'] at e1
      have eA := aux_eq_lem_9586 aux_sym_6804.ne' e1
      have aux_sym_4684 := hD (v 0) (v 1) (v 3) (aux_sym_8036 0) (aux_sym_8036 1) (aux_sym_8036 3)
      rw [eq_of_derivation_lem_41 D δ (v 1 / v 0) (v 3 / v 0)] at aux_sym_4684
      have eB := eq_of_valuation_lem_5 w aux_sym_4684
      rw [Valuation.map_neg] at eB
      have aux_sym_2158 := (aux_eq_lem_7929 eA (le_max_left _ (max (w (aux_sym_165 D (v 0 / v 1)))
        (max (w (aux_sym_165 D (v 1 / v 3))) (w (aux_sym_165 D (v 3 / v 0))))))).symm.trans
        (aux_eq_lem_7929 eB (le_max_right (w (aux_sym_165 D (v 1 / v 3))) _))
      have aux_sym_7858 := aux_eq_lem_9770 _ hf aux_sym_2158
      have aux_sym_6889 : P * w (aux_sym_165 D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 0) * w (v 2) * (w (v 1) * w (v 3)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (aux_le_lem_9337 _ _ _ _ _ _ aux_sym_6804 (hle 0) (hle 2)) (le_trans ?_ h_step_49320)
        rw [← hpp]; exact le_of_valuation_derivation_lem_209 D w v 1 3
      have aux_sym_4933 : P * w (aux_sym_165 D (v 0 / v 1)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 2) * w (v 3) * (w (v 0) * w (v 1)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (aux_le_lem_9337 _ _ _ _ _ _ aux_sym_6804 (hle 2) (hle 3)) (le_trans ?_ h_step_49320)
        rw [← hpp]; exact le_of_valuation_derivation_lem_209 D w v 0 1
      have h_step_46880 : P * w (aux_sym_165 D (v 3 / v 0)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 1) * w (v 2) * (w (v 3) * w (v 0)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (aux_le_lem_9337 _ _ _ _ _ _ aux_sym_6804 (hle 1) (hle 2)) (le_trans ?_ h_step_49320)
        rw [← hpp]; exact le_of_valuation_derivation_lem_209 D w v 3 0
      have hb := aux_le_lem_7948 _ hf aux_sym_6889 (aux_le_lem_7948 _ hf aux_sym_4933 (aux_le_lem_7948 _ hf aux_sym_6889 h_step_46880))
      rw [hjs, h_step_9721]
      exact (aux_eq_lem_7929 aux_sym_7858 hb).symm
    · have h_step_8682 : w (v 2) < N := lt_of_le_of_ne (hle 2) h2'
      have h3 : w (v 3) = N := by
        by_contra h3
        exact of_valuation_lem_26 w hs (by rw [h0]; exact h_step_48525) (by rw [h0]; exact h_step_8682)
          (by rw [h0]; exact lt_of_le_of_ne (hle 3) h3)
      exact (of_valuation_derivation_lem_8 D w v aux_sym_6589 hn h0 h3 h_step_48525 h_step_8682).elim

theorem of_valuation_derivation_lem_30 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v)
    (hN : ¬ aux_sym_7087 D w v) (hN' : ¬ aux_sym_7087 D w (v ∘ Equiv.swap 0 1)) (h0 : w (v 0) < aux_sym_4 w v)
    (h1 : w (v 1) < aux_sym_4 w v)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (aux_sym_4775 D δ (a / c) (b / c) - aux_sym_4775 D δ (b / a) (c / a)) ≤
        max (w (aux_sym_165 D (a / b))) (max (w (aux_sym_165 D (b / c))) (w (aux_sym_165 D (c / a))))) :
    max (aux_sym_6248 D w δ (v ∘ Equiv.swap 0 1)) (max (aux_sym_43 w v * aux_sym_2 D w v) (aux_sym_6 D w v)) =
      max (aux_sym_6248 D w δ v) (max (aux_sym_43 w v * aux_sym_2 D w v) (aux_sym_6 D w v)) := by
  have aux_sym_8036 := aux_sym_6589.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := aux_sym_6589.eq; rwa [Fin.sum_univ_four] at this
  set N := aux_sym_4 w v with h_step_3918
  have aux_sym_6804 : 0 < N := lt_of_le_of_lt zero_le (lt_of_le_of_lt' h0.le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 0))))
  have hle : ∀ i, w (v i) ≤ N := fun i => le_of_valuation_lem_287 w v i
  have h23 : w (v 2) = N ∧ w (v 3) = N := by
    obtain ⟨i, hi⟩ := eq_of_valuation_lem_103 w v
    fin_cases i
    · exact absurd hi (ne_of_lt h0)
    · exact absurd hi (ne_of_lt h1)
    · have hi' : w (v 2) = N := hi
      refine ⟨hi', ?_⟩
      by_contra h3
      exact of_valuation_lem_26 w (a := v 2) (b := v 0) (c := v 1) (d := v 3)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 3) h3)
    · have hi' : w (v 3) = N := hi
      refine ⟨?_, hi'⟩
      by_contra h2
      exact of_valuation_lem_26 w (a := v 3) (b := v 0) (c := v 1) (d := v 2)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 2) h2)
  obtain ⟨h2, h3⟩ := h23
  set P := w (∏ i, v i) with h_step_28935
  have hP : P = w (v 0) * w (v 1) * w (v 2) * w (v 3) := by
    rw [h_step_28935, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (aux_sym_43 w v * aux_sym_2 D w v) (aux_sym_6 D w v) with hm
  have hf : Monotone (fun x : Γ => P * x ^ 7 / N ^ 4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos aux_sym_6804 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have hpp : ∀ i j, pp D w v i j = w (v i) * w (v j) * w (aux_sym_165 D (v i / v j)) ^ 7 / N ^ 2 :=
    fun i j => eq_of_valuation_derivation_lem_8 D w v i j
  have h_step_9721 : aux_sym_6248 D w δ v = P * w (aux_sym_4775 D δ (v 3 / v 1) (v 0 / v 1)) ^ 7 / N ^ 4 := by
    unfold aux_sym_6248
    rw [if_neg hN, if_neg h0.ne, aux_eq_lem_6982, prod_eq_of_valuation_derivation_lem_5, prod_eq_lem_151,
      eq_of_valuation_lem_171]
    rfl
  have hjs : aux_sym_6248 D w δ (v ∘ Equiv.swap 0 1) =
      P * w (aux_sym_4775 D δ (v 3 / v 0) (v 1 / v 0)) ^ 7 / N ^ 4 := by
    unfold aux_sym_6248
    rw [if_neg hN', if_neg (by rw [eq_of_valuation_lem_171]; exact h1.ne), aux_lem_26254,
      prod_eq_of_valuation_derivation_lem_5, prod_eq_lem_151, eq_of_valuation_lem_171]
    rfl
  have aux_sym_9897 : aux_sym_43 w v = max (w (v 0)) (w (v 1)) / N := by
    unfold aux_sym_43
    rw [← h_step_3918, show max (w (v 2)) (w (v 3)) = N by rw [h2, h3, max_self],
      min_eq_left (max_le (hle 0) (hle 1))]
  have d1 := hD (v 3) (v 0) (v 1) (aux_sym_8036 3) (aux_sym_8036 0) (aux_sym_8036 1)
  have d2 := hD (v 0) (v 1) (v 3) (aux_sym_8036 0) (aux_sym_8036 1) (aux_sym_8036 3)
  rw [eq_of_derivation_lem_41 D δ (v 1 / v 0) (v 3 / v 0)] at d2
  have eA := eq_of_valuation_lem_5 w d1
  have eB := eq_of_valuation_lem_5 w d2
  rw [Valuation.map_neg] at eB
  have aux_sym_2158 := (aux_eq_lem_7929 eA (le_max_left _ (max (w (aux_sym_165 D (v 0 / v 1)))
    (max (w (aux_sym_165 D (v 1 / v 3))) (w (aux_sym_165 D (v 3 / v 0))))))).trans
    (aux_eq_lem_7929 eB (le_max_right (max (w (aux_sym_165 D (v 3 / v 0)))
      (max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 1 / v 3))))) _))
  have aux_sym_7858 := aux_eq_lem_9770 _ hf aux_sym_2158
  have h_step_46880 : P * w (aux_sym_165 D (v 3 / v 0)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 1) * w (v 2) * (w (v 3) * w (v 0)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (aux_le_lem_4141 _ _ _ _ _ _ aux_sym_6804 (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, aux_sym_9897]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right aux_sym_6804).mpr (le_max_right _ _))
      (le_of_valuation_derivation_lem_209 D w v 3 0)
  have aux_sym_6889 : P * w (aux_sym_165 D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 0) * w (v 2) * (w (v 1) * w (v 3)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (aux_le_lem_4141 _ _ _ _ _ _ aux_sym_6804 (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, aux_sym_9897]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right aux_sym_6804).mpr (le_max_left _ _))
      (le_of_valuation_derivation_lem_209 D w v 1 3)
  have aux_sym_4933 : P * w (aux_sym_165 D (v 0 / v 1)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 2) * w (v 3) * (w (v 0) * w (v 1)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (aux_le_lem_9337 _ _ _ _ _ _ aux_sym_6804 (hle 2) (hle 3))
      (le_trans ?_ (le_max_right _ _))
    rw [← hpp]; unfold aux_sym_6; exact le_max_left _ _
  have hb := aux_le_lem_7948 _ hf (aux_le_lem_7948 _ hf h_step_46880 (aux_le_lem_7948 _ hf aux_sym_4933 aux_sym_6889))
    (aux_le_lem_7948 _ hf aux_sym_4933 (aux_le_lem_7948 _ hf aux_sym_6889 h_step_46880))
  rw [hjs, h_step_9721]
  exact (aux_eq_lem_7929 aux_sym_7858 hb).symm

theorem eq_of_valuation_derivation_lem_215 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : aux_sym_9507) (aux_sym_6589 : aux_sym_9970 D v)
    (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) (hn : aux_sym_6 D w v < aux_sym_2 D w v)
    (hN : ¬ aux_sym_7087 D w v) : aux_sym_5278 D w δ (v ∘ Equiv.swap 0 1) = aux_sym_5278 D w δ v := by
  have aux_sym_8036 := aux_sym_6589.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := aux_sym_6589.eq; rwa [Fin.sum_univ_four] at this
  have h2 : (2 : F) ≠ 0 := by
    have e : (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (aux_sym_4775 D δ (a / c) (b / c) - aux_sym_4775 D δ (b / a) (c / a)) ≤
        max (w (aux_sym_165 D (a / b))) (max (w (aux_sym_165 D (b / c))) (w (aux_sym_165 D (c / a)))) :=
    fun a b c ha hb hc => le_of_valuation_derivation_lem_199 D w δ hw hap a b c ha hb hc
  have aux_sym_6804 : 0 < aux_sym_4 w v := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 0)))
    (le_of_valuation_lem_287 w v 0)
  have hnA : aux_sym_4 w (v ∘ Equiv.swap 0 1) = aux_sym_4 w v := eq_of_valuation_lem_171 w v _
  have hep : aux_sym_2 D w (v ∘ Equiv.swap 0 1) = aux_sym_2 D w v := (iff_of_valuation_derivation_lem_10 D w v (Equiv.swap 0 1)).1
  have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have aux_sym_7098 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  have hnn : aux_sym_6 D w (v ∘ Equiv.swap 0 1) = aux_sym_6 D w v := by
    unfold aux_sym_6
    rw [eq_of_valuation_derivation_lem_23, eq_of_valuation_derivation_lem_23, Equiv.swap_apply_left, Equiv.swap_apply_right, s2, aux_sym_7098,
      aux_sym_628]
  have aux_sym_9897 : aux_sym_43 w (v ∘ Equiv.swap 0 1) = aux_sym_43 w v := by
    unfold aux_sym_43; rw [hnA]; congr 2; exact max_comm _ _
  have hbe : w ((v ∘ Equiv.swap 0 1) 0 + (v ∘ Equiv.swap 0 1) 1) = w (v 0 + v 1) := by
    show w (v 1 + v 0) = _; rw [add_comm]
  have hN' : ¬ aux_sym_7087 D w (v ∘ Equiv.swap 0 1) := by
    rintro ⟨-, aux_sym_2961, h_step_27671⟩
    change w (v 1 + v 0) < w (v 0) at aux_sym_2961
    change w (v 1 + v 0) < w (v 3) at h_step_27671
    rw [add_comm] at aux_sym_2961 h_step_27671
    have := eq_of_valuation_lem_63 w aux_sym_2961
    exact hN ⟨hn, this ▸ aux_sym_2961, h_step_27671⟩
  have hsN : aux_sym_43 w v ≤ w (v 0 + v 1) / aux_sym_4 w v := by
    unfold aux_sym_43
    refine (div_le_div_iff_of_pos_right aux_sym_6804).mpr ?_
    by_cases hb1 : w (v 0 + v 1) < w (v 1)
    · have h_step_52102 : w (v 3) ≤ w (v 0 + v 1) := not_lt.mp (fun h => hN ⟨hn, hb1, h⟩)
      refine min_le_of_right_le ?_
      have e : w (v 0 + v 1) = w (v 2 + v 3) := by
        rw [show v 0 + v 1 = -(v 2 + v 3) by linear_combination hs, Valuation.map_neg]
      rw [e] at h_step_52102 ⊢; exact le_of_valuation_lem_442 w h_step_52102
    · exact min_le_of_left_le (le_of_valuation_lem_442 w (not_lt.mp hb1))
  have hs0 : 0 < aux_sym_43 w v := by
    unfold aux_sym_43
    refine zero_lt_iff.mpr (div_ne_zero (ne_of_gt (lt_min ?_ ?_)) aux_sym_6804.ne')
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 0)))
        (le_max_left _ _)
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 2)))
        (le_max_left _ _)
  have hT : (aux_sym_43 w v * aux_sym_2 D w v) ^ 14 ≤
      ((w (v 0 + v 1) / aux_sym_4 w v) ^ 7 * aux_sym_2 D w v ^ 2 / aux_sym_43 w v ^ 5) ^ 7 := by
    rw [show (aux_sym_43 w v * aux_sym_2 D w v) ^ 14 = ((aux_sym_43 w v * aux_sym_2 D w v) ^ 2) ^ 7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    have e : (aux_sym_43 w v * aux_sym_2 D w v) ^ 2 = aux_sym_43 w v ^ 7 * aux_sym_2 D w v ^ 2 / aux_sym_43 w v ^ 5 := by
      rw [eq_div_iff (pow_ne_zero 5 hs0.ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [e]
    exact (div_le_div_iff_of_pos_right (pow_pos hs0 5)).mpr
      (mul_le_mul_left (pow_le_pow_left' hsN 7) _)
  have aux_sym_5952 : max (aux_sym_6248 D w δ (v ∘ Equiv.swap 0 1)) (max (aux_sym_43 w v * aux_sym_2 D w v) (aux_sym_6 D w v)) =
      max (aux_sym_6248 D w δ v) (max (aux_sym_43 w v * aux_sym_2 D w v) (aux_sym_6 D w v)) := by
    by_cases h0 : w (v 0) = aux_sym_4 w v
    · exact of_valuation_derivation_lem_48 D w δ v aux_sym_6589 hap h2 hn hN hN' h0 hD
    · by_cases h1 : w (v 1) = aux_sym_4 w v
      · have hu : aux_sym_9970 D (v ∘ Equiv.swap 0 1) := (iff_of_valuation_derivation_lem_10 D w v _).2.2 aux_sym_6589
        have h_step_51869 : (v ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = v := by
          funext i; simp [Equiv.swap_apply_self]
        have := of_valuation_derivation_lem_48 D w δ (v ∘ Equiv.swap 0 1) hu hap h2 (by rw [hnn, hep]; exact hn)
          hN' (by rw [h_step_51869]; exact hN) (by rw [hnA]; exact h1) hD
        rw [h_step_51869, aux_sym_9897, hep, hnn] at this
        exact this.symm
      · exact of_valuation_derivation_lem_30 D w δ v aux_sym_6589 hN hN' (lt_of_le_of_ne (le_of_valuation_lem_287 w v 0) h0)
          (lt_of_le_of_ne (le_of_valuation_lem_287 w v 1) h1) hD
  unfold aux_sym_5278
  rw [hep, hnn, aux_sym_9897, hbe, hnA]
  exact aux_lem_626 _ _ _ _ _ _ hn.le hT aux_sym_5952

theorem aux_le_lem_10646 (aux_sym_2 nn sc j : Γ) (aux_sym_8036 : nn ≤ aux_sym_2) (aux_sym_9897 : sc ≤ 1) (hj : j ≤ nn) :
    (sc * aux_sym_2) ^ 6 * j ^ 8 ≤ (aux_sym_2 * nn) ^ 7 ∧ j ^ 14 ≤ (aux_sym_2 * nn) ^ 7 := by
  constructor
  · calc (sc * aux_sym_2) ^ 6 * j ^ 8 ≤ (1 * aux_sym_2) ^ 6 * nn ^ 8 := by gcongr
      _ = aux_sym_2 ^ 6 * nn ^ 7 * nn := by rw [one_mul, pow_succ nn      7, mul_assoc]
      _ ≤ aux_sym_2 ^ 6 * nn ^ 7 * aux_sym_2 := by gcongr
      _ = (aux_sym_2 * nn) ^ 7 := by rw [mul_pow, pow_succ aux_sym_2 6, mul_right_comm]
  · calc j ^ 14 ≤ nn ^ 14 := by gcongr
      _ = nn ^ 7 * nn ^ 7 := by rw [← pow_add]
      _ ≤ aux_sym_2 ^ 7 * nn ^ 7 := by gcongr
      _ = (aux_sym_2 * nn) ^ 7 := by rw [mul_pow]

theorem aux_le_lem_5907 (aux_sym_2 sc j γ : Γ) (aux_sym_9897 : sc ≠ 0) (hγ : γ ≤ sc)
    (hj : j * sc ^ 6 ≤ γ ^ 7 * aux_sym_2) :
    (sc * aux_sym_2) ^ 6 * j ^ 8 ≤ (γ ^ 7 * aux_sym_2 ^ 2 / sc ^ 5) ^ 7 ∧
      j ^ 14 ≤ (γ ^ 7 * aux_sym_2 ^ 2 / sc ^ 5) ^ 7 := by
  have hs : (0 : Γ) < sc := zero_lt_iff.2 aux_sym_9897
  have h_step_18467 : (0 : Γ) < sc ^ 35 := pow_pos hs 35
  have e : (γ ^ 7 * aux_sym_2 ^ 2 / sc ^ 5) ^ 7 = γ ^ 49 * aux_sym_2 ^ 14 / sc ^ 35 := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  constructor
  · rw [le_div_iff₀ h_step_18467]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 7)).1 ?_
    calc (sc * aux_sym_2) ^ 6 * j ^ 8 * sc ^ 35 * sc ^ 7 = aux_sym_2 ^ 6 * (j * sc ^ 6) ^ 8 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ aux_sym_2 ^ 6 * (γ ^ 7 * aux_sym_2) ^ 8 := by gcongr
      _ = γ ^ 49 * aux_sym_2 ^ 14 * γ ^ 7 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ ^ 49 * aux_sym_2 ^ 14 * sc ^ 7 := by gcongr
  · rw [le_div_iff₀ h_step_18467]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 49)).1 ?_
    calc j ^ 14 * sc ^ 35 * sc ^ 49 = (j * sc ^ 6) ^ 14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ (γ ^ 7 * aux_sym_2) ^ 14 := by gcongr
      _ = γ ^ 49 * γ ^ 49 * aux_sym_2 ^ 14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ ^ 49 * sc ^ 49 * aux_sym_2 ^ 14 := by gcongr
      _ = γ ^ 49 * aux_sym_2 ^ 14 * sc ^ 49 := by rw [mul_right_comm]

theorem finset_eq_lem_115 {α : Type} [SemilatticeSup α] [OrderBot α] (f : Fin 4 → α)
    (σ : Equiv.Perm (Fin 4)) : (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem eq_of_derivation_lem_729 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_165 D (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  unfold aux_sym_165
  have hab : a / b ≠ 0 := div_ne_zero ha hb
  field_simp
  field_simp at h
  linear_combination (-1) * h

theorem le_of_valuation_lem_124 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have h2 : w (δ (1 + -1) - δ 1 - δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simpa using this
  have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, h0]; ring
  rw [e]
  exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2) h1

theorem le_of_valuation_lem_63 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (b g : F) (hbg : w b ≤ w g) : w (δ (b - g) - δ b + δ g) ≤ w 2 * w g := by
  have h1 : w (δ (b + -g) - δ b - δ (-g)) ≤ w 2 * w g := by
    have := hap.add b (-g)
    rwa [Valuation.map_neg, max_eq_right hbg] at this
  have h2 : w (δ (-1 * g) - -1 * δ g - g * δ (-1)) ≤ w 2 * w g := by
    have := hap.mul (-1) g
    rwa [Valuation.map_neg, map_one, one_mul] at this
  have h3 : w (g * δ (-1)) ≤ w 2 * w g := by
    rw [map_mul, mul_comm]; exact mul_le_mul' (le_of_valuation_lem_124 w δ hap) le_rfl
  have e : δ (b - g) - δ b + δ g = (δ (b + -g) - δ b - δ (-g)) +
      (δ (-1 * g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by
    rw [neg_one_mul, ← sub_eq_add_neg]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ h1 h2) h3

theorem le_of_valuation_derivation_lem_314 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (u0 u1 aux_sym_10939 : F)
    (h0 : u0 ≠ 0) (h1 : u1 ≠ 0) (h3 : aux_sym_10939 ≠ 0) (hbe : u0 + u1 ≠ 0) (hlt : w (u0 + u1) ≤ w u1)
    (heq : w u0 = w u1) :
    w ((u1 + u0) * aux_sym_4775 D δ (u0 / aux_sym_10939) ((u1 + u0) / aux_sym_10939) / (u0 * aux_sym_10939) +
      (u1 / u0) ^ 2 * ((u0 + u1) * aux_sym_4775 D δ (u1 / aux_sym_10939) ((u0 + u1) / aux_sym_10939) / (u1 * aux_sym_10939))) * w u1 ≤
      w (D ((u0 + u1) / aux_sym_10939)) := by
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  rw [add_comm u1 u0]
  have hbg : w ((u0 + u1) / aux_sym_10939) ≤ w (u1 / aux_sym_10939) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right hlt zero_le
  have hh : u0 / aux_sym_10939 = (u0 + u1) / aux_sym_10939 - u1 / aux_sym_10939 := by ring
  have h_step_1806 := le_of_valuation_lem_63 w δ hap _ _ hbg
  rw [← hh] at h_step_1806
  have hD : D (u0 / aux_sym_10939) = D ((u0 + u1) / aux_sym_10939) - D (u1 / aux_sym_10939) := by rw [hh, map_sub]
  have hδ : δ (u0 / aux_sym_10939) = (δ (u0 / aux_sym_10939) - δ ((u0 + u1) / aux_sym_10939) + δ (u1 / aux_sym_10939)) +
      δ ((u0 + u1) / aux_sym_10939) - δ (u1 / aux_sym_10939) := by ring
  have key : (u0 + u1) * aux_sym_4775 D δ (u0 / aux_sym_10939) ((u0 + u1) / aux_sym_10939) / (u0 * aux_sym_10939) +
      (u1 / u0) ^ 2 * ((u0 + u1) * aux_sym_4775 D δ (u1 / aux_sym_10939) ((u0 + u1) / aux_sym_10939) / (u1 * aux_sym_10939)) =
      (δ (u0 / aux_sym_10939) - δ ((u0 + u1) / aux_sym_10939) + δ (u1 / aux_sym_10939)) * D ((u0 + u1) / aux_sym_10939) * aux_sym_10939 /
        (2 * u0 ^ 2) := by
    unfold aux_sym_4775 symbol
    rw [hD]
    generalize δ (u0 / aux_sym_10939) - δ ((u0 + u1) / aux_sym_10939) + δ (u1 / aux_sym_10939) = e at hδ ⊢
    rw [hδ]
    generalize δ ((u0 + u1) / aux_sym_10939) = P
    generalize δ (u1 / aux_sym_10939) = Q
    generalize D ((u0 + u1) / aux_sym_10939) = R
    generalize D (u1 / aux_sym_10939) = S
    field_simp
    ring
  rw [key]
  generalize δ (u0 / aux_sym_10939) - δ ((u0 + u1) / aux_sym_10939) + δ (u1 / aux_sym_10939) = e at h_step_1806 ⊢
  have aux_sym_5848 : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hw1 : (0 : Γ) < w u1 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h1)
  have h_step_26305 : (0 : Γ) < w aux_sym_10939 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h3)
  have he : w e * w aux_sym_10939 ≤ w 2 * w u1 := by
    rw [map_div₀] at h_step_1806
    have := mul_le_mul' h_step_1806 (le_refl (w aux_sym_10939))
    rwa [mul_assoc, div_mul_cancel₀ _ h_step_26305.ne'] at this
  rw [map_div₀, map_mul, map_mul, map_mul, map_pow, heq, div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos aux_sym_5848 (pow_pos hw1 2))]
  calc w e * w (D ((u0 + u1) / aux_sym_10939)) * w aux_sym_10939 * w u1 =
        (w e * w aux_sym_10939) * (w (D ((u0 + u1) / aux_sym_10939)) * w u1) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
    _ ≤ (w 2 * w u1) * (w (D ((u0 + u1) / aux_sym_10939)) * w u1) := by gcongr
    _ = w (D ((u0 + u1) / aux_sym_10939)) * (w 2 * w u1 ^ 2) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel

theorem eq_of_valuation_lem_378 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (aux_sym_3145 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) :
    aux_sym_4 w v = max (w (v 1)) (w (v 3)) ∧ aux_sym_43 w v = min (w (v 1)) (w (v 3)) / aux_sym_4 w v := by
  have hnA : aux_sym_4 w v = max (w (v 1)) (w (v 3)) := by
    unfold aux_sym_4
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · show w (v 0) ≤ _; rw [aux_sym_3145]; exact le_max_left _ _
      · exact le_max_left _ _
      · show w (v 2) ≤ _; rw [h23]; exact le_max_right _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  refine ⟨hnA, ?_⟩
  unfold aux_sym_43; rw [aux_sym_3145, h23, max_self, max_self]

theorem eq_of_valuation_lem_155 {F : Type} [Field F] (w : Valuation F Γ) {A B r : F} (hr : w r = 1)
    (h : A = r * B) : w A = w B := by
  rw [h, map_mul, hr, one_mul]

theorem le_of_valuation_lem_132 {F : Type} [Field F] (w : Valuation F Γ) (A z z' : F) (h : w z ≤ w z') :
    w (A * z ^ 7) ≤ w (A * z' ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]; gcongr

theorem eq_of_derivation_lem_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a0 a1 a3 : F} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h3 : a3 ≠ 0) :
    a3 * D ((a0 + a1) / a3) = (a0 + a1) * aux_sym_165 D (a1 / a3) + a0 * aux_sym_165 D (a0 / a1) := by
  rw [eq_of_derivation_lem_729 D h1 h3, eq_of_derivation_lem_729 D h0 h1, Derivation.leibniz_div, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_514 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a0 a1 a2 a3 : F} (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) (hs : a0 + a1 + a2 + a3 = 0) :
    D ((a0 + a1) / a3) = -((a2 / a3) * aux_sym_165 D (a2 / a3)) := by
  have e : a0 + a1 = -(a2 + a3) := by linear_combination hs
  rw [e, eq_of_derivation_lem_729 D h2 h3, Derivation.leibniz_div, map_neg, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem aux_sym_3007 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v) (aux_sym_3145 : w (v 0) = w (v 1))
    (h23 : w (v 2) = w (v 3)) (y : F) (hy : w y * w (v 1) ≤ w (D ((v 0 + v 1) / v 3))) :
    w ((∏ i, v i) * y ^ 7) * aux_sym_4 w v ^ 3 ≤ aux_sym_6 D w v ∨
      w ((∏ i, v i) * y ^ 7) * aux_sym_4 w v ^ 3 * aux_sym_43 w v ^ 6 ≤
        (w (v 0 + v 1) / aux_sym_4 w v) ^ 7 * aux_sym_2 D w v := by
  have n0 := aux_sym_6589.ne 0
  have n1 := aux_sym_6589.ne 1
  have aux_sym_6544 := aux_sym_6589.ne 2
  have aux_sym_1186 := aux_sym_6589.ne 3
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := aux_sym_6589.eq; rwa [Fin.sum_univ_four] at this
  have aux_sym_8200 : ∏ i, v i = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four _
  obtain ⟨hnA, aux_sym_9897⟩ := eq_of_valuation_lem_378 w v aux_sym_3145 h23
  have hpp : ∀ i j, pp D w v i j ≤ aux_sym_2 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have h_step_12241 : w (v 0 / v 1) = 1 := by
    rw [map_div₀, aux_sym_3145, div_self ((Valuation.ne_zero_iff w).2 n1)]
  have h_step_3635 : w (v 2 / v 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 aux_sym_1186)]
  have p1 : (0 : Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have aux_sym_838 : (0 : Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 aux_sym_1186)
  have h_step_46571 := eq_of_derivation_lem_514 D aux_sym_6544 aux_sym_1186 hs
  rcases le_total (w (v 3)) (w (v 1)) with hA | hB
  ·
    left
    unfold aux_sym_6
    refine le_trans ?_ (le_max_right (pp D w v 0 1) (pp D w v 2 3))
    unfold pp
    rw [hnA, max_eq_left hA, le_div_iff₀ (pow_pos p1 2)]
    have key : w ((∏ i, v i) * y ^ 7 * v 1 ^ 5) ≤ w (v 2 * v 3 * aux_sym_165 D (v 2 / v 3) ^ 7) := by
      calc w ((∏ i, v i) * y ^ 7 * v 1 ^ 5) = w ((∏ i, v i) / v 1 ^ 2 * (y * v 1) ^ 7) := by
            congr 1; field_simp
        _ ≤ w ((∏ i, v i) / v 1 ^ 2 * D ((v 0 + v 1) / v 3) ^ 7) :=
            le_of_valuation_lem_132 w _ _ _ (by rw [map_mul]; exact hy)
        _ = w (v 2 * v 3 * aux_sym_165 D (v 2 / v 3) ^ 7) := by
            apply eq_of_valuation_lem_155 w (r := -((v 0 / v 1) * (v 2 / v 3) ^ 7))
              (by rw [Valuation.map_neg, map_mul, map_pow, h_step_12241, h_step_3635, one_pow, one_mul])
            rw [h_step_46571, aux_sym_8200]; field_simp
    simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key
  ·
    have hW := eq_of_derivation_lem_102 D n0 n1 aux_sym_1186
    have h_step_40754 : w (y * v 1 * v 3) ≤ w (v 3 * D ((v 0 + v 1) / v 3)) := by
      rw [map_mul, map_mul, map_mul, mul_comm (w (v 3))]; exact mul_le_mul' hy le_rfl
    have h_step_39649 : w (v 3 * D ((v 0 + v 1) / v 3)) ≤
        max (w ((v 0 + v 1) * aux_sym_165 D (v 1 / v 3))) (w (v 0 * aux_sym_165 D (v 0 / v 1))) := by
      rw [hW]; exact Valuation.map_add _ _ _
    rcases le_max_iff.1 (h_step_40754.trans h_step_39649) with hi | hi
    · right
      refine le_trans ?_ (mul_le_mul' le_rfl (hpp 1 3))
      unfold pp
      rw [aux_sym_9897, hnA, max_eq_right hB, min_eq_left hB]
      have key : w ((∏ i, v i) * y ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 6) ≤
          w (((v 0 + v 1) / v 3) ^ 7 * (v 1 * v 3 * aux_sym_165 D (v 1 / v 3) ^ 7 / v 3 ^ 2)) := by
        calc w ((∏ i, v i) * y ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 6) =
              w ((∏ i, v i) * v 3 ^ 3 * (v 1 / v 3) ^ 6 / (v 1 * v 3) ^ 7 *
                (y * v 1 * v 3) ^ 7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i) * v 3 ^ 3 * (v 1 / v 3) ^ 6 / (v 1 * v 3) ^ 7 *
                ((v 0 + v 1) * aux_sym_165 D (v 1 / v 3)) ^ 7) := le_of_valuation_lem_132 w _ _ _ hi
          _ = w (((v 0 + v 1) / v 3) ^ 7 * (v 1 * v 3 * aux_sym_165 D (v 1 / v 3) ^ 7 / v 3 ^ 2)) := by
              apply eq_of_valuation_lem_155 w (r := (v 0 / v 1) * (v 2 / v 3))
                (by rw [map_mul, h_step_12241, h_step_3635, one_mul])
              rw [aux_sym_8200]; field_simp
      simpa only [map_mul, map_pow, map_div₀] using key
    · left
      unfold aux_sym_6
      refine le_trans ?_ (le_max_left (pp D w v 0 1) (pp D w v 2 3))
      unfold pp
      rw [hnA, max_eq_right hB, le_div_iff₀ (pow_pos aux_sym_838 2)]
      have key : w ((∏ i, v i) * y ^ 7 * v 3 ^ 5) ≤ w (v 0 * v 1 * aux_sym_165 D (v 0 / v 1) ^ 7) := by
        calc w ((∏ i, v i) * y ^ 7 * v 3 ^ 5) =
              w ((∏ i, v i) * v 3 ^ 5 / (v 1 * v 3) ^ 7 * (y * v 1 * v 3) ^ 7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i) * v 3 ^ 5 / (v 1 * v 3) ^ 7 * (v 0 * aux_sym_165 D (v 0 / v 1)) ^ 7) :=
              le_of_valuation_lem_132 w _ _ _ hi
          _ = w (v 0 * v 1 * aux_sym_165 D (v 0 / v 1) ^ 7) := by
              apply eq_of_valuation_lem_155 w (r := (v 0 / v 1) ^ 7 * (v 2 / v 3))
                (by rw [map_mul, map_pow, h_step_12241, h_step_3635, one_pow, one_mul])
              rw [aux_sym_8200]; field_simp
      simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key

theorem eq_of_valuation_derivation_lem_273 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : aux_sym_9507) (aux_sym_6589 : aux_sym_9970 D v)
    (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) (hn : aux_sym_6 D w v < aux_sym_2 D w v)
    (hN : aux_sym_7087 D w v) : aux_sym_5278 D w δ (v ∘ Equiv.swap 0 1) = aux_sym_5278 D w δ v := by
  have n0 := aux_sym_6589.ne 0
  have n1 := aux_sym_6589.ne 1
  have aux_sym_1186 := aux_sym_6589.ne 3
  have hbe : v 0 + v 1 ≠ 0 := aux_sym_6589.off 0 1 (by decide)
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := aux_sym_6589.eq; rwa [Fin.sum_univ_four] at this
  have hb1 : w (v 0 + v 1) < w (v 1) := hN.2.1
  have h_step_52102 : w (v 0 + v 1) < w (v 3) := hN.2.2
  have aux_sym_3145 : w (v 0) = w (v 1) := by
    have e : v 0 = (v 0 + v 1) + -v 1 := by ring
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have h23 : w (v 2) = w (v 3) := by
    have e : v 2 = -(v 0 + v 1) + -v 3 := by linear_combination hs
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have p1 : (0 : Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have aux_sym_838 : (0 : Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 aux_sym_1186)
  obtain ⟨hnA, aux_sym_9897⟩ := eq_of_valuation_lem_378 w v aux_sym_3145 h23
  have e0 : (v ∘ Equiv.swap 0 1) 0 = v 1 := by simp
  have e1 : (v ∘ Equiv.swap 0 1) 1 = v 0 := by simp
  have e2 : (v ∘ Equiv.swap 0 1) 2 = v 2 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have aux_sym_7858 : (v ∘ Equiv.swap 0 1) 3 = v 3 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have h_step_8532 : aux_sym_4 w (v ∘ Equiv.swap 0 1) = aux_sym_4 w v :=
    finset_eq_lem_115 (fun i => w (v i)) (Equiv.swap 0 1)
  have h_step_20194 : aux_sym_2 D w (v ∘ Equiv.swap 0 1) = aux_sym_2 D w v := (iff_of_valuation_derivation_lem_10 D w v (Equiv.swap 0 1)).1
  have h_step_869 : pp D w (v ∘ Equiv.swap 0 1) 0 1 = pp D w v 0 1 := by
    unfold pp
    rw [h_step_8532, e0, e1]
    congr 1
    rw [eq_of_derivation_lem_729 D n1 n0, eq_of_derivation_lem_729 D n0 n1]
    have e : v 1 * v 0 * (D (v 1) / v 1 - D (v 0) / v 0) ^ 7 =
        -(v 0 * v 1 * (D (v 0) / v 0 - D (v 1) / v 1) ^ 7) := by ring
    rw [e, Valuation.map_neg]
  have h_step_46931 : pp D w (v ∘ Equiv.swap 0 1) 2 3 = pp D w v 2 3 := by
    unfold pp
    rw [h_step_8532, e2, aux_sym_7858]
  have hnn' : aux_sym_6 D w (v ∘ Equiv.swap 0 1) = aux_sym_6 D w v := by
    unfold aux_sym_6
    rw [h_step_869, h_step_46931]
  have h_step_31198 : aux_sym_43 w (v ∘ Equiv.swap 0 1) = aux_sym_43 w v := by
    unfold aux_sym_43
    rw [h_step_8532, e0, e1, e2, aux_sym_7858, max_comm (w (v 1))]
  have h_step_41068 : (v ∘ Equiv.swap 0 1) 0 + (v ∘ Equiv.swap 0 1) 1 = v 0 + v 1 := by
    rw [e0, e1, add_comm]
  have hN' : aux_sym_7087 D w (v ∘ Equiv.swap 0 1) := by
    refine ⟨by rw [hnn', h_step_20194]; exact hn, ?_, ?_⟩
    · rw [h_step_41068, e1, aux_sym_3145]; exact hb1
    · rw [h_step_41068, aux_sym_7858]; exact h_step_52102
  have h_step_38865 : ∏ i, (v ∘ Equiv.swap 0 1) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 1) v
  have hjs : aux_sym_6248 D w δ v = w ((∏ i, v i) * aux_sym_8883 D δ v ^ 7) * aux_sym_4 w v ^ 3 := by
    unfold aux_sym_6248; rw [if_pos hN]
  have h_step_36960 : aux_sym_6248 D w δ (v ∘ Equiv.swap 0 1) =
      w ((∏ i, v i) * aux_sym_8883 D δ (v ∘ Equiv.swap 0 1) ^ 7) * aux_sym_4 w v ^ 3 := by
    unfold aux_sym_6248; rw [if_pos hN', h_step_38865, h_step_8532]
  have h_step_45983 : aux_sym_43 w v ≤ 1 := by
    rw [aux_sym_9897, div_le_one₀ (by rw [hnA]; exact lt_max_of_lt_left p1), hnA]; exact min_le_max
  have h_step_48665 : aux_sym_43 w v ≠ 0 := by
    rw [aux_sym_9897]
    exact div_ne_zero (lt_min p1 aux_sym_838).ne' (by rw [hnA]; exact (lt_max_of_lt_left p1).ne')
  have hγ : w (v 0 + v 1) / aux_sym_4 w v ≤ aux_sym_43 w v := by
    rw [aux_sym_9897]; exact div_le_div_of_nonneg_right (le_min hb1.le h_step_52102.le) zero_le
  have aux_sym_2842 : ∀ y, w y * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) →
      max ((aux_sym_43 w v * aux_sym_2 D w v) ^ 6 * (w ((∏ i, v i) * y ^ 7) * aux_sym_4 w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * y ^ 7) * aux_sym_4 w v ^ 3) ^ 14) ≤
      max ((aux_sym_2 D w v * aux_sym_6 D w v) ^ 7)
        (((w (v 0 + v 1) / aux_sym_4 w v) ^ 7 * aux_sym_2 D w v ^ 2 / aux_sym_43 w v ^ 5) ^ 7) := by
    intro y hy
    rcases aux_sym_3007 D w v aux_sym_6589 aux_sym_3145 h23 y hy with h | h
    · have := aux_le_lem_10646 (aux_sym_2 D w v) (aux_sym_6 D w v) (aux_sym_43 w v) _ hn.le h_step_45983 h
      exact max_le (this.1.trans (le_max_left _ _)) (this.2.trans (le_max_left _ _))
    · have := aux_le_lem_5907 (aux_sym_2 D w v) (aux_sym_43 w v) _ _ h_step_48665 hγ h
      exact max_le (this.1.trans (le_max_right _ _)) (this.2.trans (le_max_right _ _))
  have hz : aux_sym_5278 D w δ v = max (max ((aux_sym_2 D w v * aux_sym_6 D w v) ^ 7)
      (((w (v 0 + v 1) / aux_sym_4 w v) ^ 7 * aux_sym_2 D w v ^ 2 / aux_sym_43 w v ^ 5) ^ 7))
      (max ((aux_sym_43 w v * aux_sym_2 D w v) ^ 6 * (w ((∏ i, v i) * aux_sym_8883 D δ v ^ 7) * aux_sym_4 w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * aux_sym_8883 D δ v ^ 7) * aux_sym_4 w v ^ 3) ^ 14)) := by
    unfold aux_sym_5278; rw [hjs]
  have hz' : aux_sym_5278 D w δ (v ∘ Equiv.swap 0 1) = max (max ((aux_sym_2 D w v * aux_sym_6 D w v) ^ 7)
      (((w (v 0 + v 1) / aux_sym_4 w v) ^ 7 * aux_sym_2 D w v ^ 2 / aux_sym_43 w v ^ 5) ^ 7))
      (max ((aux_sym_43 w v * aux_sym_2 D w v) ^ 6 *
          (w ((∏ i, v i) * aux_sym_8883 D δ (v ∘ Equiv.swap 0 1) ^ 7) * aux_sym_4 w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * aux_sym_8883 D δ (v ∘ Equiv.swap 0 1) ^ 7) * aux_sym_4 w v ^ 3) ^ 14)) := by
    unfold aux_sym_5278; rw [h_step_36960, h_step_20194, hnn', h_step_31198, h_step_41068, h_step_8532]
  by_cases hX : w (aux_sym_8883 D δ (v ∘ Equiv.swap 0 1)) = w (aux_sym_8883 D δ v)
  · rw [hz, hz']
    simp only [map_mul, map_pow, hX]
  · have hk : w (aux_sym_8883 D δ (v ∘ Equiv.swap 0 1) + (v 1 / v 0) ^ 2 * aux_sym_8883 D δ v) * w (v 1) ≤
        w (D ((v 0 + v 1) / v 3)) := by
      have hX' : aux_sym_8883 D δ (v ∘ Equiv.swap 0 1) =
          (v 1 + v 0) * aux_sym_4775 D δ (v 0 / v 3) ((v 1 + v 0) / v 3) / (v 0 * v 3) := by
        unfold aux_sym_8883; rw [e0, e1, aux_sym_7858]
      rw [hX']
      exact le_of_valuation_derivation_lem_314 D w δ hap (v 0) (v 1) (v 3) n0 n1 aux_sym_1186 hbe hb1.le aux_sym_3145
    have h_step_21484 : w ((v 1 / v 0) ^ 2 * aux_sym_8883 D δ v) = w (aux_sym_8883 D δ v) := by
      rw [map_mul, map_pow, map_div₀, aux_sym_3145, div_self p1.ne', one_pow, one_mul]
    rw [Valuation.map_add_of_distinct_val _ (by rw [h_step_21484]; exact hX)] at hk
    have hy' : w (aux_sym_8883 D δ (v ∘ Equiv.swap 0 1)) * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) :=
      le_trans (mul_le_mul' (le_max_left _ _) le_rfl) hk
    have hy : w (aux_sym_8883 D δ v) * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) := by
      rw [← h_step_21484]; exact le_trans (mul_le_mul' (le_max_right _ _) le_rfl) hk
    rw [hz, hz', max_eq_left (aux_sym_2842 _ hy), max_eq_left (aux_sym_2842 _ hy')]

theorem aux_ne_zero_lem_53 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h

theorem eq_of_derivation_lem_56 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_165 D (a / b) = aux_sym_165 D a - aux_sym_165 D b := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem eq_zero_of_derivation_lem_119 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a : F} (ha : a ≠ 0) : aux_sym_165 D (a / a) = 0 := by
  simp [aux_sym_165, div_self ha]

theorem eq_of_valuation_derivation_lem_232 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [eq_of_derivation_lem_56 D (hu i) (hu j), eq_of_derivation_lem_56 D (hu j) (hu i),
    show u j * u i * (aux_sym_165 D (u j) - aux_sym_165 D (u i)) ^ 7 =
      -(u i * u j * (aux_sym_165 D (u i) - aux_sym_165 D (u j)) ^ 7) by ring,
    Valuation.map_neg]

theorem le_of_valuation_derivation_lem_263 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (aux_sym_4775 D δ (a / c) (b / c) - ((δ a / a - δ c / c) * (aux_sym_165 D b - aux_sym_165 D c) -
      (δ b / b - δ c / c) * (aux_sym_165 D a - aux_sym_165 D c)) / 2) ≤
      max (w (aux_sym_165 D (a / c))) (w (aux_sym_165 D (b / c))) := by
  have h2 : (2 : F) ≠ 0 := aux_ne_zero_lem_53 (K := K)
  have aux_sym_5848 : 0 < w 2 := (Valuation.pos_iff w).mpr h2
  have h_step_15935 : w (δ a - a / c * δ c - c * δ (a / c)) ≤ w 2 * w a := by
    have := hap.mul (a / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ a hc] at this
  have h_step_42796 : w (δ b - b / c * δ c - c * δ (b / c)) ≤ w 2 * w b := by
    have := hap.mul (b / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ b hc] at this
  have key : aux_sym_4775 D δ (a / c) (b / c) - ((δ a / a - δ c / c) * aux_sym_165 D (b / c) -
      (δ b / b - δ c / c) * aux_sym_165 D (a / c)) / 2 =
      ((δ b - b / c * δ c - c * δ (b / c)) / b * aux_sym_165 D (a / c) -
        (δ a - a / c * δ c - c * δ (a / c)) / a * aux_sym_165 D (b / c)) / 2 := by
    unfold aux_sym_4775 symbol aux_sym_165
    field_simp
    ring
  rw [← eq_of_derivation_lem_56 D hb hc, ← eq_of_derivation_lem_56 D ha hc, key, map_div₀,
    div_le_iff₀ aux_sym_5848]
  refine (w.map_sub _ _).trans ?_
  have hb' : w ((δ b - b / c * δ c - c * δ (b / c)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr hb)]; exact h_step_42796
  have ha' : w ((δ a - a / c * δ c - c * δ (a / c)) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr ha)]; exact h_step_15935
  rw [Valuation.map_mul, Valuation.map_mul]
  apply max_le
  · calc _ ≤ w 2 * w (aux_sym_165 D (a / c)) := mul_le_mul' hb' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_left _ _) le_rfl
  · calc _ ≤ w 2 * w (aux_sym_165 D (b / c)) := mul_le_mul' ha' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_right _ _) le_rfl

theorem lt_of_valuation_lem_67 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (i : Fin 4) : 0 < aux_sym_4 w u := by
  exact lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hu i))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))

theorem le_of_valuation_lem_274 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ aux_sym_4 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem eq_of_valuation_lem_267 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => le_of_valuation_lem_274 w u (σ i)
  · refine Finset.sup_le fun i _ => ?_
    have := le_of_valuation_lem_274 w (u ∘ σ) (σ.symm i)
    simpa using this

theorem prod_of_valuation_derivation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) :
    w ((∏ m, u m) * aux_sym_165 D (u i / u j) ^ 7) / aux_sym_4 w u ^ 4 =
      pp D w u i j * (w (u k * u l) / aux_sym_4 w u ^ 2) := by
  unfold pp
  rw [hP, show u i * u j * (u k * u l) * aux_sym_165 D (u i / u j) ^ 7 =
      u i * u j * aux_sym_165 D (u i / u j) ^ 7 * (u k * u l) by ring, Valuation.map_mul,
    show aux_sym_4 w u ^ 4 = aux_sym_4 w u ^ 2 * aux_sym_4 w u ^ 2 by rw [← pow_add], mul_div_mul_comm]

theorem le_of_valuation_lem_345 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) :
    w (u k * u l) / aux_sym_4 w u ^ 2 ≤ aux_sym_43 w u := by
  have hn := lt_of_valuation_lem_67 w u hu 0
  have hA : w (u k) ≤ max (w (u 0)) (w (u 1)) := by
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hB : w (u l) ≤ max (w (u 2)) (w (u 3)) := by
    rcases hl with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hM : max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ aux_sym_4 w u :=
    max_le (max_le (le_of_valuation_lem_274 w u 0) (le_of_valuation_lem_274 w u 1))
      (max_le (le_of_valuation_lem_274 w u 2) (le_of_valuation_lem_274 w u 3))
  unfold aux_sym_43
  rw [div_le_iff₀ (pow_pos hn 2), Valuation.map_mul]
  calc w (u k) * w (u l) ≤ max (w (u 0)) (w (u 1)) * max (w (u 2)) (w (u 3)) := mul_le_mul' hA hB
    _ = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) *
        max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := (min_mul_max _ _).symm
    _ ≤ min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) * aux_sym_4 w u := mul_le_mul' le_rfl hM
    _ = _ := by rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hn.ne']

theorem prod_le_of_valuation_derivation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) (hr : w (u k * u l) / aux_sym_4 w u ^ 2 ≤ aux_sym_43 w u) :
    w ((∏ m, u m) * aux_sym_165 D (u i / u j) ^ 7) / aux_sym_4 w u ^ 4 ≤
      max (aux_sym_43 w u * aux_sym_2 D w u) (aux_sym_6 D w u) := by
  rw [prod_of_valuation_derivation_lem_5 D w u i j k l hP, mul_comm (aux_sym_43 w u)]
  exact le_max_of_le_left (mul_le_mul'
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hr)

theorem prod_le_of_valuation_derivation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) (hpp : pp D w u i j ≤ aux_sym_6 D w u)
    (hu : ∀ i, u i ≠ 0) :
    w ((∏ m, u m) * aux_sym_165 D (u i / u j) ^ 7) / aux_sym_4 w u ^ 4 ≤
      max (aux_sym_43 w u * aux_sym_2 D w u) (aux_sym_6 D w u) := by
  rw [prod_of_valuation_derivation_lem_5 D w u i j k l hP]
  have hn := lt_of_valuation_lem_67 w u hu 0
  have hr : w (u k * u l) / aux_sym_4 w u ^ 2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), Valuation.map_mul, pow_two]
    exact mul_le_mul' (le_of_valuation_lem_274 w u k) (le_of_valuation_lem_274 w u l)
  exact le_max_of_le_right (by simpa using mul_le_mul' hpp hr)

theorem prod_le_of_valuation_derivation_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    w ((∏ m, u m) * aux_sym_165 D (u i / u j) ^ 7) / aux_sym_4 w u ^ 4 ≤
      max (aux_sym_43 w u * aux_sym_2 D w u) (aux_sym_6 D w u) := by
  have aux_sym_3145 : pp D w u 0 1 ≤ aux_sym_6 D w u := le_max_left _ _
  have h_step_42554 : pp D w u 1 0 ≤ aux_sym_6 D w u := (eq_of_valuation_derivation_lem_232 D w u hu 1 0).trans_le aux_sym_3145
  have h23 : pp D w u 2 3 ≤ aux_sym_6 D w u := le_max_right _ _
  have h32 : pp D w u 3 2 ≤ aux_sym_6 D w u := (eq_of_valuation_derivation_lem_232 D w u hu 3 2).trans_le h23
  have h_step_3269 := le_of_valuation_lem_345 w u hu 0 2 (by simp) (by simp)
  have h_step_9971 := le_of_valuation_lem_345 w u hu 0 3 (by simp) (by simp)
  have h_step_50904 := le_of_valuation_lem_345 w u hu 1 2 (by simp) (by simp)
  have h_step_12742 := le_of_valuation_lem_345 w u hu 1 3 (by simp) (by simp)
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (rw [div_self (hu _)]; simp [aux_sym_165])
    | (refine prod_le_of_valuation_derivation_lem_15 D w u _ _ 2 3 ?_ aux_sym_3145 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine prod_le_of_valuation_derivation_lem_15 D w u _ _ 2 3 ?_ h_step_42554 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine prod_le_of_valuation_derivation_lem_15 D w u _ _ 0 1 ?_ h23 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine prod_le_of_valuation_derivation_lem_15 D w u _ _ 0 1 ?_ h32 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine prod_le_of_valuation_derivation_lem_10 D w u _ _ 0 2 ?_ h_step_3269; simp only [Fin.prod_univ_four]; ring1)
    | (refine prod_le_of_valuation_derivation_lem_10 D w u _ _ 0 3 ?_ h_step_9971; simp only [Fin.prod_univ_four]; ring1)
    | (refine prod_le_of_valuation_derivation_lem_10 D w u _ _ 1 2 ?_ h_step_50904; simp only [Fin.prod_univ_four]; ring1)
    | (refine prod_le_of_valuation_derivation_lem_10 D w u _ _ 1 3 ?_ h_step_12742; simp only [Fin.prod_univ_four]; ring1)

theorem finset_prod_le_of_valuation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    w (∏ m, u m) * (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (aux_sym_165 D (u c.1 / u c.2))) ^ 7 /
      aux_sym_4 w u ^ 4 ≤ max (aux_sym_43 w u * aux_sym_2 D w u) (aux_sym_6 D w u) := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => w (aux_sym_165 D (u c.1 / u c.2)))
  rw [hc]
  have := prod_le_of_valuation_derivation_lem_8 D w u hu c.1 c.2
  rwa [Valuation.map_mul, Valuation.map_pow] at this

theorem eq_of_valuation_lem_277 {F : Type} [Field F] (w : Valuation F Γ) (P : F) (N T E : Γ) (x y ζ : F)
    (hζ : w ζ = 1) (h : w (x + ζ * y) ≤ E) (hE : w P * E ^ 7 / N ≤ T) :
    max (w (P * x ^ 7) / N) T = max (w (P * y ^ 7) / N) T := by
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
  by_cases hxy : w x = w y
  · rw [hxy]
  · have hy' : w (ζ * y) = w y := by rw [Valuation.map_mul, hζ, one_mul]
    have hmax : w (x + ζ * y) = max (w x) (w y) := by
      rw [← hy']; exact w.map_add_of_distinct_val (by rwa [hy'])
    have hx : w x ≤ E := (le_max_left _ _).trans (hmax ▸ h)
    have hy : w y ≤ E := (le_max_right _ _).trans (hmax ▸ h)
    have mono : ∀ t, t ≤ E → w P * t ^ 7 / N ≤ T := fun t ht => le_trans (by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' ht 7)) le_rfl) hE
    rw [max_eq_right (mono _ hx), max_eq_right (mono _ hy)]

theorem aux_lem_32616 (e n s j t : Γ) (hn : n ≤ e) (ht : s ^ 14 ≤ t) :
    max (max ((e * n) ^ 7) t) (max (s ^ 6 * j ^ 8) (j ^ 14)) =
      max (max ((e * n) ^ 7) t) (max j (max s n) ^ 14) := by
  have hp : ∀ a b : Γ, max a b ^ 14 = max (a ^ 14) (b ^ 14) := fun a b =>
    (pow_left_mono 14).map_max
  rw [hp, hp]
  have hnn : n ^ 14 ≤ (e * n) ^ 7 := by
    rw [mul_pow, show n ^ 14 = n ^ 7 * n ^ 7 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
  have hsj : s ^ 6 * j ^ 8 ≤ max (s ^ 14) (j ^ 14) := by
    rcases le_total s j with h | h
    · calc s ^ 6 * j ^ 8 ≤ j ^ 6 * j ^ 8 := mul_le_mul' (pow_le_pow_left' h 6) le_rfl
        _ = j ^ 14 := by rw [← pow_add]
        _ ≤ _ := le_max_right _ _
    · calc s ^ 6 * j ^ 8 ≤ s ^ 6 * s ^ 8 := mul_le_mul' le_rfl (pow_le_pow_left' h 8)
        _ = s ^ 14 := by rw [← pow_add]
        _ ≤ _ := le_max_left _ _
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    apply max_le
    · refine hsj.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left le_rfl))
      · exact le_max_of_le_right (le_max_of_le_left le_rfl)
    · exact le_max_of_le_right (le_max_of_le_left le_rfl)
  · apply max_le (le_max_left _ _)
    apply max_le
    · exact le_max_of_le_right (le_max_right _ _)
    · apply max_le
      · exact le_max_of_le_left (le_max_of_le_right ht)
      · exact le_max_of_le_left (le_max_of_le_left hnn)

theorem lt_of_valuation_lem_55 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) : 0 < aux_sym_43 w u := by
  have h0 := (Valuation.pos_iff w).mpr (hu 0)
  have h2 := (Valuation.pos_iff w).mpr (hu 2)
  unfold aux_sym_43
  exact zero_lt_iff.mpr (div_ne_zero
    (lt_min (lt_max_of_lt_left h0) (lt_max_of_lt_left h2)).ne'
    (lt_of_valuation_lem_67 w u hu 0).ne')

theorem le_of_valuation_derivation_lem_222 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0 + u 1)) :
    (aux_sym_43 w u * aux_sym_2 D w u) ^ 14 ≤
      ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7 := by
  have aux_sym_9897 := lt_of_valuation_lem_55 w u hu
  have h1 : aux_sym_43 w u ≤ w (u 0 + u 1) / aux_sym_4 w u := by
    unfold aux_sym_43; rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hs le_rfl
  have e1 : aux_sym_43 w u ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5 = (aux_sym_43 w u * aux_sym_2 D w u) ^ 2 := by
    rw [show aux_sym_43 w u ^ 7 = aux_sym_43 w u ^ 5 * aux_sym_43 w u ^ 2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 aux_sym_9897.ne'), mul_pow]
  calc (aux_sym_43 w u * aux_sym_2 D w u) ^ 14 = ((aux_sym_43 w u * aux_sym_2 D w u) ^ 2) ^ 7 := by rw [← pow_mul]
    _ = (aux_sym_43 w u ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7 := by rw [e1]
    _ ≤ _ := pow_le_pow_left' (by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' h1 7) le_rfl)                     le_rfl) 7

theorem le_of_valuation_lem_16 {F : Type} [Field F] (w : Valuation F Γ) (a b : F)
    (h : w b ≤ w (a + b)) : max (w a) (w b) ≤ w (a + b) := by
  refine max_le ?_ h
  have := w.map_sub (a + b) b
  rw [add_sub_cancel_right] at this
  exact this.trans (max_le le_rfl h)

theorem eq_of_valuation_lem_72 {F : Type} [Field F] (w : Valuation F Γ) (a b : F)
    (h : w (a + b) < w a) : w b = w a := by
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hgt
  · rw [w.map_add_eq_of_lt_left hlt] at h; exact lt_irrefl _ h
  · rw [w.map_add_eq_of_lt_right hgt] at h; exact lt_irrefl _ (h.trans hgt)

theorem le_of_valuation_derivation_lem_287 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (hn : aux_sym_6 D w u < aux_sym_2 D w u)
    (hN : ¬ aux_sym_7087 D w u) :
    min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0 + u 1) := by
  have heq : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination heq
  unfold aux_sym_7087 at hN
  push Not at hN
  by_cases h1 : w (u 0 + u 1) < w (u 1)
  · have h3 := hN hn h1
    refine min_le_of_right_le ?_
    have := le_of_valuation_lem_16 w (u 2) (u 3) (by rw [h23, Valuation.map_neg]; exact h3)
    rwa [h23, Valuation.map_neg] at this
  · exact min_le_of_left_le (le_of_valuation_lem_16 w (u 0) (u 1) (not_lt.mp h1))

theorem eq_of_derivation_lem_704 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hab : a + b ≠ 0)
    (hsum : a + b + c + d = 0) :
    aux_sym_165 D (a / c) = aux_sym_165 D (a / b) * (b / (a + b)) - aux_sym_165 D (c / d) * (d / (c + d)) := by
  rw [eq_of_derivation_lem_56 D ha hc, eq_of_derivation_lem_56 D ha hb, eq_of_derivation_lem_56 D hc hd]
  obtain rfl : d = -(a + b + c) := by linear_combination hsum
  rw [show c + -(a + b + c) = -(a + b) by ring]
  have hab' : -(a + b) ≠ 0 := neg_ne_zero.mpr hab
  have habc : a + b + c ≠ 0 := fun h => hd (by rw [h, neg_zero])
  have hcab : c + a + b ≠ 0 := fun h => habc (by linear_combination h)
  unfold aux_sym_165
  simp only [map_neg, map_add]
  field_simp
  ring

theorem le_of_valuation_lem_294 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (x s : F)
    (hx : w x ≤ aux_sym_4 w u) (hs : aux_sym_4 w u ≤ w s) (hs0 : s ≠ 0) : w (x / s) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).mpr hs0)]
  exact hx.trans hs

theorem le_of_valuation_derivation_lem_364 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i i' j j' : Fin 4)
    (hsum : u i + u i' + u j + u j' = 0) (hs : aux_sym_4 w u ≤ w (u i + u i')) :
    pp D w u i j ≤ max (pp D w u i i') (pp D w u j j') := by
  have hn := lt_of_valuation_lem_67 w u hu 0
  have hab : u i + u i' ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at hs; exact (not_le.mpr hn) hs
  have hcd : u j + u j' = -(u i + u i') := by linear_combination hsum
  have h_step_6707 : u j + u j' ≠ 0 := by rw [hcd]; exact neg_ne_zero.mpr hab
  have hs' : aux_sym_4 w u ≤ w (u j + u j') := by rwa [hcd, Valuation.map_neg]
  have hX : w (u i * u j * (aux_sym_165 D (u i / u i') * (u i' / (u i + u i'))) ^ 7) ≤
      w (u i * u i' * aux_sym_165 D (u i / u i') ^ 7) := by
    have e : u i * u j * (aux_sym_165 D (u i / u i') * (u i' / (u i + u i'))) ^ 7 =
        u i * u i' * aux_sym_165 D (u i / u i') ^ 7 * (u j / (u i + u i') * (u i' / (u i + u i')) ^ 6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (le_of_valuation_lem_294 w u _ _ (le_of_valuation_lem_274 w u j) hs hab)
      (pow_le_one' (le_of_valuation_lem_294 w u _ _ (le_of_valuation_lem_274 w u i') hs hab) 6)
  have hY : w (u i * u j * (aux_sym_165 D (u j / u j') * (u j' / (u j + u j'))) ^ 7) ≤
      w (u j * u j' * aux_sym_165 D (u j / u j') ^ 7) := by
    have e : u i * u j * (aux_sym_165 D (u j / u j') * (u j' / (u j + u j'))) ^ 7 =
        u j * u j' * aux_sym_165 D (u j / u j') ^ 7 * (u i / (u j + u j') * (u j' / (u j + u j')) ^ 6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (le_of_valuation_lem_294 w u _ _ (le_of_valuation_lem_274 w u i) hs' h_step_6707)
      (pow_le_one' (le_of_valuation_lem_294 w u _ _ (le_of_valuation_lem_274 w u j') hs' h_step_6707) 6)
  have key : ∀ X Y : F, w (u i * u j * (X - Y) ^ 7) ≤
      max (w (u i * u j * X ^ 7)) (w (u i * u j * Y ^ 7)) := by
    intro X Y
    simp only [Valuation.map_mul, Valuation.map_pow]
    rcases le_total (w X) (w Y) with h | h
    · exact le_max_of_le_right (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le h le_rfl)) 7))
    · exact le_max_of_le_left (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le le_rfl h)) 7))
  have mono : Monotone fun x : Γ => x / aux_sym_4 w u ^ 2 := fun a b h => by
    simp only [div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  unfold pp
  rw [eq_of_derivation_lem_704 D (hu i) (hu i') (hu j) (hu j') hab hsum, ← mono.map_max]
  exact mono ((key _ _).trans (max_le_max hX hY))

theorem le_of_valuation_derivation_lem_25 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (hs : aux_sym_4 w u ≤ w (u 0 + u 1)) :
    aux_sym_2 D w u ≤ aux_sym_6 D w u := by
  have aux_sym_8036 := hu.ne
  have heq : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : aux_sym_4 w u ≤ w (u 2 + u 3) := by
    rwa [show u 2 + u 3 = -(u 0 + u 1) by linear_combination heq, Valuation.map_neg]
  have h_step_42554 : aux_sym_4 w u ≤ w (u 1 + u 0) := by rwa [add_comm]
  have h32 : aux_sym_4 w u ≤ w (u 3 + u 2) := by rwa [add_comm]
  have aux_sym_3078 : pp D w u 0 1 ≤ aux_sym_6 D w u := le_max_left _ _
  have h_step_6081 : pp D w u 1 0 ≤ aux_sym_6 D w u := (eq_of_valuation_derivation_lem_232 D w u aux_sym_8036 1 0).trans_le aux_sym_3078
  have h_step_53994 : pp D w u 2 3 ≤ aux_sym_6 D w u := le_max_right _ _
  have h_step_55312 : pp D w u 3 2 ≤ aux_sym_6 D w u := (eq_of_valuation_derivation_lem_232 D w u aux_sym_8036 3 2).trans_le h_step_53994
  unfold aux_sym_2
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (unfold pp; rw [div_self (aux_sym_8036 _)]; simp [aux_sym_165])
    | exact aux_sym_3078 | exact h_step_6081 | exact h_step_53994 | exact h_step_55312
    | exact (le_of_valuation_derivation_lem_364 D w u aux_sym_8036 0 1 2 3 (by linear_combination heq) hs).trans
        (max_le aux_sym_3078 h_step_53994)
    | exact (le_of_valuation_derivation_lem_364 D w u aux_sym_8036 0 1 3 2 (by linear_combination heq) hs).trans
        (max_le aux_sym_3078 h_step_55312)
    | exact (le_of_valuation_derivation_lem_364 D w u aux_sym_8036 1 0 2 3 (by linear_combination heq) h_step_42554).trans
        (max_le h_step_6081 h_step_53994)
    | exact (le_of_valuation_derivation_lem_364 D w u aux_sym_8036 1 0 3 2 (by linear_combination heq) h_step_42554).trans
        (max_le h_step_6081 h_step_55312)
    | exact (le_of_valuation_derivation_lem_364 D w u aux_sym_8036 2 3 0 1 (by linear_combination heq) h23).trans
        (max_le h_step_53994 aux_sym_3078)
    | exact (le_of_valuation_derivation_lem_364 D w u aux_sym_8036 2 3 1 0 (by linear_combination heq) h23).trans
        (max_le h_step_53994 h_step_6081)
    | exact (le_of_valuation_derivation_lem_364 D w u aux_sym_8036 3 2 0 1 (by linear_combination heq) h32).trans
        (max_le h_step_55312 aux_sym_3078)
    | exact (le_of_valuation_derivation_lem_364 D w u aux_sym_8036 3 2 1 0 (by linear_combination heq) h32).trans
        (max_le h_step_55312 h_step_6081)

theorem finset_le_of_valuation_derivation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    w (aux_sym_165 D (u i / u j)) ≤ Finset.univ.sup fun c : Fin 4 × Fin 4 => w (aux_sym_165 D (u c.1 / u c.2)) :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (aux_sym_165 D (u c.1 / u c.2))) (Finset.mem_univ (i, j))

theorem le_of_valuation_lem_84 {F : Type} [Field F] (w : Valuation F Γ) (t e : F) (N E : Γ)
    (ht : w t ≤ N) (he : w e ≤ E) : w (t * e) ≤ E * N := by
  rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' he ht

theorem aux_lem_23382 {F : Type} [Field F] (a0 a1 a2 a3 h_step_43083 L1 L2 aux_sym_6390 M0 aux_sym_1090 M2 aux_sym_7414 : F)
    (h : a0 + a1 + a2 + a3 = 0) (h3 : a3 ≠ 0) :
    ((aux_sym_6390 - L1) * (M0 - aux_sym_1090) - (h_step_43083 - L1) * (aux_sym_7414 - aux_sym_1090)) / 2 + a2 / a3 * (((L2 - L1) * (M0 - aux_sym_1090) - (h_step_43083 -
        L1) * (M2 - aux_sym_1090)) / 2) =
      (a1 * ((L1 - aux_sym_6390) * (M0 - aux_sym_7414) - (h_step_43083 - aux_sym_6390) * (aux_sym_1090 - aux_sym_7414)) / 2 + a2 * ((L2 - aux_sym_6390) * (M0 - aux_sym_7414) -
          (h_step_43083 - aux_sym_6390) * (M2 - aux_sym_7414)) / 2 -
        a0 * ((h_step_43083 - aux_sym_6390) * (aux_sym_1090 - aux_sym_7414) - (L1 - aux_sym_6390) * (M0 - aux_sym_7414)) / 2 - a2 * ((L2 - aux_sym_6390) * (aux_sym_1090 - aux_sym_7414) -
            (L1 - aux_sym_6390) * (M2 - aux_sym_7414)) / 2) / a3 := by
  obtain rfl : a0 = -(a1 + a2 + a3) := by linear_combination h
  field_simp
  ring

theorem aux_eq_lem_9010 {F : Type} [Field F] (u : Fin 4 → F) :
    aux_sym_648 u = u ∘ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 :
      Equiv.Perm (Fin 4)) := by
  funext i
  fin_cases i <;> simp [aux_sym_648, Equiv.swap_apply_of_ne_of_ne]

theorem eq_of_valuation_lem_330 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 u) = aux_sym_4 w u := by
  rw [aux_eq_lem_9010, eq_of_valuation_lem_267]

theorem prod_eq_lem_91 {F : Type} [Field F] (u : Fin 4 → F) :
    ∏ m, aux_sym_648 u m = ∏ m, u m := by
  simp [aux_sym_648, Fin.prod_univ_four]; ring

theorem eq_of_valuation_derivation_lem_259 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (hn : aux_sym_6 D w u < aux_sym_2 D w u)
    (hN : ¬ aux_sym_7087 D w u) :
    aux_sym_5278 D w δ u = max (max ((aux_sym_2 D w u * aux_sym_6 D w u) ^ 7)
      (((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7))
      (max (aux_sym_6248 D w δ u) (max (aux_sym_43 w u * aux_sym_2 D w u) (aux_sym_6 D w u)) ^ 14) := by
  unfold aux_sym_5278
  exact aux_lem_32616 _ _ _ _ _ hn.le
    (le_of_valuation_derivation_lem_222 D w u hu.ne (le_of_valuation_derivation_lem_287 D w u hu hn hN))

theorem le_of_valuation_lem_162 {F : Type} [Field F] (w : Valuation F Γ) (x y L1 L2 aux_sym_6390 aux_sym_1090 M2 aux_sym_7414 : F)
    (E : Γ) (hx : w (x - ((L1 - aux_sym_6390) * (M2 - aux_sym_7414) - (L2 - aux_sym_6390) * (aux_sym_1090 - aux_sym_7414)) / 2) ≤ E)
    (hy : w (y - ((L1 - L2) * (aux_sym_7414 - M2) - (aux_sym_6390 - L2) * (aux_sym_1090 - M2)) / 2) ≤ E) :
    w (x + 1 * y) ≤ E := by
  rw [show x + 1 * y = (x - ((L1 - aux_sym_6390) * (M2 - aux_sym_7414) - (L2 - aux_sym_6390) * (aux_sym_1090 - aux_sym_7414)) / 2) +
    (y - ((L1 - L2) * (aux_sym_7414 - M2) - (aux_sym_6390 - L2) * (aux_sym_1090 - M2)) / 2) by ring]
  exact Valuation.map_add_le w hx hy

theorem le_of_valuation_lem_404 {F : Type} [Field F] (w : Valuation F Γ)
    (x y p1 p2 r1 r2 a0 a1 a2 a3 h_step_43083 L1 L2 aux_sym_6390 M0 aux_sym_1090 M2 aux_sym_7414 : F) (E : Γ)
    (h : a0 + a1 + a2 + a3 = 0) (h3 : a3 ≠ 0) (hζ : w (a2 / a3) = 1)
    (ha0 : w a0 ≤ w a3) (aux_sym_4153 : w a1 ≤ w a3) (aux_sym_2090 : w a2 ≤ w a3)
    (hx : w (x - ((aux_sym_6390 - L1) * (M0 - aux_sym_1090) - (h_step_43083 - L1) * (aux_sym_7414 - aux_sym_1090)) / 2) ≤ E)
    (hy : w (y - ((L2 - L1) * (M0 - aux_sym_1090) - (h_step_43083 - L1) * (M2 - aux_sym_1090)) / 2) ≤ E)
    (hp1 : w (p1 - ((L1 - aux_sym_6390) * (M0 - aux_sym_7414) - (h_step_43083 - aux_sym_6390) * (aux_sym_1090 - aux_sym_7414)) / 2) ≤ E)
    (hp2 : w (p2 - ((L2 - aux_sym_6390) * (M0 - aux_sym_7414) - (h_step_43083 - aux_sym_6390) * (M2 - aux_sym_7414)) / 2) ≤ E)
    (hr1 : w (r1 - ((h_step_43083 - aux_sym_6390) * (aux_sym_1090 - aux_sym_7414) - (L1 - aux_sym_6390) * (M0 - aux_sym_7414)) / 2) ≤ E)
    (aux_sym_4352 : w (r2 - ((L2 - aux_sym_6390) * (aux_sym_1090 - aux_sym_7414) - (L1 - aux_sym_6390) * (M2 - aux_sym_7414)) / 2) ≤ E)
    (aux_sym_6640 : w (a1 * p1 + a2 * p2) ≤ E * w a3) (aux_sym_969 : w (a0 * r1 + a2 * r2) ≤ E * w a3) :
    w (x + a2 / a3 * y) ≤ E := by
  have aux_sym_8526 := aux_lem_23382 a0 a1 a2 a3 h_step_43083 L1 L2 aux_sym_6390 M0 aux_sym_1090 M2 aux_sym_7414 h h3
  rw [show x + a2 / a3 * y = (x - ((aux_sym_6390 - L1) * (M0 - aux_sym_1090) - (h_step_43083 - L1) * (aux_sym_7414 - aux_sym_1090)) / 2) +
      a2 / a3 * (y - ((L2 - L1) * (M0 - aux_sym_1090) - (h_step_43083 - L1) * (M2 - aux_sym_1090)) / 2) +
      ((a1 * p1 + a2 * p2) - a1 * (p1 - ((L1 - aux_sym_6390) * (M0 - aux_sym_7414) - (h_step_43083 - aux_sym_6390) * (aux_sym_1090 - aux_sym_7414)) / 2) -
        a2 * (p2 - ((L2 - aux_sym_6390) * (M0 - aux_sym_7414) - (h_step_43083 - aux_sym_6390) * (M2 - aux_sym_7414)) / 2) - (a0 * r1 + a2 * r2) +
        a0 * (r1 - ((h_step_43083 - aux_sym_6390) * (aux_sym_1090 - aux_sym_7414) - (L1 - aux_sym_6390) * (M0 - aux_sym_7414)) / 2) +
        a2 * (r2 - ((L2 - aux_sym_6390) * (aux_sym_1090 - aux_sym_7414) - (L1 - aux_sym_6390) * (M2 - aux_sym_7414)) / 2)) / a3 by
      linear_combination aux_sym_8526]
  have hpos : 0 < w a3 := (Valuation.pos_iff w).mpr h3
  refine Valuation.map_add_le w (Valuation.map_add_le w hx ?_) ?_
  · rw [Valuation.map_mul, hζ, one_mul]; exact hy
  · rw [map_div₀, div_le_iff₀ hpos]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (Valuation.map_sub_le w aux_sym_6640 ?_) ?_) aux_sym_969) ?_) ?_
    · exact le_of_valuation_lem_84 w _ _ _ _ aux_sym_4153 hp1
    · exact le_of_valuation_lem_84 w _ _ _ _ aux_sym_2090 hp2
    · exact le_of_valuation_lem_84 w _ _ _ _ ha0 hr1
    · exact le_of_valuation_lem_84 w _ _ _ _ aux_sym_2090 aux_sym_4352

theorem eq_of_valuation_derivation_lem_66 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : aux_sym_9507) (aux_sym_6589 : aux_sym_9970 D v)
    (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) (hn : aux_sym_6 D w v < aux_sym_2 D w v)
    (hN : ¬ aux_sym_7087 D w v) : aux_sym_5278 D w δ (v ∘ Equiv.swap 2 3) = aux_sym_5278 D w δ v := by
  have aux_sym_8036 := aux_sym_6589.ne
  have heq : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using aux_sym_6589.eq
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have aux_sym_7858 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hv' : aux_sym_9970 D (v ∘ Equiv.swap 2 3) := (iff_of_valuation_derivation_lem_10 D w v (Equiv.swap 2 3)).2.2 aux_sym_6589
  have hnA : aux_sym_4 w (v ∘ Equiv.swap 2 3) = aux_sym_4 w v := eq_of_valuation_lem_267 w v _
  have hep : aux_sym_2 D w (v ∘ Equiv.swap 2 3) = aux_sym_2 D w v := (iff_of_valuation_derivation_lem_10 D w v (Equiv.swap 2 3)).1
  have h_step_16741 : pp D w (v ∘ Equiv.swap 2 3) 0 1 = pp D w v 0 1 := by unfold pp; rw [e0, e1, hnA]
  have h_step_13305 : pp D w (v ∘ Equiv.swap 2 3) 2 3 = pp D w v 2 3 := by
    rw [← eq_of_valuation_derivation_lem_232 D w v aux_sym_8036 3 2]; unfold pp; rw [e2, aux_sym_7858, hnA]
  have hnn : aux_sym_6 D w (v ∘ Equiv.swap 2 3) = aux_sym_6 D w v := by unfold aux_sym_6; rw [h_step_16741, h_step_13305]
  have aux_sym_9897 : aux_sym_43 w (v ∘ Equiv.swap 2 3) = aux_sym_43 w v := by
    unfold aux_sym_43; rw [e0, e1, e2, aux_sym_7858, hnA, max_comm (w (v 3))]
  have aux_sym_8200 : ∏ m, (v ∘ Equiv.swap 2 3) m = ∏ m, v m := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four, e0, e1, e2, aux_sym_7858]; ring
  have h23 : v 2 + v 3 = -(v 0 + v 1) := by linear_combination heq
  have hN' : ¬ aux_sym_7087 D w (v ∘ Equiv.swap 2 3) := by
    intro h
    apply hN
    unfold aux_sym_7087 at h ⊢
    rw [hnn, hep, e0, e1, aux_sym_7858] at h
    refine ⟨h.1, h.2.1, ?_⟩
    have : w (v 2 + v 3) < w (v 2) := by rw [h23, Valuation.map_neg]; exact h.2.2
    rw [eq_of_valuation_lem_72 w (v 2) (v 3) this]; exact h.2.2
  have hn' : aux_sym_6 D w (v ∘ Equiv.swap 2 3) < aux_sym_2 D w (v ∘ Equiv.swap 2 3) := by
    rw [hnn, hep]; exact hn
  rw [eq_of_valuation_derivation_lem_259 D w δ _ hv' hn' hN', eq_of_valuation_derivation_lem_259 D w δ v aux_sym_6589 hn hN,
    hep, hnn, aux_sym_9897, hnA, e0, e1]
  suffices hjs : max (aux_sym_6248 D w δ (v ∘ Equiv.swap 2 3)) (max (aux_sym_43 w v * aux_sym_2 D w v) (aux_sym_6 D w v)) =
      max (aux_sym_6248 D w δ v) (max (aux_sym_43 w v * aux_sym_2 D w v) (aux_sym_6 D w v)) by rw [hjs]
  have h_step_54887 := finset_prod_le_of_valuation_lem_2 D w v aux_sym_8036
  unfold aux_sym_6248
  rw [if_neg hN', if_neg hN, e0, hnA]
  by_cases h0 : w (v 0) = aux_sym_4 w v
  · rw [if_pos h0, if_pos h0]
    unfold aux_sym_7353
    rw [aux_sym_8200, hnA, e1, e2, aux_sym_7858]
    refine (eq_of_valuation_lem_277 w _ _ _ _ _ _ 1 (by simp) ?_ h_step_54887).symm
    have h1 := le_of_valuation_derivation_lem_263 D w δ hap (aux_sym_8036 1) (aux_sym_8036 2) (aux_sym_8036 3)
    have h2 := le_of_valuation_derivation_lem_263 D w δ hap (aux_sym_8036 1) (aux_sym_8036 3) (aux_sym_8036 2)
    exact le_of_valuation_lem_162 w _ _ _ _ _ _ _ _ _
      (h1.trans (max_le (finset_le_of_valuation_derivation_lem_15 D w v 1 3) (finset_le_of_valuation_derivation_lem_15 D w v 2 3)))
      (h2.trans (max_le (finset_le_of_valuation_derivation_lem_15 D w v 1 2) (finset_le_of_valuation_derivation_lem_15 D w v 3 2)))
  · rw [if_neg h0, if_neg h0]
    have h_step_14694 : w (v 0) < aux_sym_4 w v := lt_of_le_of_ne (le_of_valuation_lem_274 w v 0) h0
    have hlt : w (v 0 + v 1) < aux_sym_4 w v := by
      by_contra hc
      exact (not_le.mpr hn) (le_of_valuation_derivation_lem_25 D w v aux_sym_6589 (not_lt.mp hc))
    have h_step_13577 : w (v 1) < aux_sym_4 w v := by
      refine lt_of_le_of_ne (le_of_valuation_lem_274 w v 1) fun h1 => ?_
      rw [w.map_add_eq_of_lt_right (h1 ▸ h_step_14694)] at hlt
      exact lt_irrefl _ (h1 ▸ hlt)
    have h_step_46233 : w (v 2 + v 3) < aux_sym_4 w v := by rw [h23, Valuation.map_neg]; exact hlt
    have h_step_45294 : w (v 2) = aux_sym_4 w v ∧ w (v 3) = aux_sym_4 w v := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
        Finset.univ_nonempty (fun i => w (v i))
      change aux_sym_4 w v = w (v i) at hi
      fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue] at hi
      · exact absurd hi.symm (ne_of_lt h_step_14694)
      · exact absurd hi.symm (ne_of_lt h_step_13577)
      · refine ⟨hi.symm, ?_⟩
        by_contra h3
        have h_step_54981 : w (v 3) < w (v 2) := hi ▸ lt_of_le_of_ne (le_of_valuation_lem_274 w v 3) h3
        rw [w.map_add_eq_of_lt_left h_step_54981, ← hi] at h_step_46233
        exact lt_irrefl _ h_step_46233
      · refine ⟨?_, hi.symm⟩
        by_contra h2
        have h2' : w (v 2) < w (v 3) := hi ▸ lt_of_le_of_ne (le_of_valuation_lem_274 w v 2) h2
        rw [w.map_add_eq_of_lt_right h2', ← hi] at h_step_46233
        exact lt_irrefl _ h_step_46233
    have h_step_32156 : 0 < w (v 3) := (Valuation.pos_iff w).mpr (aux_sym_8036 3)
    have aux_sym_10896 : aux_sym_7353 D w δ (aux_sym_648 v) =
        w ((∏ m, v m) * aux_sym_4775 D δ (v 3 / v 1) (v 0 / v 1) ^ 7) / aux_sym_4 w v ^ 4 := by
      unfold aux_sym_7353; rw [prod_eq_lem_91, eq_of_valuation_lem_330]; rfl
    have ea' : aux_sym_7353 D w δ (aux_sym_648 (v ∘ Equiv.swap 2 3)) =
        w ((∏ m, v m) * aux_sym_4775 D δ (v 2 / v 1) (v 0 / v 1) ^ 7) / aux_sym_4 w v ^ 4 := by
      unfold aux_sym_7353; rw [prod_eq_lem_91, eq_of_valuation_lem_330, aux_sym_8200, hnA]; rfl
    rw [aux_sym_10896, ea']
    have hζ : w (v 2 / v 3) = 1 := by
      rw [map_div₀, h_step_45294.1, h_step_45294.2, div_self (lt_of_valuation_lem_67 w v aux_sym_8036 0).ne']
    refine (eq_of_valuation_lem_277 w _ _ _ _ _ _ (v 2 / v 3) hζ ?_ h_step_54887).symm
    have aux_sym_5336 : w (v 1 * aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 3) + v 2 * aux_sym_4775 D δ (v 2 / v 3) (v 0 / v 3)) ≤
        w (v 3 * aux_sym_165 D (v 0 / v 3)) := by
      have := hA.2.2.1 K F D (v ∘ Equiv.swap 0 2) ((iff_of_valuation_derivation_lem_10 D w v _).2.2 aux_sym_6589) w δ q hw hap hfr
        (by rw [eq_of_valuation_lem_267]; simpa [Equiv.swap_apply_of_ne_of_ne] using h_step_45294.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have aux_sym_5555 : w (v 0 * aux_sym_4775 D δ (v 0 / v 3) (v 1 / v 3) + v 2 * aux_sym_4775 D δ (v 2 / v 3) (v 1 / v 3)) ≤
        w (v 3 * aux_sym_165 D (v 1 / v 3)) := by
      have := hA.2.2.1 K F D
        (v ∘ (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2 : Equiv.Perm (Fin 4)))
        ((iff_of_valuation_derivation_lem_10 D w v _).2.2 aux_sym_6589) w δ q hw hap hfr
        (by rw [eq_of_valuation_lem_267]; simpa [Equiv.swap_apply_of_ne_of_ne] using h_step_45294.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have hx := le_of_valuation_derivation_lem_263 D w δ hap (aux_sym_8036 3) (aux_sym_8036 0) (aux_sym_8036 1)
    have hy := le_of_valuation_derivation_lem_263 D w δ hap (aux_sym_8036 2) (aux_sym_8036 0) (aux_sym_8036 1)
    have aux_sym_8407 := le_of_valuation_derivation_lem_263 D w δ hap (aux_sym_8036 1) (aux_sym_8036 0) (aux_sym_8036 3)
    have aux_sym_6691 := le_of_valuation_derivation_lem_263 D w δ hap (aux_sym_8036 2) (aux_sym_8036 0) (aux_sym_8036 3)
    have c1 := le_of_valuation_derivation_lem_263 D w δ hap (aux_sym_8036 0) (aux_sym_8036 1) (aux_sym_8036 3)
    have c2 := le_of_valuation_derivation_lem_263 D w δ hap (aux_sym_8036 2) (aux_sym_8036 1) (aux_sym_8036 3)
    have aux_sym_4271 : ∀ i, w (v i) ≤ w (v 3) := fun i => h_step_45294.2 ▸ le_of_valuation_lem_274 w v i
    have lo := finset_le_of_valuation_derivation_lem_15 D w v
    exact le_of_valuation_lem_404 w _ _ _ _ _ _ (v 0) (v 1) (v 2) (v 3) _ _ _ _ _ _ _ _ _ heq (aux_sym_8036 3) hζ
      (aux_sym_4271 0) (aux_sym_4271 1) (aux_sym_4271 2) (hx.trans (max_le (lo 3 1) (lo 0 1)))
      (hy.trans (max_le (lo 2 1) (lo 0 1))) (aux_sym_8407.trans (max_le (lo 1 3) (lo 0 3)))
      (aux_sym_6691.trans (max_le (lo 2 3) (lo 0 3))) (c1.trans (max_le (lo 0 3) (lo 1 3)))
      (c2.trans (max_le (lo 2 3) (lo 1 3)))
      (aux_sym_5336.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 0 3) le_rfl))
      (aux_sym_5555.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 1 3) le_rfl))

theorem aux_le_lem_3065 (aux_sym_2 aux_sym_8261 aux_sym_8367 τ j : Γ) (aux_sym_8036 : aux_sym_8261 ≤ aux_sym_2) (hs1 : aux_sym_8367 ≤ 1) (hτ : τ ≤ aux_sym_8367)
    (hs0 : aux_sym_8367 ≠ 0) (hj : j ≤ max aux_sym_8261 ((τ / aux_sym_8367) ^ 7 * (aux_sym_8367 * aux_sym_2))) :
    max ((aux_sym_8367 * aux_sym_2) ^ 6 * j ^ 8) (j ^ 14) ≤ max ((aux_sym_2 * aux_sym_8261) ^ 7) ((τ ^ 7 * aux_sym_2 ^ 2 / aux_sym_8367 ^ 5) ^ 7) := by
  have h0 : 0 < aux_sym_8367 := zero_lt_iff.2 hs0
  obtain ⟨ρ, rfl⟩ : ∃ ρ, τ = ρ * aux_sym_8367 := ⟨τ / aux_sym_8367, (div_mul_cancel₀ τ hs0).symm⟩
  have h_step_36804 : ρ ≤ 1 := by
    have : ρ * aux_sym_8367 ≤ 1 * aux_sym_8367 := by rwa [one_mul]
    exact (mul_le_mul_iff_of_pos_right h0).1 this
  have hq : ρ * aux_sym_8367 / aux_sym_8367 = ρ := by field_simp
  have hT : ((ρ * aux_sym_8367) ^ 7 * aux_sym_2 ^ 2 / aux_sym_8367 ^ 5) ^ 7 = (ρ ^ 7) ^ 7 * (aux_sym_8367 * aux_sym_2) ^ 14 := by field_simp
  rw [hq] at hj
  rw [hT]
  have aux_sym_7598 : aux_sym_8367 * aux_sym_2 ≤ aux_sym_2 := by simpa using mul_le_mul_left hs1 aux_sym_2
  rcases le_max_iff.1 hj with h | h
  · apply le_max_of_le_left
    apply max_le
    · calc (aux_sym_8367 * aux_sym_2) ^ 6 * j ^ 8 ≤ aux_sym_2 ^ 6 * (aux_sym_8261 ^ 7 * aux_sym_8261) := by
            rw [← pow_succ]; exact mul_le_mul' (pow_le_pow_left' aux_sym_7598 6) (pow_le_pow_left' h 8)
        _ ≤ aux_sym_2 ^ 6 * (aux_sym_8261 ^ 7 * aux_sym_2) := mul_le_mul_right (mul_le_mul_right aux_sym_8036 _) _
        _ = (aux_sym_2 * aux_sym_8261) ^ 7 := by field_simp
    · calc j ^ 14 ≤ aux_sym_8261 ^ 7 * aux_sym_8261 ^ 7 := by rw [← pow_add]; exact pow_le_pow_left' h 14
        _ ≤ aux_sym_2 ^ 7 * aux_sym_8261 ^ 7 := mul_le_mul_left (pow_le_pow_left' aux_sym_8036 7) _
        _ = (aux_sym_2 * aux_sym_8261) ^ 7 := (mul_pow _ _ _).symm
  · apply le_max_of_le_right
    have hr : ρ ^ 7 ≤ 1 := pow_le_one' h_step_36804 7
    apply max_le
    · calc (aux_sym_8367 * aux_sym_2) ^ 6 * j ^ 8 ≤ (aux_sym_8367 * aux_sym_2) ^ 6 * (ρ ^ 7 * (aux_sym_8367 * aux_sym_2)) ^ 8 :=
            mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (ρ ^ 7) ^ 7 * (ρ ^ 7 * (aux_sym_8367 * aux_sym_2) ^ 14) := by field_simp
        _ ≤ (ρ ^ 7) ^ 7 * (1 * (aux_sym_8367 * aux_sym_2) ^ 14) := mul_le_mul_right (mul_le_mul_left hr _) _
        _ = (ρ ^ 7) ^ 7 * (aux_sym_8367 * aux_sym_2) ^ 14 := by rw [one_mul]
    · calc j ^ 14 ≤ (ρ ^ 7 * (aux_sym_8367 * aux_sym_2)) ^ 14 := pow_le_pow_left' h 14
        _ = (ρ ^ 7) ^ 7 * ((ρ ^ 7) ^ 7 * (aux_sym_8367 * aux_sym_2) ^ 14) := by field_simp
        _ ≤ 1 * ((ρ ^ 7) ^ 7 * (aux_sym_8367 * aux_sym_2) ^ 14) := mul_le_mul_left (pow_le_one' hr 7) _
        _ = (ρ ^ 7) ^ 7 * (aux_sym_8367 * aux_sym_2) ^ 14 := one_mul _

theorem aux_le_lem_7785 (a c t n h_step_20464 h_step_27088 h_step_38666 h_step_44176 W aux_sym_2 aux_sym_8261 : Γ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hn : n = max a c) (h_step_16741 : a * a * h_step_20464 ^ 7 / n ^ 2 ≤ aux_sym_8261)
    (h_step_13305 : c * c * h_step_27088 ^ 7 / n ^ 2 ≤ aux_sym_8261) (h_step_47599 : a * c * h_step_38666 ^ 7 / n ^ 2 ≤ aux_sym_2)
    (h_step_39048 : a * c * h_step_44176 ^ 7 / n ^ 2 ≤ aux_sym_2) (hr1 : a * h_step_20464 ≤ max (c * h_step_27088) (t * h_step_44176))
    (aux_sym_4352 : c * h_step_27088 ≤ max (a * h_step_20464) (t * h_step_44176))
    (hW : a * c ^ 2 * W ≤
      max (max (c * a * h_step_20464) (c ^ 2 * h_step_27088)) (max (t * c * h_step_44176) (t * c * h_step_38666))) :
    a * a * c * c * W ^ 7 * n ^ 3 ≤
      max aux_sym_8261 ((t / n / (min a c / n)) ^ 7 * (min a c / n * aux_sym_2)) := by
  have ha0 : 0 < a := zero_lt_iff.2 ha
  have hc0 : 0 < c := zero_lt_iff.2 hc
  have aux_sym_1930 : n ≠ 0 := (lt_of_lt_of_le ha0 (hn ▸ le_max_left a c)).ne'
  have hm0 : min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have hm : a * c = n * min a c := by
    rcases le_total a c with h | h
    · rw [hn, max_eq_right h, min_eq_left h, mul_comm]
    · rw [hn, max_eq_left h, min_eq_right h]
  have h_step_43991 : ∀ O, a * c * O ^ 7 / n ^ 2 ≤ aux_sym_2 → a * c ^ 2 * W ≤ t * c * O →
      a * a * c * c * W ^ 7 * n ^ 3 ≤ (t / n / (min a c / n)) ^ 7 * (min a c / n * aux_sym_2) := by
    intro O hO h
    have h1 : a * c * W ≤ t * O := by
      have : a * c * W * c ≤ t * O * c := by
        calc a * c * W * c = a * c ^ 2 * W := by rw [sq]; ac_rfl
          _ ≤ t * c * O := h
          _ = t * O * c := mul_right_comm _ _ _
      exact (mul_le_mul_iff_of_pos_right hc0).1 this
    calc a * a * c * c * W ^ 7 * n ^ 3 = (a * c * W) ^ 7 * n ^ 3 / (a ^ 5 * c ^ 5) := by
          field_simp
      _ ≤ (t * O) ^ 7 * n ^ 3 / (a ^ 5 * c ^ 5) := by gcongr; exact zero_le
      _ = t ^ 7 * (a * c * O ^ 7 / n ^ 2) * n ^ 5 / (a * c) ^ 6 := by field_simp
      _ ≤ t ^ 7 * aux_sym_2 * n ^ 5 / (a * c) ^ 6 := by gcongr; exact zero_le
      _ = (t / n / (min a c / n)) ^ 7 * (min a c / n * aux_sym_2) := by rw [hm]; field_simp
  have aux_sym_6323 : n = c → c * W ≤ h_step_20464 → a * a * c * c * W ^ 7 * n ^ 3 ≤ aux_sym_8261 := by
    intro hnc h
    calc a * a * c * c * W ^ 7 * n ^ 3 = a * a * (c * W) ^ 7 / n ^ 2 := by rw [hnc]; field_simp
      _ ≤ a * a * h_step_20464 ^ 7 / n ^ 2 := by gcongr; exact zero_le
      _ ≤ aux_sym_8261 := h_step_16741
  have aux_sym_2452 : n = a → a * W ≤ h_step_27088 → a * a * c * c * W ^ 7 * n ^ 3 ≤ aux_sym_8261 := by
    intro hna h
    calc a * a * c * c * W ^ 7 * n ^ 3 = c * c * (a * W) ^ 7 / n ^ 2 := by rw [hna]; field_simp
      _ ≤ c * c * h_step_27088 ^ 7 / n ^ 2 := by gcongr; exact zero_le
      _ ≤ aux_sym_8261 := h_step_13305
  have aux_sym_10311 : a * c ^ 2 * W ≤ c * a * h_step_20464 → c * W ≤ h_step_20464 := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero ha hc))).1
      (by calc c * W * (a * c) = a * c ^ 2 * W := by rw [sq]; ac_rfl
            _ ≤ c * a * h_step_20464 := h
            _ = h_step_20464 * (a * c) := by ac_rfl)
  have aux_sym_519 : a * c ^ 2 * W ≤ c ^ 2 * h_step_27088 → a * W ≤ h_step_27088 := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hc))).1
      (by calc a * W * c ^ 2 = a * c ^ 2 * W := by ac_rfl
            _ ≤ c ^ 2 * h_step_27088 := h
            _ = h_step_27088 * c ^ 2 := mul_comm _ _)
  rcases le_max_iff.1 hW with h | h
  · rcases le_max_iff.1 h with h | h
    · rcases le_total a c with hac | hca
      · exact le_max_of_le_left (aux_sym_6323 (by rw [hn, max_eq_right hac]) (aux_sym_10311 h))
      · have hna : n = a := by rw [hn, max_eq_left hca]
        rcases le_max_iff.1 hr1 with r | r
        · refine le_max_of_le_left (aux_sym_2452 hna (aux_sym_519 ?_))
          calc a * c ^ 2 * W ≤ c * a * h_step_20464 := h
            _ = c * (a * h_step_20464) := mul_assoc _ _ _
            _ ≤ c * (c * h_step_27088) := mul_le_mul_right r _
            _ = c ^ 2 * h_step_27088 := by rw [sq, mul_assoc]
        · refine le_max_of_le_right (h_step_43991 h_step_44176 h_step_39048 ?_)
          calc a * c ^ 2 * W ≤ c * a * h_step_20464 := h
            _ = c * (a * h_step_20464) := mul_assoc _ _ _
            _ ≤ c * (t * h_step_44176) := mul_le_mul_right r _
            _ = t * c * h_step_44176 := by ac_rfl
    · rcases le_total c a with hca | hac
      · exact le_max_of_le_left (aux_sym_2452 (by rw [hn, max_eq_left hca]) (aux_sym_519 h))
      · have hnc : n = c := by rw [hn, max_eq_right hac]
        rcases le_max_iff.1 aux_sym_4352 with r | r
        · refine le_max_of_le_left (aux_sym_6323 hnc (aux_sym_10311 ?_))
          calc a * c ^ 2 * W ≤ c ^ 2 * h_step_27088 := h
            _ = c * (c * h_step_27088) := by rw [sq, mul_assoc]
            _ ≤ c * (a * h_step_20464) := mul_le_mul_right r _
            _ = c * a * h_step_20464 := (mul_assoc _ _ _).symm
        · refine le_max_of_le_right (h_step_43991 h_step_44176 h_step_39048 ?_)
          calc a * c ^ 2 * W ≤ c ^ 2 * h_step_27088 := h
            _ = c * (c * h_step_27088) := by rw [sq, mul_assoc]
            _ ≤ c * (t * h_step_44176) := mul_le_mul_right r _
            _ = t * c * h_step_44176 := by ac_rfl
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_right (h_step_43991 h_step_44176 h_step_39048 h)
    · exact le_max_of_le_right (h_step_43991 h_step_38666 h_step_47599 h)

theorem eq_of_derivation_lem_310 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : x * D y - y * D x = -(x * y * aux_sym_165 D (x / y)) := by
  unfold aux_sym_165; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; ring

theorem eq_of_derivation_lem_410 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (y / x) = -aux_sym_165 D (x / y) := by
  unfold aux_sym_165; rw [Derivation.leibniz_div, Derivation.leibniz_div]; simp only [smul_eq_mul]
  field_simp; ring

theorem eq_zero_of_derivation_lem_126 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (aux_sym_8036 : ∀ i, u i ≠ 0) :
    u 0 * aux_sym_165 D (u 0 / u 1) + u 2 * aux_sym_165 D (u 2 / u 3) + (u 0 + u 1) * aux_sym_165 D (u 1 / u 3) = 0 := by
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  have key : u 0 * aux_sym_165 D (u 0 / u 1) + u 2 * aux_sym_165 D (u 2 / u 3) + (u 0 + u 1) * aux_sym_165 D (u 1 / u 3) =
      (D (u 0) + D (u 1) + D (u 2) + D (u 3)) - D (u 3) / u 3 * (u 0 + u 1 + u 2 + u 3) := by
    unfold aux_sym_165; simp only [Derivation.leibniz_div, smul_eq_mul]; field_simp; ring
  rw [key, hD, hs]; simp

theorem of_derivation_lem_259 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (X S Z Z' : F) (hX : X ≠ 0) (hS : S ≠ 0) (aux_sym_5944 : Z ≠ 0) (hZ' : Z' ≠ 0)
    (h2 : (2 : F) ≠ 0) (hsum : Z' = -S - Z) :
    2 * X ^ 2 * (S * aux_sym_4775 D δ (X / Z') (S / Z') / (X * Z') * Z' ^ 2 +
      S * aux_sym_4775 D δ (X / Z) (S / Z) / (X * Z) * Z ^ 2) =
    (δ Z' + δ S + δ Z) * (S * D X - X * D S)
      - (δ X - X / Z * δ Z - Z * δ (X / Z)) * (Z * D S - S * D Z)
      + (δ S - S / Z * δ Z - Z * δ (S / Z)) * (Z * D X - X * D Z)
      - (δ X - X / Z' * δ Z' - Z' * δ (X / Z')) * (Z' * D S - S * D Z')
      + (δ S - S / Z' * δ Z' - Z' * δ (S / Z')) * (Z' * D X - X * D Z') := by
  subst hsum
  unfold aux_sym_4775 symbol
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring

theorem le_of_valuation_lem_429 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (y z : F) : w (δ (-(y + z)) + δ y + δ z) ≤ w 2 * max (w y) (w z) := by
  have h0 : δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -h'
  have h1 := hap.add (-(y + z)) (y + z)
  have h2 := hap.add y z
  rw [neg_add_cancel, h0, Valuation.map_neg, max_self] at h1
  simp only [Nat.cast_ofNat] at h1 h2
  have e : δ (-(y + z)) + δ y + δ z =
      -(0 - δ (-(y + z)) - δ (y + z)) - (δ (y + z) - δ y - δ z) := by ring
  rw [e]
  refine Valuation.map_sub_le w ?_ h2
  rw [Valuation.map_neg]
  exact h1.trans (mul_le_mul_right (Valuation.map_add w y z) _)

theorem le_of_valuation_lem_167 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (X Z : F) (aux_sym_5944 : Z ≠ 0) :
    w (δ X - X / Z * δ Z - Z * δ (X / Z)) ≤ w 2 * w X := by
  have h := hap.mul (X / Z) Z
  rw [div_mul_cancel₀ X aux_sym_5944, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).2 aux_sym_5944)] at h
  simpa using h

theorem eq_of_valuation_lem_35 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem eq_of_valuation_derivation_lem_25 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : aux_sym_9507) (aux_sym_6589 : aux_sym_9970 D v)
    (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) (hn : aux_sym_6 D w v < aux_sym_2 D w v)
    (hN : aux_sym_7087 D w v) : aux_sym_5278 D w δ (v ∘ Equiv.swap 2 3) = aux_sym_5278 D w δ v := by
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using aux_sym_6589.eq
  obtain ⟨hn', aux_sym_3145, h_step_12017⟩ := hN
  have aux_sym_8036 := aux_sym_6589.ne
  have hS0 : v 0 + v 1 ≠ 0 := aux_sym_6589.off 0 1 (by decide)
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_def]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_def]
  have e2 : (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have aux_sym_7858 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hw01 : w (v 0) = w (v 1) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [this] at aux_sym_3145
    exact (not_lt.2 (le_max_right _ _)) aux_sym_3145
  have h_step_21273 : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hs
  have h_step_45294 : w (v 2) = w (v 3) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [h_step_21273, Valuation.map_neg] at this
    rw [this] at h_step_12017
    exact (not_lt.2 (le_max_right _ _)) h_step_12017
  have ha : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_8036 1)
  have hc : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_8036 3)
  have hnA : aux_sym_4 w v = max (w (v 1)) (w (v 3)) := by
    unfold aux_sym_4
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [hw01, h_step_45294]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have aux_sym_1930 : aux_sym_4 w v ≠ 0 := by
    rw [hnA]; exact (lt_of_lt_of_le (zero_lt_iff.2 ha) (le_max_left _ _)).ne'
  have h_step_8532 : aux_sym_4 w (v ∘ Equiv.swap 2 3) = aux_sym_4 w v := eq_of_valuation_lem_35 w v _
  have h_step_20194 : aux_sym_2 D w (v ∘ Equiv.swap 2 3) = aux_sym_2 D w v := (iff_of_valuation_derivation_lem_10 D w v _).1
  have hpp : ∀ (u : Fin 4 → F) (i j : Fin 4),
      pp D w u i j = w (u i) * w (u j) * w (aux_sym_165 D (u i / u j)) ^ 7 / aux_sym_4 w u ^ 2 := by
    intro u i j; unfold pp; rw [map_mul, map_mul, map_pow]
  have h_step_42754 : w (aux_sym_165 D (v 3 / v 2)) = w (aux_sym_165 D (v 2 / v 3)) := by
    rw [eq_of_derivation_lem_410 D (v 2) (v 3) (aux_sym_8036 2) (aux_sym_8036 3), Valuation.map_neg]
  have hnn' : aux_sym_6 D w (v ∘ Equiv.swap 2 3) = aux_sym_6 D w v := by
    unfold aux_sym_6; simp only [hpp]; rw [h_step_8532, e0, e1, e2, aux_sym_7858, h_step_42754, mul_comm (w (v 3))]
  have h_step_31198 : aux_sym_43 w (v ∘ Equiv.swap 2 3) = aux_sym_43 w v := by
    unfold aux_sym_43; rw [h_step_8532, e0, e1, e2, aux_sym_7858, max_comm (w (v 3))]
  have aux_sym_9897 : aux_sym_43 w v = min (w (v 1)) (w (v 3)) / aux_sym_4 w v := by
    unfold aux_sym_43; rw [hw01, h_step_45294, max_self, max_self]
  have hN' : aux_sym_7087 D w (v ∘ Equiv.swap 2 3) := by
    refine ⟨by rw [hnn', h_step_20194]; exact hn', ?_, ?_⟩
    · rw [e0, e1]; exact aux_sym_3145
    · rw [e0, e1, aux_sym_7858, h_step_45294]; exact h_step_12017
  have hjs : aux_sym_6248 D w δ v = w (v 1) * w (v 1) * w (v 3) * w (v 3) * w (aux_sym_8883 D δ v) ^ 7 *
      aux_sym_4 w v ^ 3 := by
    unfold aux_sym_6248; rw [if_pos ⟨hn', aux_sym_3145, h_step_12017⟩, Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [hw01, h_step_45294]
  have h_step_36960 : aux_sym_6248 D w δ (v ∘ Equiv.swap 2 3) = w (v 1) * w (v 1) * w (v 3) * w (v 3) *
      w (aux_sym_8883 D δ (v ∘ Equiv.swap 2 3)) ^ 7 * aux_sym_4 w v ^ 3 := by
    unfold aux_sym_6248; rw [if_pos hN', Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [e0, e1, e2, aux_sym_7858, hw01, h_step_45294, h_step_8532]
  have hJ' : aux_sym_8883 D δ (v ∘ Equiv.swap 2 3) =
      (v 0 + v 1) * aux_sym_4775 D δ (v 1 / v 2) ((v 0 + v 1) / v 2) / (v 1 * v 2) := by
    unfold aux_sym_8883; rw [e0, e1, aux_sym_7858]
  have aux_sym_5952 : aux_sym_8883 D δ v = (v 0 + v 1) * aux_sym_4775 D δ (v 1 / v 3) ((v 0 + v 1) / v 3) / (v 1 * v 3) := rfl
  have h2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h
  have aux_sym_5848 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have aux_sym_8526 := of_derivation_lem_259 D δ (v 1) (v 0 + v 1) (v 3) (v 2) (aux_sym_8036 1) hS0 (aux_sym_8036 3) (aux_sym_8036 2) h2
    (by linear_combination hs)
  rw [← hJ', ← aux_sym_5952] at aux_sym_8526
  have h_step_55453 : (v 0 + v 1) * D (v 1) - v 1 * D (v 0 + v 1) = -(v 0 * v 1 * aux_sym_165 D (v 0 / v 1)) := by
    rw [← eq_of_derivation_lem_310 D _ _ (aux_sym_8036 0) (aux_sym_8036 1), map_add]; ring
  have h_step_2639 : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hs
  have h_step_27012 : v 3 * D (v 0 + v 1) - (v 0 + v 1) * D (v 3) = -(v 2 * v 3 * aux_sym_165 D (v 2 / v 3)) := by
    rw [← eq_of_derivation_lem_310 D _ _ (aux_sym_8036 2) (aux_sym_8036 3), h_step_2639]; simp only [map_neg, map_add]; ring
  have h_step_12742 : v 3 * D (v 1) - v 1 * D (v 3) = v 1 * v 3 * aux_sym_165 D (v 1 / v 3) := by
    linear_combination -(eq_of_derivation_lem_310 D _ _ (aux_sym_8036 1) (aux_sym_8036 3))
  have h_step_30386 : v 2 * D (v 0 + v 1) - (v 0 + v 1) * D (v 2) = v 2 * v 3 * aux_sym_165 D (v 2 / v 3) := by
    have h := eq_of_derivation_lem_310 D _ _ (aux_sym_8036 2) (aux_sym_8036 3)
    rw [h_step_2639]; simp only [map_neg, map_add]; linear_combination -h
  have h_step_50904 : v 2 * D (v 1) - v 1 * D (v 2) = v 1 * v 2 * aux_sym_165 D (v 1 / v 2) := by
    linear_combination -(eq_of_derivation_lem_310 D _ _ (aux_sym_8036 1) (aux_sym_8036 2))
  rw [h_step_55453, h_step_27012, h_step_12742, h_step_30386, h_step_50904] at aux_sym_8526
  have hk := le_of_valuation_lem_429 w δ hap (v 0 + v 1) (v 3)
  rw [show -(v 0 + v 1 + v 3) = v 2 by linear_combination -hs, max_eq_right h_step_12017.le] at hk
  have hm1 := le_of_valuation_lem_167 w δ hap (v 1) (v 3) (aux_sym_8036 3)
  have aux_sym_3668 := le_of_valuation_lem_167 w δ hap (v 0 + v 1) (v 3) (aux_sym_8036 3)
  have h_step_16459 := le_of_valuation_lem_167 w δ hap (v 1) (v 2) (aux_sym_8036 2)
  have h_step_41796 := le_of_valuation_lem_167 w δ hap (v 0 + v 1) (v 2) (aux_sym_8036 2)
  set aux_sym_8373 := aux_sym_8883 D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2 + aux_sym_8883 D δ v * v 3 ^ 2 with aux_sym_10652
  have hG : w (2 * v 1 ^ 2 * aux_sym_8373) ≤ w 2 * (w (v 1) * max (max (w (v 3) * w (v 1) *
      w (aux_sym_165 D (v 0 / v 1))) (w (v 3) ^ 2 * w (aux_sym_165 D (v 2 / v 3))))
      (max (w (v 0 + v 1) * w (v 3) * w (aux_sym_165 D (v 1 / v 3)))
        (w (v 0 + v 1) * w (v 3) * w (aux_sym_165 D (v 1 / v 2))))) := by
    rw [aux_sym_8526]
    refine Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, hw01]
      calc _ ≤ (w 2 * w (v 3)) * (w (v 1) * w (v 1) * w (aux_sym_165 D (v 0 / v 1))) :=
            mul_le_mul_left hk _
        _ = w 2 * (w (v 1) * (w (v 3) * w (v 1) * w (aux_sym_165 D (v 0 / v 1)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_left _ _)) _) _
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, h_step_45294]
      calc _ ≤ (w 2 * w (v 1)) * (w (v 3) * w (v 3) * w (aux_sym_165 D (v 2 / v 3))) :=
            mul_le_mul_left hm1 _
        _ = w 2 * (w (v 1) * (w (v 3) ^ 2 * w (aux_sym_165 D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ (w 2 * w (v 0 + v 1)) * (w (v 1) * w (v 3) * w (aux_sym_165 D (v 1 / v 3))) :=
            mul_le_mul_left aux_sym_3668 _
        _ = w 2 * (w (v 1) * (w (v 0 + v 1) * w (v 3) * w (aux_sym_165 D (v 1 / v 3)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_left _ _)) _) _
    · rw [map_mul, map_mul, map_mul, h_step_45294]
      calc _ ≤ (w 2 * w (v 1)) * (w (v 3) * w (v 3) * w (aux_sym_165 D (v 2 / v 3))) :=
            mul_le_mul_left h_step_16459 _
        _ = w 2 * (w (v 1) * (w (v 3) ^ 2 * w (aux_sym_165 D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul, h_step_45294]
      calc _ ≤ (w 2 * w (v 0 + v 1)) * (w (v 1) * w (v 3) * w (aux_sym_165 D (v 1 / v 2))) :=
            mul_le_mul_left h_step_41796 _
        _ = w 2 * (w (v 1) * (w (v 0 + v 1) * w (v 3) * w (aux_sym_165 D (v 1 / v 2)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_right _ _)) _) _
  set R := max (max (w (v 3) * w (v 1) * w (aux_sym_165 D (v 0 / v 1)))
      (w (v 3) ^ 2 * w (aux_sym_165 D (v 2 / v 3))))
      (max (w (v 0 + v 1) * w (v 3) * w (aux_sym_165 D (v 1 / v 3)))
        (w (v 0 + v 1) * w (v 3) * w (aux_sym_165 D (v 1 / v 2)))) with hR
  have hSig : w (v 1) * w aux_sym_8373 ≤ R := by
    have e : w (2 * v 1 ^ 2 * aux_sym_8373) = w (v 1) * w aux_sym_8373 * (w 2 * w (v 1)) := by
      rw [map_mul, map_mul, map_pow, sq]; ac_rfl
    have hG' : w (v 1) * w aux_sym_8373 * (w 2 * w (v 1)) ≤ R * (w 2 * w (v 1)) := by
      rw [← e]; exact hG.trans (le_of_eq (by ac_rfl))
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero aux_sym_5848 ha))).1 hG'
  by_cases h_step_34892 : R < w (v 1) * (w (aux_sym_8883 D δ v) * w (v 3) ^ 2)
  · have hlt : w aux_sym_8373 < w (aux_sym_8883 D δ v * v 3 ^ 2) := by
      rw [map_mul, map_pow]
      by_contra hc'
      rw [not_lt] at hc'
      exact absurd (lt_of_le_of_lt ((mul_le_mul_right hc' _).trans hSig) h_step_34892) (lt_irrefl _)
    have heq := Valuation.map_eq_of_sub_lt w (x := -(aux_sym_8883 D δ v * v 3 ^ 2))
      (y := aux_sym_8883 D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2)
      (by rw [sub_neg_eq_add, Valuation.map_neg]; exact hlt)
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, h_step_45294] at heq
    have h_step_698 : w (aux_sym_8883 D δ (v ∘ Equiv.swap 2 3)) = w (aux_sym_8883 D δ v) :=
      mul_right_cancel₀ (pow_ne_zero 2 hc) heq
    unfold aux_sym_5278
    rw [h_step_36960, hjs, h_step_698, h_step_20194, hnn', h_step_31198, h_step_8532, e0, e1]
  · rw [not_lt] at h_step_34892
    have hW : w (v 1) * w (v 3) ^ 2 * w (aux_sym_8883 D δ v) ≤ R := by
      calc _ = w (v 1) * (w (aux_sym_8883 D δ v) * w (v 3) ^ 2) := by ac_rfl
        _ ≤ R := h_step_34892
    have hW' : w (v 1) * w (v 3) ^ 2 * w (aux_sym_8883 D δ (v ∘ Equiv.swap 2 3)) ≤ R := by
      have h := Valuation.map_sub w aux_sym_8373 (aux_sym_8883 D δ v * v 3 ^ 2)
      have e : aux_sym_8373 - aux_sym_8883 D δ v * v 3 ^ 2 = aux_sym_8883 D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2 := by
        rw [aux_sym_10652]; ring
      rw [e] at h
      simp only [map_mul, map_pow] at h
      rw [h_step_45294] at h
      rcases le_max_iff.1 h with h | h
      · calc _ = w (v 1) * (w (aux_sym_8883 D δ (v ∘ Equiv.swap 2 3)) * w (v 3) ^ 2) := by ac_rfl
          _ ≤ w (v 1) * w aux_sym_8373 := mul_le_mul_right h _
          _ ≤ R := hSig
      · calc _ = w (v 1) * (w (aux_sym_8883 D δ (v ∘ Equiv.swap 2 3)) * w (v 3) ^ 2) := by ac_rfl
          _ ≤ w (v 1) * (w (aux_sym_8883 D δ v) * w (v 3) ^ 2) := mul_le_mul_right h _
          _ ≤ R := h_step_34892
    have h_step_16741 : w (v 1) * w (v 1) * w (aux_sym_165 D (v 0 / v 1)) ^ 7 / aux_sym_4 w v ^ 2 ≤ aux_sym_6 D w v := by
      unfold aux_sym_6; rw [hpp, hpp, hw01]; exact le_max_left _ _
    have h_step_13305 : w (v 3) * w (v 3) * w (aux_sym_165 D (v 2 / v 3)) ^ 7 / aux_sym_4 w v ^ 2 ≤ aux_sym_6 D w v := by
      unfold aux_sym_6; rw [hpp, hpp, hw01, h_step_45294]; exact le_max_right _ _
    have h_step_47599 : w (v 1) * w (v 3) * w (aux_sym_165 D (v 1 / v 2)) ^ 7 / aux_sym_4 w v ^ 2 ≤ aux_sym_2 D w v :=
      calc _ = pp D w v 1 2 := by rw [hpp, h_step_45294]
        _ ≤ aux_sym_2 D w v := Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1 : Fin 4), (2 : Fin 4)))
    have h_step_39048 : w (v 1) * w (v 3) * w (aux_sym_165 D (v 1 / v 3)) ^ 7 / aux_sym_4 w v ^ 2 ≤ aux_sym_2 D w v :=
      calc _ = pp D w v 1 3 := by rw [hpp]
        _ ≤ aux_sym_2 D w v := Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
    have hrel := eq_zero_of_derivation_lem_126 D v hs aux_sym_8036
    have hr1 : w (v 1) * w (aux_sym_165 D (v 0 / v 1)) ≤
        max (w (v 3) * w (aux_sym_165 D (v 2 / v 3))) (w (v 0 + v 1) * w (aux_sym_165 D (v 1 / v 3))) := by
      have h : w (v 0 * aux_sym_165 D (v 0 / v 1)) ≤ max (w (v 2 * aux_sym_165 D (v 2 / v 3)))
          (w ((v 0 + v 1) * aux_sym_165 D (v 1 / v 3))) := by
        rw [show v 0 * aux_sym_165 D (v 0 / v 1) = -(v 2 * aux_sym_165 D (v 2 / v 3) +
          (v 0 + v 1) * aux_sym_165 D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, h_step_45294] at h; exact h
    have aux_sym_4352 : w (v 3) * w (aux_sym_165 D (v 2 / v 3)) ≤
        max (w (v 1) * w (aux_sym_165 D (v 0 / v 1))) (w (v 0 + v 1) * w (aux_sym_165 D (v 1 / v 3))) := by
      have h : w (v 2 * aux_sym_165 D (v 2 / v 3)) ≤ max (w (v 0 * aux_sym_165 D (v 0 / v 1)))
          (w ((v 0 + v 1) * aux_sym_165 D (v 1 / v 3))) := by
        rw [show v 2 * aux_sym_165 D (v 2 / v 3) = -(v 0 * aux_sym_165 D (v 0 / v 1) +
          (v 0 + v 1) * aux_sym_165 D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, h_step_45294] at h; exact h
    have hb := aux_le_lem_7785 (w (v 1)) (w (v 3)) (w (v 0 + v 1)) (aux_sym_4 w v) _ _ _ _ _
      (aux_sym_2 D w v) (aux_sym_6 D w v) ha hc hnA h_step_16741 h_step_13305 h_step_47599 h_step_39048 hr1 aux_sym_4352 hW
    have hb' := aux_le_lem_7785 (w (v 1)) (w (v 3)) (w (v 0 + v 1)) (aux_sym_4 w v) _ _ _ _ _
      (aux_sym_2 D w v) (aux_sym_6 D w v) ha hc hnA h_step_16741 h_step_13305 h_step_47599 h_step_39048 hr1 aux_sym_4352 hW'
    have hs1 : aux_sym_43 w v ≤ 1 := by
      rw [aux_sym_9897, div_le_iff₀ (zero_lt_iff.2 aux_sym_1930), one_mul, hnA]; exact min_le_max
    have hτ : w (v 0 + v 1) / aux_sym_4 w v ≤ aux_sym_43 w v := by
      rw [aux_sym_9897, div_le_div_iff₀ (zero_lt_iff.2 aux_sym_1930) (zero_lt_iff.2 aux_sym_1930)]
      exact mul_le_mul_left (le_min aux_sym_3145.le h_step_12017.le) _
    have hs0 : aux_sym_43 w v ≠ 0 := by
      rw [aux_sym_9897]; refine div_ne_zero ?_ aux_sym_1930
      rcases min_choice (w (v 1)) (w (v 3)) with h | h <;> rw [h] <;> assumption
    have hab := aux_le_lem_3065 (aux_sym_2 D w v) (aux_sym_6 D w v) (aux_sym_43 w v) (w (v 0 + v 1) / aux_sym_4 w v)
      (aux_sym_6248 D w δ v) hn'.le hs1 hτ hs0 (by rw [hjs, aux_sym_9897]; exact hb)
    have hab' := aux_le_lem_3065 (aux_sym_2 D w v) (aux_sym_6 D w v) (aux_sym_43 w v) (w (v 0 + v 1) / aux_sym_4 w v)
      (aux_sym_6248 D w δ (v ∘ Equiv.swap 2 3)) hn'.le hs1 hτ hs0 (by rw [h_step_36960, aux_sym_9897]; exact hb')
    unfold aux_sym_5278
    rw [h_step_20194, hnn', h_step_31198, h_step_8532, e0, e1, max_eq_left hab, max_eq_left hab']

theorem eq_of_derivation_lem_428 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x / y) = D x / x - D y / y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem eq_of_valuation_derivation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x * y * aux_sym_165 D (x / y) ^ 7) = w (y * x * aux_sym_165 D (y / x) ^ 7) := by
  rw [eq_of_derivation_lem_428 D x y hx hy, eq_of_derivation_lem_428 D y x hy hx]
  have h : (D y / y - D x / x) ^ 7 = -((D x / x - D y / y) ^ 7) := by ring
  rw [h, mul_neg, Valuation.map_neg, mul_comm y x]

theorem aux_sym_5315 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (W : Γ) (hW : W ≠ 0) (h_step_24638 : w a ≤ W) (h_step_55926 : w b ≤ W)
    (h_step_37944 : w c ≤ W) (h_step_9116 : w d ≤ W) (hab : W ≤ w (a + b)) :
    w (a * c * aux_sym_165 D (a / c) ^ 7) ≤ w (a * b * aux_sym_165 D (a / b) ^ 7) ∨
      w (a * c * aux_sym_165 D (a / c) ^ 7) ≤ w (c * d * aux_sym_165 D (c / d) ^ 7) := by
  have aux_sym_8526 : (a + b) * aux_sym_165 D (a / c) = b * aux_sym_165 D (a / b) + d * aux_sym_165 D (c / d) := by
    rw [eq_of_derivation_lem_428 D a c ha hc, eq_of_derivation_lem_428 D a b ha hb, eq_of_derivation_lem_428 D c d hc hd]
    have h0 : D a + D b + D c + D d = 0 := by rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    have hA : a * (D a / a) = D a := mul_div_cancel₀ _ ha
    have hB : b * (D b / b) = D b := mul_div_cancel₀ _ hb
    have hC : c * (D c / c) = D c := mul_div_cancel₀ _ hc
    have hD : d * (D d / d) = D d := mul_div_cancel₀ _ hd
    linear_combination hA + hB + hC + hD + h0 - (D c / c) * hs
  have aux_sym_6589 : w (a + b) * w (aux_sym_165 D (a / c)) ≤
      max (w b * w (aux_sym_165 D (a / b))) (w d * w (aux_sym_165 D (c / d))) := by
    rw [← map_mul, aux_sym_8526, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have h_step_54638 : W ^ 7 ≠ 0 := pow_ne_zero _ hW
  have cancel : ∀ x y : Γ, x * W ^ 7 ≤ y * W ^ 7 → x ≤ y := fun x y h => by
    calc x = x * W ^ 7 * (W ^ 7)⁻¹ := (mul_inv_cancel_right₀ h_step_54638 x).symm
      _ ≤ y * W ^ 7 * (W ^ 7)⁻¹ := mul_le_mul_left h _
      _ = y := mul_inv_cancel_right₀ h_step_54638 y
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp (le_trans (mul_le_mul_left hab _) aux_sym_6589) with h1 | h1
  · left
    apply cancel
    calc w a * w c * w (aux_sym_165 D (a / c)) ^ 7 * W ^ 7
        = w a * w c * (W * w (aux_sym_165 D (a / c))) ^ 7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w c * (w b * w (aux_sym_165 D (a / b))) ^ 7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w a * w b * w (aux_sym_165 D (a / b)) ^ 7 * (w c * w b ^ 6) := by
          rw [mul_pow, pow_succ (w b) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w b * w (aux_sym_165 D (a / b)) ^ 7 * W ^ 7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W ^ 6) W]
          exact mul_le_mul' h_step_37944 (pow_le_pow_left' h_step_55926 6)
  · right
    apply cancel
    calc w a * w c * w (aux_sym_165 D (a / c)) ^ 7 * W ^ 7
        = w a * w c * (W * w (aux_sym_165 D (a / c))) ^ 7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w c * (w d * w (aux_sym_165 D (c / d))) ^ 7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w c * w d * w (aux_sym_165 D (c / d)) ^ 7 * (w a * w d ^ 6) := by
          rw [mul_pow, pow_succ (w d) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w c * w d * w (aux_sym_165 D (c / d)) ^ 7 * W ^ 7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W ^ 6) W]
          exact mul_le_mul' h_step_24638 (pow_le_pow_left' h_step_9116 6)

theorem lt_of_valuation_derivation_lem_25 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_6589 : aux_sym_9970 D v) (hn : aux_sym_6 D w v < aux_sym_2 D w v) :
    w (v 0 + v 1) < aux_sym_4 w v := by
  by_contra aux_sym_1561
  rw [not_lt] at aux_sym_1561
  have h4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using aux_sym_6589.eq
  have hi : ∀ i, w (v i) ≤ aux_sym_4 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hW : aux_sym_4 w v ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_6589.ne 0))) (hi 0)).ne'
  have hsq : 0 < aux_sym_4 w v ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hW)
  have h_step_37202 : aux_sym_4 w v ≤ w (v 1 + v 0) := by rwa [add_comm]
  have h_step_13929 : aux_sym_4 w v ≤ w (v 2 + v 3) := by
    rwa [show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg]
  have h_step_25247 : aux_sym_4 w v ≤ w (v 3 + v 2) := by rwa [add_comm]
  have hsym : ∀ i j, pp D w v i j = pp D w v j i := fun i j => by
    unfold pp
    rw [eq_of_valuation_derivation_lem_6 D w (v i) (v j) (aux_sym_6589.ne i) (aux_sym_6589.ne j)]
  have aux_sym_3145 : pp D w v 0 1 ≤ aux_sym_6 D w v := le_max_left _ _
  have h23 : pp D w v 2 3 ≤ aux_sym_6 D w v := le_max_right _ _
  have h_step_42554 : pp D w v 1 0 ≤ aux_sym_6 D w v := by rw [hsym]; exact aux_sym_3145
  have h32 : pp D w v 3 2 ≤ aux_sym_6 D w v := by rw [hsym]; exact h23
  have h_step_49023 : ∀ a b c d : Fin 4, v a + v b + v c + v d = 0 → aux_sym_4 w v ≤ w (v a + v b) →
      pp D w v a b ≤ aux_sym_6 D w v → pp D w v c d ≤ aux_sym_6 D w v → pp D w v a c ≤ aux_sym_6 D w v := by
    intro a b c d hs hab hb hd
    rcases aux_sym_5315 D w (v a) (v b) (v c) (v d) (aux_sym_6589.ne a) (aux_sym_6589.ne b) (aux_sym_6589.ne c) (aux_sym_6589.ne d)
      hs (aux_sym_4 w v) hW (hi a) (hi b) (hi c) (hi d) hab with h | h
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hb
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hd
  have hdiag : ∀ i, pp D w v i i ≤ aux_sym_6 D w v := fun i => by
    simp [pp, aux_sym_165, div_self (aux_sym_6589.ne i)]
  have aux_sym_3246 : ∀ c ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), pp D w v c.1 c.2 ≤ aux_sym_6 D w v := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    · exact hdiag 0
    · exact aux_sym_3145
    · exact h_step_49023 0 1 2 3 (by linear_combination h4) aux_sym_1561 aux_sym_3145 h23
    · exact h_step_49023 0 1 3 2 (by linear_combination h4) aux_sym_1561 aux_sym_3145 h32
    · exact h_step_42554
    · exact hdiag 1
    · exact h_step_49023 1 0 2 3 (by linear_combination h4) h_step_37202 h_step_42554 h23
    · exact h_step_49023 1 0 3 2 (by linear_combination h4) h_step_37202 h_step_42554 h32
    · exact h_step_49023 2 3 0 1 (by linear_combination h4) h_step_13929 h23 aux_sym_3145
    · exact h_step_49023 2 3 1 0 (by linear_combination h4) h_step_13929 h23 h_step_42554
    · exact hdiag 2
    · exact h23
    · exact h_step_49023 3 2 0 1 (by linear_combination h4) h_step_25247 h32 aux_sym_3145
    · exact h_step_49023 3 2 1 0 (by linear_combination h4) h_step_25247 h32 h_step_42554
    · exact h32
    · exact hdiag 3
  exact absurd (Finset.sup_le aux_sym_3246) (not_le.mpr hn)

theorem eq_of_valuation_derivation_lem_16 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : aux_sym_9507) (aux_sym_6589 : aux_sym_9970 D v)
    (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) (hn : aux_sym_6 D w v < aux_sym_2 D w v)
    (hN : ¬ aux_sym_7087 D w v) : aux_sym_5278 D w δ (aux_sym_648 v) = aux_sym_5278 D w δ v := by
  have h4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using aux_sym_6589.eq
  have hi : ∀ i, w (v i) ≤ aux_sym_4 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have aux_sym_1266 := lt_of_valuation_derivation_lem_25 D w v aux_sym_6589 hn
  have h_step_16209 : aux_sym_648 v 0 = v 2 := rfl
  have h_step_47047 : aux_sym_648 v 1 = v 3 := rfl
  have h_step_2946 : aux_sym_648 v 2 = v 0 := rfl
  have h_step_40947 : aux_sym_648 v 3 = v 1 := rfl
  have aux_sym_9233 : aux_sym_648 (aux_sym_648 v) = v := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨σ, h_step_3546⟩ : ∃ σ : Equiv.Perm (Fin 4), aux_sym_648 v = v ∘ σ := by
    refine ⟨Equiv.swap 0 2 * Equiv.swap 1 3, ?_⟩
    funext i
    fin_cases i <;> simp [aux_sym_648, Equiv.swap_apply_def]
  have hnA : aux_sym_4 w (aux_sym_648 v) = aux_sym_4 w v := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        fin_cases i
        · exact hi 2
        · exact hi 3
        · exact hi 0
        · exact hi 1
    · exact Finset.sup_le fun i _ => by
        have h : ∀ j, w (aux_sym_648 v j) ≤ aux_sym_4 w (aux_sym_648 v) := fun j =>
          Finset.le_sup (f := fun j => w (aux_sym_648 v j)) (Finset.mem_univ j)
        fin_cases i
        · exact h 2
        · exact h 3
        · exact h 0
        · exact h 1
  have hpp : ∀ i j, pp D w (aux_sym_648 v) i j = pp D w v (σ i) (σ j) := fun i j => by
    unfold pp
    rw [hnA, h_step_3546]
    rfl
  have hep : aux_sym_2 D w (aux_sym_648 v) = aux_sym_2 D w v := by
    unfold aux_sym_2
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [hpp]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (aux_sym_648 v) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [hpp] using h
  have hnn : aux_sym_6 D w (aux_sym_648 v) = aux_sym_6 D w v := by
    simp only [aux_sym_6, pp, hnA, h_step_16209, h_step_47047, h_step_2946, h_step_40947]
    exact max_comm _ _
  have aux_sym_9897 : aux_sym_43 w (aux_sym_648 v) = aux_sym_43 w v := by
    simp only [aux_sym_43, hnA, h_step_16209, h_step_47047, h_step_2946, h_step_40947]
    rw [min_comm]
  have hs : w (aux_sym_648 v 0 + aux_sym_648 v 1) = w (v 0 + v 1) := by
    rw [h_step_16209, h_step_47047, show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg]
  have h_step_55367 : ¬ aux_sym_7087 D w (aux_sym_648 v) := by
    rintro ⟨-, h1, h2⟩
    rw [hs, h_step_47047] at h1
    rw [hs, h_step_40947] at h2
    exact hN ⟨hn, h2, h1⟩
  have aux_sym_6598 : w (v 1) ≤ w (v 0 + v 1) ∨ w (v 3) ≤ w (v 0 + v 1) := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (v i))
  have hm' : aux_sym_4 w v = w (v m) := hm
  have hjs : aux_sym_6248 D w δ (aux_sym_648 v) = aux_sym_6248 D w δ v := by
    unfold aux_sym_6248
    simp only [hN, h_step_55367, h_step_16209, hnA, ↓reduceIte]
    rcases aux_sym_6598 with h | h
    · have h0 : w (v 0) < aux_sym_4 w v := by
        refine lt_of_le_of_lt ?_ aux_sym_1266
        have e := w.map_sub (v 0 + v 1) (v 1)
        rw [add_sub_cancel_right] at e
        exact le_trans e (max_le le_rfl h)
      have h2 : w (v 2) = aux_sym_4 w v := by
        by_contra aux_sym_8036
        have h_step_7046 : w (v 2) < aux_sym_4 w v := lt_of_le_of_ne (hi 2) aux_sym_8036
        fin_cases m
        · exact absurd hm' (ne_of_gt h0)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h aux_sym_1266))
        · exact absurd hm' (ne_of_gt h_step_7046)
        · have h23 : w (v 2 + v 3) = w (v 3) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le h_step_7046 (le_of_eq hm'))
          rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg] at h23
          exact absurd (h23.trans hm'.symm) (ne_of_lt aux_sym_1266)
      simp only [h2, ne_of_lt h0, ↓reduceIte]
    · have h2 : w (v 2) < aux_sym_4 w v := by
        refine lt_of_le_of_lt ?_ aux_sym_1266
        rw [show v 2 = -(v 0 + v 1) - v 3 by linear_combination h4]
        refine le_trans (w.map_sub _ _) (max_le ?_ h)
        rw [Valuation.map_neg]
      have h0 : w (v 0) = aux_sym_4 w v := by
        by_contra aux_sym_8036
        have h_step_14539 : w (v 0) < aux_sym_4 w v := lt_of_le_of_ne (hi 0) aux_sym_8036
        fin_cases m
        · exact absurd hm' (ne_of_gt h_step_14539)
        · have aux_sym_3145 : w (v 0 + v 1) = w (v 1) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le h_step_14539 (le_of_eq hm'))
          exact absurd (aux_sym_3145.trans hm'.symm) (ne_of_lt aux_sym_1266)
        · exact absurd hm' (ne_of_gt h2)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h aux_sym_1266))
      simp only [ne_of_lt h2, h0, aux_sym_9233, ↓reduceIte]
  simp only [aux_sym_5278, hep, hnn, hnA, aux_sym_9897, hs, hjs]

theorem aux_le_lem_5256 (nn aux_sym_2 b sc x : Γ) (h1 : nn < aux_sym_2) (h2 : b < sc) (h3 : sc ≤ 1)
    (hx : x ≤ max nn (b ^ 7 * aux_sym_2 / sc ^ 6)) :
    max ((sc * aux_sym_2) ^ 6 * x ^ 8) (x ^ 14) ≤
      max ((aux_sym_2 * nn) ^ 7) ((b ^ 7 * aux_sym_2 ^ 2 / sc ^ 5) ^ 7) := by
  have aux_sym_9897 : sc ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h2)
  have hbs : b / sc ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr aux_sym_9897), one_mul]; exact h2.le
  rcases le_max_iff.mp hx with hx | hx
  · have aux_sym_8036 : nn ≤ aux_sym_2 := h1.le
    refine max_le (le_max_of_le_left ?_) (le_max_of_le_left ?_)
    · calc (sc * aux_sym_2) ^ 6 * x ^ 8 ≤ (1 * aux_sym_2) ^ 6 * nn ^ 8 := by gcongr
        _ = aux_sym_2 ^ 6 * nn ^ 7 * nn := by rw [one_mul, mul_assoc, ←     pow_succ]
        _ ≤ aux_sym_2 ^ 6 * nn ^ 7 * aux_sym_2 := by gcongr
        _ = (aux_sym_2 * nn) ^ 7 := by
          rw [mul_pow, pow_succ aux_sym_2 6]; simp only [mul_assoc, mul_comm]
    · calc x ^ 14 ≤ nn ^ 14 := by gcongr
        _ = nn ^ 7 * nn ^ 7 := by rw [← pow_add]
        _ ≤ aux_sym_2 ^ 7 * nn ^ 7 := by gcongr
        _ = (aux_sym_2 * nn) ^ 7 := by rw [mul_pow]
  · refine max_le (le_max_of_le_right ?_) (le_max_of_le_right ?_)
    · calc (sc * aux_sym_2) ^ 6 * x ^ 8 ≤ (sc * aux_sym_2) ^ 6 * (b ^ 7 * aux_sym_2 / sc ^ 6) ^ 8 := by gcongr
        _ = (b ^ 7 * aux_sym_2 ^ 2 / sc ^ 5) ^ 7 * (b / sc) ^ 7 := by field_simp
        _ ≤ (b ^ 7 * aux_sym_2 ^ 2 / sc ^ 5) ^ 7 * 1 := by gcongr; exact pow_le_one' hbs 7
        _ = _ := mul_one _
    · calc x ^ 14 ≤ (b ^ 7 * aux_sym_2 / sc ^ 6) ^ 14 := by gcongr
        _ = (b ^ 7 * aux_sym_2 ^ 2 / sc ^ 5) ^ 7 * (b / sc) ^ 49 := by field_simp
        _ ≤ (b ^ 7 * aux_sym_2 ^ 2 / sc ^ 5) ^ 7 * 1 := by gcongr; exact pow_le_one' hbs 49
        _ = _ := mul_one _

theorem eq_of_derivation_lem_196 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * aux_sym_165 D h - δ h / h * aux_sym_165 D g := by
  unfold symbol aux_sym_165
  field_simp

theorem eq_of_derivation_lem_89 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_719 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : aux_sym_165 D (-x) = aux_sym_165 D x := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem le_of_valuation_lem_88 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have key : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hw0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h

theorem le_of_valuation_lem_234 {F : Type} [Field F] (w : Valuation F Γ) (e : F) (he : w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])

theorem le_of_valuation_lem_445 {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (δ q : F → F)
    (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have aux_sym_6653 : δ 0 = 0 := by
    have := hap.mul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have aux_sym_2439 : q 0 = 0 := by
    have := hfr.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  refine ⟨h1, ?_⟩
  have ha := hfr.add 1 (-1)
  rw [add_neg_cancel, aux_sym_6653, aux_sym_2439] at ha
  set Y := (0 - δ 1 - δ (-1)) / 2 with hY
  have aux_sym_1386 : w (q 1) ≤ 1 := by simpa using hfr.bound 1
  have hqm : w (q (-1)) ≤ 1 := by simpa using hfr.bound (-1)
  have aux_sym_5848 : w (2 : F) ≤ 1 := by
    have := w.map_add 1 1
    rw [map_one, max_self, one_add_one_eq_two] at this
    exact this
  have hr : w (0 - q 1 - q (-1) - 1 * -1 - Y ^ 2) ≤ 1 := by
    refine ha.trans ?_
    simp only [map_one, Valuation.map_neg, max_self, one_pow, mul_one]
    exact aux_sym_5848
  have h_step_48780 : w (Y ^ 2) ≤ 1 := by
    have e : Y ^ 2 = (0 - q 1 - q (-1) - 1 * -1) - (0 - q 1 - q (-1) - 1 * -1 - Y ^ 2) := by ring
    rw [e]
    refine Valuation.map_sub_le w ?_ hr
    refine Valuation.map_sub_le w ?_ (by simp)
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (by simp) aux_sym_1386) hqm
  have h_step_36684 : w Y ≤ 1 := by
    by_contra hc
    push Not at hc
    have := one_lt_pow' hc (two_ne_zero)
    rw [← map_pow] at this
    exact absurd h_step_48780 (not_le.mpr this)
  have hs : w (δ 1 + δ (-1)) ≤ w 2 := by
    have e : δ 1 + δ (-1) = -(2 * Y) := by rw [hY]; field_simp; ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_right' h_step_36684
  have e : δ (-1) = (δ 1 + δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w hs h1

theorem le_of_valuation_derivation_lem_356 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h1 : w (δ 1) ≤ w 2) (hm1 : w (δ (-1)) ≤ w 2)
    (v : Fin 4 → F) (aux_sym_8036 : ∀ i, v i ≠ 0) (hb : v 0 + v 1 ≠ 0) (hs : v 2 + v 3 = -(v 0 + v 1)) :
    w ((aux_sym_8883 D δ v - aux_sym_8883 D δ (aux_sym_648 v)) * (v 1 * v 3)) ≤
      max (w ((v 0 + v 1) * aux_sym_165 D ((v 0 + v 1) / v 3))) (w ((v 0 + v 1) * aux_sym_165 D (v 1 / v 3))) := by
  have h0 := aux_sym_8036 0
  have h_step_48525 := aux_sym_8036 1
  have h3 := aux_sym_8036 3
  have hX : v 1 / v 3 ≠ 0 := div_ne_zero h_step_48525 h3
  have hh : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero hb h3
  have hg1 : v 3 / v 1 ≠ 0 := div_ne_zero h3 h_step_48525
  have h_step_20972 : -((v 0 + v 1) / v 3) ≠ 0 := neg_ne_zero.mpr hh
  have hg2 : -(v 0 + v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) h_step_48525
  have e1 := le_of_valuation_lem_88 w δ hap _ _ hX hg1
  have e2 := le_of_valuation_lem_88 w δ hap _ _ h_step_20972 hg1
  have aux_sym_7858 := le_of_valuation_lem_88 w δ hap (-1) _ (by norm_num) hh
  have aux_sym_1323 : v 1 / v 3 * (v 3 / v 1) = 1 := by field_simp
  have aux_sym_1492 : -((v 0 + v 1) / v 3) * (v 3 / v 1) = -(v 0 + v 1) / v 1 := by field_simp
  have aux_sym_4257 : -1 * ((v 0 + v 1) / v 3) = -((v 0 + v 1) / v 3) := by ring
  rw [aux_sym_1323] at e1
  rw [aux_sym_1492] at e2
  rw [aux_sym_4257] at aux_sym_7858
  obtain ⟨aux_sym_10280, aux_sym_4735, e1⟩ : ∃ x, x = δ 1 / 1 - δ (v 1 / v 3) / (v 1 / v 3) -
      δ (v 3 / v 1) / (v 3 / v 1) ∧ w x ≤ w 2 := ⟨_, rfl, e1⟩
  obtain ⟨E2, aux_sym_2947, e2⟩ : ∃ x, x = δ (-(v 0 + v 1) / v 1) / (-(v 0 + v 1) / v 1) -
      δ (-((v 0 + v 1) / v 3)) / (-((v 0 + v 1) / v 3)) - δ (v 3 / v 1) / (v 3 / v 1) ∧
      w x ≤ w 2 := ⟨_, rfl, e2⟩
  obtain ⟨aux_sym_2639, aux_sym_3652, aux_sym_7858⟩ : ∃ x, x = δ (-((v 0 + v 1) / v 3)) / (-((v 0 + v 1) / v 3)) -
      δ (-1) / (-1) - δ ((v 0 + v 1) / v 3) / ((v 0 + v 1) / v 3) ∧ w x ≤ w 2 := ⟨_, rfl, aux_sym_7858⟩
  have ja : aux_sym_8883 D δ (aux_sym_648 v) =
      (v 2 + v 3) * aux_sym_4775 D δ (v 3 / v 1) ((v 2 + v 3) / v 1) / (v 3 * v 1) := rfl
  have key : (aux_sym_8883 D δ v - aux_sym_8883 D δ (aux_sym_648 v)) * (v 1 * v 3) =
      (v 0 + v 1) * aux_sym_165 D ((v 0 + v 1) / v 3) * ((δ 1 / 1 - aux_sym_10280) / 2) +
      (v 0 + v 1) * aux_sym_165 D (v 1 / v 3) * ((E2 + aux_sym_2639 + δ (-1) / (-1)) / 2) := by
    rw [ja, hs]
    unfold aux_sym_8883 aux_sym_4775
    rw [eq_of_derivation_lem_196 D δ _ _ hX hh, eq_of_derivation_lem_196 D δ _ _ hg1 hg2, aux_sym_4735, aux_sym_2947, aux_sym_3652,
      eq_of_derivation_lem_89 D (v 1) (v 3) h_step_48525 h3, eq_of_derivation_lem_89 D (v 0 + v 1) (v 3) hb h3,
      eq_of_derivation_lem_89 D (v 3) (v 1) h3 h_step_48525,
      eq_of_derivation_lem_89 D (-(v 0 + v 1)) (v 1) (neg_ne_zero.mpr hb) h_step_48525, eq_of_derivation_lem_719]
    field_simp
    ring
  have ha : w ((δ 1 / 1 - aux_sym_10280) / 2) ≤ 1 := by
    rw [div_one]
    exact le_of_valuation_lem_234 w _ (Valuation.map_sub_le w h1 e1)
  have hb' : w ((E2 + aux_sym_2639 + δ (-1) / (-1)) / 2) ≤ 1 := by
    refine le_of_valuation_lem_234 w _ ?_
    rw [div_neg, div_one, ← sub_eq_add_neg]
    exact Valuation.map_sub_le w (le_trans (Valuation.map_add w _ _) (max_le e2 aux_sym_7858)) hm1
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' ha).trans (le_max_left _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' hb').trans (le_max_right _ _)

theorem aux_le_lem_9485 (m1 aux_sym_9946 A sc j aux_sym_6754 aux_sym_10151 nn aux_sym_2 b : Γ) (hm1 : m1 ≠ 0) (aux_sym_1236 : aux_sym_9946 ≠ 0)
    (hA : A = max m1 aux_sym_9946) (aux_sym_9897 : sc = min m1 aux_sym_9946 / A)
    (hj : j * (m1 * aux_sym_9946) ≤ max aux_sym_6754 aux_sym_10151) (h_step_40752 : aux_sym_6754 ^ 7 ≤ nn * (sc ^ 5 * A ^ 7))
    (h_step_33477 : aux_sym_10151 ^ 7 ≤ b ^ 7 * aux_sym_2 / sc ^ 6 * (sc ^ 5 * A ^ 7)) :
    (m1 * aux_sym_9946) ^ 2 * j ^ 7 * A ^ 3 ≤ max nn (b ^ 7 * aux_sym_2 / sc ^ 6) := by
  have h_step_37854 : A ≠ 0 := by rw [hA]; rcases le_total m1 aux_sym_9946 with h | h <;> simp [h, hm1, aux_sym_1236]
  have aux_sym_2099 : min m1 aux_sym_9946 ≠ 0 := by rcases le_total m1 aux_sym_9946 with h | h <;> simp [h, hm1, aux_sym_1236]
  have h_step_48665 : sc ≠ 0 := by rw [aux_sym_9897]; exact div_ne_zero aux_sym_2099 h_step_37854
  have hm : m1 * aux_sym_9946 = sc * A ^ 2 := by
    rw [aux_sym_9897, ← min_mul_max m1 aux_sym_9946, ← hA]; field_simp
  have hc : sc ^ 5 * A ^ 7 ≠ 0 := mul_ne_zero (pow_ne_zero _ h_step_48665) (pow_ne_zero _ h_step_37854)
  have e : (m1 * aux_sym_9946) ^ 2 * j ^ 7 * A ^ 3 = (j * (m1 * aux_sym_9946)) ^ 7 / (sc ^ 5 * A ^ 7) := by
    rw [hm]; field_simp
  rw [e, div_le_iff₀ (zero_lt_iff.mpr hc)]
  rcases le_max_iff.mp hj with h | h
  · calc (j * (m1 * aux_sym_9946)) ^ 7 ≤ aux_sym_6754 ^ 7 := by gcongr
      _ ≤ nn * (sc ^ 5 * A ^ 7) := h_step_40752
      _ ≤ _ := by gcongr; exact le_max_left _          _
  · calc (j * (m1 * aux_sym_9946)) ^ 7 ≤ aux_sym_10151 ^ 7 := by gcongr
      _ ≤ b ^ 7 * aux_sym_2 / sc ^ 6 * (sc ^ 5 * A ^     7) := h_step_33477
      _ ≤ _ := by gcongr; exact le_max_right           _ _

theorem aux_le_lem_3522 (m A o nn : Γ) (h_step_37854 : A ≠ 0) (hp : m * m * o ^ 7 / A ^ 2 ≤ nn) :
    (m * o) ^ 7 ≤ nn * ((m / A) ^ 5 * A ^ 7) := by
  calc (m * o) ^ 7 = m * m * o ^ 7 / A ^ 2 * ((m / A) ^ 5 * A ^ 7) := by field_simp
    _ ≤ _ := by gcongr

theorem aux_le_lem_10199 (m1 aux_sym_9946 A sc o be aux_sym_2 : Γ) (h_step_37854 : A ≠ 0) (h_step_48665 : sc ≠ 0)
    (hm : m1 * aux_sym_9946 = sc * A ^ 2) (hp : m1 * aux_sym_9946 * o ^ 7 / A ^ 2 ≤ aux_sym_2) :
    (be * o) ^ 7 ≤ (be / A) ^ 7 * aux_sym_2 / sc ^ 6 * (sc ^ 5 * A ^ 7) := by
  calc (be * o) ^ 7 = (be / A) ^ 7 * (m1 * aux_sym_9946 * o ^ 7 / A ^ 2) / sc ^ 6 * (sc ^ 5 * A ^ 7) := by
        rw [hm]; field_simp
    _ ≤ _ := by gcongr; exact zero_le


theorem eq_of_derivation_lem_93 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (aux_sym_8036 : ∀ i, v i ≠ 0) (hb : v 0 + v 1 ≠ 0)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) :
    (v 0 + v 1) * aux_sym_165 D ((v 0 + v 1) / v 3) = -(v 2 * aux_sym_165 D (v 2 / v 3)) ∧
    (v 0 + v 1) * aux_sym_165 D ((v 0 + v 1) / v 3) =
      v 0 * aux_sym_165 D (v 0 / v 1) + (v 0 + v 1) * aux_sym_165 D (v 1 / v 3) := by
  have hD : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  rw [eq_of_derivation_lem_89 D (v 0 + v 1) (v 3) hb h3, eq_of_derivation_lem_89 D (v 2) (v 3) h2 h3,
    eq_of_derivation_lem_89 D (v 0) (v 1) h0 h1, eq_of_derivation_lem_89 D (v 1) (v 3) h1 h3]
  unfold aux_sym_165
  rw [map_add]
  constructor
  · field_simp
    linear_combination v 3 * hD - D (v 3) * hsum
  · field_simp
    ring

theorem eq_of_valuation_derivation_lem_33 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : aux_sym_9507) (aux_sym_6589 : aux_sym_9970 D v)
    (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (hfr : AuxStruct248 w δ q) (hn : aux_sym_6 D w v < aux_sym_2 D w v)
    (hN : aux_sym_7087 D w v) : aux_sym_5278 D w δ (aux_sym_648 v) = aux_sym_5278 D w δ v := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ1, h_step_41054⟩ := le_of_valuation_lem_445 w δ q hap hfr
  obtain ⟨heq, aux_sym_8036, hoff, -⟩ := aux_sym_6589
  have hN' := hN
  obtain ⟨hnn, hb1, h_step_52102⟩ := hN
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using heq
  have hs : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hsum
  have hbe : v 0 + v 1 ≠ 0 := hoff 0 1 (by decide)
  have hw0 : w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rwa [add_sub_cancel_right] at this
  have aux_sym_5848 : w (v 2) = w (v 3) := by
    have h' : w (-(v 0 + v 1)) < w (v 3) := by rwa [Valuation.map_neg]
    have := Valuation.map_sub_eq_of_lt_right w h'
    rwa [← hs, add_sub_cancel_right] at this
  have hm1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (aux_sym_8036 1)
  have aux_sym_1236 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (aux_sym_8036 3)
  have hnA : aux_sym_4 w v = max (w (v 1)) (w (v 3)) := by
    unfold aux_sym_4
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, aux_sym_5848]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have h_step_5084 : aux_sym_4 w (aux_sym_648 v) = aux_sym_4 w v := by
    rw [hnA]
    unfold aux_sym_4
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [aux_sym_648, hw0, aux_sym_5848]
    · exact max_le (Finset.le_sup (f := fun i => w (aux_sym_648 v i)) (Finset.mem_univ 3))
        (Finset.le_sup (f := fun i => w (aux_sym_648 v i)) (Finset.mem_univ 1))
  have h_step_37854 : aux_sym_4 w v ≠ 0 := by
    rw [hnA]; rcases le_total (w (v 1)) (w (v 3)) with h | h <;> simp [h, hm1, aux_sym_1236]
  have hσ : aux_sym_648 v = v ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
    funext i
    fin_cases i <;> simp [aux_sym_648, Equiv.swap_apply_def]
  have hep : aux_sym_5167.aux_sym_6426.aux_sym_2 D w (aux_sym_648 v) = aux_sym_5167.aux_sym_6426.aux_sym_2 D w v := by
    rw [hσ]; exact (iff_of_valuation_derivation_lem_10 D w v _).1
  have h_step_7951 : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_648 v) = aux_sym_5167.aux_sym_6426.aux_sym_6 D w v := by
    have e : aux_sym_5167.aux_sym_6426.aux_sym_6 D w (aux_sym_648 v) = max (pp D w v 2 3) (pp D w v 0 1) := by
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6 pp
      rw [h_step_5084]
      rfl
    rw [e, max_comm]
    rfl
  have aux_sym_9897 : aux_sym_43 w v = min (w (v 1)) (w (v 3)) / aux_sym_4 w v := by
    unfold aux_sym_43
    rw [hw0, aux_sym_5848, max_self, max_self]
  have h_step_22385 : aux_sym_43 w (aux_sym_648 v) = aux_sym_43 w v := by
    unfold aux_sym_43
    rw [h_step_5084]
    show min (max (w (v 2)) (w (v 3))) (max (w (v 0)) (w (v 1))) / aux_sym_4 w v = _
    rw [min_comm]
  have h_step_27505 : w (aux_sym_648 v 0 + aux_sym_648 v 1) = w (v 0 + v 1) := by
    show w (v 2 + v 3) = _
    rw [hs, Valuation.map_neg]
  have h_step_55367 : aux_sym_7087 D w (aux_sym_648 v) := by
    refine ⟨by rw [h_step_7951, hep]; exact hnn, ?_, ?_⟩
    · show w (v 2 + v 3) < w (v 3)
      rw [hs, Valuation.map_neg]; exact h_step_52102
    · show w (v 2 + v 3) < w (v 1)
      rw [hs, Valuation.map_neg]; exact hb1
  have aux_sym_8200 : ∏ i, aux_sym_648 v i = ∏ i, v i := by
    simp only [Fin.prod_univ_four]
    show v 2 * v 3 * v 0 * v 1 = _
    ring
  have h_step_26676 : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ v = w ((∏ i, v i) * aux_sym_8883 D δ v ^ 7) * aux_sym_4 w v ^ 3 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
    rw [if_pos hN']
  have h_step_38498 : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ (aux_sym_648 v) =
      w ((∏ i, v i) * aux_sym_8883 D δ (aux_sym_648 v) ^ 7) * aux_sym_4 w v ^ 3 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
    rw [if_pos h_step_55367, aux_sym_8200, h_step_5084]
  have hwP : w (∏ i, v i) = (w (v 1) * w (v 3)) ^ 2 := by
    simp only [Fin.prod_univ_four, map_mul]
    rw [hw0, aux_sym_5848, mul_pow, sq, sq]
    simp only [mul_comm, mul_left_comm]
  have h_step_39048 : pp D w v 1 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_2 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
  have h_step_13305 : pp D w v 2 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w v := le_max_right _ _
  have h_step_16741 : pp D w v 0 1 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w v := le_max_left _ _
  have h_step_28134 : pp D w v 1 3 = w (v 1) * w (v 3) * w (aux_sym_165 D (v 1 / v 3)) ^ 7 / aux_sym_4 w v ^ 2 := by
    simp only [pp, map_mul, map_pow]
  have h_step_23490 : pp D w v 2 3 = w (v 3) * w (v 3) * w (aux_sym_165 D (v 2 / v 3)) ^ 7 / aux_sym_4 w v ^ 2 := by
    simp only [pp, map_mul, map_pow, aux_sym_5848]
  have h_step_39727 : pp D w v 0 1 = w (v 1) * w (v 1) * w (aux_sym_165 D (v 0 / v 1)) ^ 7 / aux_sym_4 w v ^ 2 := by
    simp only [pp, map_mul, map_pow, hw0]
  rw [h_step_28134] at h_step_39048
  rw [h_step_23490] at h_step_13305
  rw [h_step_39727] at h_step_16741
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
  rw [h_step_38498, h_step_26676, hep, h_step_7951, h_step_22385, h_step_27505, h_step_5084]
  by_cases aux_sym_5952 : w (aux_sym_8883 D δ (aux_sym_648 v)) = w (aux_sym_8883 D δ v)
  · rw [map_mul, map_mul, map_pow, map_pow, aux_sym_5952]
  set J := aux_sym_8883 D δ v with h_step_5234
  set J' := aux_sym_8883 D δ (aux_sym_648 v) with h_step_24586
  have h_step_45966 : w J ≤ w (J - J') ∧ w J' ≤ w (J - J') := by
    rcases lt_or_gt_of_ne aux_sym_5952 with h | h
    · rw [Valuation.map_sub_eq_of_lt_left w h]; exact ⟨le_rfl, h.le⟩
    · rw [Valuation.map_sub_eq_of_lt_right w h]; exact ⟨h.le, le_rfl⟩
  have hd := le_of_valuation_derivation_lem_356 D w δ hap hδ1 h_step_41054 v aux_sym_8036 hbe hs
  rw [← h_step_5234, ← h_step_24586, map_mul, map_mul] at hd
  obtain ⟨h_step_36811, h_step_53198⟩ := eq_of_derivation_lem_93 D v aux_sym_8036 hbe hsum
  set A := aux_sym_4 w v with h_step_53407
  set m1 := w (v 1) with h_step_43687
  set aux_sym_9946 := w (v 3) with h_step_11294
  set h_step_51931 := aux_sym_43 w v with h_step_31663
  set b := w (v 0 + v 1) / A with h_step_48490
  set h_step_50639 := aux_sym_5167.aux_sym_6426.aux_sym_2 D w v with h_step_11855
  set h_step_49060 := aux_sym_5167.aux_sym_6426.aux_sym_6 D w v with h_step_28233
  have h_step_48665 : h_step_51931 ≠ 0 := by
    rw [aux_sym_9897]
    refine div_ne_zero ?_ h_step_37854
    rcases le_total m1 aux_sym_9946 with h | h <;> simp [h, hm1, aux_sym_1236]
  have hm : m1 * aux_sym_9946 = h_step_51931 * A ^ 2 := by
    rw [aux_sym_9897, hnA, ← min_mul_max m1 aux_sym_9946]; field_simp
  have h_step_33050 : b < h_step_51931 := by
    rw [aux_sym_9897]
    exact div_lt_div_of_pos_right (lt_min hb1 h_step_52102) (zero_lt_iff.mpr h_step_37854)
  have h_step_45983 : h_step_51931 ≤ 1 := by
    rw [aux_sym_9897, div_le_iff₀ (zero_lt_iff.mpr h_step_37854), one_mul, hnA]
    exact min_le_max
  have h_step_33477 : w ((v 0 + v 1) * aux_sym_165 D (v 1 / v 3)) ^ 7 ≤
      b ^ 7 * h_step_50639 / h_step_51931 ^ 6 * (h_step_51931 ^ 5 * A ^ 7) := by
    rw [map_mul]
    exact aux_le_lem_10199 m1 aux_sym_9946 A h_step_51931 _ _ h_step_50639 h_step_37854 h_step_48665 hm h_step_39048
  obtain ⟨aux_sym_6754, h_step_40752, h_step_25392⟩ : ∃ aux_sym_6754 : Γ, aux_sym_6754 ^ 7 ≤ h_step_49060 * (h_step_51931 ^ 5 * A ^ 7) ∧
      w ((v 0 + v 1) * aux_sym_165 D ((v 0 + v 1) / v 3)) ≤ max aux_sym_6754 (w ((v 0 + v 1) * aux_sym_165 D (v 1 / v 3))) := by
    rcases le_total aux_sym_9946 m1 with h | h
    · refine ⟨w (v 2 * aux_sym_165 D (v 2 / v 3)), ?_, ?_⟩
      · have h_step_31198 : h_step_51931 = aux_sym_9946 / A := by rw [aux_sym_9897, hnA, min_eq_right h]
        rw [map_mul, aux_sym_5848, h_step_31198]
        exact aux_le_lem_3522 aux_sym_9946 A _ h_step_49060           h_step_37854 h_step_13305
      · rw [h_step_36811, Valuation.map_neg]; exact le_max_left _ _
    · refine ⟨w (v 0 * aux_sym_165 D (v 0 / v 1)), ?_, ?_⟩
      · have h_step_31198 : h_step_51931 = m1 / A := by rw [aux_sym_9897, hnA, min_eq_left h]
        rw [map_mul, hw0, h_step_31198]
        exact aux_le_lem_3522 m1 A _ h_step_49060           h_step_37854 h_step_16741
      · rw [h_step_53198]; exact Valuation.map_add w _ _
  have h_step_21305 : ∀ j : Γ, j ≤ w (J - J') →
      (m1 * aux_sym_9946) ^ 2 * j ^ 7 * A ^ 3 ≤ max h_step_49060 (b ^ 7 * h_step_50639 / h_step_51931 ^ 6) := by
    intro j hj
    refine aux_le_lem_9485 m1 aux_sym_9946 A h_step_51931 j aux_sym_6754 _ h_step_49060 h_step_50639 b hm1 aux_sym_1236 hnA aux_sym_9897 ?_ h_step_40752 h_step_33477
    calc j * (m1 * aux_sym_9946) ≤ w (J - J') * (m1 * aux_sym_9946) := by gcongr
      _ ≤ max (w ((v 0 + v 1) * aux_sym_165 D ((v 0 + v 1) / v 3)))
          (w ((v 0 + v 1) * aux_sym_165 D (v 1 / v 3))) := by exact  hd
      _ ≤ _ := max_le h_step_25392 (le_max_right _ _)
  have habs := fun x hx => aux_le_lem_5256 h_step_49060 h_step_50639 b h_step_51931 x hnn h_step_33050 h_step_45983 hx
  rw [map_mul, map_mul, map_pow, map_pow, hwP]
  rw [max_eq_left (habs _ (h_step_21305 _ h_step_45966.2)), max_eq_left (habs _ (h_step_21305 _ h_step_45966.1))]

end ValuationDerivationNs4

theorem aux_lem_18218 : auxDef_6851 := by
  unfold auxDef_6851 auxDef_180 Val aux_sym_8690
  intro hA K F _ _ _ _ _ D u hu w δ q hw hap hfr
  have hB : ∀ v : Fin 4 → F, aux_sym_9970 D v → ∀ i j : Fin 3, aux_sym_6 D w (aux_sym_7863 i v) < aux_sym_2 D w v →
      aux_sym_6 D w (aux_sym_7863 j v) < aux_sym_2 D w v → i = j := fun v aux_sym_6589 => ValuationDerivationNs4.eq_of_valuation_derivation_lem_156 D w v aux_sym_6589
  have hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), aux_sym_2 D w (v ∘ τ) = aux_sym_2 D w v ∧
      (auxDef_5698 D w (v ∘ τ) ↔ auxDef_5698 D w v) ∧ (aux_sym_9970 D v → aux_sym_9970 D (v ∘ τ)) :=
    fun v τ => ValuationDerivationNs4.iff_of_valuation_derivation_lem_10 D w v τ
  have hgen : ∀ v : Fin 4 → F, aux_sym_9970 D v → aux_sym_6 D w v < aux_sym_2 D w v →
      aux_sym_5278 D w δ (v ∘ Equiv.swap 0 1) = aux_sym_5278 D w δ v ∧ aux_sym_5278 D w δ (v ∘ Equiv.swap 2 3) = aux_sym_5278 D w δ v ∧
      aux_sym_5278 D w δ (aux_sym_648 v) = aux_sym_5278 D w δ v := by
    intro v aux_sym_6589 hn
    by_cases hN : aux_sym_7087 D w v
    · exact ⟨ValuationDerivationNs4.eq_of_valuation_derivation_lem_273 D w δ q v hA aux_sym_6589 hw hap hfr hn hN,
        ValuationDerivationNs4.eq_of_valuation_derivation_lem_25 D w δ q v hA aux_sym_6589 hw hap hfr hn hN,
        ValuationDerivationNs4.eq_of_valuation_derivation_lem_33 D w δ q v hA aux_sym_6589 hw hap hfr hn hN⟩
    · exact ⟨ValuationDerivationNs4.eq_of_valuation_derivation_lem_215 D w δ q v hA aux_sym_6589 hw hap hfr hn hN,
        ValuationDerivationNs4.eq_of_valuation_derivation_lem_66 D w δ q v hA aux_sym_6589 hw hap hfr hn hN,
        ValuationDerivationNs4.eq_of_valuation_derivation_lem_16 D w δ q v hA aux_sym_6589 hw hap hfr hn hN⟩
  have hA' := ValuationDerivationNs4.ne_zero_of_valuation_derivation_lem_2 D w δ u hu (hB u hu)
  refine ⟨hA'.1, fun σ => ?_, hA'.2⟩
  by_cases hz : auxDef_5698 D w u
  · exact ValuationDerivationNs4.eq_of_valuation_derivation_lem_59 D w δ u hB hgen hC hu σ hz ((hC u σ).2.1.mpr hz)
  · exact ValuationDerivationNs4.eq_of_valuation_derivation_lem_26 D w δ u (ValuationDerivationNs4.le_of_valuation_derivation_lem_199 D w δ hw hap) hu σ (hC u σ).1 hz
      (fun h => hz ((hC u σ).2.1.mp h))

end aux_sym_5167.aux_sym_6426
