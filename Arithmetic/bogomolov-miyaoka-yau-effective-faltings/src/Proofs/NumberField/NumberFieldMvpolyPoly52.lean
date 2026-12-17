import Proofs.Galois.GaloisIntermediateFieldNumberField19

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

open NumberField Height Module Polynomial

theorem aux_lem_11000 : auxDef_9057 := by
  intro hsize h_step_15321 h_step_40330 d hd ε hε
  obtain ⟨h_step_3470, aux_sym_2965⟩ := hsize
  obtain ⟨cs, h_step_29430, hcs⟩ := aux_sym_2965 d
  obtain ⟨ch, h_step_11202, hch⟩ := h_step_15321 d
  have aux_sym_6653 : (0 : ℝ) < 2 * d := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set e : ℝ := ε / (2 * d) with he
  have he0 : 0 < e := div_pos hε aux_sym_6653
  obtain ⟨aux_sym_9070, hBt⟩ := h_step_40330 d hd e he0
  set K : ℝ := cs ^ 2 * ch ^ (2 * d - 1) * ((d : ℝ) + 1) ^ d with hK
  refine ⟨((d : ℝ) + 1) ^ (d - 2) * max aux_sym_9070 0 * (√cs * ch ^ (2 * d - 3)) * K ^ e, ?_⟩
  intro G L hG hsq hL x y H hxy hV0 hH
  set V := MvPolynomial.eval ![x, y] G with h_step_49860
  obtain ⟨f, t, ht, aux_sym_706, hfd, hD0, aux_sym_6822, hfG⟩ := hch G L hG hsq hL
  have hcop : IsCoprime x (y - t * x) := by
    have := hxy.add_mul_left_right (-(t : ℤ))
    convert this using 1
    ring
  have h_step_6581 : V = MvPolynomial.eval ![x, y - t * x] (f.homogenize d) := (hfG x y).symm
  have hT := hBt f hfd hD0 x (y - t * x) V hcop h_step_6581 hV0
  obtain ⟨hS1, -, h_step_46571, -, -, h_step_13759⟩ := hcs f aux_sym_706 hfd
  set S := size f
  set D := f.discr
  set H1 : ℝ := max |(x : ℝ)| |((y - t * x : ℤ) : ℝ)| with h_step_6656
  have ht' : (t : ℝ) ≤ d := by exact_mod_cast ht
  have aux_sym_5826 : ((y - t * x : ℤ) : ℝ) = (y : ℝ) - t * x := by push_cast; ring
  have h_step_40877 : |(x : ℝ)| ≤ H1 := le_max_left _ _
  have h_step_34190 : |((y - t * x : ℤ) : ℝ)| ≤ H1 := le_max_right _ _
  have hxH : |(x : ℝ)| ≤ H := hH ▸ le_max_left _ _
  have h_step_8828 : |(y : ℝ)| ≤ H := hH ▸ le_max_right _ _
  have h_step_6123 : 0 ≤ H1 := (abs_nonneg _).trans h_step_40877
  have h_step_16835 : H ≤ ((d : ℝ) + 1) * H1 := by
    rw [hH]
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · have : (y : ℝ) = ((y - t * x : ℤ) : ℝ) + t * x := by rw [aux_sym_5826]; ring
      rw [this]
      calc |((y - t * x : ℤ) : ℝ) + t * x|
          ≤ |((y - t * x : ℤ) : ℝ)| + |(t : ℝ) * x| := abs_add_le _ _
        _ = |((y - t * x : ℤ) : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H1 + d * H1 := by gcongr
        _ = ((d : ℝ) + 1) * H1 := by ring
  have h_step_16617 : H1 ≤ ((d : ℝ) + 1) * H := by
    have h_step_8519 : 0 ≤ H := (abs_nonneg _).trans hxH
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · rw [aux_sym_5826]
      calc |(y : ℝ) - t * x| ≤ |(y : ℝ)| + |(t : ℝ) * x| := abs_sub _ _
        _ = |(y : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H + d * H := by gcongr
        _ = ((d : ℝ) + 1) * H := by ring
  have h_step_45867 : 1 ≤ H := by
    by_cases hx : x = 0
    · subst hx
      have hu : IsUnit y := isCoprime_zero_left.mp hxy
      rcases Int.isUnit_iff.mp hu with h | h <;> subst h <;> simp at h_step_8828 <;> linarith
    · have : (1 : ℝ) ≤ |(x : ℝ)| := by
        have := Int.one_le_abs hx
        exact_mod_cast this
      linarith
  have h_step_41509 : G ≠ 0 := by
    rintro rfl
    exact hV0 (by simp [h_step_49860])
  have aux_sym_9303 : 1 ≤ L := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp h_step_41509
    have : (1 : ℝ) ≤ |(G.coeff s : ℝ)| := by
      have := Int.one_le_abs hs
      exact_mod_cast this
    exact this.trans (hL s)
  have aux_sym_9614 : S ≤ ch * L := aux_sym_6822
  have hS0 : 0 ≤ S := by linarith
  have h_step_19773 : min (aux_sym_6549 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3) := by
    have hsq : √|(D : ℝ)| ≤ √cs * S ^ (d - 1) := by
      calc √|(D : ℝ)| ≤ √(cs * S ^ (2 * d - 2)) := Real.sqrt_le_sqrt h_step_46571
        _ = √cs * S ^ (d - 1) := by
          rw [Real.sqrt_mul (by linarith)]
          congr 1
          have : S ^ (2 * d - 2) = (S ^ (d - 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [this, Real.sqrt_sq (pow_nonneg hS0 _)]
    calc min (aux_sym_6549 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √cs * S ^ (d - 1) * S ^ (d - 2) := by
          gcongr
          exact (min_le_right _ _).trans hsq
      _ = √cs * S ^ (2 * d - 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ √cs * (ch * L) ^ (2 * d - 3) := by gcongr
      _ = √cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3) := by rw [mul_pow]; ring
  have hR : aux_sym_6549 (V * D) ^ e ≤ K ^ e * (H * L) ^ ε := by
    have h_step_23407 : aux_sym_6549 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := by
      have h1 := (h_step_3470 V).2.2 D
      have h2 := (h_step_3470 V).2.1 hV0
      have h3 := (h_step_3470 D).2.1 hD0
      have h4 := (h_step_3470 D).1
      calc aux_sym_6549 (V * D) ≤ aux_sym_6549 V * aux_sym_6549 D := h1
        _ ≤ |(V : ℝ)| * |(D : ℝ)| := mul_le_mul h2 h3 (by linarith) (abs_nonneg _)
    have h_step_33578 : |(V : ℝ)| ≤ cs * S * H1 ^ d := by
      have := h_step_13759 x (y - t * x)
      rw [← h_step_6581] at this
      simpa [h_step_6656] using this
    have hbound : aux_sym_6549 (V * D) ≤ K * (H * L) ^ (2 * d) := by
      have h_step_14704 : 0 ≤ L := by linarith
      calc aux_sym_6549 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := h_step_23407
        _ ≤ (cs * S * H1 ^ d) * (cs * S ^ (2 * d - 2)) := by
          apply mul_le_mul h_step_33578 h_step_46571 (abs_nonneg _); positivity
        _ = cs ^ 2 * S ^ (2 * d - 1) * H1 ^ d := by
          have : S ^ (2 * d - 1) = S * S ^ (2 * d - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        _ ≤ cs ^ 2 * (ch * L) ^ (2 * d - 1) * (((d : ℝ) + 1) * H) ^ d := by gcongr
        _ = K * (L ^ (2 * d - 1) * H ^ d) := by rw [hK, mul_pow, mul_pow]; ring
        _ ≤ K * (L ^ (2 * d) * H ^ (2 * d)) := by
          have hK0 : 0 ≤ K := by positivity
          gcongr
          · omega
          · omega
        _ = K * (H * L) ^ (2 * d) := by rw [mul_pow]; ring
    have hr0 : 0 ≤ aux_sym_6549 (V * D) := by linarith [(h_step_3470 (V * D)).1]
    have hK0 : 0 ≤ K := by positivity
    have hHL : 0 ≤ H * L := by positivity
    calc aux_sym_6549 (V * D) ^ e ≤ (K * (H * L) ^ (2 * d)) ^ e := Real.rpow_le_rpow hr0 hbound he0.le
      _ = K ^ e * (H * L) ^ ε := by
        rw [Real.mul_rpow hK0 (pow_nonneg hHL _), ← Real.rpow_natCast, ← Real.rpow_mul hHL]
        congr 2
        rw [he]; push_cast; field_simp
  have hB0 : 0 ≤ max aux_sym_9070 0 := le_max_right _ _
  have h_step_49316 : 0 ≤ aux_sym_6549 V := by linarith [(h_step_3470 V).1]
  have hm0 : 0 ≤ min (aux_sym_6549 D) √|(D : ℝ)| * S ^ (d - 2) := by
    have : 0 ≤ min (aux_sym_6549 D) √|(D : ℝ)| := le_min (by linarith [(h_step_3470 D).1]) (Real.sqrt_nonneg _)
    positivity
  have h_step_14626 : 0 ≤ aux_sym_6549 (V * D) ^ e := Real.rpow_nonneg (by linarith [(h_step_3470 (V * D)).1]) _
  have hT' : H1 ^ (d - 2) ≤ max aux_sym_9070 0 * aux_sym_6549 V * (min (aux_sym_6549 D) √|(D : ℝ)| * S ^ (d - 2)) *
      aux_sym_6549 (V * D) ^ e := by
    calc H1 ^ (d - 2) ≤ aux_sym_9070 * aux_sym_6549 V * min (aux_sym_6549 D) √|(D : ℝ)| * S ^ (d - 2) * aux_sym_6549 (V * D) ^ e := hT
      _ = aux_sym_9070 * (aux_sym_6549 V * (min (aux_sym_6549 D) √|(D : ℝ)| * S ^ (d - 2)) * aux_sym_6549 (V * D) ^ e) := by ring
      _ ≤ max aux_sym_9070 0 * (aux_sym_6549 V * (min (aux_sym_6549 D) √|(D : ℝ)| * S ^ (d - 2)) * aux_sym_6549 (V * D) ^ e) := by
        gcongr
        exact le_max_left _ _
      _ = _ := by ring
  have h_step_8519 : 0 ≤ H := by linarith
  calc H ^ (d - 2) ≤ (((d : ℝ) + 1) * H1) ^ (d - 2) := pow_le_pow_left₀ h_step_8519 h_step_16835 _
    _ = ((d : ℝ) + 1) ^ (d - 2) * H1 ^ (d - 2) := mul_pow _ _ _
    _ ≤ ((d : ℝ) + 1) ^ (d - 2) * (max aux_sym_9070 0 * aux_sym_6549 V * (√cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3)) *
        (K ^ e * (H * L) ^ ε)) := by
      gcongr ((d : ℝ) + 1) ^ (d - 2) * ?_
      exact hT'.trans (by gcongr)
    _ = ((d : ℝ) + 1) ^ (d - 2) * max aux_sym_9070 0 * (√cs * ch ^ (2 * d - 3)) * K ^ e * aux_sym_6549 V *
        L ^ (2 * d - 3) * (H * L) ^ ε := by ring

end aux_sym_5167.aux_sym_7962.aux_sym_279
