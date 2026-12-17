module
public import Proofs.Galois.GaloisNumberFieldMatrix

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs6472

section
variable {L : Type} [Field L]

theorem aux_eq_lem_7424 (t : ℝ) : max (-t) 0 - max t 0 = -t := by
  rcases le_total t 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

theorem log_le_lem_162 (aux_sym_1303 : AbsoluteValue L ℝ) {y : L} (h1 : y ≠ 1)
    (h : 1 / 2 ≤ aux_sym_1303 (1 - y)) :
    auxDef_2750 (fun z => -Real.log (aux_sym_1303 z)) y + Real.log (aux_sym_1303 y) ≤ Real.log 2 := by
  have hb : 0 < aux_sym_1303 (1 - y) := aux_sym_1303.pos (sub_ne_zero.mpr (Ne.symm h1))
  have aux_sym_5417 : -Real.log 2 ≤ Real.log (aux_sym_1303 (1 - y)) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by rw [inv_eq_one_div]; exact h)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := aux_eq_lem_7424 (Real.log (aux_sym_1303 y))
  show max (-Real.log (aux_sym_1303 y)) 0 + max (-Real.log (aux_sym_1303 (1 - y))) 0 - max (- -Real.log (aux_sym_1303 y)) 0 +
    Real.log (aux_sym_1303 y) ≤ Real.log 2
  rw [neg_neg]
  have : max (-Real.log (aux_sym_1303 (1 - y))) 0 ≤ Real.log 2 := max_le (by linarith) h2.le
  linarith

theorem log_le_lem_764 (aux_sym_1303 : AbsoluteValue L ℝ) {y : L} (h1 : y ≠ 1)
    (h : aux_sym_1303 (1 - y) < 1 / 2) :
    auxDef_2750 (fun z => -Real.log (aux_sym_1303 z)) y + Real.log (aux_sym_1303 (1 - y)) ≤ Real.log 2 := by
  have hb : 0 < aux_sym_1303 (1 - y) := aux_sym_1303.pos (sub_ne_zero.mpr (Ne.symm h1))
  have h_step_35581 : (1 : ℝ) ≤ aux_sym_1303 y + aux_sym_1303 (1 - y) := by
    have e : y + (1 - y) = 1 := by ring
    have := aux_sym_1303.add_le y (1 - y)
    rwa [e, aux_sym_1303.map_one] at this
  have hlb : Real.log (aux_sym_1303 (1 - y)) < 0 := Real.log_neg hb (by linarith)
  have hla : -Real.log 2 < Real.log (aux_sym_1303 y) := by
    rw [← Real.log_inv]
    exact Real.log_lt_log (by norm_num) (by rw [inv_eq_one_div]; linarith)
  have hm := aux_eq_lem_7424 (Real.log (aux_sym_1303 y))
  show max (-Real.log (aux_sym_1303 y)) 0 + max (-Real.log (aux_sym_1303 (1 - y))) 0 - max (- -Real.log (aux_sym_1303 y)) 0 +
    Real.log (aux_sym_1303 (1 - y)) ≤ Real.log 2
  rw [neg_neg, max_eq_left (by linarith : (0 : ℝ) ≤ -Real.log (aux_sym_1303 (1 - y)))]
  linarith

theorem log_ne_zero_lem_5 (aux_sym_1303 : AbsoluteValue L ℝ) {N : L} (hN : N ≠ 0) {y : L} (hy : y ≠ 0)
    (h1 : y ≠ 1) :
    ∃ u : Fin 3, auxDef_3566 u y ≠ 0 ∧ auxDef_2744 u y ≠ 0 ∧
      auxDef_2750 (fun z => -Real.log (aux_sym_1303 z)) y - (Real.log 2 - Real.log (aux_sym_1303 N)) ≤
        Real.log (aux_sym_1303 (N * auxDef_2744 u y / auxDef_3566 u y)) := by
  have ha : 0 < aux_sym_1303 y := aux_sym_1303.pos hy
  have hb' : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hn : 0 < aux_sym_1303 N := aux_sym_1303.pos hN
  have c0 : auxDef_3566 (0 : Fin 3) y = y := rfl
  have d0 : auxDef_2744 (0 : Fin 3) y = 1 := rfl
  have c1 : auxDef_3566 (1 : Fin 3) y = 1 - y := rfl
  have d1 : auxDef_2744 (1 : Fin 3) y = -1 := rfl
  by_cases h : 1 / 2 ≤ aux_sym_1303 (1 - y)
  · refine ⟨0, by rw [c0]; exact hy, by rw [d0]; exact one_ne_zero, ?_⟩
    rw [c0, d0, mul_one, map_div₀, Real.log_div hn.ne' ha.ne']
    have := log_le_lem_162 aux_sym_1303 h1 h
    linarith
  · push_neg at h
    refine ⟨1, by rw [c1]; exact hb', by rw [d1]; exact neg_ne_zero.mpr one_ne_zero, ?_⟩
    have e : N * -1 / (1 - y) = -(N / (1 - y)) := by ring
    rw [c1, d1, e, AbsoluteValue.map_neg, map_div₀, Real.log_div hn.ne' (aux_sym_1303.pos hb').ne']
    have := log_le_lem_764 aux_sym_1303 h1 h
    linarith

def auxDef_6009 {d : ℕ} (u : Fin 3) (i : Fin d) : AuxNs323 d :=
  ⟨1, u, i, ⟨0, Nat.factorial_pos d⟩, false⟩

theorem aux_eq_lem_8939 {d : ℕ} (ζ : L) (x : Fin d → L) (u : Fin 3) (i : Fin d) :
    (auxDef_6009 u i).aux_sym_363 ζ x = (d.factorial : L) * auxDef_3566 u (x i) := by
  simp [auxDef_6009, AuxNs323.aux_sym_363]

theorem aux_eq_lem_11555 {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (u : Fin 3)
    (i : Fin d) :
    (auxDef_6009 u i).aux_sym_5438 ζ x g = ((d.factorial : L) * auxDef_2744 u (x i)) • g i := by
  ext k
  simp [auxDef_6009, AuxNs323.aux_sym_5438, Finset.sum_apply, mul_assoc]

theorem aux_lem_12786 {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (u : Fin 3)
    (i : Fin d) (hN : (d.factorial : L) ≠ 0) (hu : auxDef_3566 u (x i) ≠ 0) :
    ((d.factorial : L) / (auxDef_6009 u i).aux_sym_363 ζ x) • (auxDef_6009 u i).aux_sym_5438 ζ x g =
      ((d.factorial : L) * auxDef_2744 u (x i) / auxDef_3566 u (x i)) • g i := by
  rw [aux_eq_lem_8939, aux_eq_lem_11555, smul_smul]
  congr 1
  field_simp

end

theorem aux_lem_8245 : numberFieldMatrixDetDef := by
  intro L _ _ d s ζ x g A aux_sym_1303 hx aux_sym_6395
  have hN : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  choose u hu0 hu1 hu using fun a : Fin s => log_ne_zero_lem_5 aux_sym_1303 hN (hx (A a)).1 (hx (A a)).2
  set c : Fin s → L := fun a => (d.factorial : L) * auxDef_2744 (u a) (x (A a)) / auxDef_3566 (u a) (x (A a))
    with hc
  have hc0 : ∀ a, c a ≠ 0 := fun a => div_ne_zero (mul_ne_zero hN (hu1 a)) (hu0 a)
  have h_step_4656 : aux_sym_343 ζ x g (fun a => auxDef_6009 (u a) (A a)) =
      (∏ a, c a) * (Matrix.of fun a => g (A a)).det := by
    unfold aux_sym_343
    have hM : (Matrix.of fun a => ((d.factorial : L) / (auxDef_6009 (u a) (A a)).aux_sym_363 ζ x) •
        (auxDef_6009 (u a) (A a)).aux_sym_5438 ζ x g) = Matrix.diagonal c * Matrix.of fun a => g (A a) := by
      ext a k
      rw [Matrix.of_apply, aux_lem_12786 ζ x g (u a) (A a) hN (hu0 a), Matrix.diagonal_mul]
      simp [hc]
    rw [hM, Matrix.det_mul, Matrix.det_diagonal]
  have aux_sym_8200 : (∏ a, c a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hc0 a
  refine ⟨fun a => auxDef_6009 (u a) (A a), fun a => ⟨rfl, fun h => by simp [auxDef_6009] at h⟩, ?_, ?_⟩
  · rw [h_step_4656]; exact mul_ne_zero aux_sym_8200 aux_sym_6395
  · rw [h_step_4656, map_mul, map_prod, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun a _ => (aux_sym_1303.pos (hc0 a)).ne') (aux_sym_1303.pos aux_sym_6395).ne',
      Real.log_prod fun a _ => (aux_sym_1303.pos (hc0 a)).ne']
    have hs : ∑ a, (auxDef_2750 (fun y => -Real.log (aux_sym_1303 y)) (x (A a)) -
        (Real.log 2 - Real.log (aux_sym_1303 ((d.factorial : ℕ) : L)))) ≤ ∑ a, Real.log (aux_sym_1303 (c a)) :=
      Finset.sum_le_sum fun a _ => hu a
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith

end aux_sym_5167.aux_sym_10678.AuxNs6472
