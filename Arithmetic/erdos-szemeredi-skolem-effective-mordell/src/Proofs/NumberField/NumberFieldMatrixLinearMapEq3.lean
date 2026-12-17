import Proofs.Measure.MeasureMatrixComplexEq2
import Proofs.NumberField.NumberFieldMatrixDetEq4

namespace AuxNs4304

open AuxNs2092.K AuxNs1944 aux_sym_4240.aux_sym_7528

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

open aux_sym_6445 in
theorem aux_eq_lem_1521 (h : aux_sym_4990 Ω) {b b' : aux_sym_6119 (Fin g) M} {l} (e : aux_sym_283 b' = -aux_sym_283 b + aux_sym_5846 l) :
    aux_sym_5167.aux_sym_6953.matrixComplexDef_138 M Ω b' = ex (-2 * ((aux_sym_283 b).1 ⬝ᵥ (aux_sym_5846 l).2) : ℝ) * aux_sym_5167.aux_sym_6953.matrixComplexDef_138 M Ω b := by
  have c : ((l.1 ⬝ᵥ l.2 : ℤ) : ℝ) = (aux_sym_5846 l).1 ⬝ᵥ (aux_sym_5846 l).2 := by simp [aux_sym_5846, dotProduct]
  rw [aux_eq_lem_6215 h.1, aux_eq_lem_6215 h.1, complexDef_561, complexDef_561, e, complex_eq_lem_355 h,
    aux_eq_lem_15567, ← aux_lem_5761, complex_eq_lem_224, complex_eq_lem_224, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← aux_lem_32162, ← aux_lem_32162, ← aux_lem_32162,
    eq_of_complex_lem_13 (l.1 ⬝ᵥ l.2)]
  rw [← Complex.ofReal_intCast, c]
  simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_dotProduct, dotProduct_add,
    neg_dotProduct, dotProduct_neg, dotProduct_comm (aux_sym_5846 l).2 (aux_sym_283 b).1]
  push_cast
  ring

theorem aux_eq_lem_341 {m : ℕ} (m₀ : m ≠ 0) (o : Fin g) (t : aux_sym_6119 (Fin g) 2) :
    ∃ b : aux_sym_6119 (Fin g) (4 * m), aux_sym_283 b = (Pi.single o (1 / 4), fun _ => 1 / 4) + aux_sym_283 t := by
  have lt (x : Fin 2) {k : ℕ} (hk : k ≤ m) : k + 2 * m * x < 4 * m := by
    have : 2 * m * x ≤ 2 * m * 1 := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ x.2)
    omega
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  refine ⟨(fun j => ⟨(if j = o then m else 0) + 2 * m * t.1 j, lt _ (by split_ifs <;> omega)⟩,
    fun j => ⟨m + 2 * m * t.2 j, lt _ le_rfl⟩), Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
  · by_cases hj : j = o <;> simp [aux_sym_283, hj] <;> field_simp <;> ring
  · simp [aux_sym_283]; field_simp; ring

open aux_sym_6445 in
theorem complex_eq_of_ring_hom_lem_5 (g₀ : g ≠ 0) (h : aux_sym_4990 Ω) (M₀ : M ≠ 0) (h4 : 4 ∣ M) {L : Type} [Field L] {i : L →+* ℂ} {y}
    (hy : aux_sym_5167.aux_sym_6953.ringHomComplexDef_4 i (aux_sym_5167.aux_sym_6953.matrixComplexDef_138 M Ω) y) : ∃ x, i x = Complex.I := by
  obtain ⟨m, rfl⟩ := h4
  have m₀ : m ≠ 0 := right_ne_zero_of_mul M₀
  let o : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 h even_two two_ne_zero (Pi.single o (1 / 4), fun _ => 1 / 4))
  obtain ⟨b, hb⟩ := aux_eq_lem_341 m₀ o t
  obtain ⟨b', hb'⟩ := aux_eq_lem_341 m₀ o (fun j => if j = o then (t.1 j).rev else t.1 j, fun j => (t.2 j).rev)
  have rev (x : Fin 2) : ((x.rev : ℕ) : ℝ) = 1 - x := by fin_cases x <;> simp
  have e := aux_eq_lem_1521 h (b := b) (b' := b')
    (l := (fun j => if j = o then 1 else (t.1 j : ℕ), fun _ => 1)) (by
      rw [hb, hb']
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · by_cases hj : j = o <;> simp [aux_sym_283, aux_sym_5846, hj, rev, -Fin.val_rev] <;> ring
      · simp [aux_sym_283, aux_sym_5846, rev, -Fin.val_rev]; ring)
  have n : aux_sym_5167.aux_sym_6953.matrixComplexDef_138 (4 * m) Ω b ≠ 0 := by
    rw [aux_eq_lem_13289 h, aux_sym_79, ← hb] at ht
    rw [aux_eq_lem_6215 h.1]
    exact mul_ne_zero (aux_ne_zero_lem_866 _) (right_ne_zero_of_mul ht)
  obtain ⟨κ, hκ⟩ := hy
  rw [← div_eq_iff n, hκ] at e
  rw [hκ] at n
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e n
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul n), ← map_div₀] at e
  have sq : i (y b' / y b) ^ 2 = Complex.I ^ 2 := by
    rw [e, Complex.I_sq, pow_two, ← aux_lem_32162, ← zpow_one (-1 : ℂ), ← aux_lem_5761, eq_of_complex_lem_13 (-1 - ∑ j, (t.1 j : ℕ))]
    have u : (aux_sym_283 b).1 ⬝ᵥ (fun _ => 1) = 1 / 4 + (∑ j, ((t.1 j : ℕ) : ℝ)) / 2 := by
      rw [hb, Prod.fst_add, add_dotProduct, single_dotProduct]
      simp [aux_sym_283, dotProduct, Finset.sum_div]
    simp only [aux_sym_5846, Int.cast_one, u]
    push_cast
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq with k | k
  · exact ⟨_, k⟩
  · exact ⟨-_, by rw [map_neg, k, neg_neg]⟩

theorem eq_of_number_field_ring_hom_lem_5 (g₀ : g ≠ 0) {K : AuxStruct297} [NumberField K] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {j : V (Fin g) →+ AuxStruct232 A e}
    (t : aux_sym_1065 A Ω j) (principal : ∀ l, j (aux_sym_5846 l) = 0) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z)
    (hI : σ Complex.I = Complex.I) (fixed : ∀ P, 256 • P = 0 → aux_sym_4629 A hσ P = P) : σ (ex (1 / 8)) = ex (1 / 8) := by
  obtain ⟨φ, ga, mor, -⟩ := complex_eq_lem_703 t
  have fx (a) (ha : j (256 • a) = 0) : φ ⟨σ, aux_sym_9917.J.aux_sym_7615.aux_decl_371 hσ⟩ (j a) = j a :=
    (AuxNs372.aux_sym_3628.ext (mor _ _)).trans (fixed _ (by rw [← map_nsmul, ha]))
  have pr := of_number_field_matrix_lem_8 ga ⟨σ, aux_sym_9917.J.aux_sym_7615.aux_decl_371 hσ⟩ (fun a ha => fx a (by
    rw [show 256 • a = 32 • 8 • a from mul_nsmul' a 32 8, map_nsmul, ha, nsmul_zero])) hI
  let o : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  have tor (l) : j (256 • (256 : ℝ)⁻¹ • aux_sym_5846 l) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num), principal]
  have k := pr 256 _ _ _ _ (by norm_num) (tor (Pi.single o 1, 0)) (tor (0, Pi.single o 1)) ⟨_, fx _ (tor _)⟩
    ⟨_, fx _ (tor _)⟩
  have s : sym ((256 : ℝ)⁻¹ • aux_sym_5846 (Pi.single o 1, 0)) ((256 : ℝ)⁻¹ • aux_sym_5846 (0, Pi.single o 1)) = 1 / 65536 := by
    rw [aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227, aux_sym_6445.aux_eq_lem_5543]
    simp
    norm_num
  rw [aux_sym_2950.T.MatrixLinearMapNs2.aux_sym_6682, LinearMap.mk₂_apply, s, ← eq_of_complex_lem_430, ← eq_of_complex_lem_430] at k
  convert k using 2 <;> push_cast <;> norm_num

end AuxNs4304
