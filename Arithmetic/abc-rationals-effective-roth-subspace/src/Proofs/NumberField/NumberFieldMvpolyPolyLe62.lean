import Proofs.MvPolynomial.MvpolyPolyAlgHom53
import Proofs.MvPolynomial.MvpolyPolyAlgHom54
import Proofs.MvPolynomial.MvpolyPolyMatrix149
import Proofs.NumberField.NumberFieldMvpolyPolyEq42
import Proofs.NumberField.NumberFieldMvpolyPolyLe56
import Proofs.MvPolynomial.MvpolyPolyMatrix138

noncomputable section
namespace aux_sym_4781.AuxNs1710.aux_sym_7744
open aux_sym_5167
open D Polynomial

variable {F : Type} [Field F]

section AuxNs1028
variable [NumberField F]

private theorem aux_le_lem_684 (x : F) : 0 ≤ aux_sym_4157.ht x := by
  unfold aux_sym_4157.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_sym_5873 : aux_sym_4157.ht (1 : F) = 0 := by
  unfold aux_sym_4157.ht; rw [Height.logHeight₁_one, zero_div]

private theorem aux_sym_5522 : aux_sym_4157.ht (0 : F) = 0 := by
  unfold aux_sym_4157.ht; rw [Height.logHeight₁_zero, zero_div]

private theorem log_le_lem_111 (x y : F) : aux_sym_4157.ht (x + y) ≤
    Real.log 2 + aux_sym_4157.ht x + aux_sym_4157.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [show ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F by
    exact_mod_cast NumberField.totalWeight_eq_finrank F] at h
  unfold aux_sym_4157.ht
  rw [show Real.log 2 = Module.finrank ℚ F * Real.log 2 / Module.finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private theorem aux_le_lem_6379 (x y : F) : aux_sym_4157.ht (x * y) ≤ aux_sym_4157.ht x + aux_sym_4157.ht y := by
  unfold aux_sym_4157.ht
  rw [← add_div]
  gcongr
  exact Height.logHeight₁_mul_le x y

private theorem aux_eq_lem_12048 (x : F) : aux_sym_4157.ht x⁻¹ = aux_sym_4157.ht x := by
  unfold aux_sym_4157.ht; rw [Height.logHeight₁_inv]

private theorem aux_le_lem_8711 (x y : F) : aux_sym_4157.ht (x / y) ≤ aux_sym_4157.ht x + aux_sym_4157.ht y := by
  rw [div_eq_mul_inv]
  have h := aux_le_lem_6379 x y⁻¹
  rwa [aux_eq_lem_12048] at h

private theorem log_le_lem_612 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem aux_le_lem_4975 {n N : ℕ} (hn : n ≤ N) : aux_sym_4157.ht (n : F) ≤ N := by
  have h : aux_sym_4157.ht (n : F) ≤ n * Real.log 2 := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, aux_sym_5522, le_refl]
    | succ n ih =>
      push_cast
      have h := log_le_lem_111 (n : F) 1
      rw [aux_sym_5873] at h
      have := ih (by omega)
      linarith
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h2 := log_le_lem_612
  have h0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

private theorem aux_le_lem_6709 (H : (AuxStruct153 F)[X]) : 0 ≤ coeffSumDef H := by
  unfold coeffSumDef mvpolyCoeffSumDef
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_le_lem_684 _

private theorem aux_le_lem_2810 {P c : Fin 3 → F} {a : F} (hP : ∀ k, P k = a * c k) (ha : a ≠ 0)
    {i j : Fin 3} (hi : P i ≠ 0) {B : Fin 3 → ℝ} (hB : ∀ k, aux_sym_4157.ht (c k) ≤ B k) {M : ℝ}
    (hM : 0 ≤ M)
    (h_step_16059 : ∀ k l, k ≠ l → B k + B l ≤ M) : aux_sym_4157.ht (P j / P i) ≤ M := by
  have hci : c i ≠ 0 := by
    intro h; apply hi; rw [hP i, h, mul_zero]
  rw [hP j, hP i, mul_div_mul_left _ _ ha]
  by_cases hij : j = i
  · subst hij; rw [div_self hci, aux_sym_5873]; exact hM
  · exact (aux_le_lem_8711 _ _).trans ((add_le_add (hB j) (hB i)).trans (h_step_16059 j i hij))

end AuxNs1028

private theorem eval_of_mvpoly_lem_5 {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hH : G.IsHomogeneous N)
    (a : F) (c : Fin 3 → F) : MvPolynomial.eval (fun k => a * c k) G =
        a ^ N * MvPolynomial.eval c G := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have aux_sym_8921 := hH.degree_eq_sum_deg_support hm
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← aux_sym_8921]
  ring

private theorem aux_eq_lem_15259 (H : (AuxStruct153 F)[X]) : lift F H = H := by
  have e : (MvPolynomial.map (algebraMap F F) : AuxStruct153 F →+* AuxStruct153 F) = RingHom.id _ :=
    RingHom.ext fun p => by rw [Algebra.algebraMap_self, MvPolynomial.map_id]; rfl
  simp only [lift, e, Polynomial.map_id]
theorem aux_sym_780 [NumberField F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    {u v : ℕ}
    (hu : u ≤ N) (aux_sym_6589 : v ≤ N) (hc : MvPolynomial.eval ![(u : F), 1, (v : F)] G ≠ 0) {P : Fin 3 → F}
    (hPG : MvPolynomial.eval P G = 0) {i j : Fin 3} (hi : P i ≠ 0) :
    aux_sym_4157.ht (P j / P i) ≤ 2 * coeffSumDef (aux_sym_864 G u v) + 3 * (N + 1) ^ 2 ∨
      ∃ s t : F, aux_sym_42 (aux_sym_864 G u v) 1 s t = 0 ∧
        aux_sym_4157.ht (P j / P i) ≤ 2 * coeffSumDef (aux_sym_864 G u v) + 3 * (N + 1) ^ 3 * (1 + aux_sym_4157.ht t) := by
  have hF : AuxNs781 1 N (aux_sym_864 G (u : F) (v : F)) := of_mvpoly_eval_lem_10 hH hc
  have h_step_49339 : 0 ≤ coeffSumDef (aux_sym_864 G (u : F) (v : F)) := aux_le_lem_6709 _
  have hu' : aux_sym_4157.ht (u : F) ≤ N := aux_le_lem_4975 hu
  have hv' : aux_sym_4157.ht (v : F) ≤ N := aux_le_lem_4975 aux_sym_6589
  have aux_sym_5417 := log_le_lem_612
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have aux_sym_1515 : ∀ a b d : F, aux_sym_42 (aux_sym_864 G (u : F) (v : F)) a b d =
      (MvPolynomial.eval ![(u : F), 1, (v : F)] G)⁻¹ * MvPolynomial.eval
          ![a + u * b, b, d + v * b] G := by
    intro a b d
    have h := mvpoly_alg_hom_eq_lem_5 F G (u : F) (v : F) a b d
    simp only [aux_eq_lem_15259, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  obtain ⟨x, hx0⟩ : ∃ x : F, P 0 = x + u * P 1 := ⟨P 0 - u * P 1, by ring⟩
  obtain ⟨z, hz2⟩ : ∃ z : F, P 2 = z + v * P 1 := ⟨P 2 - v * P 1, by ring⟩
  have h_step_53885 : ![x + u * P 1, P 1, z + v * P 1] = P := by
    ext k; fin_cases k <;> simp [hx0, hz2]
  by_cases hx : x = 0
  ·
    subst hx
    left
    have hM : (0 : ℝ) ≤ 2 * coeffSumDef (aux_sym_864 G (u : F) (v : F)) + 3 * (N + 1) ^ 2 := by positivity
    by_cases hy : P 1 = 0
    · have hP0 : P 0 = 0 := by rw [hx0, hy, mul_zero, add_zero]
      have ha : P 2 ≠ 0 := by
        intro h2; apply hi; fin_cases i <;> simp [hP0, hy, h2]
      refine aux_le_lem_2810 (c         := ![0, 0, 1]) (a := P 2) (B := fun _ => 0) ?_ ha hi ?_ hM ?_
      · intro k; fin_cases k <;> simp [hP0, hy]
      · intro k; fin_cases k <;> simp [aux_sym_5522, aux_sym_5873]
      · intro k l _
        show (0 : ℝ) + 0 ≤ _
        linarith
    · have h_step_7558 : aux_sym_42 (aux_sym_864 G (u : F) (v : F)) 0 (P 1) z = 0 := by
        rw [aux_sym_1515, h_step_53885, hPG, mul_zero]
      have hzy : aux_sym_4157.ht (z / P 1) ≤ coeffSumDef (aux_sym_864 G (u : F) (v : F)) + (N + 1) ^ 2 := by
        by_cases hz : z = 0
        · rw [hz, zero_div, aux_sym_5522]; positivity
        · rw [← inv_div, aux_eq_lem_12048]
          exact le_of_number_field_lem_116 hF hz h_step_7558
      have h2 : aux_sym_4157.ht (z / P 1 + v) ≤ 1 + (coeffSumDef (aux_sym_864 G (u : F) (v : F)) + (N + 1) ^ 2) + N := by
        have := log_le_lem_111 (z / P 1) (v : F)
        linarith
      refine aux_le_lem_2810 (c := ![(u : F), 1, z / P 1 + v]) (a := P 1)
        (B := ![(N : ℝ), 0, 1 + (coeffSumDef (aux_sym_864 G (u : F) (v : F)) + (N + 1) ^ 2) + N]) ?_ hy hi ?_ hM ?_
      · intro k; fin_cases k
        · simp [hx0, mul_comm]
        · simp
        · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2]
          field_simp
      · intro k; fin_cases k
        · simpa using hu'
        · simp [aux_sym_5873]
        · simpa using h2
      · have hsq : 2 * (N : ℝ) + 1 ≤ (N + 1) ^ 2 := by nlinarith
        intro k l aux_sym_8910
        fin_cases k <;> fin_cases l <;> simp at aux_sym_8910 ⊢ <;> nlinarith
  ·
    right
    have hN : N ≠ 0 := by
      rintro rfl
      have h0 : G.totalDegree = 0 := Nat.le_zero.mp hH.totalDegree_le
      have hC : G = MvPolynomial.C (G.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      apply hc
      rw [hC, MvPolynomial.eval_C]
      rw [hC, MvPolynomial.eval_C] at hPG
      exact hPG
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    set s := P 1 / x with hs
    set t := z / x with ht
    have hPc : ∀ k, P k = x * ![1 + u * s, s, t + v * s] k := by
      intro k; fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, hx0, hs]
        field_simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hs]
        field_simp
      · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2, hs, ht]
        field_simp
    have hst : aux_sym_42 (aux_sym_864 G (u : F) (v : F)) 1 s t = 0 := by
      rw [aux_sym_1515]
      have h := eval_of_mvpoly_lem_5 hH x ![1 + u * s, s, t + v * s]
      rw [show (fun k => x * ![1 + u * s, s, t + v * s] k) = P from (funext hPc).symm, hPG] at h
      have h' : MvPolynomial.eval ![1 + u * s, s, t + v * s] G = 0 := by
        rcases mul_eq_zero.mp h.symm with h1 | h1
        · exact absurd (pow_eq_zero_iff hN |>.mp h1) hx
        · exact h1
      rw [h', mul_zero]
    refine ⟨s, t, hst, ?_⟩
    have aux_sym_8090 := aux_le_lem_6085 hF hst
    have aux_sym_1982 := aux_le_lem_684 t
    have hsn := aux_le_lem_684 s
    have h0 : aux_sym_4157.ht (1 + u * s) ≤ 1 + N + aux_sym_4157.ht s := by
      have h1 := log_le_lem_111 (1 : F) (u * s)
      have h2 := aux_le_lem_6379 (u : F) s
      rw [aux_sym_5873] at h1
      linarith
    have h2 : aux_sym_4157.ht (t + v * s) ≤ 1 + N + aux_sym_4157.ht t + aux_sym_4157.ht s := by
      have h1 := log_le_lem_111 t (v * s)
      have h2 := aux_le_lem_6379 (v : F) s
      linarith
    have aux_sym_1236 : (1 : ℝ) ≤ (N + 1) ^ 3 := by nlinarith
    have h_step_32201 : 2 * ((N : ℝ) + 1) + 2 * (N + 1) ^ 2 ≤ 3 * (N + 1) ^ 3 := by nlinarith
    have hmt : aux_sym_4157.ht t ≤ (N + 1) ^ 3 * aux_sym_4157.ht t := by nlinarith
    have hM : (0 : ℝ) ≤ 2 * coeffSumDef (aux_sym_864 G (u : F) (v : F)) + 3 * (N + 1) ^ 3 * (1 + aux_sym_4157.ht t) := by
      have : (0 : ℝ) ≤ 3 * (N + 1) ^ 3 * (1 + aux_sym_4157.ht t) :=
          mul_nonneg (by positivity) (by linarith)
      linarith
    refine aux_le_lem_2810 hPc hx hi
      (B := ![1 + N + aux_sym_4157.ht s, aux_sym_4157.ht s, 1 + N + aux_sym_4157.ht t + aux_sym_4157.ht s]) ?_ hM ?_
    · intro k; fin_cases k
      · simpa using h0
      · exact le_rfl
      · simpa using h2
    · intro k l aux_sym_8910
      fin_cases k <;> fin_cases l <;> simp at aux_sym_8910 ⊢ <;> nlinarith

end aux_sym_4781.AuxNs1710.aux_sym_7744
