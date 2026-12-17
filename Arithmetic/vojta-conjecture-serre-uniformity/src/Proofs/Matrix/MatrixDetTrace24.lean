module
public import Proofs.Polynomial.PolyMatrixDet31
public import Proofs.Matrix.MatrixDetRingHomEq18

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix Finset Real Module
open scoped MatrixGroups Classical

namespace AuxNs3512.I
open H
noncomputable section
variable {p : ℕ} [Fact p.Prime] {φ A B : matrixZmodDef_42 p}

theorem aux_lem_15299 (a : AuxStruct196 φ A) (b : AuxStruct196 φ B) : AuxStruct196 φ (A * B) := by
  obtain ⟨c, a⟩ := a
  obtain ⟨d, b⟩ := b
  exact ⟨d * c, by rw [Matrix.mul_assoc, b, Matrix.mul_smul, ← Matrix.mul_assoc, a, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]⟩
theorem of_det_lem_15 (n : φ ≠ 0) (d : IsUnit A.det) (a : AuxStruct196 φ A) : AuxStruct196 φ A⁻¹ := by
  obtain ⟨c, a⟩ := a
  have e : φ * A⁻¹ = c • (A⁻¹ * φ) := by
    rw [← nonsing_inv_mul_cancel_left A φ d, a, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right _ _ d, ← Matrix.mul_smul _ c (φ * A), ← a, nonsing_inv_mul_cancel_left _ _ d]
  have c0 : c ≠ 0 := fun z => n (by rw [← nonsing_inv_mul_cancel_left A φ d, a, z]; simp)
  exact ⟨c⁻¹, by rw [e, inv_smul_smul₀ c0]⟩
theorem aux_lem_6284 (a : AuxStruct196 φ A) : AuxStruct196 φ (-A) := a.imp fun c h => by simp [h]
theorem aux_sym_7239 (t : φ.trace = 0) (d : A.det ≠ 0) {k : ZMod p} (h : A * φ = k • φ) : AuxStruct196 φ A := by
  have e : φ.adjugate = -φ := by
    rw [trace_fin_two] at t
    simp [adjugate_fin_two, aux_sym_6188, eq_neg_of_add_eq_zero_left t]
  have := congrArg (fun X => adjugate X * A) h
  simp only [adjugate_mul_distrib, adjugate_smul, e, Matrix.mul_assoc, adjugate_mul, Fintype.card_fin, Matrix.neg_mul,
    smul_neg, neg_inj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Nat.add_one_sub_one, pow_one] at this
  exact ⟨k / A.det * k, by rw [h, mul_smul, ← this, smul_smul, div_mul_cancel₀ _ d]⟩

theorem card_sum_le_of_finset_lem_13 (s : Finset ℕ) : ∑ m ∈ s, 1 / √m ≤ 1 + 2 * √s.card := by
  suffices h : ∀ s : Finset ℕ, 0 ∉ s → ∑ m ∈ s, 1 / √m ≤ 2 * √s.card by
    rw [← sum_erase s (a := 0) (by simp)]
    refine (h _ (by simp)).trans (le_add_of_nonneg_of_le zero_le_one ?_)
    gcongr; exact erase_subset _ _
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    intro z
    have n : a ∉ s := fun c => (h a c).false
    have c : (insert a s).card ≤ a := (card_le_card fun x hx => mem_Icc.2 ⟨Nat.pos_of_ne_zero fun e => z (e ▸ hx),
      (mem_insert.1 hx).elim le_of_eq fun e => (h x e).le⟩).trans (by simp)
    have := ih fun e => z (mem_insert_of_mem e)
    rw [card_insert_of_notMem n] at c ⊢
    rw [sum_insert n]
    have r : 0 < √(s.card + 1 : ℕ) := by positivity
    have k : 1 / √a ≤ 1 / √(s.card + 1 : ℕ) := by gcongr
    refine (add_le_add (k.trans ((div_le_iff₀ r).2 ?_)) this).trans_eq (sub_add_cancel _ _)
    have e1 : √(s.card + 1 : ℕ) ^ 2 = s.card + 1 := by rw [sq_sqrt (by positivity)]; simp
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) s.card), sq_nonneg (√(s.card + 1 : ℕ) - √s.card)]

def aux_sym_5458 (φ M : matrixZmodDef_42 p) (b : Bool) (X : aux_sym_10380) (m : ℕ) : Prop := ¬p ∣ m ∧
  if b then X.det = m ∧ AuxStruct196 φ (M⁻¹ * aux_sym_27 p X) else X.det = p * m ∧ φ.det = 0 ∧ ∃ c : ZMod p, M⁻¹ * aux_sym_27 p X = c • φ

theorem det_eq_zero_lem_2 (φ : matrixZmodDef_42 p) : 1 ≤ aux_sym_8905 φ ∧ √(p ^ (4 - if φ.det = 0 then 3 else 2) : ℕ) = aux_sym_8905 φ ^ 2 ∧
    (p : ℝ) = aux_sym_8905 φ ^ (if φ.det = 0 then 4 else 2) := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have e : (p : ℝ) = aux_sym_8905 φ ^ (if φ.det = 0 then 4 else 2) := by
    rw [aux_sym_8905, ← rpow_natCast, ← rpow_mul (by positivity)]
    split_ifs <;> norm_num
  refine ⟨one_le_rpow p1 (by split_ifs <;> norm_num), ?_, e⟩
  rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), Nat.cast_pow, e]
  split_ifs <;> ring

theorem det_ne_zero_of_zmod_lem_3 {M : matrixZmodDef_42 p} (hM : IsUnit M.det) {U : Sub p} (h1 : ∀ A, A.det ≠ 0 → A ∈ U ∨ AuxNs2332 U A → AuxStruct196 φ A)
    (h2 : φ.det = 0 → ∀ A, AuxNs2332 U A → ∃ c : ZMod p, A = c • φ) {τ τ' : ℍ} (c : auxDef_3070 τ) : ∃ (b : Bool) (m : ℕ),
    aux_sym_199 (if φ.det = 0 then 3 else 2) (p ^ (4 - if φ.det = 0 then 3 else 2)) (aux_sym_192 M 1 U) τ τ' ≤ 24 + 12 * aux_sym_8905 φ * (1 / √m) ∧
      (m ≠ 0 → ∃ X, AuxNs369 X ∧ aux_sym_9908 X τ τ' ∧ aux_sym_5458 φ M b X m) := by
  by_cases ex : ∃ X, aux_sym_9908 X τ τ'
  swap
  · exact ⟨true, 0, (aux_eq_zero_lem_125 (not_exists.1 ex)).trans_le (by simp), fun z => absurd rfl z⟩
  obtain ⟨X, pr, h⟩ := D.aux_exists_lem_453 ex.choose_spec
  have p0 := (Fact.out : p.Prime).pos
  have k := aux_le_lem_9002 (i := if φ.det = 0 then 3 else 2) (U := aux_sym_192 M 1 U) c pr h (Nat.one_le_pow _ _ p0) le_rfl
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := det_eq_zero_lem_2 φ
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h.1.le
  have n0 : 0 < n := by have := h.1; omega
  have r : 0 < √n := by positivity
  have e : aux_sym_27 p X = M * (M⁻¹ * aux_sym_27 p X) * 1 := by rw [Matrix.mul_one, mul_nonsing_inv_cancel_left _ _ hM]
  have dt : (M⁻¹ * aux_sym_27 p X).det = 0 ↔ p ∣ n := by
    rw [det_mul, mul_eq_zero_iff_left (isUnit_nonsing_inv_det M hM).ne_zero, aux_sym_615, hn, Int.cast_natCast,
      ZMod.natCast_eq_zero_iff]
  rw [aux_sym_1492, Nat.cast_pow, div_self (by positivity), one_mul, e, hn, Int.cast_natCast, sqrt_div' _ (by positivity),
    sqrt_div' _ (by positivity), sqrt_mul (by positivity), sqrt_sq (by positivity), sqrt_sq (by positivity)] at k
  simp only [aux_iff_lem_1137 (U := U) hM.ne_zero (show (1 : matrixZmodDef_42 p).det ≠ 0 by simp),
    iff_of_det_lem_2 (U := U) hM.ne_zero (show (1 : matrixZmodDef_42 p).det ≠ 0 by simp)] at k
  generalize aux_sym_199 _ _ (aux_sym_192 M 1 U) τ τ' = μ at k ⊢
  have q0 : 0 < aux_sym_8905 φ := by linarith
  have a1 : 6 / (√n / aux_sym_8905 φ) = 6 * aux_sym_8905 φ * (1 / √n) := by field_simp
  have a2 : φ.det ≠ 0 → 6 / (√n * aux_sym_8905 φ / p) = 6 * aux_sym_8905 φ * (1 / √n) := fun z => by rw [aux_sym_4257, ite_eq_right z]; field_simp
  have a0 : 0 ≤ 6 * aux_sym_8905 φ * (1 / √n) := by positivity
  rw [a1] at k
  by_cases d : p ∣ n
  · have a3 : 6 * aux_sym_8905 φ * (1 / √n) ≤ 6 := by
      rw [mul_one_div, div_le_iff₀ r]
      gcongr
      refine le_sqrt_of_sq_le (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd n0 d)))
      rw [aux_sym_4257]; exact pow_le_pow_right₀ aux_sym_1323 (by split_ifs <;> simp)
    by_cases z : φ.det = 0 ∧ AuxNs2332 U (M⁻¹ * aux_sym_27 p X)
    · obtain ⟨m, rfl⟩ := d
      rw [ite_eq_left z.1] at aux_sym_4257
      have aux_sym_6438 : 6 / (√(p * m : ℕ) * aux_sym_8905 φ / p) = 6 * aux_sym_8905 φ * (1 / √m) := by
        rw [Nat.cast_mul, sqrt_mul (by positivity), aux_sym_4257, show aux_sym_8905 φ ^ 4 = (aux_sym_8905 φ ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
        field_simp
      have aux_sym_6135 : 0 ≤ 6 * aux_sym_8905 φ * (1 / √m) := by positivity
      rw [ite_eq_left z.2, aux_sym_6438] at k
      by_cases d : p ∣ m
      · have m0 := Nat.pos_of_mul_pos_left n0
        have : 6 * aux_sym_8905 φ * (1 / √m) ≤ 6 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          gcongr
          refine le_sqrt_of_sq_le (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd m0 d)))
          rw [aux_sym_4257]; exact pow_le_pow_right₀ aux_sym_1323 (by simp)
        exact ⟨true, 0, by split_ifs at k <;> simp <;> linarith, fun z => absurd rfl z⟩
      · exact ⟨false, m, by split_ifs at k <;> linarith, fun _ => ⟨X, pr, h, d, by simpa using hn, z.1, h2 z.1 _ z.2⟩⟩
    · refine ⟨true, 0, ?_, fun z => absurd rfl z⟩
      split_ifs at k with x y y <;> simp <;> first | linarith | (rw [a2 fun w => z ⟨w, y⟩] at k; linarith)
  · by_cases z : AuxStruct196 φ (M⁻¹ * aux_sym_27 p X)
    · refine ⟨true, n, ?_, fun _ => ⟨X, pr, h, d, hn, z⟩⟩
      have aux_sym_1912 : AuxNs2332 U (M⁻¹ * aux_sym_27 p X) → φ.det ≠ 0 := fun y w => d (dt.1 (by
        obtain ⟨c, e⟩ := h2 w _ y
        rw [e, det_smul, w, mul_zero]))
      split_ifs at k with x y y <;> first | linarith | (rw [a2 (aux_sym_1912 y)] at k; linarith)
    · have := not_or.1 (mt (h1 _ (mt dt.1 d)) z)
      rw [ite_eq_right this.1, ite_eq_right this.2] at k
      exact ⟨true, 0, by simp; linarith, fun z => absurd rfl z⟩

theorem aux_sym_7060 {X : aux_sym_10380} {e m : ℕ} (h : X.det = p ^ e * m) (d : ¬p ∣ m) : aux_sym_92 p X = m := by
  rw [aux_sym_92, h, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast,
    Nat.ordCompl_self_pow_mul _ _ Fact.out, Nat.factorization_eq_zero_of_not_dvd d, pow_zero, Nat.div_one]

theorem eq_of_det_trace_lem_3 (n : φ ≠ 0) (t : φ.trace = 0) {τ s s' : ℍ} (c : auxDef_3070 τ) (ce : auxDef_1821 p τ) {σ σ' : ℂ ≃+* ℂ}
    (e : σ (aux_sym_10519 τ) = aux_sym_10519 s) (e' : σ' (aux_sym_10519 τ) = aux_sym_10519 s') {M M' : matrixZmodDef_42 p} (hM : IsUnit M.det) (hM' : IsUnit M'.det)
    {X X' : aux_sym_10380} {b m} (pr : AuxNs369 X) (aux_sym_7211 : AuxNs369 X') (h : aux_sym_9908 X τ s) (h' : aux_sym_9908 X' τ s') (a : aux_sym_5458 φ M b X m)
    (a' : aux_sym_5458 φ M' b X' m) : aux_sym_10519 s = aux_sym_10519 s' ∧ (s = s' → AuxStruct196 φ (M⁻¹ * M')) := by
  have cm := aux_lem_18088 h' (aux_sym_7197 h)
  have p0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨W, k, hW, aux_sym_4404, d, d'⟩ : ∃ (W : aux_sym_10380) (k : ℕ), aux_sym_9908 W s s' ∧ W.det = m ^ 2 ∧ X.det = p ^ k * m ∧
      X'.det = p ^ k * m := by
    cases b
    · have z : ∀ {M : matrixZmodDef_42 p} {X}, IsUnit M.det → aux_sym_5458 φ M false X m → aux_sym_27 p X * φ = 0 := fun {M X} hM ⟨_, _, d, c, e⟩ => by
        have : φ * φ = 0 := by
          rw [trace_fin_two] at t
          rw [det_fin_two] at d
          simp only [aux_sym_6188, mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
          grind
        rw [← mul_nonsing_inv_cancel_left M (aux_sym_27 p X) hM, e, Matrix.mul_assoc, Matrix.smul_mul, this]; simp
      obtain ⟨W, aux_sym_3055, -, aux_sym_2416⟩ := D.aux_decl_310 (l := p) cm (by rw [aux_sym_6601, matrix_eq_lem_332]; exact D.aux_sym_1626 n (z hM' a') (z hM a))
      refine ⟨W, 1, aux_sym_3055, mul_left_cancel₀ (pow_ne_zero 2 p0) ?_, by simpa using a.2.1, by simpa using a'.2.1⟩
      rw [← aux_sym_2416, det_mul, D.matrix_det_eq_lem_23, a.2.1, a'.2.1]; ring
    · exact ⟨_, 0, cm, by rw [det_mul, D.matrix_det_eq_lem_23, a.2.1, a'.2.1, sq], by simpa using a.2.1, by simpa using a'.2.1⟩
  constructor
  · obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := D.aux_exists_lem_453 hW
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le aux_sym_619.1.le
    have aux_sym_3308 := D.det_lem_2 (D.aux_sym_7545 c h) aux_sym_7014 aux_sym_619 hW
    rw [hz, aux_sym_4404] at aux_sym_3308
    have := (ce ![s, τ, s'] _ _ _ (fun i => by fin_cases i; exacts [⟨σ, e⟩, ⟨.refl _, rfl⟩, ⟨σ', e'⟩]) (D.aux_sym_8849 pr) aux_sym_7211 aux_sym_7014
      (aux_sym_7197 h) h' aux_sym_619).2
    rw [aux_sym_7060 (D.matrix_det_eq_lem_23.trans d) a.1, aux_sym_7060 d' a.1, aux_sym_7060 (e := 0) (m := z) (by simpa using hz) fun x =>
      a.1 ((Fact.out : p.Prime).dvd_of_dvd_pow (x.trans (by exact_mod_cast aux_sym_3308))), Nat.gcd_self, ← sq,
      mul_eq_right₀ (pow_ne_zero _ fun x => a.1 (by simp [x]))] at this
    exact D.aux_eq_lem_175 aux_sym_619 (by rw [hz, this]; rfl)
  · rintro rfl
    have sg : aux_sym_27 p X' = aux_sym_27 p X ∨ aux_sym_27 p X' = -aux_sym_27 p X := (D.aux_sym_194 c pr h h' (d'.trans d.symm)).imp (congrArg _)
      fun x => by rw [x]; ext; simp
    cases b
    · obtain ⟨-, -, -, x, ex⟩ := a
      obtain ⟨-, -, -, y, aux_sym_5223⟩ := a'
      have aux_sym_5223 : aux_sym_27 p X' = y • (M' * φ) := by rw [← Matrix.mul_smul, ← aux_sym_5223, mul_nonsing_inv_cancel_left _ _ hM']
      have aux_sym_3129 : y ≠ 0 := fun z => D.aux_ne_zero_lem_928 aux_sym_7211 (by rw [aux_sym_5223, z, zero_smul])
      have aux_sym_4684 : (M⁻¹ * M').det ≠ 0 := by rw [det_mul]; exact ((isUnit_nonsing_inv_det M hM).mul hM').ne_zero
      have : M⁻¹ * M' * φ = y⁻¹ • (M⁻¹ * aux_sym_27 p X') := by rw [aux_sym_5223, Matrix.mul_smul, inv_smul_smul₀ aux_sym_3129, Matrix.mul_assoc]
      rcases sg with z | z
      · exact aux_sym_7239 t aux_sym_4684 (by rw [this, z, ex, smul_smul])
      · exact aux_sym_7239 t aux_sym_4684 (by rw [this, z, Matrix.mul_neg, ex, ← _root_.neg_smul, smul_smul])
    · have u : IsUnit (aux_sym_27 p X').det := by
        rw [aux_sym_615, a'.2.1, Int.cast_natCast]; exact Ne.isUnit (mt (ZMod.natCast_eq_zero_iff _ _).1 a.1)
      have := aux_lem_15299 (show AuxStruct196 φ (M⁻¹ * aux_sym_27 p X') from sg.elim (fun z => z ▸ a.2.2) fun z => by
        rw [z, Matrix.mul_neg]; exact aux_lem_6284 a.2.2)
        (of_det_lem_15 n (by rw [det_mul]; exact (isUnit_nonsing_inv_det _ hM').mul u) a'.2.2)
      rwa [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hM', Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u] at this

theorem aux_sym_8259 (hC : AuxNs39) (hI : detRingHomComplexDef_2) {σ : ℂ ≃+* ℂ} {P P' Q Q' : aux_sym_2504} {M M' : matrixZmodDef_42 p} (c : auxDef_3070 P.τ)
    (a : AuxNs297 σ P P' p M) (b : AuxNs297 σ Q Q' p M') (e : Q.τ = P.τ) (e' : Q'.τ = P'.τ) : M' = M ∨ M' = -M := by
  obtain ⟨X, x1, aux_sym_9368, -, x⟩ := hI σ P Q P' Q' 1 c (e ▸ D.aux_sym_2244 _) (D.aux_sym_1468 a) (D.aux_sym_1468 b)
  have x := x p M M' (Fact.out : p.Prime).one_lt a b
  rcases D.aux_sym_194 (D.aux_sym_5766 hC c (D.aux_sym_1468 a)) (D.aux_sym_2612 (by simp)) (D.aux_sym_2244 _) (e' ▸ x1) aux_sym_9368 with rfl | rfl
  · exact (show M = M' ∨ M = -M' by simpa [aux_sym_27] using x).imp Eq.symm fun z => by rw [z, neg_neg]
  · rw [show aux_sym_27 p (-1) = -1 by ext; simp [one_apply]] at x
    simpa [aux_sym_27, eq_comm, or_comm] using x

end
end AuxNs3512.I
