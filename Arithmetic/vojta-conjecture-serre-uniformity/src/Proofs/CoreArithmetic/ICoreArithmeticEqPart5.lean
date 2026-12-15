module
public import Proofs.MatrixLinear.HMatrixLinearNs1586
public import Proofs.CoreArithmetic.DMatrix10

@[expose] public section

open Corollaries UpperHalfPlane Matrix Finset Real Module
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.I
open H
noncomputable section
variable {p : ℕ} [Fact p.Prime] {φ A B : matrixZmodDef_32 p}

theorem core_arithmetic_eq_lem_11824 (a : MatrixLinearNs1586 φ A) (b : MatrixLinearNs1586 φ B) : MatrixLinearNs1586 φ (A * B) := by
  obtain ⟨c, a⟩ := a
  obtain ⟨d, b⟩ := b
  exact ⟨d * c, by rw [Matrix.mul_assoc, b, Matrix.mul_smul, ← Matrix.mul_assoc, a, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]⟩
theorem core_arithmetic_eq_of_det_lem_30 (n : φ ≠ 0) (d : IsUnit A.det) (a : MatrixLinearNs1586 φ A) : MatrixLinearNs1586 φ A⁻¹ := by
  obtain ⟨c, a⟩ := a
  have e : φ * A⁻¹ = c • (A⁻¹ * φ) := by
    rw [← nonsing_inv_mul_cancel_left A φ d, a, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right _ _ d, ← Matrix.mul_smul _ c (φ * A), ← a, nonsing_inv_mul_cancel_left _ _ d]
  have c0 : c ≠ 0 := fun z => n (by rw [← nonsing_inv_mul_cancel_left A φ d, a, z]; simp)
  exact ⟨c⁻¹, by rw [e, inv_smul_smul₀ c0]⟩
theorem supp_coeff_tot_deg_le_lem_2 (a : MatrixLinearNs1586 φ A) : MatrixLinearNs1586 φ (-A) := a.imp fun c h => by simp [h]
theorem polynomial_rings_eq_lem_4800 (t : φ.trace = 0) (d : A.det ≠ 0) {k : ZMod p} (h : A * φ = k • φ) : MatrixLinearNs1586 φ A := by
  have e : φ.adjugate = -φ := by
    rw [trace_fin_two] at t
    simp [adjugate_fin_two, artinGaloisDef_934, eq_neg_of_add_eq_zero_left t]
  have := congrArg (fun X => adjugate X * A) h
  simp only [adjugate_mul_distrib, adjugate_smul, e, Matrix.mul_assoc, adjugate_mul, Fintype.card_fin, Matrix.neg_mul,
    smul_neg, neg_inj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Nat.add_one_sub_one, pow_one] at this
  exact ⟨k / A.det * k, by rw [h, mul_smul, ← this, smul_smul, div_mul_cancel₀ _ d]⟩

theorem card_sum_le_lem_118 (s : Finset ℕ) : ∑ m ∈ s, 1 / √m ≤ 1 + 2 * √s.card := by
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

def IsMultiplicativeSpectrumPoint (φ M : matrixZmodDef_32 p) (b : Bool) (X : MatrixLinearNs2774) (m : ℕ) : Prop := ¬p ∣ m ∧
  if b then X.det = m ∧ MatrixLinearNs1586 φ (M⁻¹ * zmodZmodDef p X) else X.det = p * m ∧ φ.det = 0 ∧ ∃ c : ZMod p, M⁻¹ * zmodZmodDef p X = c • φ

theorem det_eq_zero_lem_22 (φ : matrixZmodDef_32 p) : 1 ≤ core_arithmetic_ne_zero_lem_632 φ ∧ √(p ^ (4 - if φ.det = 0 then 3 else 2) : ℕ) = core_arithmetic_ne_zero_lem_632 φ ^ 2 ∧
    (p : ℝ) = core_arithmetic_ne_zero_lem_632 φ ^ (if φ.det = 0 then 4 else 2) := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have e : (p : ℝ) = core_arithmetic_ne_zero_lem_632 φ ^ (if φ.det = 0 then 4 else 2) := by
    rw [core_arithmetic_ne_zero_lem_632, ← rpow_natCast, ← rpow_mul (by positivity)]
    split_ifs <;> norm_num
  refine ⟨one_le_rpow p1 (by split_ifs <;> norm_num), ?_, e⟩
  rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), Nat.cast_pow, e]
  split_ifs <;> ring

theorem det_exists_of_zmod_lem {M : matrixZmodDef_32 p} (hM : IsUnit M.det) {U : Sub p} (h1 : ∀ A, A.det ≠ 0 → A ∈ U ∨ ConvexMeasureNs724 U A → MatrixLinearNs1586 φ A)
    (h2 : φ.det = 0 → ∀ A, ConvexMeasureNs724 U A → ∃ c : ZMod p, A = c • φ) {τ τ' : ℍ} (c : WithoutComplexMultiplication τ) : ∃ (b : Bool) (m : ℕ),
    sumDef_10 (if φ.det = 0 then 3 else 2) (p ^ (4 - if φ.det = 0 then 3 else 2)) (matrix_linear_eq_lem_120 M 1 U) τ τ' ≤ 24 + 12 * core_arithmetic_ne_zero_lem_632 φ * (1 / √m) ∧
      (m ≠ 0 → ∃ X, MatrixLinearNs120 X ∧ CoreArithmeticNs3616 X τ τ' ∧ IsMultiplicativeSpectrumPoint φ M b X m) := by
  by_cases ex : ∃ X, CoreArithmeticNs3616 X τ τ'
  swap
  · exact ⟨true, 0, (matrix_linear_eq_zero_lem_60 (not_exists.1 ex)).trans_le (by simp), fun z => absurd rfl z⟩
  obtain ⟨X, pr, h⟩ := D.core_arithmetic_exists_lem_1060 ex.choose_spec
  have p0 := (Fact.out : p.Prime).pos
  have k := abs_eventually_lem_52 (i := if φ.det = 0 then 3 else 2) (U := matrix_linear_eq_lem_120 M 1 U) c pr h (Nat.one_le_pow _ _ p0) le_rfl
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := det_eq_zero_lem_22 φ
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h.1.le
  have n0 : 0 < n := by have := h.1; omega
  have r : 0 < √n := by positivity
  have e : zmodZmodDef p X = M * (M⁻¹ * zmodZmodDef p X) * 1 := by rw [Matrix.mul_one, mul_nonsing_inv_cancel_left _ _ hM]
  have dt : (M⁻¹ * zmodZmodDef p X).det = 0 ↔ p ∣ n := by
    rw [det_mul, mul_eq_zero_iff_left (isUnit_nonsing_inv_det M hM).ne_zero, det_zmod_eq_lem, hn, Int.cast_natCast,
      ZMod.natCast_eq_zero_iff]
  rw [core_arithmetic_exists_lem_182, Nat.cast_pow, div_self (by positivity), one_mul, e, hn, Int.cast_natCast, sqrt_div' _ (by positivity),
    sqrt_div' _ (by positivity), sqrt_mul (by positivity), sqrt_sq (by positivity), sqrt_sq (by positivity)] at k
  simp only [submodule_iff_lem_114 (U := U) hM.ne_zero (show (1 : matrixZmodDef_32 p).det ≠ 0 by simp),
    det_iff_lem_20 (U := U) hM.ne_zero (show (1 : matrixZmodDef_32 p).det ≠ 0 by simp)] at k
  generalize sumDef_10 _ _ (matrix_linear_eq_lem_120 M 1 U) τ τ' = μ at k ⊢
  have q0 : 0 < core_arithmetic_ne_zero_lem_632 φ := by linarith
  have a1 : 6 / (√n / core_arithmetic_ne_zero_lem_632 φ) = 6 * core_arithmetic_ne_zero_lem_632 φ * (1 / √n) := by field_simp
  have a2 : φ.det ≠ 0 → 6 / (√n * core_arithmetic_ne_zero_lem_632 φ / p) = 6 * core_arithmetic_ne_zero_lem_632 φ * (1 / √n) := fun z => by rw [matrix_linear_ne_zero_lem_334, ite_eq_right z]; field_simp
  have a0 : 0 ≤ 6 * core_arithmetic_ne_zero_lem_632 φ * (1 / √n) := by positivity
  rw [a1] at k
  by_cases d : p ∣ n
  · have a3 : 6 * core_arithmetic_ne_zero_lem_632 φ * (1 / √n) ≤ 6 := by
      rw [mul_one_div, div_le_iff₀ r]
      gcongr
      refine le_sqrt_of_sq_le (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd n0 d)))
      rw [matrix_linear_ne_zero_lem_334]; exact pow_le_pow_right₀ witt_subspace_eq_lem_336 (by split_ifs <;> simp)
    by_cases z : φ.det = 0 ∧ ConvexMeasureNs724 U (M⁻¹ * zmodZmodDef p X)
    · obtain ⟨m, rfl⟩ := d
      rw [ite_eq_left z.1] at matrix_linear_ne_zero_lem_334
      have polynomial_rings_le_lem_1128 : 6 / (√(p * m : ℕ) * core_arithmetic_ne_zero_lem_632 φ / p) = 6 * core_arithmetic_ne_zero_lem_632 φ * (1 / √m) := by
        rw [Nat.cast_mul, sqrt_mul (by positivity), matrix_linear_ne_zero_lem_334, show core_arithmetic_ne_zero_lem_632 φ ^ 4 = (core_arithmetic_ne_zero_lem_632 φ ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
        field_simp
      have polynomial_rings_le_lem_1056 : 0 ≤ 6 * core_arithmetic_ne_zero_lem_632 φ * (1 / √m) := by positivity
      rw [ite_eq_left z.2, polynomial_rings_le_lem_1128] at k
      by_cases d : p ∣ m
      · have m0 := Nat.pos_of_mul_pos_left n0
        have : 6 * core_arithmetic_ne_zero_lem_632 φ * (1 / √m) ≤ 6 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          gcongr
          refine le_sqrt_of_sq_le (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd m0 d)))
          rw [matrix_linear_ne_zero_lem_334]; exact pow_le_pow_right₀ witt_subspace_eq_lem_336 (by simp)
        exact ⟨true, 0, by split_ifs at k <;> simp <;> linarith, fun z => absurd rfl z⟩
      · exact ⟨false, m, by split_ifs at k <;> linarith, fun _ => ⟨X, pr, h, d, by simpa using hn, z.1, h2 z.1 _ z.2⟩⟩
    · refine ⟨true, 0, ?_, fun z => absurd rfl z⟩
      split_ifs at k with x y y <;> simp <;> first | linarith | (rw [a2 fun w => z ⟨w, y⟩] at k; linarith)
  · by_cases z : MatrixLinearNs1586 φ (M⁻¹ * zmodZmodDef p X)
    · refine ⟨true, n, ?_, fun _ => ⟨X, pr, h, d, hn, z⟩⟩
      have polynomial_rings_exists_lem_148 : ConvexMeasureNs724 U (M⁻¹ * zmodZmodDef p X) → φ.det ≠ 0 := fun y w => d (dt.1 (by
        obtain ⟨c, e⟩ := h2 w _ y
        rw [e, det_smul, w, mul_zero]))
      split_ifs at k with x y y <;> first | linarith | (rw [a2 (polynomial_rings_exists_lem_148 y)] at k; linarith)
    · have := not_or.1 (mt (h1 _ (mt dt.1 d)) z)
      rw [ite_eq_right this.1, ite_eq_right this.2] at k
      exact ⟨true, 0, by simp; linarith, fun z => absurd rfl z⟩

theorem finrank_lt_lem_72 {X : MatrixLinearNs2774} {e m : ℕ} (h : X.det = p ^ e * m) (d : ¬p ∣ m) : matrix_linear_le_lem_12 p X = m := by
  rw [matrix_linear_le_lem_12, h, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast,
    Nat.ordCompl_self_pow_mul _ _ Fact.out, Nat.factorization_eq_zero_of_not_dvd d, pow_zero, Nat.div_one]

theorem core_arithmetic_eq_of_det_lem_28 (n : φ ≠ 0) (t : φ.trace = 0) {τ s s' : ℍ} (c : WithoutComplexMultiplication τ) (ce : IsCardLePred12 p τ) {σ σ' : ℂ ≃+* ℂ}
    (e : σ (discrMatrixDef τ) = discrMatrixDef s) (e' : σ' (discrMatrixDef τ) = discrMatrixDef s') {M M' : matrixZmodDef_32 p} (hM : IsUnit M.det) (hM' : IsUnit M'.det)
    {X X' : MatrixLinearNs2774} {b m} (pr : MatrixLinearNs120 X) (val_fld_4360 : MatrixLinearNs120 X') (h : CoreArithmeticNs3616 X τ s) (h' : CoreArithmeticNs3616 X' τ s') (a : IsMultiplicativeSpectrumPoint φ M b X m)
    (a' : IsMultiplicativeSpectrumPoint φ M' b X' m) : discrMatrixDef s = discrMatrixDef s' ∧ (s = s' → MatrixLinearNs1586 φ (M⁻¹ * M')) := by
  have cm := det_eq_lem_206 h' (det_eq_lem_244 h)
  have p0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨W, k, hW, matrixLinearDef_622, d, d'⟩ : ∃ (W : MatrixLinearNs2774) (k : ℕ), CoreArithmeticNs3616 W s s' ∧ W.det = m ^ 2 ∧ X.det = p ^ k * m ∧
      X'.det = p ^ k * m := by
    cases b
    · have z : ∀ {M : matrixZmodDef_32 p} {X}, IsUnit M.det → IsMultiplicativeSpectrumPoint φ M false X m → zmodZmodDef p X * φ = 0 := fun {M X} hM ⟨_, _, d, c, e⟩ => by
        have : φ * φ = 0 := by
          rw [trace_fin_two] at t
          rw [det_fin_two] at d
          simp only [artinGaloisDef_934, mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
          grind
        rw [← mul_nonsing_inv_cancel_left M (zmodZmodDef p X) hM, e, Matrix.mul_assoc, Matrix.smul_mul, this]; simp
      obtain ⟨W, abelianHeightsDef_260, -, complexAnalyticDef_38⟩ := D.coreArithmeticDef_68 (l := p) cm (by rw [zmod_le_lem_74, sum_zmod_le_lem_14]; exact D.statement_type_bridge n (z hM' a') (z hM a))
      refine ⟨W, 1, abelianHeightsDef_260, mul_left_cancel₀ (pow_ne_zero 2 p0) ?_, by simpa using a.2.1, by simpa using a'.2.1⟩
      rw [← complexAnalyticDef_38, det_mul, D.det_eq_lem_62, a.2.1, a'.2.1]; ring
    · exact ⟨_, 0, cm, by rw [det_mul, D.det_eq_lem_62, a.2.1, a'.2.1, sq], by simpa using a.2.1, by simpa using a'.2.1⟩
  constructor
  · obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := D.core_arithmetic_exists_lem_1060 hW
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le matrix_linear_ne_zero_lem_38.1.le
    have val_iff_lem_160 := D.matrix_det_deriv_dvd_lem (D.core_arithmetic_eq_lem_17518 c h) matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 hW
    rw [hz, matrixLinearDef_622] at val_iff_lem_160
    have := (ce ![s, τ, s'] _ _ _ (fun i => by fin_cases i; exacts [⟨σ, e⟩, ⟨.refl _, rfl⟩, ⟨σ', e'⟩]) (D.det_eq_lem_290 pr) val_fld_4360 matrix_linear_mem_lem_1776
      (det_eq_lem_244 h) h' matrix_linear_ne_zero_lem_38).2
    rw [finrank_lt_lem_72 (D.det_eq_lem_62.trans d) a.1, finrank_lt_lem_72 d' a.1, finrank_lt_lem_72 (e := 0) (m := z) (by simpa using hz) fun x =>
      a.1 ((Fact.out : p.Prime).dvd_of_dvd_pow (x.trans (by exact_mod_cast val_iff_lem_160))), Nat.gcd_self, ← sq,
      mul_eq_right₀ (pow_ne_zero _ fun x => a.1 (by simp [x]))] at this
    exact D.artin_galois_eq_lem_82 matrix_linear_ne_zero_lem_38 (by rw [hz, this]; rfl)
  · rintro rfl
    have sg : zmodZmodDef p X' = zmodZmodDef p X ∨ zmodZmodDef p X' = -zmodZmodDef p X := (D.core_arithmetic_eq_lem_140 c pr h h' (d'.trans d.symm)).imp (congrArg _)
      fun x => by rw [x]; ext; simp
    cases b
    · obtain ⟨-, -, -, x, ex⟩ := a
      obtain ⟨-, -, -, y, mvpolyPolyMvpolyDef_202⟩ := a'
      have mvpolyPolyMvpolyDef_202 : zmodZmodDef p X' = y • (M' * φ) := by rw [← Matrix.mul_smul, ← mvpolyPolyMvpolyDef_202, mul_nonsing_inv_cancel_left _ _ hM']
      have sumDef_200 : y ≠ 0 := fun z => D.abelian_heights_ne_zero_lem_304 val_fld_4360 (by rw [mvpolyPolyMvpolyDef_202, z, zero_smul])
      have mvpoly_poly_det_exists_lem_2 : (M⁻¹ * M').det ≠ 0 := by rw [det_mul]; exact ((isUnit_nonsing_inv_det M hM).mul hM').ne_zero
      have : M⁻¹ * M' * φ = y⁻¹ • (M⁻¹ * zmodZmodDef p X') := by rw [mvpolyPolyMvpolyDef_202, Matrix.mul_smul, inv_smul_smul₀ sumDef_200, Matrix.mul_assoc]
      rcases sg with z | z
      · exact polynomial_rings_eq_lem_4800 t mvpoly_poly_det_exists_lem_2 (by rw [this, z, ex, smul_smul])
      · exact polynomial_rings_eq_lem_4800 t mvpoly_poly_det_exists_lem_2 (by rw [this, z, Matrix.mul_neg, ex, ← _root_.neg_smul, smul_smul])
    · have u : IsUnit (zmodZmodDef p X').det := by
        rw [det_zmod_eq_lem, a'.2.1, Int.cast_natCast]; exact Ne.isUnit (mt (ZMod.natCast_eq_zero_iff _ _).1 a.1)
      have := core_arithmetic_eq_lem_11824 (show MatrixLinearNs1586 φ (M⁻¹ * zmodZmodDef p X') from sg.elim (fun z => z ▸ a.2.2) fun z => by
        rw [z, Matrix.mul_neg]; exact supp_coeff_tot_deg_le_lem_2 a.2.2)
        (core_arithmetic_eq_of_det_lem_30 n (by rw [det_mul]; exact (isUnit_nonsing_inv_det _ hM').mul u) a'.2.2)
      rwa [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hM', Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u] at this

theorem core_arithmetic_eq_lem_19122 (hC : ArtinGaloisNs4) (hI : IsDetExistsPred22) {σ : ℂ ≃+* ℂ} {P P' Q Q' : MatrixLinearNs718} {M M' : matrixZmodDef_32 p} (c : WithoutComplexMultiplication P.τ)
    (a : MatrixLinearNs100 σ P P' p M) (b : MatrixLinearNs100 σ Q Q' p M') (e : Q.τ = P.τ) (e' : Q'.τ = P'.τ) : M' = M ∨ M' = -M := by
  obtain ⟨X, x1, core_arithmetic_le_lem_5742, -, x⟩ := hI σ P Q P' Q' 1 c (e ▸ D.core_arithmetic_eq_lem_4742 _) (D.prime_ne_zero_lem_6 a) (D.prime_ne_zero_lem_6 b)
  have x := x p M M' (Fact.out : p.Prime).one_lt a b
  rcases D.core_arithmetic_eq_lem_140 (D.core_arithmetic_eq_lem_13136 hC c (D.prime_ne_zero_lem_6 a)) (D.det_eq_lem_88 (by simp)) (D.core_arithmetic_eq_lem_4742 _) (e' ▸ x1) core_arithmetic_le_lem_5742 with rfl | rfl
  · exact (show M = M' ∨ M = -M' by simpa [zmodZmodDef] using x).imp Eq.symm fun z => by rw [z, neg_neg]
  · rw [show zmodZmodDef p (-1) = -1 by ext; simp [one_apply]] at x
    simpa [zmodZmodDef, eq_comm, or_comm] using x

end
end AbelianHeightsNs304.I
