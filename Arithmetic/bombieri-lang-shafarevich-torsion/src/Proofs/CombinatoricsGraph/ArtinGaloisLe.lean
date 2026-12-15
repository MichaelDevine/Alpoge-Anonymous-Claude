import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.MatrixLinear.MatrixLinearNs1724MatrixLinearEq
set_option autoImplicit false

open CanonicalHeights CanonicalHeights.P.MatrixLinearNs1724 Matrix in
theorem CanonicalHeights.P.artin_galois_le_of_submodule_sum_lem (core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100) (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (matrixLinearDef_900 : CanonicalHeights.LogStruct6) (norm_lt_of_prime_lem : CanonicalHeights.IsValIffPred16) : CanonicalHeights.IsLinIndepExistsPred20 := by
  classical
  intro α ι _ k R H Y fd matrixDef_284 H0 hY
  obtain ⟨M, d0, m1, log_sum_prod_exists_lem⟩ := matrix_linear_eq_of_mvpoly_poly_lem Y
  have artin_galois_le_lem_2234 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → Q) (y : κ → Q), (∀ j, y j = 0 ∨ ∃ i, y j = x i) → ht y ≤ ht x := fun x y h =>
    (hk _ _ x y).2.2.2.2.2.1 fun j => (h j).imp_right fun ⟨i, e⟩ => ⟨i, 1, IsOfFinOrder.one, e.trans (one_mul _).symm⟩
  have matrix_linear_mem_lem_1776 : ∀ {κ : Type} [Fintype κ] (y : κ → Q), (∀ j, y j = 0 ∨ y j = 1) → ht y ≤ 0 := fun y h => by
    have e := (hk _ _ y y).2.2.2.2.1 0
    rw [Nat.cast_zero, zero_mul] at e
    exact (artin_galois_le_lem_2234 (prod_eq_lem_2 0 y) y fun j => (h j).imp_right fun q => ⟨Fin.elim0, q.trans (Fin.prod_univ_zero _).symm⟩).trans e.le
  have row : ∀ s, ArtinGaloisNs846 k (M s) ∧ ht (mvpoly_poly_eq_lem (M s)) ≤ H := fun s => by
    obtain ⟨a, e⟩ | ⟨l, e⟩ := m1 s <;> rw [e]
    · exact hY a
    · have : ∀ i, (Pi.single l 1 : ι → Q) i = 0 ∨ (Pi.single l 1 : ι → Q) i = 1 := fun i => by rw [Pi.single_apply]; split <;> simp
      refine ⟨fun i => (this i).elim (fun q => by rw [q]; exact zero_mem k) fun q => by rw [q]; exact one_mem k, (matrix_linear_mem_lem_1776 _ ?_).trans H0⟩
      rintro (_ | i)
      exacts [.inr rfl, this i]
  have polynomial_rings_eq_lem_4394 : ∀ S : Finset ι, ht (mvpoly_poly_eq_lem fun p : ι × ι => if p.1 ∈ S then M p.1 p.2 else 0) ≤ S.card * H := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      refine (matrix_linear_mem_lem_1776 _ ?_).trans (by simp)
      rintro (_ | p)
      exacts [.inr rfl, .inl (by simp [mvpoly_poly_eq_lem])]
    | insert s S n ih =>
      rw [Finset.card_insert_of_notMem n, Nat.cast_succ, add_mul, one_mul]
      refine (artin_galois_le_lem_2234 (mvpoly_poly_eq_lem (Sum.elim (fun p : ι × ι => if p.1 ∈ S then M p.1 p.2 else 0) (M s))) _ ?_).trans (((hk _ _ _ _).2.2.2.2.2.2.1).trans (add_le_add ih (row s).2))
      rintro (_ | p)
      · exact .inr ⟨none, rfl⟩
      · by_cases e : p.1 = s
        · exact .inr ⟨some (.inr p.2), by simp [mvpoly_poly_eq_lem, e]⟩
        · exact .inr ⟨some (.inl p), by simp [mvpoly_poly_eq_lem, e]⟩
  have h1 : ht (mvpoly_poly_eq_lem fun p : ι × ι => M p.1 p.2) ≤ Fintype.card ι * H := by simpa using polynomial_rings_eq_lem_4394 Finset.univ
  have h2 := matrixLinearDef_900 _ _ _ (mvpoly_poly_eq_lem fun _ : Unit => M.det⁻¹) (mvpoly_poly_eq_lem fun p : ι × ι => M p.1 p.2) (fun _ : Unit => 1) M.det 1 (Fintype.card ι) (Fintype.card ι).factorial d0
    (fun e => one_ne_zero (congrFun e none)) (fun e => one_ne_zero (congrFun e ())) (Nat.factorial_pos _) fun v => by
      have le : ∀ o, v (mvpoly_poly_eq_lem (fun p : ι × ι => M p.1 p.2) o) ≤ val_iff_lem_8 v (mvpoly_poly_eq_lem fun p : ι × ι => M p.1 p.2) := fun o =>
        le_ciSup (f := fun o => v (mvpoly_poly_eq_lem (fun p : ι × ι => M p.1 p.2) o)) (Finite.bddAbove_range _) o
      have l1 : 1 ≤ val_iff_lem_8 v (mvpoly_poly_eq_lem fun p : ι × ι => M p.1 p.2) := (map_one v).ge.trans (le none)
      have sqrtNormIntegralDef : ∀ i j, v (M i j) ≤ val_iff_lem_8 v (mvpoly_poly_eq_lem fun p : ι × ι => M p.1 p.2) := fun i j => le (some (i, j))
      have e : val_iff_lem_8 v (fun _ : Unit => (1 : Q)) = 1 := by simp [val_iff_lem_8]
      generalize val_iff_lem_8 v (mvpoly_poly_eq_lem fun p : ι × ι => M p.1 p.2) = m at l1 sqrtNormIntegralDef
      have abelianHeightsDef_260 : 1 ≤ wt v (Fintype.card ι).factorial := by
        unfold wt
        split
        exacts [le_rfl, Nat.one_le_cast.2 (Nat.factorial_pos _)]
      have complexAnalyticDef_38 : v M.det ≤ wt v (Fintype.card ι).factorial * m ^ Fintype.card ι := by
        unfold wt
        split
        · rw [one_mul]; exact det_card_le_of_matrix_lem_36 ‹_› M (zero_le_one.trans l1) sqrtNormIntegralDef
        · exact (det_le sqrtNormIntegralDef).trans (nsmul_eq_mul _ _).le
      rw [pow_one, e, mul_one, ← le_div_iff₀' (v.pos d0)]
      refine ciSup_le ?_
      rintro (_ | _) <;> rw [le_div_iff₀' (v.pos d0), ← v.map_mul]
      · exact (congrArg v (mul_one _)).le.trans complexAnalyticDef_38
      · exact ((congrArg v (mul_inv_cancel₀ d0)).trans (map_one v)).le.trans (one_le_mul_of_one_le_of_one_le abelianHeightsDef_260 (one_le_pow₀ l1))
  have h3 := matrix_linear_mem_lem_1776 (fun _ : Unit => (1 : Q)) fun _ => .inr rfl
  have h4 := (hk _ _ (fun p : ι × ι => M p.1 p.2) fun _ : Unit => M.det⁻¹).2.2.2.2.2.2.1
  have h5 := Real.log_le_self (Nat.cast_nonneg (Fintype.card ι).factorial)
  have core_arithmetic_eq_lem_23628 := (abelian_heights_le_lem_14 matrixDef_284).trans ((Nat.factorial_le (Nat.le_self_pow (by positivity) _)).trans (core_arithmetic_eq_lem_17394.2.2.1 0 R (R + 2) (le_trans (by omega) (core_arithmetic_eq_lem_17394.2.1 0 R))))
  rw [zero_add] at core_arithmetic_eq_lem_23628
  generalize absDef_436 1 R = W at core_arithmetic_eq_lem_23628 ⊢
  obtain ⟨N, n0, n1, polynomial_rings_not_lem_24⟩ := norm_lt_of_prime_lem _ k (Sum.elim (fun p : ι × ι => M p.1 p.2) fun _ : Unit => M.det⁻¹) fd (by
    rintro (p | _)
    exacts [(row _).1 _, inv_mem (convex_measure_mem_lem_12 k M fun i j => (row i).1 j)])
  refine ⟨N, n0, n1.trans ?_, fun v sum_le_lem_288 e i j h y m sumDef_200 => ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h4.trans ?_) (Nat.cast_nonneg _)
    have h7 : (Fintype.card ι : ℝ) + Fintype.card ι * Fintype.card ι + (Fintype.card ι).factorial ≤ W := by exact_mod_cast core_arithmetic_eq_lem_23628
    have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have c1 : (0 : ℝ) ≤ (Fintype.card ι).factorial := Nat.cast_nonneg _
    rw [Nat.cast_one, one_mul] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 c0, mul_le_mul_of_nonneg_right h7 H0, mul_nonneg c1 H0, mul_nonneg c0 c0]
  · obtain ⟨c, rfl, hc⟩ := log_sum_prod_exists_lem y m
    have t := polynomial_rings_not_lem_24 v sum_le_lem_288 e
    refine core_arithmetic_eq_lem_236 sum_le_lem_288 M d0 (fun i j => t (.inl (i, j))) (t (.inr ())) c i j (fun s n => ?_) sumDef_200
    obtain ⟨a, q⟩ := hc s n
    rw [q]
    exact h a fun l => q ▸ t (.inl (s, l))
