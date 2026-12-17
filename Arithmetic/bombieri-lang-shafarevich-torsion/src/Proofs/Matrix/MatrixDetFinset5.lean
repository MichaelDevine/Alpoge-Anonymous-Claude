import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
import Proofs.Matrix.MatrixDetSubmoduleNeZero8
set_option autoImplicit false

open aux_sym_3085 aux_sym_3085.P.AuxNs4273 Matrix in
theorem aux_sym_3085.P.aux_sym_4680 (aux_sym_7488 : aux_sym_3085.auxDef_8356) (hk : aux_sym_3085.aux_sym_7685) (aux_sym_6360 : aux_sym_3085.auxDef_1208) (aux_sym_734 : aux_sym_3085.auxDef_6416) : aux_sym_3085.auxDef_12405 := by
  classical
  intro α ι _ k R H Y fd aux_sym_2847 H0 hY
  obtain ⟨M, d0, m1, aux_sym_1112⟩ := aux_decl_33 Y
  have aux_sym_6682 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → Q) (y : κ → Q), (∀ j, y j = 0 ∨ ∃ i, y j = x i) → ht y ≤ ht x := fun x y h =>
    (hk _ _ x y).2.2.2.2.2.1 fun j => (h j).imp_right fun ⟨i, e⟩ => ⟨i, 1, IsOfFinOrder.one, e.trans (one_mul _).symm⟩
  have aux_sym_7014 : ∀ {κ : Type} [Fintype κ] (y : κ → Q), (∀ j, y j = 0 ∨ y j = 1) → ht y ≤ 0 := fun y h => by
    have e := (hk _ _ y y).2.2.2.2.1 0
    rw [Nat.cast_zero, zero_mul] at e
    exact (aux_sym_6682 (aux_sym_176 0 y) y fun j => (h j).imp_right fun q => ⟨Fin.elim0, q.trans (Fin.prod_univ_zero _).symm⟩).trans e.le
  have row : ∀ s, AuxStruct101 k (M s) ∧ ht (aux_sym_62 (M s)) ≤ H := fun s => by
    obtain ⟨a, e⟩ | ⟨l, e⟩ := m1 s <;> rw [e]
    · exact hY a
    · have : ∀ i, (Pi.single l 1 : ι → Q) i = 0 ∨ (Pi.single l 1 : ι → Q) i = 1 := fun i => by rw [Pi.single_apply]; split <;> simp
      refine ⟨fun i => (this i).elim (fun q => by rw [q]; exact zero_mem k) fun q => by rw [q]; exact one_mem k, (aux_sym_7014 _ ?_).trans H0⟩
      rintro (_ | i)
      exacts [.inr rfl, this i]
  have aux_sym_6674 : ∀ S : Finset ι, ht (aux_sym_62 fun p : ι × ι => if p.1 ∈ S then M p.1 p.2 else 0) ≤ S.card * H := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      refine (aux_sym_7014 _ ?_).trans (by simp)
      rintro (_ | p)
      exacts [.inr rfl, .inl (by simp [aux_sym_62])]
    | insert s S n ih =>
      rw [Finset.card_insert_of_notMem n, Nat.cast_succ, add_mul, one_mul]
      refine (aux_sym_6682 (aux_sym_62 (Sum.elim (fun p : ι × ι => if p.1 ∈ S then M p.1 p.2 else 0) (M s))) _ ?_).trans (((hk _ _ _ _).2.2.2.2.2.2.1).trans (add_le_add ih (row s).2))
      rintro (_ | p)
      · exact .inr ⟨none, rfl⟩
      · by_cases e : p.1 = s
        · exact .inr ⟨some (.inr p.2), by simp [aux_sym_62, e]⟩
        · exact .inr ⟨some (.inl p), by simp [aux_sym_62, e]⟩
  have h1 : ht (aux_sym_62 fun p : ι × ι => M p.1 p.2) ≤ Fintype.card ι * H := by simpa using aux_sym_6674 Finset.univ
  have h2 := aux_sym_6360 _ _ _ (aux_sym_62 fun _ : Unit => M.det⁻¹) (aux_sym_62 fun p : ι × ι => M p.1 p.2) (fun _ : Unit => 1) M.det 1 (Fintype.card ι) (Fintype.card ι).factorial d0
    (fun e => one_ne_zero (congrFun e none)) (fun e => one_ne_zero (congrFun e ())) (Nat.factorial_pos _) fun v => by
      have le : ∀ o, v (aux_sym_62 (fun p : ι × ι => M p.1 p.2) o) ≤ aux_sym_225 v (aux_sym_62 fun p : ι × ι => M p.1 p.2) := fun o =>
        le_ciSup (f := fun o => v (aux_sym_62 (fun p : ι × ι => M p.1 p.2) o)) (Finite.bddAbove_range _) o
      have l1 : 1 ≤ aux_sym_225 v (aux_sym_62 fun p : ι × ι => M p.1 p.2) := (map_one v).ge.trans (le none)
      have aux_sym_1247 : ∀ i j, v (M i j) ≤ aux_sym_225 v (aux_sym_62 fun p : ι × ι => M p.1 p.2) := fun i j => le (some (i, j))
      have e : aux_sym_225 v (fun _ : Unit => (1 : Q)) = 1 := by simp [aux_sym_225]
      generalize aux_sym_225 v (aux_sym_62 fun p : ι × ι => M p.1 p.2) = m at l1 aux_sym_1247
      have aux_sym_3055 : 1 ≤ wt v (Fintype.card ι).factorial := by
        unfold wt
        split
        exacts [le_rfl, Nat.one_le_cast.2 (Nat.factorial_pos _)]
      have aux_sym_2416 : v M.det ≤ wt v (Fintype.card ι).factorial * m ^ Fintype.card ι := by
        unfold wt
        split
        · rw [one_mul]; exact det_card_le_of_matrix_lem_11 ‹_› M (zero_le_one.trans l1) aux_sym_1247
        · exact (det_le aux_sym_1247).trans (nsmul_eq_mul _ _).le
      rw [pow_one, e, mul_one, ← le_div_iff₀' (v.pos d0)]
      refine ciSup_le ?_
      rintro (_ | _) <;> rw [le_div_iff₀' (v.pos d0), ← v.map_mul]
      · exact (congrArg v (mul_one _)).le.trans aux_sym_2416
      · exact ((congrArg v (mul_inv_cancel₀ d0)).trans (map_one v)).le.trans (one_le_mul_of_one_le_of_one_le aux_sym_3055 (one_le_pow₀ l1))
  have h3 := aux_sym_7014 (fun _ : Unit => (1 : Q)) fun _ => .inr rfl
  have h4 := (hk _ _ (fun p : ι × ι => M p.1 p.2) fun _ : Unit => M.det⁻¹).2.2.2.2.2.2.1
  have h5 := Real.log_le_self (Nat.cast_nonneg (Fintype.card ι).factorial)
  have aux_sym_10106 := (aux_sym_373 aux_sym_2847).trans ((Nat.factorial_le (Nat.le_self_pow (by positivity) _)).trans (aux_sym_7488.2.2.1 0 R (R + 2) (le_trans (by omega) (aux_sym_7488.2.1 0 R))))
  rw [zero_add] at aux_sym_10106
  generalize aux_sym_8248 1 R = W at aux_sym_10106 ⊢
  obtain ⟨N, n0, n1, aux_sym_6544⟩ := aux_sym_734 _ k (Sum.elim (fun p : ι × ι => M p.1 p.2) fun _ : Unit => M.det⁻¹) fd (by
    rintro (p | _)
    exacts [(row _).1 _, inv_mem (aux_sym_208 k M fun i j => (row i).1 j)])
  refine ⟨N, n0, n1.trans ?_, fun v aux_sym_2268 e i j h y m aux_sym_3129 => ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h4.trans ?_) (Nat.cast_nonneg _)
    have h7 : (Fintype.card ι : ℝ) + Fintype.card ι * Fintype.card ι + (Fintype.card ι).factorial ≤ W := by exact_mod_cast aux_sym_10106
    have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have c1 : (0 : ℝ) ≤ (Fintype.card ι).factorial := Nat.cast_nonneg _
    rw [Nat.cast_one, one_mul] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 c0, mul_le_mul_of_nonneg_right h7 H0, mul_nonneg c1 H0, mul_nonneg c0 c0]
  · obtain ⟨c, rfl, hc⟩ := aux_sym_1112 y m
    have t := aux_sym_6544 v aux_sym_2268 e
    refine aux_decl_367 aux_sym_2268 M d0 (fun i j => t (.inl (i, j))) (t (.inr ())) c i j (fun s n => ?_) aux_sym_3129
    obtain ⟨a, q⟩ := hc s n
    rw [q]
    exact h a fun l => q ▸ t (.inl (s, l))
