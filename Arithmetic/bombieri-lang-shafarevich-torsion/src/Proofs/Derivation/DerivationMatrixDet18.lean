module
public import Proofs.Matrix.MatrixDetComplex17

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs110

open Matrix Complex

variable {g M : ℕ}

private def auxDef_11675 (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def auxDef_4142 (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) (p : auxDef_8359 g) : ℤ :=
  auxDef_11675 M c n p.1.1 * auxDef_11675 M c n p.1.2

private def sumDef_139 (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) : ℤ :=
  8 * ∑ j, auxDef_11675 M c n j * ((c.2 j : ℕ) : ℤ)

private def auxDef_11607 (s : Multiset (Fin g)) (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) : ℤ :=
  (s.map fun j => auxDef_11675 M c n j).prod

private def auxDef_13010 (s : Multiset (Fin g)) (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) : ℂ :=
  auxDef_3497 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) * auxDef_11426 M ^ sumDef_139 M c n

private theorem complex_eq_lem_713 (hM : 0 < M) (c : aux_sym_10374 g M) (n : Fin g → ℤ) (j : Fin g) :
    (auxDef_11675 M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [auxDef_11675]
  push_cast
  field_simp

private theorem aux_lem_21266 (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) :
    AuxNs2141 (auxDef_4142 M c n) := by
  intro p
  simp only [auxDef_4142, auxDef_12882, abs_mul]
  have h := two_mul_le_add_sq |auxDef_11675 M c n p.1.1| |auxDef_11675 M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem aux_le_lem_8455 (c : aux_sym_10374 g M) (n : Fin g → ℤ) (j : Fin g) :
    |auxDef_11675 M c n j| ≤ aux_sym_5547 (auxDef_4142 M c n) := by
  have h1 : auxDef_11675 M c n j * auxDef_11675 M c n j ≤ aux_sym_5547 (auxDef_4142 M c n) := by
    unfold aux_sym_5547 auxDef_4142 auxDef_12882
    exact Finset.single_le_sum (f := fun i => auxDef_11675 M c n i * auxDef_11675 M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  have h2 := Int.le_self_sq |auxDef_11675 M c n j|
  rw [sq_abs, sq] at h2
  exact h2.trans h1

private theorem aux_le_lem_8299 (hM : 0 < M) (c : aux_sym_10374 g M) (B : ℕ) :
    {n : Fin g → ℤ | aux_sym_5547 (auxDef_4142 M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : aux_sym_5547 (auxDef_4142 M c n) ≤ B := hn
  have hj : ∀ j, |auxDef_11675 M c n j| ≤ B := fun j => (aux_le_lem_8455 c n j).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := abs_le.1 (hj j)
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    simp only [auxDef_11675] at h
    rcases le_or_gt 0 (n j) with aux_sym_1930 | aux_sym_1930
    · nlinarith [mul_le_mul_of_nonneg_right hM1 aux_sym_1930]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 aux_sym_1930.le]

private theorem complex_of_multiset_lem_6 (hM : 0 < M) (s : Multiset (Fin g)) (c : aux_sym_10374 g M)
    (n : Fin g → ℤ) (x : optionDef_95 g → ℂ) :
    auxDef_13010 s M c n * complexDef_264 M 0 (auxDef_4142 M c n) x =
      auxDef_3497 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        aux_sym_8395 (matrixDef_67 x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := complex_eq_lem_713 hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (auxDef_4142 M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [auxDef_4142, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, auxDef_11675 M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [auxDef_13010, sumDef_139, complexDef_264, aux_sym_8395, matrixDef_67, sum_eq_of_complex_lem_82, pow_zero, one_mul,
    Complex.exp_add, auxDef_11426, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

private theorem norm_of_multiset_lem (hM : 0 < M) (s : Multiset (Fin g)) (c : aux_sym_10374 g M) (x : aux_sym_1936 g) :
    HasSum (fun n => auxDef_13010 s M c n * complexDef_264 M 0 (auxDef_4142 M c n) x.1) ((multisetDef_2 s M c).1 x) ∧
      Summable fun n => ‖auxDef_13010 s M c n * complexDef_264 M 0 (auxDef_4142 M c n) x.1‖ := by
  have hs := norm_of_matrix_complex_lem_3 s (τ := matrixDef_67 x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [complex_of_multiset_lem_6 hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem finset_sum_eq_of_multiset_lem (hM : 0 < M) (s : Multiset (Fin g)) (c : aux_sym_10374 g M)
    (m : auxDef_8359 g → ℤ) : ∃ S : Finset (Fin g → ℤ), (∀ n ∈ S, auxDef_4142 M c n = m) ∧
      measureIntegralLinearMapDef M 0 m (multisetDef_2 s M c) = ∑ n ∈ S, auxDef_13010 s M c n := by
  classical
  have hfin : ∀ D B : ℕ,
      {n : Fin g → ℤ | (fun _ => 0) n ≤ D ∧ aux_sym_5547 (auxDef_4142 M c n) ≤ B}.Finite := fun D B => by
    simp only [zero_le, true_and]
    exact aux_le_lem_8299 hM c B
  rw [sum_eq_of_complex_norm_lem hM (d := fun _ => 0) (aux_lem_21266 M c) hfin
    (norm_of_multiset_lem hM s c) 0 m]
  refine ⟨(aux_le_lem_8299 hM c (aux_sym_5547 m).toNat).toFinset.filter fun n => auxDef_4142 M c n = m,
    fun n hn => (Finset.mem_filter.1 hn).2, ?_⟩
  rw [tsum_eq_sum (s := (aux_le_lem_8299 hM c (aux_sym_5547 m).toNat).toFinset) fun n hn => ?_,
    Finset.sum_filter]
  · simp
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    split_ifs with h
    · rw [h.2] at hn
      exact absurd (Int.self_le_toNat _) hn
    · rfl

private theorem eq_of_multiset_lem_6 (j : Fin g) (s : Multiset (Fin g)) (c : aux_sym_10374 g M) (n : Fin g → ℤ) :
    auxDef_11607 (j ::ₘ s) M c n = auxDef_11675 M c n j * auxDef_11607 s M c n := by
  simp [auxDef_11607]

private theorem complex_card_eq_lem_7 (hM : 0 < M) (s : Multiset (Fin g)) (c : aux_sym_10374 g M)
    (n : Fin g → ℤ) :
    (M : ℂ) ^ Multiset.card s * auxDef_3497 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) = auxDef_11607 s M c n := by
  induction s using Multiset.induction_on with
  | empty => simp [auxDef_3497, auxDef_11607]
  | cons j s ih =>
    rw [complex_eq_of_multiset_lem_3, Multiset.card_cons, pow_succ, eq_of_multiset_lem_6, Int.cast_mul, ← ih, complex_eq_lem_713 hM]
    ring

private theorem card_multiset_le_lem_3 (s : Multiset (Fin g)) (c : aux_sym_10374 g M) (n : Fin g → ℤ) {T : ℕ}
    (hT : ∀ j, |auxDef_11675 M c n j| ≤ T) : |auxDef_11607 s M c n| ≤ (T : ℤ) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [auxDef_11607]
  | cons j s ih =>
    rw [eq_of_multiset_lem_6, abs_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hT j) ih (abs_nonneg _) (Int.natCast_nonneg T)

private theorem card_le_of_finset_lem_61 (hM : 0 < M) (c : aux_sym_10374 g M) (m : auxDef_8359 g → ℤ)
    (S : Finset (Fin g → ℤ)) (hS : ∀ n ∈ S, auxDef_4142 M c n = m) : S.card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ auxDef_11675 M c n j))
    (s := S) (t := (Finset.univ : Finset (Fin g → Bool))) (fun _ _ => by simp) ?_
  · simpa using h
  · intro n hn n' hn' he
    funext j
    have h1 : auxDef_11675 M c n j * auxDef_11675 M c n j = auxDef_11675 M c n' j * auxDef_11675 M c n' j := by
      have := congrFun ((hS n hn).trans (hS n' hn').symm) (auxDef_12882 j)
      simpa [auxDef_4142, auxDef_12882] using this
    have h2 := congrFun he j
    simp only [decide_eq_decide] at h2
    have h3 : auxDef_11675 M c n j = auxDef_11675 M c n' j := by
      rcases mul_self_eq_mul_self_iff.1 h1 with h | h
      · exact h
      · by_cases ha : 0 ≤ auxDef_11675 M c n j
        · have hb := h2.1 ha
          omega
        · have hb : ¬ 0 ≤ auxDef_11675 M c n' j := fun hb => ha (h2.2 hb)
          omega
    simp only [auxDef_11675] at h3
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem aux_eq_lem_8266 (hM : 0 < M) : auxDef_11426 M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [auxDef_11426, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  field_simp

private theorem aux_eq_lem_726 (hM : 0 < M) (e : ℤ) :
    auxDef_11426 M ^ e = auxDef_11426 M ^ (e % ((8 * M ^ 2 : ℕ) : ℤ)).toNat := by
  have h0 : auxDef_11426 M ≠ 0 := Complex.exp_ne_zero _
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  conv_lhs => rw [← Int.emod_add_mul_ediv e ((8 * M ^ 2 : ℕ) : ℤ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, aux_eq_lem_8266 hM, _root_.one_zpow, mul_one, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hK.ne')]

private theorem complex_card_lem_10 (hM : 0 < M) (s : Multiset (Fin g)) (c : aux_sym_10374 g M) :
    AuxNs3100 M 0 (2 ^ g) (Multiset.card s) (((M : ℂ) ^ Multiset.card s) • multisetDef_2 s M c) := by
  classical
  refine ⟨(AuxNs3064.mono le_top (of_multiset_lem_3 hM s c)).smul (Subfield.mem_top _),
    ⟨fun τ => (M : ℂ) ^ Multiset.card s * matrixComplexMultisetDef_6 s M τ 0 c, fun x => by rw [pow_zero, one_mul]; rfl⟩,
    fun m => ?_⟩
  obtain ⟨S, hS, hcoeff⟩ := finset_sum_eq_of_multiset_lem hM s c m
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  let k : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n =>
    ⟨(sumDef_139 M c n % ((8 * M ^ 2 : ℕ) : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos (sumDef_139 M c n) hK
      have h2 := Int.emod_nonneg (sumDef_139 M c n) hK.ne'
      omega⟩
  refine ⟨fun j => ∑ n ∈ S, if k n = j then auxDef_11607 s M c n else 0, ?_, ?_⟩
  · rw [map_smul, hcoeff, smul_eq_mul, Finset.mul_sum]
    simp only [Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [auxDef_13010, ← mul_assoc, complex_card_eq_lem_7 hM, aux_eq_lem_726 hM]
  · have hT : ∀ n ∈ S, |auxDef_11607 s M c n| ≤ (((aux_sym_5547 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s :=
      fun n hn => card_multiset_le_lem_3 s c n fun j => (aux_le_lem_8455 c n j).trans (by
        rw [hS n hn]
        push_cast
        linarith [Int.self_le_toNat (aux_sym_5547 m)])
    have hcard := card_le_of_finset_lem_61 hM c m S hS
    calc ∑ j, |∑ n ∈ S, if k n = j then auxDef_11607 s M c n else 0|
        ≤ ∑ j, ∑ n ∈ S, |if k n = j then auxDef_11607 s M c n else 0| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |auxDef_11607 s M c n| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [apply_ite abs, abs_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ ≤ ∑ n ∈ S, (((aux_sym_5547 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := Finset.sum_le_sum hT
      _ = (S.card : ℤ) * (((aux_sym_5547 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ g : ℕ) : ℤ) * (((aux_sym_5547 m).toNat : ℤ) + 1) ^ Multiset.card s := by
          push_cast
          gcongr
          exact_mod_cast hcard

private theorem card_eq_lem_98 (g : ℕ) : Fintype.card (auxDef_8359 g) = auxDef_13695 g := by
  unfold auxDef_13695
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private def multisetDef_3 : optionDef_95 g → Multiset (Fin g) := fun t => t.elim 0 fun p => p.1.1 ::ₘ p.1.2 ::ₘ 0

private def complexCardMultisetDef (M : ℕ) (f : Frame g M) (s t : optionDef_95 g) : aux_sym_765 g :=
  ((M : ℂ) ^ Multiset.card (multisetDef_3 t)) • multisetDef_2 (multisetDef_3 t) M (f s)

private theorem complex_card_lem_9 (hM : 0 < M) (c : aux_sym_10374 g M) (t : optionDef_95 g) :
    aux_sym_5167.AuxStruct51.AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (aux_sym_3115 M c) =
      (t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • auxDef_13853 g) *
        ((M : ℂ) ^ Multiset.card (multisetDef_3 t)) • multisetDef_2 (multisetDef_3 t) M c := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [aux_sym_3115, Derivation.leibniz, aux_eq_lem_4599]
  cases t with
  | none =>
    simp [eq_zero_of_multiset_lem_3, multisetDef_3]
  | some p =>
    have hc : Multiset.card (p.1.1 ::ₘ p.1.2 ::ₘ (0 : Multiset (Fin g))) = 2 := by simp
    simp only [complex_of_multiset_lem, multisetDef_3, Option.elim_some, hc, reduceCtorEq, ↓reduceIte,
      smul_zero, add_zero]
    rw [smul_eq_mul, mul_smul_comm, smul_mul_smul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hM')]

private theorem matrix_det_eq_lem_25 (hM : 0 < M) (f : Frame g M) :
    ((M : ℂ) ^ (2 * auxDef_13695 g)) • auxDef_10476 M f = auxDef_13853 g ^ auxDef_1891 g * (Matrix.of (complexCardMultisetDef M f)).det := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hn := card_eq_lem_98 g
  have hk : auxDef_1891 g = auxDef_13695 g + (2 * g + 3) := by
    simp only [auxDef_1891]
    ring
  have hA : (Matrix.of fun s t : optionDef_95 g =>
      aux_sym_5167.AuxStruct51.AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (aux_sym_3115 M (f s))) =
      Matrix.of fun s t => (fun t : optionDef_95 g => t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • auxDef_13853 g) t *
        Matrix.of (complexCardMultisetDef M f) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, complex_card_lem_9 hM]
    rfl
  have aux_sym_5952 : aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_343 (fun s => aux_sym_3115 M (f s)) =
      ((2 * Real.pi * I / (M : ℂ) ^ 2) • auxDef_13853 g) ^ auxDef_13695 g * (Matrix.of (complexCardMultisetDef M f)).det := by
    rw [aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_343, hA, det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, hn]
  have hs : (M : ℂ) ^ (2 * auxDef_13695 g) * ((2 * Real.pi * I) ^ auxDef_13695 g)⁻¹ * (2 * Real.pi * I / (M : ℂ) ^ 2) ^ auxDef_13695 g
      = 1 := by
    rw [div_pow, ← pow_mul]
    field_simp [Complex.two_pi_I_ne_zero]
  have key : algebraMap ℂ (aux_sym_765 g) ((M : ℂ) ^ (2 * auxDef_13695 g)) *
      algebraMap ℂ (aux_sym_765 g) ((2 * Real.pi * I) ^ auxDef_13695 g)⁻¹ *
      algebraMap ℂ (aux_sym_765 g) (2 * Real.pi * I / (M : ℂ) ^ 2) ^ auxDef_13695 g = 1 := by
    rw [← map_pow, ← map_mul, ← map_mul, hs, map_one]
  rw [auxDef_10476, cardDef_99, aux_sym_5952, hn, hk]
  simp only [Algebra.smul_def]
  linear_combination (auxDef_13853 g ^ (auxDef_13695 g + (2 * g + 3)) * (Matrix.of (complexCardMultisetDef M f)).det) * key

theorem complex_lem_125 (hM : 0 < M) (f : Frame g M) :
    AuxNs3100 M (auxDef_1891 g) (auxDef_6591 g) (auxDef_4773 g) (((M : ℂ) ^ (2 * auxDef_13695 g)) • auxDef_10476 M f) := by
  classical
  rw [matrix_det_eq_lem_25 hM f]
  have hn := card_eq_lem_98 g
  have hE : ∀ s t, AuxNs3100 M 0 (2 ^ g) 2 (complexCardMultisetDef M f s t) := fun s t =>
    (complex_card_lem_10 hM (multisetDef_3 t) (f s)).mono le_rfl (by cases t <;> simp [multisetDef_3])
  have hP : ∀ σ : Equiv.Perm (optionDef_95 g), AuxNs3100 M 0 ((2 ^ auxDef_13695 g * 2 ^ g) ^ (auxDef_13695 g + 1))
      ((auxDef_13695 g + 1) * (2 + auxDef_13695 g)) (∏ i, Matrix.of (complexCardMultisetDef M f) (σ i) i) := fun σ => by
    have h := card_sum_mem_of_finset_lem_10 hM Finset.univ (fun _ => 0) (fun _ => 2 ^ g) (fun _ => 2)
      (fun i => Matrix.of (complexCardMultisetDef M f) (σ i) i) fun i _ => hE _ _
    convert h using 2 <;> simp [Finset.card_univ, Fintype.card_option, hn]
  have hD : AuxNs3100 M 0 ((auxDef_13695 g + 1).factorial * (2 ^ auxDef_13695 g * 2 ^ g) ^ (auxDef_13695 g + 1))
      ((auxDef_13695 g + 1) * (2 + auxDef_13695 g)) (Matrix.of (complexCardMultisetDef M f)).det := by
    rw [Matrix.det_apply]
    have h := sum_mem_of_finset_lem_4 Finset.univ (fun _ => (2 ^ auxDef_13695 g * 2 ^ g) ^ (auxDef_13695 g + 1))
      (fun σ : Equiv.Perm (optionDef_95 g) => Equiv.Perm.sign σ • ∏ i, Matrix.of (complexCardMultisetDef M f) (σ i) i)
      fun σ _ => by
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
        simpa [Int.units_natAbs] using (hP σ).aux_sym_128 (Equiv.Perm.sign σ : ℤ)
    convert h using 2
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_option, hn]
  have h := ((aux_lem_18897 (g := g) hM).pow hM (auxDef_1891 g)).mul hM hD
  rw [hn, show 1 * auxDef_1891 g + 0 = auxDef_1891 g by ring] at h
  refine h.mono ?_ ?_
  · have h1 : 2 ^ auxDef_13695 g * (2 ^ auxDef_13695 g * 1) ^ auxDef_1891 g *
        ((auxDef_13695 g + 1).factorial * (2 ^ auxDef_13695 g * 2 ^ g) ^ (auxDef_13695 g + 1)) =
        (auxDef_13695 g + 1).factorial * 2 ^ (auxDef_13695 g + auxDef_13695 g * auxDef_1891 g + (auxDef_13695 g + g) * (auxDef_13695 g + 1)) := by
      ring
    rw [h1, auxDef_6591]
    gcongr
    nlinarith [Nat.zero_le (auxDef_13695 g * auxDef_1891 g), Nat.zero_le (g * auxDef_1891 g), Nat.zero_le (auxDef_13695 g * g),
      Nat.zero_le (auxDef_13695 g * auxDef_13695 g)]
  · rw [auxDef_4773]
    nlinarith [Nat.zero_le (auxDef_13695 g * auxDef_1891 g), Nat.zero_le (auxDef_13695 g * auxDef_13695 g)]

end aux_sym_5167.aux_sym_6953.AuxNs110
