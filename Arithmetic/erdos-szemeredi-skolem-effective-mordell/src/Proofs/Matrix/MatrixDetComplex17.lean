module
public import Proofs.Matrix.MatrixSubfieldComplex2
public import Proofs.IntermediateField.IntermediateFieldMatrixRingHomMem
public import Proofs.Matrix.MatrixComplexDerivEq
public import Proofs.MvPolynomial.MvpolyMatrixZmod

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs110

open Matrix Complex

variable {g M : ℕ}

private def aux_sym_1000 (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def auxDef_10944 (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) (p : auxDef_8359 g) : ℤ :=
  aux_sym_1000 M c n p.1.1 * aux_sym_1000 M c n p.1.2

private def complexMultisetSumDef (s : Multiset (Fin g)) (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) : ℂ :=
  auxDef_3497 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    auxDef_11426 M ^ (8 * ∑ j, aux_sym_1000 M c n j * ((c.2 j : ℕ) : ℤ))

private theorem card_eq_lem_98 (g : ℕ) : Fintype.card (auxDef_8359 g) = auxDef_13695 g := by
  rw [auxDef_13695, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem complex_eq_lem_671 (hM : 0 < M) (c : aux_sym_10374 g M) (n : Fin g → ℤ) (j : Fin g) :
    (aux_sym_1000 M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [aux_sym_1000]
  push_cast
  field_simp

private theorem aux_lem_22814 (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) :
    AuxNs2141 (auxDef_10944 M c n) := by
  intro p
  simp only [auxDef_10944, auxDef_12882, abs_mul]
  have h := two_mul_le_add_sq |aux_sym_1000 M c n p.1.1| |aux_sym_1000 M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem aux_eq_lem_13325 (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) (j : Fin g) :
    auxDef_10944 M c n (auxDef_12882 j) = aux_sym_1000 M c n j * aux_sym_1000 M c n j :=
  rfl

private theorem aux_le_lem_8840 (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) (j : Fin g) :
    aux_sym_1000 M c n j * aux_sym_1000 M c n j ≤ aux_sym_5547 (auxDef_10944 M c n) :=
  Finset.single_le_sum (f := fun i => aux_sym_1000 M c n i * aux_sym_1000 M c n i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)

private theorem aux_le_lem_10272 (hM : 0 < M) (c : aux_sym_10374 g M) (B : ℕ) :
    {n : Fin g → ℤ | aux_sym_5547 (auxDef_10944 M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : aux_sym_5547 (auxDef_10944 M c n) ≤ B := hn
  have hj : ∀ j, aux_sym_1000 M c n j * aux_sym_1000 M c n j ≤ B := fun j =>
    (aux_le_lem_8840 M c n j).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := hj j
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    have h1 := Int.le_self_sq (aux_sym_1000 M c n j)
    have h2 := Int.le_self_sq (-aux_sym_1000 M c n j)
    simp only [aux_sym_1000] at h h1 h2
    rcases le_or_gt 0 (n j) with aux_sym_1930 | aux_sym_1930
    · nlinarith [mul_le_mul_of_nonneg_right hM1 aux_sym_1930]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 aux_sym_1930.le]

private theorem complex_of_multiset_lem_7 (hM : 0 < M) (s : Multiset (Fin g)) (c : aux_sym_10374 g M)
    (n : Fin g → ℤ) (x : optionDef_95 g → ℂ) :
    complexMultisetSumDef s M c n * complexDef_264 M 0 (auxDef_10944 M c n) x =
      auxDef_3497 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        aux_sym_8395 (matrixDef_67 x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := complex_eq_lem_671 hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (auxDef_10944 M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [auxDef_10944, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, aux_sym_1000 M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [complexMultisetSumDef, complexDef_264, aux_sym_8395, matrixDef_67, sum_eq_of_complex_lem_82, pow_zero, one_mul,
    Complex.exp_add, auxDef_11426, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

private theorem norm_of_multiset_lem (hM : 0 < M) (s : Multiset (Fin g)) (c : aux_sym_10374 g M)
    (x : aux_sym_1936 g) :
    HasSum (fun n => complexMultisetSumDef s M c n * complexDef_264 M 0 (auxDef_10944 M c n) x.1) ((multisetDef_2 s M c).1 x) ∧
      Summable fun n => ‖complexMultisetSumDef s M c n * complexDef_264 M 0 (auxDef_10944 M c n) x.1‖ := by
  have hs := norm_of_matrix_complex_lem_3 s (τ := matrixDef_67 x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [complex_of_multiset_lem_7 hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem aux_eq_lem_726 (hM : 0 < M) (e : ℤ) :
    auxDef_11426 M ^ e = auxDef_11426 M ^ (e % (8 * M ^ 2 : ℕ)).toNat := by
  have h1 : auxDef_11426 M ^ (8 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [auxDef_11426, ← Complex.exp_nat_mul]
    have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
      push_cast
      field_simp
    rw [h, Complex.exp_two_pi_mul_I]
  have h0 : auxDef_11426 M ≠ 0 := Complex.exp_ne_zero _
  have hN : ((8 * M ^ 2 : ℕ) : ℤ) ≠ 0 := by positivity
  have hk : (((e % (8 * M ^ 2 : ℕ)).toNat : ℕ) : ℤ) = e % (8 * M ^ 2 : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN)
  conv_lhs => rw [← Int.emod_add_mul_ediv e (8 * M ^ 2 : ℕ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, h1, _root_.one_zpow, mul_one]
  conv_lhs => rw [← hk, zpow_natCast]

private theorem aux_eq_lem_10736 {s s' : ℤ} (h : s * s = s' * s') (hs : 0 ≤ s ↔ 0 ≤ s') : s = s' := by
  rcases mul_self_eq_mul_self_iff.1 h with h | h
  · exact h
  · rcases le_or_gt 0 s with h0 | h0
    · have := hs.1 h0
      omega
    · have h1 : s' < 0 := by
        by_contra h1
        exact absurd (hs.2 (not_lt.1 h1)) (not_le.2 h0)
      omega

private theorem card_le_of_finset_lem_47 (hM : 0 < M) (c : aux_sym_10374 g M) (S : Finset (Fin g → ℤ))
    (m : auxDef_8359 g → ℤ) : (S.filter fun n => auxDef_10944 M c n = m).card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ aux_sym_1000 M c n j))
    (s := S.filter fun n => auxDef_10944 M c n = m) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa using h
  · intro n hn n' hn' hsg
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn')).2
    funext j
    have hsq : aux_sym_1000 M c n j * aux_sym_1000 M c n j = aux_sym_1000 M c n' j * aux_sym_1000 M c n' j := by
      rw [← aux_eq_lem_13325, ← aux_eq_lem_13325, h1, h2]
    have hs := congrFun hsg j
    simp only [decide_eq_decide] at hs
    have hs' := aux_eq_lem_10736 hsq hs
    simp only [aux_sym_1000] at hs'
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem of_complex_norm_lem_3 (hM : 0 < M) (c : aux_sym_10374 g M) {d K E : ℕ} {F : aux_sym_765 g}
    (a : (Fin g → ℤ) → ℂ) (w e : (Fin g → ℤ) → ℤ) (ha : ∀ n, a n = (w n : ℂ) * auxDef_11426 M ^ e n)
    (hw : ∀ n, |w n| ≤ K * ((aux_sym_5547 (auxDef_10944 M c n)).toNat + 1) ^ E)
    (hF : ∀ x : aux_sym_1936 g, HasSum (fun n => a n * complexDef_264 M d (auxDef_10944 M c n) x.1) (F.1 x) ∧
      Summable fun n => ‖a n * complexDef_264 M d (auxDef_10944 M c n) x.1‖)
    (hd : AuxNs6355 d F) : AuxNs3100 M d (2 ^ g * K) E F := by
  classical
  have hm := aux_lem_22814 M c
  have hfin : ∀ D B : ℕ, {n | (fun _ => d) n ≤ D ∧ aux_sym_5547 (auxDef_10944 M c n) ≤ B}.Finite :=
    fun D B => (aux_le_lem_10272 hM c B).subset fun n hn => hn.2
  refine ⟨⟨Fin g → ℤ, fun _ => d, auxDef_10944 M c, a, fun _ => trivial, hm, hfin, hF⟩, hd, fun m => ?_⟩
  rw [sum_eq_of_complex_norm_lem (d := fun _ => d) hM hm hfin hF]
  set S := (aux_le_lem_10272 hM c (aux_sym_5547 m).toNat).toFinset.filter
    (fun n => auxDef_10944 M c n = m) with hS
  have hsum : (∑' n, if d = d ∧ auxDef_10944 M c n = m then a n else 0) = ∑ n ∈ S, a n := by
    rw [tsum_eq_sum (s := S) ?_]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [ite_eq_left_iff]
      exact fun h => absurd ⟨rfl, (Finset.mem_filter.1 hn).2⟩ h
    · intro n hn
      rw [ite_eq_right_iff]
      rintro ⟨-, h⟩
      refine absurd ?_ hn
      refine Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ?_, h⟩
      show aux_sym_5547 (auxDef_10944 M c n) ≤ _
      rw [h]
      exact Int.self_le_toNat _
  have hr : ∀ n, (e n % (8 * M ^ 2 : ℕ)).toNat < 8 * M ^ 2 := by
    intro n
    have hpos : 0 < 8 * M ^ 2 := by positivity
    generalize 8 * M ^ 2 = N at hpos ⊢
    have h0 : (0 : ℤ) < N := by exact_mod_cast hpos
    have := Int.emod_lt_of_pos (e n) h0
    have := Int.emod_nonneg (e n) h0.ne'
    omega
  let r : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n => ⟨(e n % (8 * M ^ 2 : ℕ)).toNat, hr n⟩
  refine ⟨fun j => ∑ n ∈ S with r n = j, w n, ?_, ?_⟩
  · rw [hsum]
    have hj : ∀ j : Fin (8 * M ^ 2), ((∑ n ∈ S with r n = j, w n : ℤ) : ℂ) * auxDef_11426 M ^ (j : ℕ) =
        ∑ n ∈ S with r n = j, (w n : ℂ) * auxDef_11426 M ^ (r n : ℕ) := by
      intro j
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.1 hn).2]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_fiberwise]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ha, aux_eq_lem_726 hM]
  · have hcard := card_le_of_finset_lem_47 hM c
      (aux_le_lem_10272 hM c (aux_sym_5547 m).toNat).toFinset m
    rw [← hS] at hcard
    calc ∑ j, |∑ n ∈ S with r n = j, w n| ≤ ∑ j, ∑ n ∈ S with r n = j, |w n| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |w n| := Finset.sum_fiberwise S r _
      _ ≤ ∑ n ∈ S, (K * ((aux_sym_5547 m).toNat + 1) ^ E : ℤ) := Finset.sum_le_sum fun n hn => by
          have h := hw n
          rwa [(Finset.mem_filter.1 hn).2] at h
      _ = S.card * (K * ((aux_sym_5547 m).toNat + 1) ^ E : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ g * (K * ((aux_sym_5547 m).toNat + 1) ^ E : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard
      _ = _ := by push_cast; ring

private theorem aux_le_lem_3541 (c : aux_sym_10374 g M) (n : Fin g → ℤ) (j : Fin g) :
    |aux_sym_1000 M c n j| ≤ ((aux_sym_5547 (auxDef_10944 M c n)).toNat : ℤ) + 1 := by
  have h1 := aux_le_lem_8840 M c n j
  have h2 := Int.self_le_toNat (aux_sym_5547 (auxDef_10944 M c n))
  have h3 : |aux_sym_1000 M c n j| ≤ aux_sym_1000 M c n j * aux_sym_1000 M c n j := by
    rw [← abs_mul_abs_self]
    rcases (abs_nonneg (aux_sym_1000 M c n j)).eq_or_lt with h | h
    · rw [← h]
      simp
    · nlinarith
  linarith

private theorem complex_lem_279 (hM : 0 < M) (c : aux_sym_10374 g M) (j : Fin g) :
    AuxNs3100 M 0 (2 ^ g * 1) 1 ((M : ℂ) • multisetDef_2 {j} M c) := by
  refine of_complex_norm_lem_3 hM c (fun n => (M : ℂ) * complexMultisetSumDef {j} M c n) (fun n => aux_sym_1000 M c n j)
    (fun n => 8 * ∑ i, aux_sym_1000 M c n i * ((c.2 i : ℕ) : ℤ)) (fun n => ?_) (fun n => ?_) (fun x => ?_) ?_
  · simp only [complexMultisetSumDef, auxDef_3497, Multiset.map_singleton, Multiset.prod_singleton]
    rw [complex_eq_lem_671 hM]
    ring
  · simpa using aux_le_lem_3541 c n j
  · obtain ⟨h1, h2⟩ := norm_of_multiset_lem hM {j} c x
    have aux_sym_6589 : ((M : ℂ) • multisetDef_2 {j} M c).1 x = M * (multisetDef_2 {j} M c).1 x := rfl
    refine ⟨?_, ?_⟩
    · rw [aux_sym_6589]
      simpa only [mul_assoc] using h1.mul_left (M : ℂ)
    · simpa only [mul_assoc, norm_mul] using h2.mul_left ‖(M : ℂ)‖
  · refine ⟨fun τ => (M : ℂ) * matrixComplexMultisetDef_6 {j} M τ 0 c, fun x => ?_⟩
    rw [pow_zero, one_mul]
    rfl

theorem aux_lem_7867 (hM : 0 < M) (c : aux_sym_10374 g M) : AuxNs3100 M 1 (2 ^ g) 0 (aux_sym_3115 M c) := by
  have h := of_complex_norm_lem_3 (d := 1) (K := 1) (E := 0) (F := aux_sym_3115 M c) hM c (complexMultisetSumDef 0 M c)
    (fun _ => 1) (fun n => 8 * ∑ j, aux_sym_1000 M c n j * ((c.2 j : ℕ) : ℤ))
    (fun n => by simp [complexMultisetSumDef, auxDef_3497]) (fun n => by simp) (fun x => ?_)
    (aux_lem_8698 M c)
  · simpa using h
  · obtain ⟨h1, h2⟩ := norm_of_multiset_lem hM 0 c x
    have aux_sym_6589 : (aux_sym_3115 M c).1 x = x.1 none * (multisetDef_2 0 M c).1 x := rfl
    have ht : ∀ n, complexMultisetSumDef 0 M c n * complexDef_264 M 1 (auxDef_10944 M c n) x.1 =
        x.1 none * (complexMultisetSumDef 0 M c n * complexDef_264 M 0 (auxDef_10944 M c n) x.1) := fun n => by
      simp only [complexDef_264, pow_one, pow_zero]
      ring
    refine ⟨?_, (h2.mul_left ‖x.1 none‖).congr fun n => by rw [ht]; exact (norm_mul _ _).symm⟩
    rw [aux_sym_6589]
    convert h1.mul_left (x.1 none) using 1
    funext n
    exact ht n

theorem complex_lem_151 (hM : 0 < M) (E : Fin g → aux_sym_10374 g M) :
    AuxNs3100 M (g + 2) (auxDef_7509 g) (auxDef_9154 g) (((M : ℂ) ^ g) • matrixDetDef_33 M E) := by
  classical
  set A : Matrix (Fin g) (Fin g) (aux_sym_765 g) := Matrix.of fun i j => multisetDef_2 {j} M (E i) with hA
  have heq : ((M : ℂ) ^ g) • matrixDetDef_33 M E = auxDef_13853 g ^ (g + 2) * ((M : ℂ) • A).det := by
    rw [Matrix.det_smul_of_tower, Fintype.card_fin, mul_smul_comm]
    rfl
  have aux_sym_6395 : AuxNs3100 M 0 (g.factorial * (2 ^ auxDef_13695 g * (2 ^ g * 1)) ^ g) (g * (1 + auxDef_13695 g))
      ((M : ℂ) • A).det := by
    rw [Matrix.det_apply]
    have h := sum_mem_of_finset_lem_4 (M := M) (s := (Finset.univ : Finset (Equiv.Perm (Fin g)))) (d := 0)
      (E := g * (1 + auxDef_13695 g)) (H := fun _ => (2 ^ auxDef_13695 g * (2 ^ g * 1)) ^ g)
      (F := fun σ => Equiv.Perm.sign σ • ∏ i, ((M : ℂ) • A) (σ i) i) (hF := fun σ _ => ?_)
    · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using h
    · have hp := card_sum_mem_of_finset_lem_10 hM (Finset.univ : Finset (Fin g)) (fun _ => 0) (fun _ => 2 ^ g * 1) (fun _ => 1)
        (fun i => ((M : ℂ) • A) (σ i) i) fun i _ => complex_lem_279 hM (E (σ i)) i
      simp only [Finset.sum_const_zero, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, card_eq_lem_98] at hp
      have hz := hp.aux_sym_128 (Equiv.Perm.sign σ : ℤ)
      rw [Int.units_natAbs, one_mul, Int.cast_smul_eq_zsmul, ← Units.smul_def] at hz
      exact hz
  have aux_sym_8200 := ((aux_lem_18897 (g := g) hM).pow hM (g + 2)).mul hM aux_sym_6395
  rw [card_eq_lem_98] at aux_sym_8200
  have hd : 1 * (g + 2) + 0 = g + 2 := by ring
  rw [hd] at aux_sym_8200
  rw [heq]
  refine aux_sym_8200.mono ?_ ?_
  · rw [auxDef_7509]
    have h1 : 2 ^ auxDef_13695 g * (2 ^ auxDef_13695 g * 1) ^ (g + 2) * (g.factorial * (2 ^ auxDef_13695 g * (2 ^ g * 1)) ^ g) =
        g.factorial * 2 ^ (auxDef_13695 g + auxDef_13695 g * (g + 2) + (auxDef_13695 g + g) * g) := by
      ring
    rw [h1]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (g * g)]))
  · rw [auxDef_9154]
    nlinarith [Nat.zero_le (g * auxDef_13695 g)]

end aux_sym_5167.aux_sym_6953.AuxNs110
