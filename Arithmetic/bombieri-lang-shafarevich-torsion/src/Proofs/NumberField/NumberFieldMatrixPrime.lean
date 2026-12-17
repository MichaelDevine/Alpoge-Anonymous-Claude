import Proofs.NumberField.NumberFieldMatrixFinrank3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 NumberField

variable {A : AuxStruct6} {ℓ : Nat.Primes}

private def matrixDef_359 (A : AuxStruct6) (ℓ : Nat.Primes) (a : A.AuxStruct4) (i : ℕ) : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.aux_sym_68 ℓ).T.o

private theorem le_of_matrix_lem_63 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.AuxStruct4) {S S' : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem aux_le_lem_3776 (S : A.M.Sub Unit) : A.B.aux_sym_2528 ℓ S ≤ (A.aux_sym_68 ℓ).T.o := by
  rw [A.B.fld_2772, ← (A.aux_sym_68 ℓ).aux_eq_lem_9487]
  exact (A.aux_sym_68 ℓ).aux_sym_2528.mono le_top

private theorem aux_lem_31078 (b c : A.AuxStruct4) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit => b * c := by
  ext
  simp [Matrix.mul_apply]

private theorem matrix_eq_lem_13 (c : A.AuxStruct4) :
    aux_sym_137 (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [aux_sym_137]

private theorem aux_le_lem_3428 (c : A.AuxStruct4) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.aux_sym_2528 ℓ S) ≤ A.B.aux_sym_2528 ℓ S := by
  refine (A.B.matrix_fld_13 ℓ _ S).trans ((A.B.aux_sym_2528 ℓ).mono ?_)
  rw [matrix_eq_lem_13]
  exact (AuxStruct26.Sub.aux_le_lem_6595 _ _ S).trans_eq (AuxStruct26.Sub.aux_lem_78 S)

private theorem aux_le_lem_8028 (c : A.AuxStruct4) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.aux_sym_68 ℓ).T.o ≤ (A.aux_sym_68 ℓ).T.o := by
  have h := aux_le_lem_3428 (ℓ := ℓ) c ⊤
  rwa [A.B.fld_2772, (A.aux_sym_68 ℓ).aux_eq_lem_9487] at h

private theorem aux_le_lem_4603 (a : A.AuxStruct4) {i j : ℕ} (h : i ≤ j) : matrixDef_359 A ℓ a j ≤ matrixDef_359 A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [matrixDef_359, matrixDef_359, pow_add, ← aux_lem_31078, A.B.op_mul]
  exact le_of_matrix_lem_63 _ (aux_le_lem_8028 _)

private theorem aux_le_lem_2658 (a : A.AuxStruct4) {Z : ℕ → A.M.Sub Unit} (aux_sym_5944 : Monotone Z) {i r : ℕ} (hi : i < r) :
    matrixFinsetDef_7 A ℓ a Z r ≤ A.B.aux_sym_2528 ℓ (Z i) ⊔ matrixDef_359 A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (aux_le_lem_4603 a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((aux_le_lem_3428 _ _).trans ((A.B.aux_sym_2528 ℓ).mono (aux_sym_5944 hj)))
  · exact le_sup_of_le_right ((le_of_matrix_lem_63 _ (aux_le_lem_3776 _)).trans (aux_le_lem_4603 a hj))

private theorem norm_eq_lem_144 (a : A.AuxStruct4) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]

private theorem norm_ennreal_lem (a : A.AuxStruct4) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ S ⊓ matrixDef_359 A ℓ a i) (matrixDef_359 A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * aux_sym_3844.aux_sym_6360 S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * aux_sym_3844.aux_sym_6360 S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.aux_sym_10455)) (aux_sym_3844.aux_le_lem_9167 S)
  have scalar : ∀ n : ℕ, (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ S) (matrixDef_359 A ℓ a n) = ENNReal.ofReal (n * c) := by
    intro n
    rw [matrixDef_359, A.B.fld_1415 ℓ (a ^ n) S (pow_ne_zero n ha), norm_eq_lem_144 a n]
    simp only [c, AuxStruct6.dim]
    ring_nf
  have hle : matrixDef_359 A ℓ a (i + 1) ≤ matrixDef_359 A ℓ a i := aux_le_lem_4603 a (Nat.le_succ i)
  have key := (A.aux_sym_68 ℓ).T.rel_add (A := A.B.aux_sym_2528 ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.aux_sym_2528 ℓ S ⊓ matrixDef_359 A ℓ a i ⊓ matrixDef_359 A ℓ a (i + 1) =
      A.B.aux_sym_2528 ℓ S ⊓ matrixDef_359 A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.aux_sym_68 ℓ).T.fld_2898, (A.aux_sym_68 ℓ).T.fld_2898, ← e, (A.aux_sym_68 ℓ).T.fld_2898, scalar, scalar, Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem norm_ennreal_le_lem_5 (a : A.AuxStruct4) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (aux_sym_3844.aux_sym_6360 U - aux_sym_3844.aux_sym_6360 (Z i)) 0) ≤
      (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U ⊓ matrixDef_359 A ℓ a i)
        (A.B.aux_sym_2528 ℓ (Z i) ⊔ matrixDef_359 A ℓ a (i + 1)) := by
  set P := A.B.aux_sym_2528 ℓ U ⊓ matrixDef_359 A ℓ a i
  set Y := A.B.aux_sym_2528 ℓ (Z i)
  set C := matrixDef_359 A ℓ a (i + 1)
  have aux_sym_6589 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.aux_sym_10455)
  have hC : C ≤ matrixDef_359 A ℓ a i := aux_le_lem_4603 a (Nat.le_succ i)
  have aux_sym_9805 := (A.aux_sym_68 ℓ).T.aux_le_lem_7259 P (Y ⊓ matrixDef_359 A ℓ a i ⊔ C) C
  rw [(A.aux_sym_68 ℓ).T.aux_eq_lem_15046, norm_ennreal_lem a ha U i, norm_ennreal_lem a ha (Z i) i] at aux_sym_9805
  have aux_sym_3024 : Y ⊓ matrixDef_359 A ℓ a i ⊔ C = (Y ⊔ C) ⊓ matrixDef_359 A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.aux_sym_68 ℓ).T.rel P (Y ⊓ matrixDef_359 A ℓ a i ⊔ C) = (A.aux_sym_68 ℓ).T.rel P (Y ⊔ C) := by
    refine (A.aux_sym_68 ℓ).T.aux_eq_lem_146 ?_
    rw [aux_sym_3024, inf_comm (Y ⊔ C), ← inf_assoc, inf_eq_left.2 (inf_le_right : P ≤ matrixDef_359 A ℓ a i)]
  rw [hP] at aux_sym_9805
  refine le_trans ?_ (tsub_le_iff_right.2 aux_sym_9805)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg aux_sym_6589 (aux_sym_3844.aux_le_lem_9167 _))]
  rcases le_total (aux_sym_3844.aux_sym_6360 U - aux_sym_3844.aux_sym_6360 (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]

theorem aux_lem_19477 : normEnnrealFinsetDef := by
  intro A ℓ a Z r U ha aux_sym_5944
  set X := matrixFinsetDef_7 A ℓ a Z r
  set V := A.B.aux_sym_2528 ℓ U
  set W : ℕ → (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit := fun i => V ⊓ (X ⊔ matrixDef_359 A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i := fun h => inf_le_inf_left _ (sup_le_sup_left (aux_le_lem_4603 a h) _)
  have chain : ∀ n, (A.aux_sym_68 ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n, (A.aux_sym_68 ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.aux_sym_68 ℓ).T.aux_sym_7315 le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih, (A.aux_sym_68 ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (aux_sym_3844.aux_sym_6360 U - aux_sym_3844.aux_sym_6360 (Z i)) 0) ≤
      (A.aux_sym_68 ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ matrixDef_359 A ℓ a (i + 1) ≤ X ⊔ matrixDef_359 A ℓ a i :=
      sup_le_sup_left (aux_le_lem_4603 a (Nat.le_succ i)) _
    have e : W (i + 1) = W i ⊓ (X ⊔ matrixDef_359 A ℓ a (i + 1)) := by
      simp only [W]
      rw [inf_assoc, inf_eq_right.2 hle]
    rw [e, (A.aux_sym_68 ℓ).T.fld_2898]
    refine (norm_ennreal_le_lem_5 a ha Z i U).trans ((A.aux_sym_68 ℓ).T.aux_lem_178 (inf_le_inf_left _ le_sup_right) ?_)
    exact sup_le (aux_le_lem_2658 a aux_sym_5944 hi) le_sup_right
  have last : W r = V ⊓ X := by
    simp only [W]
    have h : matrixDef_359 A ℓ a r ≤ X := le_sup_right
    rw [sup_eq_left.2 h]
  have top : (A.aux_sym_68 ℓ).T.rel (W 0) (W r) = (A.aux_sym_68 ℓ).T.rel (W 0) X := by
    refine (A.aux_sym_68 ℓ).T.aux_eq_lem_146 ?_
    rw [last, ← inf_assoc, inf_eq_left.2 (inf_le_left : W 0 ≤ V)]
  have aux_sym_6589 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.aux_sym_10455)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg aux_sym_6589 (le_max_right _ _)]
  calc _ ≤ ∑ i ∈ Finset.range r, (A.aux_sym_68 ℓ).T.rel (W i) (W (i + 1)) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.aux_sym_68 ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.aux_sym_68 ℓ).T.aux_le_lem_5168 inf_le_left X

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
