import Proofs.NumberField.NumberFieldMatrixFinrank3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

private theorem matrix_eq_lem_137 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem matrix_eq_lem_313 {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem sum_lem_145 {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    aux_sym_10033.aux_sym_8762 (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • aux_sym_10033.aux_sym_271 R e i := by
  ext x c
  simp [aux_sym_10033.aux_sym_8762, aux_sym_10033.aux_sym_271, Matrix.sum_apply, Fin.val_inj]

private theorem aux_le_lem_9434 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (aux_sym_10033.aux_sym_3244 V).map (aux_sym_10033.aux_sym_271 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (aux_sym_10033.aux_iff_lem_857 V x).1 hx i
  convert hx' using 1
  funext k
  simp [aux_sym_9294, aux_sym_10033.aux_sym_271, Fin.val_inj]

variable (A : AuxStruct6) (ℓ : Nat.Primes)

private theorem le_of_matrix_lem_63 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.AuxStruct4) {S S' : (A.aux_sym_68 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem le_of_matrix_lem_110 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.AuxStruct4) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.aux_sym_2528 ℓ S) ≤ (A.aux_sym_68 ℓ).T.o := by
  refine (A.B.matrix_fld_13 ℓ t S).trans ?_
  rw [← (A.aux_sym_68 ℓ).aux_eq_lem_9487, ← A.B.fld_2772]
  exact (A.B.aux_sym_2528 ℓ).mono le_top

private theorem matrix_le_lem_53 (c : A.AuxStruct4) (V : A.M.Sub Unit) : V.map (aux_sym_137 (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : aux_sym_47 A.M.W (aux_sym_137 (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [aux_sym_9294]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem matrix_le_lem_12 (c : A.AuxStruct4) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.aux_sym_2528 ℓ V) ≤ A.B.aux_sym_2528 ℓ V :=
  (A.B.matrix_fld_13 ℓ _ _).trans ((A.B.aux_sym_2528 ℓ).mono (matrix_le_lem_53 A _ _))

private theorem matrix_eq_lem_315 {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.AuxStruct4)) (A.B.aux_sym_2528 ℓ V) = A.B.aux_sym_2528 ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.AuxStruct4)) = aux_sym_9362 A.AuxStruct4 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [aux_sym_9362, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply]
    push_cast
    rfl
  have aux_sym_6589 : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.matrix_fld_17, A.B.aux_sym_3447 ℓ _ (A.B.fld_288 ℓ V).1.1 _ hm0, aux_sym_6589, Nat.cast_zero,
    aux_sym_223.aux_eq_lem_845 (A.B.fld_288 ℓ V).1.1]

private theorem matrix_lem_134 (c d : A.AuxStruct4) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (h : (m : A.AuxStruct4) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.aux_sym_2528 ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.aux_sym_2528 ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.aux_sym_2528 ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.AuxStruct4)) (A.B.aux_sym_2528 ℓ V)) := by rw [matrix_eq_lem_315 A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.AuxStruct4)) (A.B.aux_sym_2528 ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.aux_sym_2528 ℓ V) := by rw [← matrix_eq_lem_313, mul_comm, h]

theorem aux_lem_15781 : auxDef_1266 := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.AuxStruct4 := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with aux_sym_5944
  set g : Matrix (Fin 2) (Fin 2) A.AuxStruct4 := !![1, (N v : A.AuxStruct4); 0, 1] with hg
  set aux_sym_2554 : Fin e → Matrix Unit (Fin e) A.AuxStruct4 := fun i => aux_sym_10033.aux_sym_271 A.AuxStruct4 e i * aux_sym_10033.matrixDef_277 g e with hCf
  have hG : C.E.aux_decl_973 e ≤ (aux_sym_10033.aux_sym_3244 fun j : Fin e => Z j).map (aux_sym_10033.matrixDef_277 (aux_sym_9362 A.F (AuxNs2799.aux_sym_118 (N v))) e) := by
    have h0 : C.E.aux_decl_973 e ≤ (aux_sym_10033.aux_sym_3244 fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map (aux_sym_10033.matrixDef_277 (C.E.g v) e) :=
      iInf_le (fun w => (aux_sym_10033.aux_sym_3244 fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map (aux_sym_10033.matrixDef_277 (C.E.g w) e)) v
    rwa [C.E.cast v, C.aux_sym_9587 v, C.aux_sym_5829 v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (aux_sym_2554 i) (A.B.aux_sym_2528 ℓ (C.E.aux_decl_973 e)) ≤ A.B.aux_sym_2528 ℓ (Z i) := by
    intro i
    refine (A.B.matrix_fld_13 ℓ _ _).trans ((A.B.aux_sym_2528 ℓ).mono ((AuxStruct26.Sub.aux_lem_91 _ hG).trans ?_))
    have hgn : aux_sym_9362 A.F (AuxNs2799.aux_sym_118 (N v)) * g.map (algebraMap A.AuxStruct4 A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, aux_sym_9362, AuxNs2799.aux_sym_118, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (aux_sym_10033.aux_sym_271 A.AuxStruct4 e i).map (algebraMap A.AuxStruct4 A.F) = aux_sym_10033.aux_sym_271 A.F e i := by
      ext x c
      simp [aux_sym_10033.aux_sym_271, apply_ite (algebraMap A.AuxStruct4 A.F)]
    have ht : aux_sym_137 (aux_sym_2554 i) * aux_sym_10033.matrixDef_277 (aux_sym_9362 A.F (AuxNs2799.aux_sym_118 (N v))) e = aux_sym_10033.aux_sym_271 A.F e i := by
      rw [aux_sym_137, Matrix.map_mul, hc, aux_sym_10033.eq_of_matrix_ring_hom_lem_38, Matrix.mul_assoc, ← aux_sym_10033.eq_of_matrix_lem_552, hgn, aux_sym_10033.matrix_eq_lem_212,
        Matrix.mul_one]
    rw [AuxStruct26.Sub.aux_eq_lem_195, ht]
    exact aux_le_lem_9434 _ i
  have aux_sym_398 : aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.AuxStruct4) ^ (e - 1 - i)) * aux_sym_2554 i := by
    have h1 : aux_sym_10033.matrixDef_277 !![1, -(N v : A.AuxStruct4); 0, 1] e * aux_sym_10033.matrixDef_277 g e = 1 := by
      rw [← aux_sym_10033.eq_of_matrix_lem_552]
      have : g * !![1, -(N v : A.AuxStruct4); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, aux_sym_10033.matrix_eq_lem_212]
    calc aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) e
        = aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) e * aux_sym_10033.matrixDef_277 !![1, -(N v : A.AuxStruct4); 0, 1] e * aux_sym_10033.matrixDef_277 g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = aux_sym_10033.aux_sym_8762 (u, (Q : A.AuxStruct4)) e * aux_sym_10033.matrixDef_277 g e := by
          rw [aux_sym_10033.of_matrix_lem_360]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [sum_lem_145, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrix_eq_lem_137]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have aux_sym_7610 : ∀ i : ℕ, ((m ^ i : ℕ) : A.AuxStruct4) * (u ^ i * (Q : A.AuxStruct4) ^ (e - 1 - i)) = a ^ i * (b ^ i * (Q : A.AuxStruct4) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [aux_sym_398]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.aux_sym_2528 ℓ (C.E.aux_decl_973 e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.AuxStruct4)) (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (le_of_matrix_lem_63 A ℓ _ (le_of_matrix_lem_110 A ℓ _ _))
  rw [A.B.op_mul]
  refine (le_of_matrix_lem_63 A ℓ _ (coef i)).trans ?_
  rw [matrix_lem_134 A ℓ _ _ (hm' i) (aux_sym_7610 i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [matrix_eq_lem_313, A.B.op_mul]
    refine le_sup_of_le_left ((le_of_matrix_lem_63 A ℓ _ (matrix_le_lem_12 A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j) (A.B.aux_sym_2528 ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.AuxStruct4) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, matrix_eq_lem_313, A.B.op_mul]
    exact le_sup_of_le_right (le_of_matrix_lem_63 A ℓ _ (le_of_matrix_lem_110 A ℓ _ _))

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
