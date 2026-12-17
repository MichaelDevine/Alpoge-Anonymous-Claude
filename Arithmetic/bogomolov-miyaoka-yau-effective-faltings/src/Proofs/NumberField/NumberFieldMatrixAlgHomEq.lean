import Proofs.NumberField.NumberFieldMatrixEnnreal2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs3947

theorem matrix_eq_lem_137 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem matrix_eq_lem_313 {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ : Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem sum_lem_145 {R : Type} [CommRing R] (a : R) (e : ℕ) :
    aux_sym_10033.aux_sym_8762 (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • aux_sym_10033.aux_sym_271 R e i := by
  ext x c
  simp [aux_sym_10033.aux_sym_8762, aux_sym_10033.aux_sym_271, Matrix.sum_apply, Fin.val_inj]

theorem aux_le_lem_9434 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (aux_sym_10033.aux_sym_3244 V).map (aux_sym_10033.aux_sym_271 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (aux_sym_10033.aux_iff_lem_857 V x).1 hx i
  convert hx' using 1
  funext k
  simp [aux_sym_9294, aux_sym_10033.aux_sym_271, Fin.val_inj]

variable (A : AuxStruct6) (ℓ : Nat.Primes)

theorem le_of_matrix_lem_63 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.AuxStruct4) {S S' : (A.aux_sym_68 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem le_of_matrix_lem_110 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.AuxStruct4) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.aux_sym_2528 ℓ S) ≤ (A.aux_sym_68 ℓ).T.o := by
  refine (A.B.matrix_fld_13 ℓ t S).trans ?_
  rw [← (A.aux_sym_68 ℓ).aux_eq_lem_9487, ← A.B.fld_2772]
  exact (A.B.aux_sym_2528 ℓ).mono le_top

theorem matrix_le_lem_53 (a : A.AuxStruct4) (V : A.M.Sub Unit) : V.map (aux_sym_137 (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : aux_sym_47 A.M.W (aux_sym_137 (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [aux_sym_9294]
  rw [e]
  exact V.1.smul_mem _ hx

end AuxNs3947

open AuxNs3947 in
theorem aux_lem_19750 : ∀ (h : auxDef_3878), AuxNs3947 := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i => (E.aux_sym_347 ((s : A.F), 1)).step ((E.aux_sym_5734 : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.aux_sym_2528 ℓ ((E.aux_sym_347 ((s : A.F), 1)).step ((E.aux_sym_5734 : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.aux_sym_68 ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.AuxStruct4 := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.AuxStruct4 := fun i => aux_sym_10033.aux_sym_271 A.AuxStruct4 (j + 1) i * aux_sym_10033.matrixDef_277 g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.aux_sym_2528 ℓ (E.aux_decl_973 (j + 1))) ≤ A.B.aux_sym_2528 ℓ (V i) := by
    intro i
    refine (A.B.matrix_fld_13 ℓ _ _).trans ((A.B.aux_sym_2528 ℓ).mono ((AuxStruct26.Sub.aux_lem_91 _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map (algebraMap A.AuxStruct4 A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (aux_sym_10033.aux_sym_271 A.AuxStruct4 (j + 1) i).map (algebraMap A.AuxStruct4 A.F) = aux_sym_10033.aux_sym_271 A.F (j + 1) i := by
      ext x c
      simp [aux_sym_10033.aux_sym_271, apply_ite (algebraMap A.AuxStruct4 A.F)]
    have ht : aux_sym_137 (C i) * aux_sym_10033.matrixDef_277 !![1, -(s : A.F); 0, 1] (j + 1) = aux_sym_10033.aux_sym_271 A.F (j + 1) i := by
      rw [aux_sym_137, Matrix.map_mul, hc, aux_sym_10033.eq_of_matrix_ring_hom_lem_38, Matrix.mul_assoc, ← aux_sym_10033.eq_of_matrix_lem_552, hg, aux_sym_10033.matrix_eq_lem_212,
        Matrix.mul_one]
    rw [AuxStruct26.Sub.aux_eq_lem_195, ht]
    exact aux_le_lem_9434 _ i
  have aux_sym_398 : aux_sym_9362 A.AuxStruct4 (AuxNs4651.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : aux_sym_10033.matrixDef_277 !![1, -s; 0, 1] (j + 1) * aux_sym_10033.matrixDef_277 g (j + 1) = 1 := by
      rw [← aux_sym_10033.eq_of_matrix_lem_552]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, aux_sym_10033.matrix_eq_lem_212]
    have h0 : aux_sym_9362 A.AuxStruct4 (AuxNs4651.ev 0 (j + 1)) = aux_sym_10033.aux_sym_8762 ((0 : A.AuxStruct4), 1) (j + 1) := by
      simpa [aux_sym_9362] using aux_sym_10033.eq_of_ring_hom_lem_368 (Int.castRingHom A.AuxStruct4) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc aux_sym_9362 A.AuxStruct4 (AuxNs4651.ev 0 (j + 1))
        = aux_sym_10033.aux_sym_8762 ((0 : A.AuxStruct4), 1) (j + 1) * aux_sym_10033.matrixDef_277 !![1, -s; 0, 1] (j + 1) * aux_sym_10033.matrixDef_277 g (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = aux_sym_10033.aux_sym_8762 (-s, 1) (j + 1) * aux_sym_10033.matrixDef_277 g (j + 1) := by
          rw [aux_sym_10033.of_matrix_lem_360]
          simp
      _ = _ := by
          rw [sum_lem_145, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrix_eq_lem_137]
  have key : (A.B.aux_sym_2528 ℓ (E.aux_decl_973 (j + 1))).map (AuxNs4651.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.matrix_fld_17, aux_sym_398]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.aux_sym_2528 ℓ (E.aux_decl_973 (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.AuxStruct4)) (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (le_of_matrix_lem_63 A ℓ _ (le_of_matrix_lem_110 A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((le_of_matrix_lem_63 A ℓ _ (coef i)).trans ((A.B.matrix_fld_13 ℓ _ _).trans
        ((A.B.aux_sym_2528 ℓ).mono ((matrix_le_lem_53 A _ _).trans (aux_sym_6440.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, matrix_eq_lem_313, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (le_of_matrix_lem_63 A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact le_of_matrix_lem_110 A ℓ _ _
  have e0 : (E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - j) = (E.aux_decl_973 (j + 1)).map (aux_sym_9362 A.F (AuxNs4651.ev 0 (j + 1))) := by
    rw [AuxNs6798.aux_eq_lem_7220 E.toAuxStruct29 h₀ j]
    congr 1
    simpa [aux_sym_9362] using (aux_sym_10033.eq_of_ring_hom_lem_368 (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - j))) Y
      ≤ (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - j)))
          ((A.B.aux_sym_2528 ℓ (E.aux_decl_973 (j + 1))).map (AuxNs4651.ev 0 (j + 1))) +
        (A.aux_sym_68 ℓ).T.rel ((A.B.aux_sym_2528 ℓ (E.aux_decl_973 (j + 1))).map (AuxNs4651.ev 0 (j + 1))) Y :=
        AuxStruct318.aux_le_lem_7259 _ _ _ _
    _ = A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1)) := by
        rw [(A.aux_sym_68 ℓ).T.aux_sym_7315 key, add_zero, e0]
        rfl

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
