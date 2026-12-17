import Proofs.NumberField.NumberFieldMvpolyPoly21

noncomputable section
namespace aux_sym_4781.AuxNs1710
open aux_sym_5167
open Polynomial D

section AuxNs781
variable {F : Type} [Field F]

def mvpolyPolyDef_37 (f : F[X]) (n : ℕ) : AuxStruct153 F :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f.homogenize n)

def polyDef_111 (f : F[X]) (n N : ℕ) : (AuxStruct153 F)[X] := X ^ N - C (mvpolyPolyDef_37 f n)

theorem of_poly_lem_200 (f : F[X]) (n : ℕ) : (mvpolyPolyDef_37 f n).IsHomogeneous n :=
  (Polynomial.isHomogeneous_homogenize f).rename_isHomogeneous

theorem mvpoly_eval_eq_of_poly_lem_3 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (t : F) :
    MvPolynomial.eval ![1, t] (mvpolyPolyDef_37 f n) = f.eval t := by
  rw [mvpolyPolyDef_37, MvPolynomial.eval_rename]
  have hc : (![1, t] ∘ Equiv.swap (0 : Fin 2) 1) = ![t, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hc]
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F) hn ![t, 1] rfl
  simpa [MvPolynomial.coe_aeval_eq_eval] using h

theorem ne_zero_of_poly_lem_29 {f : F[X]} (hf : f ≠ 0) {n : ℕ} (hn : f.natDegree ≤ n) :
    mvpolyPolyDef_37 f n ≠ 0 := by
  intro h
  apply hf
  rw [← Polynomial.homogenize_eq_zero_iff hn]
  apply MvPolynomial.rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective
  simpa [mvpolyPolyDef_37] using h

theorem poly_lem_8 (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) : (polyDef_111 f n N).Monic :=
  monic_X_pow_sub_C _ (by omega)

theorem poly_eq_lem_160 (f : F[X]) (n N : ℕ) : (polyDef_111 f n N).natDegree = N :=
  natDegree_X_pow_sub_C

theorem of_poly_lem_43 (f : F[X]) {a N : ℕ} (hN : 1 ≤ N) : AuxNs781 a N (polyDef_111 f (a * N) N) where
  monic := poly_lem_8 f _ hN
  deg := poly_eq_lem_160 f _ N
  hom i hi := by
    rw [polyDef_111, coeff_sub, coeff_X_pow, coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | aux_sym_8999
    · have h0 : (0 : ℕ) ≠ N := by omega
      simp only [h0, ite_false, ite_true, zero_sub, Nat.sub_zero]
      exact (of_poly_lem_200               f _).neg
    · by_cases aux_sym_11024 : i = N
      · subst aux_sym_11024
        simp only [ite_true, aux_sym_8999.ne', ite_false, sub_zero, Nat.sub_self, mul_zero]
        exact MvPolynomial.isHomogeneous_one _ _
      · simp only [aux_sym_11024, aux_sym_8999.ne', ite_false, sub_zero]
        exact MvPolynomial.isHomogeneous_zero _ _ _

theorem mvpoly_eval_eq_of_poly_lem_7 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (N : ℕ) (s t : F) :
    (polyDef_111 f n N).eval₂ (MvPolynomial.eval ![1, t]) s = s ^ N - f.eval t := by
  simp [polyDef_111, eval₂_sub, mvpoly_eval_eq_of_poly_lem_3 hn]

end AuxNs781

section AuxNs1028
variable {F : Type} [Field F] [NumberField F]

private theorem aux_eq_lem_6731 (x : F) : aux_sym_4157.ht (-x) = aux_sym_4157.ht x := by
  unfold aux_sym_4157.ht; rw [Height.logHeight₁_neg]

private theorem aux_le_lem_3525 (x : F) : 0 ≤ aux_sym_4157.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem eq_of_poly_lem_168 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) : mvpolyCoeffSumDef (mvpolyPolyDef_37 f n) = auxDef_24 f := by
  classical
  have hinj : Function.Injective (Equiv.swap (0 : Fin 2) 1) := (Equiv.swap (0 : Fin 2) 1).injective
  unfold mvpolyCoeffSumDef auxDef_24 mvpolyPolyDef_37
  rw [MvPolynomial.support_rename_of_injective hinj,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hinj h]
  simp only [MvPolynomial.coeff_rename_mapDomain _ hinj]
  refine Finset.sum_nbij' (fun s => s 0) (fun i => fun₀ | 0 => i | 1 => n - i)
    (fun s hs => ?_) (fun i hi => ?_) (fun s hs => ?_) (fun i _ => by simp) (fun s hs => ?_)
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · exact Polynomial.mem_support_iff.mpr hs'
    · exact absurd rfl hs'
  · have hi' := Polynomial.le_natDegree_of_mem_supp i hi
    rw [MvPolynomial.mem_support_iff, Polynomial.coeff_homogenize]
    simp only [Finsupp.update_apply, Finsupp.single_apply]
    simp only [Polynomial.mem_support_iff] at hi
    simp [show i + (n - i) = n by omega, hi]
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · ext k; fin_cases k <;> simp; omega
    · exact absurd rfl hs'
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs' ⊢
    split_ifs at hs' ⊢ with h
    · rfl
    · exact absurd rfl hs'

theorem le_of_poly_lem_6 {f : F[X]} {n N : ℕ} (hn : f.natDegree ≤ n) (hN : 1 ≤ N) :
    coeffSumDef (polyDef_111 f n N) ≤ auxDef_24 f := by
  classical
  have hnn : ∀ P : AuxStruct153 F, 0 ≤ mvpolyCoeffSumDef P := fun P => Finset.sum_nonneg fun _ _ => aux_le_lem_3525 _
  have hsub : (polyDef_111 f n N).support ⊆ {0, N} := by
    intro i hi
    rw [Polynomial.mem_support_iff, polyDef_111, coeff_sub, coeff_X_pow, coeff_C] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    simp [h1, h2] at hi
  unfold coeffSumDef
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _).trans ?_
  have h_step_25897 : (0 : ℕ) ≠ N := by omega
  rw [Finset.sum_pair h_step_25897]
  have hc0 : (polyDef_111 f n N).coeff 0 = -mvpolyPolyDef_37 f n := by
    simp [polyDef_111, coeff_X_pow, h_step_25897]
  have h_step_7475 : (polyDef_111 f n N).coeff N = 1 := by
    simp [polyDef_111, coeff_X_pow, coeff_C, (Nat.pos_of_ne_zero h_step_25897.symm).ne']
  have hneg : mvpolyCoeffSumDef (-mvpolyPolyDef_37 f n) = mvpolyCoeffSumDef (mvpolyPolyDef_37 f n) := by
    unfold mvpolyCoeffSumDef
    rw [MvPolynomial.support_neg]
    simp only [MvPolynomial.coeff_neg, aux_eq_lem_6731]
  have aux_sym_3753 : mvpolyCoeffSumDef (1 : AuxStruct153 F) = 0 := by
    unfold mvpolyCoeffSumDef
    rw [MvPolynomial.support_one]
    simp [aux_sym_4157.ht, Height.logHeight₁_one]
  rw [hc0, h_step_7475, hneg, aux_sym_3753, eq_of_poly_lem_168 hn, add_zero]

end AuxNs1028

end aux_sym_4781.AuxNs1710
