import Proofs.PolynomialRings.DDefsArtinGaloisNs1316

noncomputable section
namespace ExplicitBounds.CurveHeights
open Arithmetic2
open Polynomial D

section PolynomialRingsNs232
variable {F : Type} [Field F]

def mvpolyPolyDef_1410 (f : F[X]) (n : ℕ) : ArtinGaloisNs1316 F :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f.homogenize n)

def abelianHeightsDef_452 (f : F[X]) (n N : ℕ) : (ArtinGaloisNs1316 F)[X] := X ^ N - C (mvpolyPolyDef_1410 f n)

theorem mvpoly_poly_nat_deg_le_lem_32 (f : F[X]) (n : ℕ) : (mvpolyPolyDef_1410 f n).IsHomogeneous n :=
  (Polynomial.isHomogeneous_homogenize f).rename_isHomogeneous

theorem mvpoly_poly_eq_of_nat_deg_lem_10 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (t : F) :
    MvPolynomial.eval ![1, t] (mvpolyPolyDef_1410 f n) = f.eval t := by
  rw [mvpolyPolyDef_1410, MvPolynomial.eval_rename]
  have hc : (![1, t] ∘ Equiv.swap (0 : Fin 2) 1) = ![t, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hc]
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F) hn ![t, 1] rfl
  simpa [MvPolynomial.coe_aeval_eq_eval] using h

theorem mvpoly_poly_ne_zero_of_nat_deg_lem_2 {f : F[X]} (hf : f ≠ 0) {n : ℕ} (hn : f.natDegree ≤ n) :
    mvpolyPolyDef_1410 f n ≠ 0 := by
  intro h
  apply hf
  rw [← Polynomial.homogenize_eq_zero_iff hn]
  apply MvPolynomial.rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective
  simpa [mvpolyPolyDef_1410] using h

theorem nat_deg_eq_lem_12 (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) : (abelianHeightsDef_452 f n N).Monic :=
  monic_X_pow_sub_C _ (by omega)

theorem nat_deg_le_lem_234 (f : F[X]) (n N : ℕ) : (abelianHeightsDef_452 f n N).natDegree = N :=
  natDegree_X_pow_sub_C

theorem abelian_heights_prop_lem_90 (f : F[X]) {a N : ℕ} (hN : 1 ≤ N) : PolynomialRingsNs232 a N (abelianHeightsDef_452 f (a * N) N) where
  monic := nat_deg_eq_lem_12 f _ hN
  deg := nat_deg_le_lem_234 f _ N
  hom i hi := by
    rw [abelianHeightsDef_452, coeff_sub, coeff_X_pow, coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | matrix_linear_eq_zero_lem_1390
    · have h0 : (0 : ℕ) ≠ N := by omega
      simp only [h0, ite_false, ite_true, zero_sub, Nat.sub_zero]
      exact (mvpoly_poly_nat_deg_le_lem_32               f _).neg
    · by_cases convexMeasureDef_912 : i = N
      · subst convexMeasureDef_912
        simp only [ite_true, matrix_linear_eq_zero_lem_1390.ne', ite_false, sub_zero, Nat.sub_self, mul_zero]
        exact MvPolynomial.isHomogeneous_one _ _
      · simp only [convexMeasureDef_912, matrix_linear_eq_zero_lem_1390.ne', ite_false, sub_zero]
        exact MvPolynomial.isHomogeneous_zero _ _ _

theorem mvpoly_poly_eq_of_nat_deg_lem_22 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (N : ℕ) (s t : F) :
    (abelianHeightsDef_452 f n N).eval₂ (MvPolynomial.eval ![1, t]) s = s ^ N - f.eval t := by
  simp [abelianHeightsDef_452, eval₂_sub, mvpoly_poly_eq_of_nat_deg_lem_10 hn]

end PolynomialRingsNs232

section Heights
variable {F : Type} [Field F] [NumberField F]

private theorem log_height_le_lem_60 (x : F) : AbcStatement.ht (-x) = AbcStatement.ht x := by
  unfold AbcStatement.ht; rw [Height.logHeight₁_neg]

private theorem log_height_le_lem_50 (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem inj_eq_of_nat_deg_lem {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) : hP_2 (mvpolyPolyDef_1410 f n) = hU_2 f := by
  classical
  have hinj : Function.Injective (Equiv.swap (0 : Fin 2) 1) := (Equiv.swap (0 : Fin 2) 1).injective
  unfold hP_2 hU_2 mvpolyPolyDef_1410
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

theorem abelian_heights_le_of_nat_deg_lem {f : F[X]} {n N : ℕ} (hn : f.natDegree ≤ n) (hN : 1 ≤ N) :
    suppCoeffSumDef (abelianHeightsDef_452 f n N) ≤ hU_2 f := by
  classical
  have hnn : ∀ P : ArtinGaloisNs1316 F, 0 ≤ hP_2 P := fun P => Finset.sum_nonneg fun _ _ => log_height_le_lem_50 _
  have hsub : (abelianHeightsDef_452 f n N).support ⊆ {0, N} := by
    intro i hi
    rw [Polynomial.mem_support_iff, abelianHeightsDef_452, coeff_sub, coeff_X_pow, coeff_C] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    simp [h1, h2] at hi
  unfold suppCoeffSumDef
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _).trans ?_
  have h_le_hyp_7226 : (0 : ℕ) ≠ N := by omega
  rw [Finset.sum_pair h_le_hyp_7226]
  have hc0 : (abelianHeightsDef_452 f n N).coeff 0 = -mvpolyPolyDef_1410 f n := by
    simp [abelianHeightsDef_452, coeff_X_pow, h_le_hyp_7226]
  have h_le_hyp_2026 : (abelianHeightsDef_452 f n N).coeff N = 1 := by
    simp [abelianHeightsDef_452, coeff_X_pow, coeff_C, (Nat.pos_of_ne_zero h_le_hyp_7226.symm).ne']
  have hneg : hP_2 (-mvpolyPolyDef_1410 f n) = hP_2 (mvpolyPolyDef_1410 f n) := by
    unfold hP_2
    rw [MvPolynomial.support_neg]
    simp only [MvPolynomial.coeff_neg, log_height_le_lem_60]
  have matrix_linear_le_lem_796 : hP_2 (1 : ArtinGaloisNs1316 F) = 0 := by
    unfold hP_2
    rw [MvPolynomial.support_one]
    simp [AbcStatement.ht, Height.logHeight₁_one]
  rw [hc0, h_le_hyp_2026, hneg, matrix_linear_le_lem_796, inj_eq_of_nat_deg_lem hn, add_zero]

end Heights

end ExplicitBounds.CurveHeights
