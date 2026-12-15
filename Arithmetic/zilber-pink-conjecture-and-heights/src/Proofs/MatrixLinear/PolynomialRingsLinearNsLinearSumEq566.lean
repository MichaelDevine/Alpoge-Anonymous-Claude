module
public import Proofs.ArtinGalois.PolynomialRingsNs74PolynomialRingsNs1412

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs.PolynomialRingsLinearNs
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Fintype (card)

section Linear
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
  (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_566 (l : σ ⊕ Fin r) :
    ∃ β : γ ⊕ Fin s → S, ∀ z, 𝒮.polynomialRingsDef_630 c t ϑ z l = ∑ m, z m * β m := by
  let e := fun (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) m =>
    mvpolyPolyDef_1352 c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv m b))
  let w := mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒮.W)
  refine ⟨fun m => (e (𝒮.A l) m - mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative (𝒮.A l)) * e 𝒮.W m / w) /
      mvpolyPolyDef_1352 c t ϑ (𝒮.A l) - (e 𝒮.B m - mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒮.B) * e 𝒮.W m / w) /
      mvpolyPolyDef_1352 c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [MatrixLinearNs598.polynomialRingsDef_630, MatrixLinearNs598.MatrixLinearNs108, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [e, w]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_1186 (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z y) l - 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z y') l =
      ∑ j, (y j - y' j) * 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  obtain ⟨β, hβ⟩ := sum_eq_lem_566 𝒮 c t ϑ l
  simp only [hβ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
  simp only [Pi.single_eq_same, one_mul]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_2296 (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z y) l * 𝒮.mvpolyPolyMvpolyDef c t ϑ I -
        ∑ i, 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z y) (I i) * 𝒮.mvpolyPolyMvpolyDef c t ϑ (Function.update I i l) =
      𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z y') l * 𝒮.mvpolyPolyMvpolyDef c t ϑ I -
        ∑ i, 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z y') (I i) * 𝒮.mvpolyPolyMvpolyDef c t ϑ (Function.update I i l) := by
  classical
  set T : Fin s → σ ⊕ Fin r → S := fun j l => 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim 0 (Pi.single j 1)) l with hT
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => T j (I i) with hM
  have h_step_hyp_22058 : 𝒮.mvpolyPolyMvpolyDef c t ϑ I = M.det := rfl
  have h_det_eq_hyp_6 : ∀ i, 𝒮.mvpolyPolyMvpolyDef c t ϑ (Function.update I i l) = (M.updateCol i fun j => T j l).det := by
    intro i
    unfold MatrixLinearNs598.mvpolyPolyMvpolyDef
    congr 1
    ext j i'
    by_cases h : i' = i
    · subst h; simp [M, T]
    · simp [M, T, h, Function.update_apply]
  have h_step_hyp_41694 : ∀ j, ∑ i, M j i * (M.updateCol i fun j => T j l).det = T j l * M.det := by
    intro j
    have := congr_fun (Matrix.mulVec_cramer M fun j => T j l) j
    simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_comm]
  have hd : ∀ l', 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z y) l' =
      𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z y') l' + ∑ j, (y j - y' j) * T j l' := by
    intro l'
    rw [← sum_eq_lem_1186 𝒮 c t ϑ z y y' l']
    ring
  simp_rw [h_det_eq_hyp_6, h_step_hyp_22058, hd]
  have hsum : ∑ i, (∑ j, (y j - y' j) * T j (I i)) * (M.updateCol i fun j => T j l).det =
      ∑ j, (y j - y' j) * (T j l * M.det) := by
    simp_rw [← h_step_hyp_41694, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [M, Matrix.of_apply]
    ring
  simp_rw [add_mul, Finset.sum_add_distrib, hsum, Finset.sum_mul]
  simp_rw [mul_assoc]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_2298 (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S)
    (core_arithmetic_eq_lem_15176 : ∀ j, 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z y) (I j) = 0) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z y) l * 𝒮.mvpolyPolyMvpolyDef c t ϑ I =
      𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z y') l * 𝒮.mvpolyPolyMvpolyDef c t ϑ I -
        ∑ i, 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z y') (I i) * 𝒮.mvpolyPolyMvpolyDef c t ϑ (Function.update I i l) := by
  rw [← sum_eq_lem_2296 𝒮 c t ϑ I z y y' l]
  simp [core_arithmetic_eq_lem_15176]

end Linear

section MvpolyPolyStruct112
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
  (coreArithmeticDef_926 : γ → k)

def subst (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  h.eval₂ (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (coreArithmeticDef_926 g)) (fun i => X (some i)))) (X none)

def core_arithmetic_nonempty_lem {S : Type} (t : Fin s → S) (ϑ : S) : Option (Fin s) → S := fun o => Option.elim o ϑ t

omit [Fintype γ] in
theorem matrix_linear_eq_of_mvpoly_poly_lem_506 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyDef_1352 (algebraMap k S ∘ coreArithmeticDef_926) t ϑ h = aeval (core_arithmetic_nonempty_lem t ϑ) (subst coreArithmeticDef_926 h) := by
  unfold mvpolyPolyDef_1352 core_arithmetic_nonempty_lem subst
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n; simp [abelianHeightsDef_36]
    · intro i; cases i <;> simp [abelianHeightsDef_36]
  · simp

def mvpolyPolyDerivDef_66 (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  ∑ m, C (ζ m) * subst coreArithmeticDef_926 (h.sum fun n b => Polynomial.monomial n (pderiv m b))

def mvpolyPolyMvpolyDef_386 (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  mvpolyPolyDerivDef_66 coreArithmeticDef_926 ζ h * subst coreArithmeticDef_926 (Polynomial.derivative 𝒮.W) - subst coreArithmeticDef_926 (Polynomial.derivative h) * mvpolyPolyDerivDef_66 coreArithmeticDef_926 ζ 𝒮.W

theorem poly_deriv_eq_of_mvpoly_lem_74 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∑ m, (algebraMap k S ∘ ζ) m * mvpolyPolyDef_1352 (algebraMap k S ∘ coreArithmeticDef_926) t ϑ
        (h.sum fun n b => Polynomial.monomial n (pderiv m b)) = aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_66 coreArithmeticDef_926 ζ h) := by
  simp [mvpolyPolyDerivDef_66, map_sum, matrix_linear_eq_of_mvpoly_poly_lem_506]

omit [Fintype σ] [DecidableEq σ] in
theorem poly_deriv_eq_of_mvpoly_lem_38 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : aeval (core_arithmetic_nonempty_lem t ϑ) (subst coreArithmeticDef_926 (Polynomial.derivative 𝒮.W)) ≠ 0) :
    𝒮.MatrixLinearNs108 (algebraMap k S ∘ coreArithmeticDef_926) t ϑ (algebraMap k S ∘ ζ) h *
        aeval (core_arithmetic_nonempty_lem t ϑ) (subst coreArithmeticDef_926 (Polynomial.derivative 𝒮.W)) = aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMvpolyDef_386 𝒮 coreArithmeticDef_926 ζ h) := by
  have e := poly_deriv_eq_of_mvpoly_lem_74 coreArithmeticDef_926 t ϑ ζ
  simp only [MatrixLinearNs598.MatrixLinearNs108, matrix_linear_eq_of_mvpoly_poly_lem_506] at *
  rw [e, e, mvpolyPolyMvpolyDef_386, map_sub, map_mul, map_mul]
  field_simp

def mvpolyPolyDerivDef_64 : MvPolynomial (Option (Fin s)) k :=
  subst coreArithmeticDef_926 (Polynomial.derivative 𝒮.W) * subst coreArithmeticDef_926 𝒮.B * ∏ l, subst coreArithmeticDef_926 (𝒮.A l)

def mvpolyPolyMvpolyDef_30 (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (mvpolyPolyMvpolyDef_386 𝒮 coreArithmeticDef_926 ζ (𝒮.A l) * subst coreArithmeticDef_926 𝒮.B - mvpolyPolyMvpolyDef_386 𝒮 coreArithmeticDef_926 ζ 𝒮.B * subst coreArithmeticDef_926 (𝒮.A l)) *
    ∏ l' ∈ Finset.univ.erase l, subst coreArithmeticDef_926 (𝒮.A l')

theorem matrix_linear_eq_lem_5418 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (hP : aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ≠ 0) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 (algebraMap k S ∘ coreArithmeticDef_926) t ϑ (algebraMap k S ∘ ζ) l * aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) =
      aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMvpolyDef_30 𝒮 coreArithmeticDef_926 ζ l) := by
  have mvpoly_poly_tot_deg_le_lem_206 := Finset.mul_prod_erase Finset.univ (fun l => aeval (core_arithmetic_nonempty_lem t ϑ) (subst coreArithmeticDef_926 (𝒮.A l)))
    (Finset.mem_univ l)
  simp only [mvpolyPolyDerivDef_64, map_mul, map_prod] at hP
  rw [← mvpoly_poly_tot_deg_le_lem_206] at hP
  have hw : aeval (core_arithmetic_nonempty_lem t ϑ) (subst coreArithmeticDef_926 (Polynomial.derivative 𝒮.W)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hb : aeval (core_arithmetic_nonempty_lem t ϑ) (subst coreArithmeticDef_926 𝒮.B) ≠ 0 := by
    intro h; apply hP; simp [h]
  have ha : aeval (core_arithmetic_nonempty_lem t ϑ) (subst coreArithmeticDef_926 (𝒮.A l)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hA := poly_deriv_eq_of_mvpoly_lem_38 𝒮 coreArithmeticDef_926 t ϑ ζ (𝒮.A l) hw
  have hB := poly_deriv_eq_of_mvpoly_lem_38 𝒮 coreArithmeticDef_926 t ϑ ζ 𝒮.B hw
  simp only [MatrixLinearNs598.polynomialRingsDef_630, mvpolyPolyDerivDef_64, mvpolyPolyMvpolyDef_30, matrix_linear_eq_of_mvpoly_poly_lem_506, map_mul, map_sub, map_prod]
  rw [← mvpoly_poly_tot_deg_le_lem_206, ← hA, ← hB]
  field_simp

def mvpolyPolyMatrixDef_142 (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (Matrix.of fun j i => mvpolyPolyMvpolyDef_30 𝒮 coreArithmeticDef_926 (Sum.elim 0 (Pi.single j 1)) (I i)).det

theorem matrix_linear_eq_lem_11630 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (hP : aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ≠ 0) (I : Fin s → σ ⊕ Fin r) :
    𝒮.mvpolyPolyMvpolyDef (algebraMap k S ∘ coreArithmeticDef_926) t ϑ I * aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ^ s =
      aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I) := by
  have hz : ∀ j : Fin s, (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → S) =
      algebraMap k S ∘ (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → k) := by
    intro j; funext x
    cases x with
    | inl g => simp
    | inr i => by_cases h : i = j <;> simp [h]
  have hs : (aeval (core_arithmetic_nonempty_lem t ϑ)) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ^ s = (aeval (core_arithmetic_nonempty_lem t ϑ)) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ^ card (Fin s) := by
    rw [Fintype.card_fin]
  rw [MatrixLinearNs598.mvpolyPolyMvpolyDef, mvpolyPolyMatrixDef_142, AlgHom.map_det, mul_comm, hs, ← Matrix.det_smul]
  congr 1
  ext j i
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply]
  rw [hz j, mul_comm, matrix_linear_eq_lem_5418 𝒮 coreArithmeticDef_926 t ϑ _ hP]

def IsMvpolyPolySumNeZeroPred6 (IsHasSumEqPred : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  mvpolyPolyMvpolyDef_30 𝒮 coreArithmeticDef_926 (Sum.elim IsHasSumEqPred 0) l * mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I -
    ∑ i, mvpolyPolyMvpolyDef_30 𝒮 coreArithmeticDef_926 (Sum.elim IsHasSumEqPred 0) (I i) * mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 (Function.update I i l)

theorem matrix_linear_eq_lem_8660 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (IsHasSumEqPred : γ → k)
    (hP : aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ≠ 0) (I : Fin s → σ ⊕ Fin r) (y : Fin s → S)
    (core_arithmetic_eq_lem_15176 : ∀ j, 𝒮.polynomialRingsDef_630 (algebraMap k S ∘ coreArithmeticDef_926) t ϑ (Sum.elim (algebraMap k S ∘ IsHasSumEqPred) y) (I j) = 0)
    (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 (algebraMap k S ∘ coreArithmeticDef_926) t ϑ (Sum.elim (algebraMap k S ∘ IsHasSumEqPred) y) l *
        aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926 * mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I) =
      aeval (core_arithmetic_nonempty_lem t ϑ) (IsMvpolyPolySumNeZeroPred6 𝒮 coreArithmeticDef_926 IsHasSumEqPred I l) := by
  have hw0 : (Sum.elim (algebraMap k S ∘ IsHasSumEqPred) 0 : γ ⊕ Fin s → S) = algebraMap k S ∘ Sum.elim IsHasSumEqPred 0 := by
    funext x; cases x <;> simp
  have hC := sum_eq_lem_2298 𝒮 (algebraMap k S ∘ coreArithmeticDef_926) t ϑ I (algebraMap k S ∘ IsHasSumEqPred) y 0 core_arithmetic_eq_lem_15176 l
  rw [hw0] at hC
  have hm := matrix_linear_eq_lem_11630 𝒮 coreArithmeticDef_926 t ϑ hP
  have hn := matrix_linear_eq_lem_5418 𝒮 coreArithmeticDef_926 t ϑ (Sum.elim IsHasSumEqPred 0) hP
  have hsum : ∑ i, aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMvpolyDef_30 𝒮 coreArithmeticDef_926 (Sum.elim IsHasSumEqPred 0) (I i)) *
      aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 (Function.update I i l)) =
      (aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ^ s * aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926)) *
        ∑ i, 𝒮.polynomialRingsDef_630 (algebraMap k S ∘ coreArithmeticDef_926) t ϑ (algebraMap k S ∘ Sum.elim IsHasSumEqPred 0) (I i) *
          𝒮.mvpolyPolyMvpolyDef (algebraMap k S ∘ coreArithmeticDef_926) t ϑ (Function.update I i l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hn, ← hm]
    ring
  simp only [IsMvpolyPolySumNeZeroPred6, map_mul, map_sub, map_sum]
  rw [hsum, ← hn, ← hm]
  linear_combination (aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ^ s * aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926)) * hC

end MvpolyPolyStruct112

section Clear
variable {k R S ι : Type} [Field k] [CommRing R] [Algebra k R] [Field S] [Algebra k S]

def IsMvpolyPolySuppLePred16 (M : ℕ) (p : MvPolynomial ι k) (u : ι → R) (d : R) : R :=
  ∑ m ∈ p.support, algebraMap k R (p.coeff m) * m.prod (fun i e => u i ^ e) * d ^ (M - m.degree)

def IsMvpolyPolySuppNeZeroPred (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (num : Option ι → R) (d : R) : R :=
  ∑ n ∈ Finset.range (N + 1), IsMvpolyPolySuppLePred16 M (Q.coeff n) (num ∘ some) d * num none ^ n * d ^ (N - n)

theorem matrix_linear_eq_of_mvpoly_poly_lem_436 (φ : R →ₐ[k] S) (M : ℕ) (p : MvPolynomial ι k) (hp : p.totalDegree ≤ M) (u : ι → R) (d : R)
    (hd : φ d ≠ 0) : φ (IsMvpolyPolySuppLePred16 M p u d) = φ d ^ M * aeval (fun i => φ (u i) / φ d) p := by
  rw [IsMvpolyPolySuppLePred16, map_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 : m.degree ≤ M := (le_totalDegree hm).trans hp
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i ∈ m.support, (φ (u i) / φ d) ^ m i =
      (∏ i ∈ m.support, φ (u i) ^ m i) / φ d ^ m.degree := by
    simp_rw [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [mvpoly_poly_tot_deg_le_lem_206, map_mul, map_mul, map_pow, AlgHom.commutes, Finsupp.prod, map_prod]
  simp_rw [map_pow]
  rw [← Nat.sub_add_cancel IsPolyCoeffNatDegLePred6, pow_add, Nat.add_sub_cancel]
  field_simp

theorem matrix_linear_eq_of_mvpoly_poly_lem_522 (φ : R →ₐ[k] S) (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (hN : Q.natDegree ≤ N)
    (hM : ∀ n, (Q.coeff n).totalDegree ≤ M) (num : Option ι → R) (d : R) (hd : φ d ≠ 0) :
    φ (IsMvpolyPolySuppNeZeroPred Q N M num d) = φ d ^ (M + N) *
      Q.eval₂ (aeval fun i => φ (num (some i)) / φ d).toRingHom (φ (num none) / φ d) := by
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hN), IsMvpolyPolySuppNeZeroPred, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [map_mul, map_mul, map_pow, map_pow, matrix_linear_eq_of_mvpoly_poly_lem_436 φ M _ (hM n) _ d hd]
  simp only [Function.comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← Nat.sub_add_cancel hn', pow_add (φ d) M, pow_add, Nat.add_sub_cancel, div_pow]
  field_simp

theorem coeff_tot_deg_le_of_mvpoly_poly_lem_52 {p q : Polynomial (MvPolynomial ι k)} {a b : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (hq : ∀ n, (q.coeff n).totalDegree ≤ b) (n : ℕ) :
    ((p * q).coeff n).totalDegree ≤ a + b := by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (add_le_add (hp _) (hq _))

theorem coeff_tot_deg_le_of_mvpoly_poly_lem_44 {α : Type} (s : Finset α) (f : α → Polynomial (MvPolynomial ι k)) (b : α → ℕ)
    (hf : ∀ j ∈ s, ∀ n, ((f j).coeff n).totalDegree ≤ b j) (n : ℕ) :
    ((∏ j ∈ s, f j).coeff n).totalDegree ≤ ∑ j ∈ s, b j := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact coeff_tot_deg_le_of_mvpoly_poly_lem_52 (hf j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hf j' (Finset.mem_insert_of_mem hj')) n

theorem poly_coeff_le_of_mvpoly_lem_12 {p : Polynomial (MvPolynomial ι k)} {a : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (m n : ℕ) : ((p * Polynomial.X ^ m).coeff n).totalDegree ≤ a := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs
  · exact hp _
  · simp

theorem poly_nat_deg_eq_of_mvpoly_lem {Q : Polynomial (MvPolynomial ι k)} {N : ℕ} (hQ : Q.Monic) (hN : Q.natDegree ≤ N) :
    (Q * Polynomial.X ^ (N - Q.natDegree)).Monic ∧ (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
  refine ⟨hQ.mul (Polynomial.monic_X_pow _), ?_⟩
  rw [hQ.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow]
  omega

omit [Algebra k S] in
theorem coeff_prop_of_mvpoly_poly_lem_62 (f : MvPolynomial ι k →+* S) {Q : Polynomial (MvPolynomial ι k)} {N : ℕ}
    (hQ : Q.Monic) (hN : Q.natDegree = N) (x : S) :
    Q.eval₂ f x = x ^ N + ∑ j : Fin N, f (Q.coeff j) * x ^ (j : ℕ) := by
  rw [Polynomial.eval₂_eq_sum_range' f (n := N + 1) (by omega), Finset.sum_range_succ,
    Fin.sum_univ_eq_sum_range (fun j => f (Q.coeff j) * x ^ j)]
  have h1 : Q.coeff N = 1 := by rw [← hN]; exact hQ.coeff_natDegree
  rw [h1, map_one, one_mul, add_comm]
end Clear
end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs.PolynomialRingsLinearNs
