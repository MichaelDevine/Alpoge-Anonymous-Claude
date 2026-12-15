module
public import Proofs.WittSubspace.EffectiveFormCardLePred42
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3
public import Proofs.ArtinGalois.ArtinGaloisNs2960PolyArtinGaloisEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm
open MvPolynomial

namespace CombinatoricsGraphQuotientsNs

open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (mvpolyPolySuppDef_48 mvpoly_poly_le_lem_272 sum_le_of_mvpoly_poly_lem_54 prod_le_of_mvpoly_poly_lem_6 mvpoly_poly_supp_le_lem_90 mvpoly_poly_supp_eq_zero_lem_6 mvpoly_poly_prod_le_lem_10)

section ConvexMeasureNs2232

variable {σ : Type}

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (h : Bounded2 g P) : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem mvpoly_poly_le_lem_90 (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := by simp [Bounded2]

theorem mvpoly_poly_eq_lem_34 (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change mvpolyPolySuppDef_48 (1 : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [mvpoly_poly_prod_le_lem_10]
  exact Nat.one_le_two_pow

theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  change mvpolyPolySuppDef_48 (monomial (Finsupp.single i 1) (1 : ℤ)) ≤ 2 ^ 1
  rw [mvpoly_poly_supp_eq_zero_lem_6]
  norm_num

theorem mvpoly_poly_tot_deg_eq_lem_20 {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact h.1, ?_⟩
  change mvpolyPolySuppDef_48 (-P) ≤ 2 ^ g
  rw [mvpoly_poly_supp_le_lem_90]
  exact h.2

theorem mvpoly_poly_matrix_eq_lem_42 {g : ℕ} {P : MvPolynomial σ ℤ} (u : ℤˣ) (h : Bounded2 g P) : Bounded2 g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using mvpoly_poly_tot_deg_eq_lem_20 h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (mvpoly_poly_le_lem_272 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem prod_mem_of_mvpoly_poly_lem_12 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {g : ℕ}
    (h : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (prod_le_of_mvpoly_poly_lem_6 s f).trans ?_⟩
  · calc ∑ i ∈ s, (f i).totalDegree ≤ ∑ _i ∈ s, g := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = s.card * g := by simp
  · calc ∏ i ∈ s, mvpolyPolySuppDef_48 (f i) ≤ ∏ _i ∈ s, 2 ^ g := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

theorem deriv_prop_of_mvpoly_poly_lem_30 {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) := by
  refine ⟨(Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.ArtinGaloisPolyNs.deriv_tot_deg_le_of_mvpoly_poly_lem_30 i P).trans (h.1.trans (by omega)), ?_⟩
  calc mvpolyPolySuppDef_48 (pderiv i P) ≤ P.totalDegree * mvpolyPolySuppDef_48 P := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.ArtinGaloisPolyNs.deriv_tot_deg_le_of_mvpoly_poly_lem_8 i P
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (h.1.trans Nat.lt_two_pow_self.le) h.2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

theorem det_card_prop_of_mvpoly_poly_lem_8 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial σ ℤ)) {g : ℕ}
    (h : ∀ i j, Bounded2 g (M i j)) : Bounded2 (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  have h_abs_hyp_36 : ∀ π : Equiv.Perm ι, Bounded2 (Fintype.card ι * g) (Equiv.Perm.sign π • ∏ i, M (π i) i) :=
    fun π => mvpoly_poly_matrix_eq_lem_42 _ (by simpa using prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun i _ => h (π i) i)
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => (h_abs_hyp_36 π).1.trans ?_), ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  calc mvpolyPolySuppDef_48 (∑ π : Equiv.Perm ι, Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ ∑ π : Equiv.Perm ι, mvpolyPolySuppDef_48 (Equiv.Perm.sign π • ∏ i, M (π i) i) := sum_le_of_mvpoly_poly_lem_54 _ _
    _ ≤ ∑ h_step_hyp_26946 : Equiv.Perm ι, 2 ^ (Fintype.card ι * g) := Finset.sum_le_sum fun π _ => (h_abs_hyp_36 π).2
    _ = (Fintype.card ι).factorial * 2 ^ (Fintype.card ι * g) := by simp [Fintype.card_perm]
    _ ≤ 2 ^ (Fintype.card ι * Fintype.card ι) * 2 ^ (Fintype.card ι * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (Fintype.card ι * (g + Fintype.card ι)) := by rw [← pow_add]; ring_nf

end ConvexMeasureNs2232

section MatrixLinearNs724

open Matrix

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

def matrixDetDerivDef (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)

def mvpolyPolyMatrixDef_72 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) (j : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  (Matrix.of fun i k => if k = j then pderiv (.inl s) (ρ i) else pderiv (.inr k) (ρ i)).det

def mvpolyPolyMvpolyDef_170 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) : σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (matrixDetDerivDef ρ).det else 0
  | .inr j => -mvpolyPolyMatrixDef_72 ρ s j

omit [Fintype σ] [DecidableEq σ] in
theorem matrix_det_eq_of_mvpoly_poly_lem_34 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) :
    aeval x (matrixDetDerivDef ρ).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1

theorem det_eq_of_mvpoly_poly_lem_8 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : Tangent2 ρ x v) (s : σ) (l : σ ⊕ ν) : aeval x (matrixDetDerivDef ρ).det * v s l = aeval x (mvpolyPolyMvpolyDef_170 ρ s l) := by
  rcases l with t | j
  · rw [hT.2.2.1 s t]
    by_cases hst : s = t <;> simp [mvpolyPolyMvpolyDef_170, hst]
  · set A : Matrix ν ν F := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hA
    set c : ν → F := fun i => aeval x (pderiv (.inl s) (ρ i)) with hc
    have hw : A *ᵥ (fun j => v s (.inr j)) = -c := by
      funext i
      have h := hT.2.2.2 s i
      rw [Fintype.sum_sum_type] at h
      simp only [hT.2.2.1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
      simp only [Matrix.mulVec, dotProduct, hA, hc, Matrix.of_apply, Pi.neg_apply]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      simpa [mul_comm] using h
    have h_step_hyp_41694 : A.det • (fun j => v s (.inr j)) = -A.cramer c := by
      rw [← map_neg, Matrix.cramer_eq_adjugate_mulVec, ← hw, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have h := congrFun h_step_hyp_41694 j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Matrix.cramer_apply] at h
    rw [matrix_det_eq_of_mvpoly_poly_lem_34, h]
    simp only [mvpolyPolyMvpolyDef_170, mvpolyPolyMatrixDef_72, map_neg, AlgHom.map_det]
    congr 2
    ext i k
    by_cases hk : k = j <;> simp [AlgHom.mapMatrix_apply, hk, hA, hc]

end MatrixLinearNs724

section Quotients

open Matrix

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

omit [Fintype σ] [DecidableEq σ] in
theorem det_card_prop_of_mvpoly_poly_lem_6 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, Bounded2 g (ρ i)) :
    Bounded2 (Fintype.card ν * (2 * g + Fintype.card ν)) (matrixDetDerivDef ρ).det :=
  det_card_prop_of_mvpoly_poly_lem_8 _ fun i _ => deriv_prop_of_mvpoly_poly_lem_30 (hρ i) _

omit [Fintype σ] in
theorem card_prop_of_mvpoly_poly_lem_16 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, Bounded2 g (ρ i)) (s : σ)
    (l : σ ⊕ ν) : Bounded2 (Fintype.card ν * (2 * g + Fintype.card ν)) (mvpolyPolyMvpolyDef_170 ρ s l) := by
  rcases l with t | j
  · by_cases hst : s = t
    · simpa [mvpolyPolyMvpolyDef_170, hst] using det_card_prop_of_mvpoly_poly_lem_6 hρ
    · simpa [mvpolyPolyMvpolyDef_170, hst] using mvpoly_poly_le_lem_90 (σ := σ ⊕ ν) (Fintype.card ν * (2 * g + Fintype.card ν))
  · refine mvpoly_poly_tot_deg_eq_lem_20 (det_card_prop_of_mvpoly_poly_lem_8 _ fun i k => ?_)
    simp only [Matrix.of_apply]
    split_ifs <;> exact deriv_prop_of_mvpoly_poly_lem_30 (hρ i) _

theorem matrix_det_eq_of_mvpoly_poly_lem_26 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : Tangent2 ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (∏ t, (matrixDetDerivDef ρ).det * X (I t)) * matrixDetDef_4 x v I =
      aeval x (Matrix.of fun s t => mvpolyPolyMvpolyDef_170 ρ s (I t)).det := by
  have hD : aeval x (matrixDetDerivDef ρ).det ≠ 0 := by rw [matrix_det_eq_of_mvpoly_poly_lem_34]; exact hT.2.1
  have h_eq_hyp_8270 : (Matrix.of fun s t => v s (I t) / x (I t)) = Matrix.of fun s t =>
      (aeval x (matrixDetDerivDef ρ).det * x (I t))⁻¹ * aeval x (mvpolyPolyMvpolyDef_170 ρ s (I t)) := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, ← det_eq_of_mvpoly_poly_lem_8 hT, div_eq_mul_inv, mul_inv]
    field_simp
  have artin_galois_le_lem_3434 := Matrix.det_mul_row (fun t => (aeval x (matrixDetDerivDef ρ).det * x (I t))⁻¹)
    (Matrix.of fun s t => aeval x (mvpolyPolyMvpolyDef_170 ρ s (I t)))
  simp only [Matrix.of_apply] at artin_galois_le_lem_3434
  rw [matrixDetDef_4, h_eq_hyp_8270, artin_galois_le_lem_3434, map_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [map_mul, aeval_X]
  rw [Finset.prod_eq_one fun t _ => mul_inv_cancel₀ (mul_ne_zero hD (hx t)), one_mul, AlgHom.map_det]
  congr 1

theorem abs_le_lem_2312 (g : ℕ) : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end Quotients

end CombinatoricsGraphQuotientsNs

open CombinatoricsGraphQuotientsNs in
theorem det_ne_zero_lem_162 : CombinatoricsGraphQuotientsNs := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (matrixDetDerivDef ρ).det ≠ 0 := by rw [matrix_det_eq_of_mvpoly_poly_lem_34]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have h1 : G g ≤ G^[99] g := by simpa using hG.1.core_arithmetic_le_lem_2330 (i := 1) (j := 99) (b := g) (by norm_num) le_rfl
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := ((abs_le_lem_2312 g).trans (hG.1.2 g)).trans (h1.trans (hG.2 g))
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have h_eq_hyp_6446 : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, witt_subspace_prop_of_mvpoly_poly_lem_190 h_eq_hyp_6446 (card_prop_of_mvpoly_poly_lem_16 hρ s l),
    witt_subspace_prop_of_mvpoly_poly_lem_190 h_eq_hyp_6446 (det_card_prop_of_mvpoly_poly_lem_6 hρ), hD, det_eq_of_mvpoly_poly_lem_8 hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((det_eq_of_mvpoly_poly_lem_8 hT' s l).trans (det_eq_of_mvpoly_poly_lem_8 hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, mvpoly_poly_le_lem_90 _, mvpoly_poly_eq_lem_34 _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, matrixDetDef_4]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (det_card_prop_of_mvpoly_poly_lem_8 _ fun s t => card_prop_of_mvpoly_poly_lem_16 hρ s (I t)),
    witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun t _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (det_card_prop_of_mvpoly_poly_lem_6 hρ) (mvpoly_poly_inj_le_lem_8 (I t))),
    ?_, matrix_det_eq_of_mvpoly_poly_lem_26 hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)

end Arithmetic2.V.EffectiveForm
