import Proofs.WittSubspace.FixedDegreeDefsMatrixMatrix194
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.RelativeForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)

namespace MatrixLinearNs1008

variable {F : Type} [Field F]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_400 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 c x P = aeval (Sum.elim c x) P := by
  rw [abelianHeightsDef_36, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem deriv_eq_of_mvpoly_poly_lem_6 {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem deriv_eq_of_mvpoly_poly_lem_76 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = abelianHeightsDef_36 c x (pderiv (Sum.inr l) q) := by
  rw [deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_232, polynomial_rings_eq_of_mvpoly_poly_lem_400]

theorem det_eq_of_matrix_lem_120 {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing S] (f : R →+* S) (M : Matrix ι ι R) (b : ι → R) (v : ι → S)
    (h : (f.mapMatrix M).mulVec v = f ∘ b) (l : ι) :
    f M.det * v l = f (M.updateCol l b).det := by
  have key : (f.mapMatrix M).cramer (f ∘ b) = (f.mapMatrix M).det • v := by
    rw [← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hl := congrFun key l
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hl
  rw [RingHom.map_det, RingHom.map_det, ← hl, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_updateCol]

theorem mvpoly_poly_prop_lem_316 {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded2 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  · simpa using CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (σ := τ) (g := g) (m := 0) (by simp)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : PolynomialRingsNs116 σ r)

def mvpolyPolyDef_368 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l =>
    Sum.elim (fun j => if l = .inl j then 1 else 0) (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def mvpolyPolyDef_1256 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

omit [Fintype σ] in
theorem polynomial_rings_prop_lem_80 {g : ℕ} (hS : 𝓛.PolynomialRingsNs10 g) (a l : σ ⊕ Fin r) :
    Bounded2 (2 * g) (mvpolyPolyDef_368 𝓛 a l) := by
  rcases a with j | i
  · exact mvpoly_poly_prop_lem_316 _ _
  · exact CombinatoricsGraphNs518.deriv_prop_of_mvpoly_poly_lem_30 (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem polynomial_rings_prop_lem_412 (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    Bounded2 (2 * g) (mvpolyPolyDef_1256 𝓛 i a) := by
  rcases a with j | i'
  · exact mvpoly_poly_prop_lem_316 _ _
  · simpa [mvpolyPolyDef_1256] using mvpoly_poly_prop_lem_316 (τ := 𝓛.γ ⊕ (σ ⊕ Fin r)) (2 * g) False

variable {𝓛} {c : 𝓛.γ → F} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
  {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

theorem polynomial_rings_eq_zero_of_matrix_lem_2 (h_le_hyp_8720 : ArtinGaloisNs1958 𝓛 c x V A) (u : σ ⊕ Fin r → F)
    (hu : ((abelianHeightsDef_36 c x).mapMatrix (mvpolyPolyDef_368 𝓛)).mulVec u = 0) : u = 0 := by
  have hσ : ∀ j, u (.inl j) = 0 := fun j => by
    have h := congrFun hu (.inl j)
    simpa [mvpolyPolyDef_368, Matrix.mulVec, dotProduct, apply_ite] using h
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => abelianHeightsDef_36 c x (pderiv (.inr (.inr m)) (𝓛.ρ i)) with matrix_eq_zero_lem_168
  have diff_det_eq_of_matrix_lem_6 : J.det ≠ 0 := by
    have h := h_le_hyp_8720.prop_fld_1786
    rw [matrixDetDerivDef, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [matrix_eq_zero_lem_168, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      AlgHom.coe_toRingHom]
    rw [deriv_eq_of_mvpoly_poly_lem_76]
  have core_arithmetic_eq_lem_15176 : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := congrFun hu (.inr i)
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, mvpolyPolyDef_368,
      Matrix.of_apply, Sum.elim_inr, Pi.zero_apply, Fintype.sum_sum_type, hσ, mul_zero,
      Finset.sum_const_zero, zero_add] at h
    simpa [matrix_eq_zero_lem_168, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero diff_det_eq_of_matrix_lem_6 core_arithmetic_eq_lem_15176
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

theorem det_ne_zero_lem_30 (h_le_hyp_8720 : ArtinGaloisNs1958 𝓛 c x V A) : abelianHeightsDef_36 c x (mvpolyPolyDef_368 𝓛).det ≠ 0 := by
  intro h0
  rw [RingHom.map_det] at h0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hu0 (polynomial_rings_eq_zero_of_matrix_lem_2 h_le_hyp_8720 u hu)

theorem matrix_eq_lem_96 (h_le_hyp_8720 : ArtinGaloisNs1958 𝓛 c x V A) (i : σ) :
    ((abelianHeightsDef_36 c x).mapMatrix (mvpolyPolyDef_368 𝓛)).mulVec (V i) = abelianHeightsDef_36 c x ∘ mvpolyPolyDef_1256 𝓛 i := by
  funext a
  rcases a with j | i'
  · simp [Matrix.mulVec, dotProduct, mvpolyPolyDef_368, mvpolyPolyDef_1256, apply_ite, h_le_hyp_8720.dual i j]
  · simpa [Matrix.mulVec, dotProduct, mvpolyPolyDef_368, mvpolyPolyDef_1256] using h_le_hyp_8720.tangent i i'

end MatrixLinearNs1008

open MatrixLinearNs1008 in
theorem det_ne_zero_lem_112 : MatrixLinearNs1008 := by
  intro F _ _ s r g 𝓛 c x V A hS hg h_le_hyp_8720 a l
  have hsize : card (Fin s ⊕ Fin r) * (2 * g + card (Fin s ⊕ Fin r)) ≤ (g + 1) ^ 3 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h1 : (s + r) * (2 * g + (s + r)) ≤ g * (3 * g) :=
      Nat.mul_le_mul hg (by omega)
    have h2 : (g + 1) ^ 3 = g * (3 * g) + (g ^ 3 + 3 * g + 1) := by ring
    exact h1.trans (h2 ▸ Nat.le_add_right _ _)
  refine ⟨((mvpolyPolyDef_368 𝓛).updateCol l (mvpolyPolyDef_1256 𝓛 a)).det, (mvpolyPolyDef_368 𝓛).det, ?_, ?_, ?_, ?_⟩
  · refine CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hsize (CombinatoricsGraphNs518.det_card_prop_of_mvpoly_poly_lem_8 _ fun i j => ?_)
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact polynomial_rings_prop_lem_412 𝓛 g a i
    · exact polynomial_rings_prop_lem_80 𝓛 hS i j
  · exact CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hsize
      (CombinatoricsGraphNs518.det_card_prop_of_mvpoly_poly_lem_8 _ fun i j => polynomial_rings_prop_lem_80 𝓛 hS i j)
  · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_400]
    exact det_ne_zero_lem_30 h_le_hyp_8720
  · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_400, ← polynomial_rings_eq_of_mvpoly_poly_lem_400]
    exact det_eq_of_matrix_lem_120 _ _ _ _ (matrix_eq_lem_96 h_le_hyp_8720 a) l

end Arithmetic2.FixedDegree
