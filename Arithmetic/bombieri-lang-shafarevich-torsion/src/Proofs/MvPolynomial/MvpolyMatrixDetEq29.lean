import Proofs.NumberField.NumberFieldPlaceMvpoly38
import Proofs.MvPolynomial.MvpolyPolyMatrix9

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs108
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open Fintype (card)

namespace AuxNs2603

variable {F : Type} [Field F]

theorem aeval_eq_of_mvpoly_lem_60 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_636 c x P = aeval (Sum.elim c x) P := by
  rw [aux_sym_636, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aux_sym_2151 {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem mvpoly_lem_10 {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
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

theorem mvpoly_aeval_eq_lem_48 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = aux_sym_636 c x (pderiv (Sum.inr l) q) := by
  rw [mvpoly_lem_10, aux_sym_2151, aeval_eq_of_mvpoly_lem_60]

theorem det_eq_of_matrix_ring_hom_lem_3 {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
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

theorem mvpoly_lem_256 {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    aux_sym_388 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using AuxNs3435.mvpoly_lem_66 (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  · simpa using AuxNs3435.mvpoly_lem_66 (σ := τ) (g := g) (m := 0) (by simp)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : AuxNs455 σ r)

def aux_sym_2690 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l =>
    Sum.elim (fun j => if l = .inl j then 1 else 0) (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def mvpolyDef_300 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

omit [Fintype σ] in
theorem aux_lem_1313 {g : ℕ} (hS : 𝓛.AuxNs32 g) (a l : σ ⊕ Fin r) :
    aux_sym_388 (2 * g) (aux_sym_2690 𝓛 a l) := by
  rcases a with j | i
  · exact mvpoly_lem_256 _ _
  · exact AuxNs3435.mvpoly_lem_307 (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem aux_lem_6653 (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    aux_sym_388 (2 * g) (mvpolyDef_300 𝓛 i a) := by
  rcases a with j | i'
  · exact mvpoly_lem_256 _ _
  · simpa [mvpolyDef_300] using mvpoly_lem_256 (τ := 𝓛.γ ⊕ (σ ⊕ Fin r)) (2 * g) False

variable {𝓛} {c : 𝓛.γ → F} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
  {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

theorem eq_zero_of_matrix_lem_17 (h_step_31185 : aux_sym_6738 𝓛 c x V A) (u : σ ⊕ Fin r → F)
    (hu : ((aux_sym_636 c x).mapMatrix (aux_sym_2690 𝓛)).mulVec u = 0) : u = 0 := by
  have hσ : ∀ j, u (.inl j) = 0 := fun j => by
    have h := congrFun hu (.inl j)
    simpa [aux_sym_2690, Matrix.mulVec, dotProduct, apply_ite] using h
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => aux_sym_636 c x (pderiv (.inr (.inr m)) (𝓛.ρ i)) with aux_sym_5952
  have aux_sym_6395 : J.det ≠ 0 := by
    have h := h_step_31185.aeval_fld_4
    rw [aux_sym_343, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [aux_sym_5952, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      AlgHom.coe_toRingHom]
    rw [mvpoly_aeval_eq_lem_48]
  have aux_sym_6589 : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := congrFun hu (.inr i)
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, aux_sym_2690,
      Matrix.of_apply, Sum.elim_inr, Pi.zero_apply, Fintype.sum_sum_type, hσ, mul_zero,
      Finset.sum_const_zero, zero_add] at h
    simpa [aux_sym_5952, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 aux_sym_6589
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

theorem det_ne_zero_lem_12 (h_step_31185 : aux_sym_6738 𝓛 c x V A) : aux_sym_636 c x (aux_sym_2690 𝓛).det ≠ 0 := by
  intro h0
  rw [RingHom.map_det] at h0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hu0 (eq_zero_of_matrix_lem_17 h_step_31185 u hu)

theorem matrix_eq_lem_17 (h_step_31185 : aux_sym_6738 𝓛 c x V A) (i : σ) :
    ((aux_sym_636 c x).mapMatrix (aux_sym_2690 𝓛)).mulVec (V i) = aux_sym_636 c x ∘ mvpolyDef_300 𝓛 i := by
  funext a
  rcases a with j | i'
  · simp [Matrix.mulVec, dotProduct, aux_sym_2690, mvpolyDef_300, apply_ite, h_step_31185.dual i j]
  · simpa [Matrix.mulVec, dotProduct, aux_sym_2690, mvpolyDef_300] using h_step_31185.tangent i i'

end AuxNs2603

open AuxNs2603 in
theorem aux_lem_19071 : AuxNs2603 := by
  intro F _ _ s r g 𝓛 c x V A hS hg h_step_31185 a l
  have hsize : card (Fin s ⊕ Fin r) * (2 * g + card (Fin s ⊕ Fin r)) ≤ (g + 1) ^ 3 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h1 : (s + r) * (2 * g + (s + r)) ≤ g * (3 * g) :=
      Nat.mul_le_mul hg (by omega)
    have h2 : (g + 1) ^ 3 = g * (3 * g) + (g ^ 3 + 3 * g + 1) := by ring
    exact h1.trans (h2 ▸ Nat.le_add_right _ _)
  refine ⟨((aux_sym_2690 𝓛).updateCol l (mvpolyDef_300 𝓛 a)).det, (aux_sym_2690 𝓛).det, ?_, ?_, ?_, ?_⟩
  · refine AuxNs3435.aux_sym_6714 hsize (AuxNs3435.det_of_mvpoly_matrix_lem_9 _ fun i j => ?_)
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact aux_lem_6653 𝓛 g a i
    · exact aux_lem_1313 𝓛 hS i j
  · exact AuxNs3435.aux_sym_6714 hsize
      (AuxNs3435.det_of_mvpoly_matrix_lem_9 _ fun i j => aux_lem_1313 𝓛 hS i j)
  · rw [← aeval_eq_of_mvpoly_lem_60]
    exact det_ne_zero_lem_12 h_step_31185
  · rw [← aeval_eq_of_mvpoly_lem_60, ← aeval_eq_of_mvpoly_lem_60]
    exact det_eq_of_matrix_ring_hom_lem_3 _ _ _ _ (matrix_eq_lem_17 h_step_31185 a) l

end aux_sym_5167.AuxNs1036
