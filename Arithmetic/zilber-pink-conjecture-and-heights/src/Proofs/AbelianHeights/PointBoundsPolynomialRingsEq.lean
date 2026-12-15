import Proofs.WittSubspace.PointBoundsMvpolyPolyInf
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp

noncomputable section
namespace Arithmetic2.PointBounds
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518 AbcStatement Height
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 IsMatrixDerivSumEqZeroPred height_2)
variable {F : Type} [Field F]

namespace AbelianHeightsNs422
variable {γ ι : Type}

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 (c : γ → F) (y : ι → F) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with k | l <;> simp

theorem abelian_heights_eq_of_mvpoly_poly_lem_62 {σ ν : Type} (c : γ → F) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    subst c (rename (Sum.map id (Sum.inl : σ → σ ⊕ ν)) f) = rename Sum.inl (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with k | l <;> simp

theorem deriv_eq_zero_of_mvpoly_poly_lem_2 {σ ν : Type} (j : ν) (q : MvPolynomial σ F) :
    pderiv (Sum.inr j) (rename (Sum.inl : σ → σ ⊕ ν) q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hj => ?_
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename Sum.inl q hj)
  exact Sum.inl_ne_inr hi

def mvpolyPolyDef_368 {σ : Type} {r : ℕ} (𝓛 : PolynomialRingsNs116 σ r) (i : σ ⊕ Fin r) : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ i

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem polynomial_rings_prop_lem_80 {𝓛 : PolynomialRingsNs116 σ r} {g : ℕ} (h : 𝓛.PolynomialRingsNs10 g) (i : σ ⊕ Fin r) : Bounded2 g (mvpolyPolyDef_368 𝓛 i) := by
  rcases i with i | j
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 (h.2.1 i) _
  · exact h.2.2 j

theorem polynomial_rings_eq_of_deriv_lem_6 {𝓛 : PolynomialRingsNs116 σ r} {c₀ : 𝓛.γ → F}
    {x : σ ⊕ Fin r → F} {V A} (h : ArtinGaloisNs1958 𝓛 c₀ x V A) (hs : 𝓛.s = 0) :
    IsMvpolyPolyPropPred238 (∅ : Finset (σ ⊕ Fin r)) (fun i => subst c₀ (mvpolyPolyDef_368 𝓛 i)) x := by
  have hT : ∀ i, i ∉ Finset.univ.map 𝓛.e := fun i hi => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 hi
    exact absurd j.2 (by omega)
  refine ⟨fun i _ => ?_, fun v _ core_arithmetic_eq_lem_15176 => ?_⟩
  · rcases i with i | j
    · simp only [mvpolyPolyDef_368, Sum.elim_inl, abelian_heights_eq_of_mvpoly_poly_lem_62, aeval_rename]
      exact h.etale.1 i (hT i)
    · have := h.zero j
      simp only [mvpolyPolyDef_368, Sum.elim_inr, polynomial_rings_eq_of_mvpoly_poly_lem_232]
      simpa [abelianHeightsDef_36, aeval_def] using this
  · have h_supp_mem_hyp_54 : (fun i => v (.inl i)) = 0 := by
      refine h.etale.2 _ (fun l hl => absurd hl (hT l)) fun i _ => ?_
      have := core_arithmetic_eq_lem_15176 (.inl i) (Finset.notMem_empty _)
      simpa [Fintype.sum_sum_type, mvpolyPolyDef_368, abelian_heights_eq_of_mvpoly_poly_lem_62, pderiv_rename Sum.inl_injective,
        deriv_eq_zero_of_mvpoly_poly_lem_2, aeval_rename, eval_rename] using this
    have h_lin_indep_not_hyp : (fun j => v (.inr j)) = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      apply h.prop_fld_1786
      rw [matrixDetDerivDef, AlgHom.map_det]
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, coeff_ne_zero_of_val_lem, funext fun j => ?_⟩
      have := core_arithmetic_eq_lem_15176 (.inr j) (Finset.notMem_empty _)
      rw [Fintype.sum_sum_type] at this
      simp only [mvpolyPolyDef_368, Sum.elim_inr, fun i => congrFun h_supp_mem_hyp_54 i, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    funext l
    rcases l with l | l
    · exact congrFun h_supp_mem_hyp_54 l
    · exact congrFun h_lin_indep_not_hyp l

theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 (c : γ → F) (y : F) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp

theorem abelian_heights_le_lem_62 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : a * b ≤ G b ∧ b ≤ G b := by
  have key : a * b ≤ (a + b + 2) ^ 2 ∧ b ≤ (a + b + 2) ^ 2 :=
    ⟨by nlinarith, (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow two_ne_zero _)⟩
  have deriv_coeff_nat_deg_le_lem_6 : (a + b + 2) ^ 2 ≤ coreArithmeticDef_1626 a b :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  exact ⟨key.1.trans (deriv_coeff_nat_deg_le_lem_6.trans (hG.2 b)), key.2.trans (deriv_coeff_nat_deg_le_lem_6.trans (hG.2 b))⟩

theorem core_arithmetic_le_lem_262 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (abelian_heights_le_lem_62 hG _).2

theorem val_iff_lem_104 [NumberField F] {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (witt_subspace_prop_of_mvpoly_poly_lem_138 : Lang.AbelianHeightsNs158 G)
    (coreArithmeticDef_1500 : PolynomialRingsNs1758 a G) {g : ℕ} {𝓛 : PolynomialRingsNs116 σ r} {c₀ : 𝓛.γ → F}
    {x : σ ⊕ Fin r → F} {V A} (hcard : card σ + r ≤ a)
    (hsize : 𝓛.PolynomialRingsNs10 g) (h : ArtinGaloisNs1958 𝓛 c₀ x V A) (hs : 𝓛.s = 0) (l : σ ⊕ Fin r) :
    ht (x l) ≤ G (G (G g)) * height_2 c₀ := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < coreArithmeticDef_1626 a g := by unfold coreArithmeticDef_1626; positivity
    exact hpos.trans_le (hG.2 g)
  obtain ⟨P, hPb, hP0, hPx⟩ := coreArithmeticDef_1500 (G g) F F 𝓛.γ (σ ⊕ Fin r) c₀ ∅ (mvpolyPolyDef_368 𝓛) (X (.inr l)) x
    (by simp [Fintype.card_sum]; omega)
    (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 ((abelian_heights_le_lem_62 hG g).2) (polynomial_rings_prop_lem_80 hsize i))
    (witt_subspace_prop_of_mvpoly_poly_lem_190 hg (mvpoly_poly_inj_le_lem_8 _)) (polynomial_rings_eq_of_deriv_lem_6 h hs)
  set e : 𝓛.γ ⊕ Option ↥(∅ : Finset (σ ⊕ Fin r)) → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ (f : Option ↥(∅ : Finset (σ ⊕ Fin r)) → F), f = fun _ => f none := by
    intro f; funext o; rcases o with _ | ⟨t, ht⟩
    · rfl
    · exact absurd ht (Finset.notMem_empty t)
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c₀).toRingHom y =
      aeval (Sum.elim c₀ fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c₀) ∘ e = Sum.elim c₀ fun _ => y := by
      funext o; rcases o with k | o <;> rfl
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_666, aeval_rename, hcomp]
  have hsub : ∀ f : Option ↥(∅ : Finset (σ ⊕ Fin r)) → F, aeval f (subst c₀ P) =
      aeval (Sum.elim c₀ fun _ => f none) P := by
    intro f; rw [polynomial_rings_eq_of_mvpoly_poly_lem_232]; conv_lhs => rw [hunique f]
  have hbound := witt_subspace_prop_of_mvpoly_poly_lem_138 (G (G g)) F 𝓛.γ c₀ (x l) _ (combinatorics_graph_prop_of_mvpoly_poly_lem_118 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hPb e))
    (by
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c₀ P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [core_arithmetic_eq_lem_7230])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  exact hbound

omit [Fintype σ] [DecidableEq σ] in
theorem sum_le_lem_770 [NumberField F] {𝓛 : PolynomialRingsNs116 σ r} {c₀ : 𝓛.γ → F}
    : 0 ≤ height_2 c₀ := by
  unfold height_2
  have : ∀ k, 0 ≤ ht (c₀ k) := fun k => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => this k
  linarith

end AbelianHeightsNs422

open AbelianHeightsNs422 in
theorem abelian_heights_eq_lem_1404 : AbelianHeightsNs422 := by
  intro a G G' core_arithmetic_exists_lem_630 witt_subspace_prop_of_mvpoly_poly_lem_138 coreArithmeticDef_1500 F _ _ σ _ _ r g 𝓛 c₀ x V A hcard hsize h hs
  have h_step_hyp_46074 := val_iff_lem_104 core_arithmetic_exists_lem_630.1 witt_subspace_prop_of_mvpoly_poly_lem_138 coreArithmeticDef_1500 hcard hsize h hs
  have hconst : ((a * G (G (G g)) : ℕ) : ℝ) ≤ G' g := by
    have h1 : a * G (G (G g)) ≤ G^[4] g := (abelian_heights_le_lem_62 core_arithmetic_exists_lem_630.1 _).1
    have h2 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact core_arithmetic_le_lem_262 core_arithmetic_exists_lem_630.1 5 _
    exact_mod_cast (h1.trans h2).trans (core_arithmetic_exists_lem_630.2 g)
  calc ∑ l, ht (x l) ≤ ∑ _l : σ ⊕ Fin r, (G (G (G g)) : ℝ) * height_2 c₀ :=
        Finset.sum_le_sum fun l _ => h_step_hyp_46074 l
    _ = ((card σ + r : ℕ) : ℝ) * (G (G (G g)) * height_2 c₀) := by
        simp [Finset.sum_const, Fintype.card_sum]
    _ ≤ ((a * G (G (G g)) : ℕ) : ℝ) * height_2 c₀ := by
        rw [Nat.cast_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg (Nat.cast_nonneg _) sum_le_lem_770)
    _ ≤ G' g * height_2 c₀ := mul_le_mul_of_nonneg_right hconst sum_le_lem_770

end Arithmetic2.PointBounds
