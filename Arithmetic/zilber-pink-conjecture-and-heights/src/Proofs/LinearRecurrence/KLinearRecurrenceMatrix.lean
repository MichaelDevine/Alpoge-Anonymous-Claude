import Proofs.MatrixLinear.KMatrixLinearEqPart5
import Proofs.MatrixLinear.UMatrixLinearExistsPart2
import Proofs.MatrixLinear.UGaloisMem4
import Proofs.MatrixLinear.MatrixLinearNs2288MatrixLinearEq

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.ArtinGaloisNs3102.K
open Matrix Polynomial PureShimura.L
open Lie (matrix_linear_le_of_matrix_lem_2 MatrixLinearNs34)
open NormedSpace (exp)
open Lie Top Top.U
variable {D G H : PolynomialRingsNs280}

theorem linear_recurrence_prop_of_matrix_lem_4 {α : Matrix (Fin G.n) (Fin D.n) ℂ} {β : Matrix (Fin D.n) (Fin G.n) ℂ} (e : β * α = 1) {x y}
    (h : ad G.L ℂ y * α = α * ad D.L ℂ x) (a : ArtinGaloisNs2546 G.L y) : ArtinGaloisNs2546 D.L x := by
  simpa only [← Matrix.mul_assoc, e, one_mul, ArtinGaloisNs2546] using congrArg (β * ·) ((matrix_abs_eq_lem_8 h 3).symm.trans ((congrArg (· * α) a).trans h))
theorem submodule_mem_of_matrix_lem_2 {β : Matrix (Fin D.n) (Fin G.n) ℂ} (h : MatrixLinearNs2806 G.L D.L β) {x y} (c : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 G.L ℂ) x y) : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) (β *ᵥ x) (β *ᵥ y) :=
  matrix_eq_lem_2710 _ _ (fun _ _ => (mulVec_sub _ _ _).symm) (fun _ _ => (h.matrix_linear_le_of_matrix_lem_2 _ _).symm) c
theorem abs_eq_zero_of_submodule_lem {K : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)} (h : ∀ x, ∀ y ∈ K, matrix_linear_le_of_matrix_lem_2 D.L ℂ x y ∈ K) {x y} (c : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x y) (m : y ∈ K) : x ∈ K := by
  induction c with
  | refl => exact m
  | tail _ e i => exact i (e.elim (fun e => (K.sub_mem_iff_right m).1 (e ▸ h _ _ m)) fun e => (K.sub_mem_iff_left m).1 (e ▸ h _ _ m))
theorem core_arithmetic_eq_lem_114 {x e f h : IsPolynomialRingsEqPred490 D.n ℂ} (a : matrix_linear_le_of_matrix_lem_2 D.L ℂ x e = e) (b : matrix_linear_le_of_matrix_lem_2 D.L ℂ x f = -f) (c : matrix_linear_le_of_matrix_lem_2 D.L ℂ x h = 0) (d : matrix_linear_le_of_matrix_lem_2 D.L ℂ e f = h)
    (p : matrix_linear_le_of_matrix_lem_2 D.L ℂ h e = 2 • e) (q : matrix_linear_le_of_matrix_lem_2 D.L ℂ h f = -(2 • f)) : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x (x - h) := by
  refine ((Relation.ReflTransGen.single (b := x + e) (.inl ?_)).tail (c := x - h + f) (.inr ?_)).tail (.inl ?_) <;>
    unfold matrix_linear_le_of_matrix_lem_2 at * <;> simp only [matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7996, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, matrix_linear_eq_zero_lem_986, matrix_eq_lem_1910 e x, matrix_eq_lem_1910 e h,
      matrix_eq_lem_1910 f x, matrix_eq_lem_1910 f h, matrix_eq_lem_1910 h x, a, b, c, d, p, q] <;> module
theorem det_eq_lem_342 {c : ℂ} {x y : IsPolynomialRingsEqPred490 D.n ℂ} (a : ArtinGaloisNs2546 D.L x) (z : y ≠ 0) (h : matrix_linear_le_of_matrix_lem_2 D.L ℂ x y = c • y) : c = 0 ∨ c = 1 ∨ c = -1 := by
  have := congrArg (· *ᵥ y) a
  simp only [pow_three, ← mulVec_mulVec, show ad D.L ℂ x *ᵥ y = _ from h, mulVec_smul, smul_smul] at this
  simpa only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using
    (by linear_combination smul_left_injective ℂ z this : c * ((c - 1) * (c + 1)) = 0)

theorem threeSiteGhzOrWittVar : IsLinearRecurrenceEqPred230 := fun val_exists_lem_92 _ schemes_curves_eq_lem_2204 D E r A P n x x' a a' s => by
  obtain ⟨μ₀, u⟩ := schemes_curves_eq_lem_2204 r A P.matrix_linear_le_lem_378.1 n
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, p, rfl, matrix_eq_lem_2552, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, p1, p2⟩ := polynomialRingsDef_2 P D.mem
  replace mvpolyPolyDef_950 : ∀ x y, matrix_linear_le_of_matrix_lem_2 D.L ℂ (j x) (j y) = j ⁅x, y⁆ := fun x y => (mvpolyPolyDef_950 x y).symm
  have pr : ∀ x y, matrix_linear_le_of_matrix_lem_2 D.L ℂ x (p *ᵥ y) = p *ᵥ matrix_linear_le_of_matrix_lem_2 D.L ℂ x y := fun x y => by rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, mulVec_mulVec, mulVec_mulVec, (p1 x).2]
  have pl : ∀ x y, matrix_linear_le_of_matrix_lem_2 D.L ℂ (p *ᵥ x) y = p *ᵥ matrix_linear_le_of_matrix_lem_2 D.L ℂ x y := fun x y =>
    (matrix_eq_lem_1910 _ _).trans ((congrArg _ (pr y x)).trans (by rw [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910, mulVec_neg, neg_neg, matrix_linear_le_of_matrix_lem_2]))
  have pp : ∀ x, p *ᵥ p *ᵥ x = p *ᵥ x := fun x => p2 _ (p1 x).1
  have IsSchemesCurvesNeZeroPred10 : ∀ d, (∀ i, matrix_linear_le_of_matrix_lem_2 D.L ℂ d (P.e i) = 0 ∧ matrix_linear_le_of_matrix_lem_2 D.L ℂ d (P.f i) = 0) ↔ p *ᵥ d = 0 := fun d => ⟨fun h => matrix_linear_eq_zero_lem_210 D.mem
    (ext_iff_mulVec.2 fun v => (pl d v).trans ((pr d v).symm.trans ((LT.A.core_arithmetic_prop_lem_1694 (W := LinearMap.ker (ad D.L ℂ d).mulVecLin)
      (fun y k z l => (matrix_linear_eq_lem_128 d y z).trans (by
        rw [show _ *ᵥ y = 0 from k, show ad D.L ℂ d *ᵥ z = 0 from l, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero])) h (p1 v).1).trans
          (zero_mulVec v).symm))), fun h i => by
    rw [← p2 _ (LT.A.submodule_mem_lem_332 i), ← p2 _ (LT.A.submodule_le_lem_174 i), pr, pr, ← pl, ← pl, h, matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, sum_eq_zero_lem_176]; simp⟩
  have he : ∀ (z : H) i, matrix_linear_le_of_matrix_lem_2 D.L ℂ (j z) (P.e i) = b.baseSupp i z • P.e i ∧ matrix_linear_le_of_matrix_lem_2 D.L ℂ (j z) (P.f i) = -b.baseSupp i z • P.f i :=
    fun z i => by
      rw [← (core_arithmetic_eq_lem_9840 i).1, ← (core_arithmetic_eq_lem_9840 i).2, mvpolyPolyDef_950, mvpolyPolyDef_950, neg_smul, ← map_smul, ← map_smul, b.baseSupp_apply_smul_e, b.baseSupp_apply_smul_f, map_neg,
        neg_neg]
      exact ⟨rfl, rfl⟩
  have h0 : ∀ z : H, (∀ i, b.baseSupp i z = 0) → j z = 0 := fun z h =>
    (p2 _ (prop_fld_68.le ⟨z, rfl⟩)).symm.trans ((IsSchemesCurvesNeZeroPred10 _).1 fun i => by simpa [h] using he z i)
  have submodule_eq_lem_354 : ∀ a : 𝔤, ArtinGaloisNs2546 D.L (j a) → j a ≠ 0 → ∃ z : H, CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) (j a) (j z) ∧ ∀ i, b.baseSupp i z = μ₀ i := fun a g a0 => by
    let := b.isCartanSubalgebra
    have jp : ∀ (e : 𝔤) (i : ℕ) y, ad D.L ℂ (j e) ^ i *ᵥ j y = j ((LieAlgebra.ad ℂ 𝔤 e ^ i) y) := fun e i => i.rec (by simp) fun i h y => by
      rw [pow_succ, pow_succ, ← mulVec_mulVec, show _ *ᵥ j y = _ from mvpolyPolyDef_950 e y, h]; rfl
    obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := val_exists_lem_92 𝔤 H a (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ 3 - X) tensor_liouville_le_lem_126
      (LinearMap.ext fun y => matrix_eq_lem_2552 (by simp [← jp, show ad D.L ℂ (j a) ^ 3 = _ from g, ← mvpolyPolyDef_950, matrix_linear_le_of_matrix_lem_2])))
    have c : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) (j a) (j (⟨_, complexAnalyticDef_38⟩ : H)) := by
      dsimp only
      clear complexAnalyticDef_38
      induction w with
      | nil => exact .refl
      | cons e w i =>
        replace i := i fun e m => abelianHeightsDef_260 e (.tail _ m)
        refine i.trans ((congrArg _ ?_).mp (matrix_linear_eq_lem_1146 (abs_eq_lem_666 i g).1 (j e)))
        rw [has_deriv_eq_of_matrix_lem_6 (N := Module.finrank ℂ 𝔤) (by
          rw [jp, ← aeval_X_pow (R := ℂ), ← (abelianHeightsDef_260 e (.head _)).charpoly_eq_X_pow_finrank, LinearMap.aeval_self_charpoly]; simp)]
        simp [jp]
    generalize (⟨_, complexAnalyticDef_38⟩ : H) = z at c
    choose μ m using fun i => show ∃ k : ℤ, b.baseSupp i z = k from (det_eq_lem_342 (abs_eq_lem_666 c g).1 (P.mem i).1 (he z i).1).elim
      (⟨0, by simpa using ·⟩) (·.elim (⟨1, by simpa using ·⟩) (⟨-1, by simpa using ·⟩))
    obtain ⟨s, o, rfl⟩ := u μ (fun v r => by
      obtain ⟨y, sumDef_200, e⟩ := LT.sum_eq_lem_1302 b id r
      have := det_eq_lem_342 (abs_eq_lem_666 c g).1 ((map_ne_zero_iff j matrix_eq_lem_2552).2 sumDef_200) ((mvpolyPolyDef_950 _ _).trans ((congrArg j (e z)).trans (map_smul _ _ _)))
      rw [show ∑ k, v k * b.baseSupp (id k) z = (v ⬝ᵥ μ : ℤ) by simp [m, dotProduct]] at this
      norm_cast at this
      rcases this with e | e | e <;> simp [e]) fun e => a0 (abs_eq_zero_of_submodule_lem (K := ⊥) (fun x y k => by rw [show y = 0 from k]; exact mulVec_zero _)
        c (h0 z (by simp [m, e])))
    clear u
    induction o with
    | z => exact ⟨z, c, by simpa using m⟩
    | s s i _ h =>
      obtain ⟨y, c, m⟩ := h
      refine ⟨y - b.baseSupp i y • b.h' i, c.trans ?_, fun k => by
        simp [m, b.baseSupp_apply_h', vecMul_transpose, mulVec_add, sub_sub, mul_comm]⟩
      have q := he y i
      have q0 : matrix_linear_le_of_matrix_lem_2 D.L ℂ (j y) (j (b.h i)) = 0 := (mvpolyPolyDef_950 _ _).trans ((congrArg j (congrArg Subtype.val
        (b.isLieAbelian_cartan.trivial y (b.h' i)))).trans (map_zero j))
      have witt_subspace_eq_lem_336 := (mvpolyPolyDef_950 _ _).trans (congrArg j (b.sl2 i).lie_e_f)
      have core_arithmetic_exists_lem_182 := (mvpolyPolyDef_950 _ _).trans ((congrArg j (b.sl2 i).lie_h_e_nsmul).trans (map_nsmul _ _ _))
      have matrix_linear_ne_zero_lem_334 := (mvpolyPolyDef_950 _ _).trans ((congrArg j (b.sl2 i).lie_h_f_nsmul).trans ((map_neg _ _).trans (congrArg _ (map_nsmul _ _ _))))
      simp only [core_arithmetic_eq_lem_9840] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
      change CoreArithmeticNs3204 _ _ (j (y - _ • b.h i))
      rcases det_eq_lem_342 (abs_eq_lem_666 c g).1 (P.mem i).1 q.1 with e | e | e <;>
        simp only [e, zero_smul, sub_zero, neg_smul, one_smul, neg_neg, map_sub, map_neg] at q ⊢
      exacts [.refl, core_arithmetic_eq_lem_114 q.1 q.2 q0 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334, core_arithmetic_eq_lem_114 q.2 q.1 ((mulVec_neg _ _).trans (neg_eq_zero.2 q0)) ((matrix_eq_lem_1910 _ _).trans
        (congrArg _ witt_subspace_eq_lem_336)) (by rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_11984, neg_mulVec]; exact neg_eq_iff_eq_neg.2 matrix_linear_ne_zero_lem_334) (by
          rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_11984, neg_mulVec]; exact congrArg _ core_arithmetic_exists_lem_182)]
  have one : ∀ x x', ArtinGaloisNs2546 D.L x → ArtinGaloisNs2546 D.L x' → (p *ᵥ x = 0 ↔ p *ᵥ x' = 0) → CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x (p *ᵥ x' + (x - p *ᵥ x)) := fun x x' a a' s => by
    have g : ∀ x, ArtinGaloisNs2546 D.L x → ∃ y, j y = p *ᵥ x ∧ ArtinGaloisNs2546 D.L (j y) := fun x a => (prop_fld_68.ge (p1 x).1).imp fun y e => ⟨e, ext_iff_mulVec.2 fun v => by
      simpa only [e, pow_three, ← mulVec_mulVec, ← matrix_linear_le_of_matrix_lem_2.eq_1, pl, pr, pp] using congrArg (p *ᵥ · *ᵥ v) a⟩
    simpa only [pp, add_sub_cancel] using matrix_eq_lem_2710 (B' := matrix_linear_le_of_matrix_lem_2 D.L ℂ) (p *ᵥ · + (x - p *ᵥ x)) (p *ᵥ ·) (fun _ _ => by
      rw [add_sub_add_right_eq_sub, mulVec_sub]) (fun c d => by
        have : p *ᵥ (x - p *ᵥ x) = 0 := by rw [mulVec_sub, pp, sub_self]
        rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, matrix_linear_eq_zero_lem_986, matrix_eq_lem_1910 (x - _)]
        have k : ∀ c, matrix_linear_le_of_matrix_lem_2 D.L ℂ (p *ᵥ c) (x - p *ᵥ x) = 0 := fun c => by rw [pl, ← pr, this, matrix_linear_le_of_matrix_lem_2, mulVec_zero]
        simp only [← matrix_linear_le_of_matrix_lem_2.eq_1, k, pl c (p *ᵥ d), pr c d, pp, neg_zero, add_zero]) (show CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) (p *ᵥ x) (p *ᵥ x') from by
      by_cases z : p *ᵥ x = 0
      · rw [z, s.1 z]; exact .refl
      obtain ⟨⟨y, e, c⟩, y', e', c'⟩ := g x a, g x' a'
      obtain ⟨⟨w, d, f⟩, w', d', f'⟩ := submodule_eq_lem_354 y c (e ▸ z), submodule_eq_lem_354 y' c' (e' ▸ mt s.2 z)
      exact e ▸ e' ▸ d.trans ((sub_eq_zero.1 ((map_sub j _ _).symm.trans (h0 (w' - w) (by simp [f, f']))) :) ▸ artin_galois_eq_lem_822 d'))
  have artin_galois_le_lem_2234 : ∀ (σ : ℂ ≃+* ℂ) y z, matrix_linear_le_of_matrix_lem_2 D.L ℂ (σ ∘ y) (σ ∘ z) = σ ∘ matrix_linear_le_of_matrix_lem_2 D.L ℂ y z := fun σ y z => funext fun i => by
    simp [matrix_linear_le_of_matrix_lem_2, ad, mulVec, dotProduct, Matrix.sum_apply]
  have matrixLinearDef_1370 : ∀ (σ : ℂ ≃+* ℂ) (y : IsPolynomialRingsEqPred490 D.n ℂ), σ ∘ σ.symm ∘ y = y := fun σ y => funext fun _ => σ.apply_symm_apply _
  have s0 : ∀ (σ : ℂ ≃+* ℂ) (y : IsPolynomialRingsEqPred490 D.n ℂ), σ ∘ y = 0 ↔ y = 0 := fun σ y => by simp [funext_iff]
  have mvpoly_poly_ideal_mem_lem_34 : ∀ (σ : ℂ ≃+* ℂ) (y z : IsPolynomialRingsEqPred490 D.n ℂ), σ ∘ y - σ ∘ z = σ ∘ (y - z) := fun σ y z => funext fun _ => (map_sub σ _ _).symm
  have subsetLogPrice : ∀ (σ : ℂ ≃+* ℂ) y, ArtinGaloisNs2546 D.L y → ArtinGaloisNs2546 D.L (σ ∘ y) := fun σ y a => ext_iff_mulVec.2 fun v => by
    rw [← matrixLinearDef_1370 σ v]
    simpa only [pow_three, ← mulVec_mulVec, ← matrix_linear_le_of_matrix_lem_2.eq_1, artin_galois_le_lem_2234] using congrArg (fun M => σ ∘ (M *ᵥ σ.symm ∘ v)) a
  have h_step_hyp_478 : ∀ (σ : ℂ ≃+* ℂ) d, PolynomialRingsNs988 D.L P.e P.f σ d ↔ p *ᵥ σ.symm ∘ d = 0 := fun σ d => by
    rw [← IsSchemesCurvesNeZeroPred10, ← congrArg (PolynomialRingsNs988 D.L P.e P.f σ) (matrixLinearDef_1370 σ d)]; simp only [PolynomialRingsNs988, artin_galois_le_lem_2234, s0]
  obtain ⟨y, c, IsMatrixLinearLePred76⟩ := exists_maximalFor_of_wellFoundedGT (CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x) (fun y => LinearMap.ker (ad D.L ℂ (y - x')).mulVecLin)
    ⟨x, .refl⟩
  refine sub_eq_zero.1 (matrix_linear_eq_zero_lem_170 P D.mem (x := y - x') fun σ i => ?_) ▸ c
  have k := matrix_eq_lem_2710 (σ.symm ∘ ·) _ (mvpoly_poly_ideal_mem_lem_34 _) (artin_galois_le_lem_2234 _) c
  have id : ∀ x, ∀ y ∈ LinearMap.ker p.mulVecLin, matrix_linear_le_of_matrix_lem_2 D.L ℂ x y ∈ LinearMap.ker p.mulVecLin := fun x y h =>
    (pr x y).symm.trans (by rw [show p *ᵥ y = 0 from h, matrix_linear_le_of_matrix_lem_2, mulVec_zero])
  have c' := matrix_eq_lem_2710 (σ ∘ ·) _ (mvpoly_poly_ideal_mem_lem_34 _) (artin_galois_le_lem_2234 _) (one _ _ (subsetLogPrice σ.symm _ (abs_eq_lem_666 c a).1) (subsetLogPrice _ _ a') (Iff.trans ⟨abs_eq_zero_of_submodule_lem id k,
    abs_eq_zero_of_submodule_lem id (artin_galois_eq_lem_822 k)⟩ ((h_step_hyp_478 σ x).symm.trans ((s σ).trans (h_step_hyp_478 σ x')))))
  have e : ∀ v, ad D.L ℂ (σ ∘ (p *ᵥ σ.symm ∘ x' + (σ.symm ∘ y - p *ᵥ σ.symm ∘ y)) - x') *ᵥ σ ∘ v =
      σ ∘ (matrix_linear_le_of_matrix_lem_2 D.L ℂ (σ.symm ∘ (y - x')) v - p *ᵥ matrix_linear_le_of_matrix_lem_2 D.L ℂ (σ.symm ∘ (y - x')) v) := fun v => by
    rw [← pl, matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, ← sub_mulVec, ← matrix_linear_eq_lem_7996, ← matrix_linear_le_of_matrix_lem_2.eq_1, ← matrix_linear_le_of_matrix_lem_2.eq_1, ← artin_galois_le_lem_2234, ← mvpoly_poly_ideal_mem_lem_34 σ.symm, mulVec_sub]
    exact congrArg (matrix_linear_le_of_matrix_lem_2 D.L ℂ · _) (funext fun i => by simp; ring)
  refine IsMatrixLinearLePred76 (c.trans (matrixLinearDef_1370 σ y ▸ c' :)) (fun v h => ?_) ((e _).trans ((s0 _ _).2 ?_))
  · rw [← matrixLinearDef_1370 σ v]
    exact (e _).trans (by rw [artin_galois_le_lem_2234, show matrix_linear_le_of_matrix_lem_2 D.L ℂ _ v = 0 from h, (s0 _ _).2 rfl, mulVec_zero, sub_zero, s0])
  rw [← pr, p2 _ (LT.A.submodule_mem_lem_332 i), sub_self]

end PureShimura.ArtinGaloisNs3102.K
