import Proofs.Padic.PadicMvpolyPolyLe
import Proofs.IntermediateField.IntermediateFieldMatrixDetEq6
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq13
import Proofs.Matrix.MatrixTraceSubmoduleEq14

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_10769.K
open Matrix Polynomial aux_sym_6671.L
open Lie (aux_sym_1028 AuxNs120)
open NormedSpace (exp)
open Lie Top Top.U
variable {D G H : AuxStruct54}

theorem of_matrix_complex_lem_114 {α : Matrix (Fin G.n) (Fin D.n) ℂ} {β : Matrix (Fin D.n) (Fin G.n) ℂ} (e : β * α = 1) {x y}
    (h : ad G.L ℂ y * α = α * ad D.L ℂ x) (a : aux_sym_8878 G.L y) : aux_sym_8878 D.L x := by
  simpa only [← Matrix.mul_assoc, e, one_mul, aux_sym_8878] using congrArg (β * ·) ((eq_of_matrix_complex_lem_37 h 3).symm.trans ((congrArg (· * α) a).trans h))
theorem complex_of_matrix_lem_25 {β : Matrix (Fin D.n) (Fin G.n) ℂ} (h : aux_sym_10518 G.L D.L β) {x y} (c : aux_sym_8668 (aux_sym_1028 G.L ℂ) x y) : aux_sym_8668 (aux_sym_1028 D.L ℂ) (β *ᵥ x) (β *ᵥ y) :=
  aux_lem_29561 _ _ (fun _ _ => (mulVec_sub _ _ _).symm) (fun _ _ => (h.aux_sym_1028 _ _).symm) c
theorem mem_of_submodule_complex_lem_2 {K : Submodule ℂ (aux_sym_3583 D.n ℂ)} (h : ∀ x, ∀ y ∈ K, aux_sym_1028 D.L ℂ x y ∈ K) {x y} (c : aux_sym_8668 (aux_sym_1028 D.L ℂ) x y) (m : y ∈ K) : x ∈ K := by
  induction c with
  | refl => exact m
  | tail _ e i => exact i (e.elim (fun e => (K.sub_mem_iff_right m).1 (e ▸ h _ _ m)) fun e => (K.sub_mem_iff_left m).1 (e ▸ h _ _ m))
theorem aux_sym_169 {x e f h : aux_sym_3583 D.n ℂ} (a : aux_sym_1028 D.L ℂ x e = e) (b : aux_sym_1028 D.L ℂ x f = -f) (c : aux_sym_1028 D.L ℂ x h = 0) (d : aux_sym_1028 D.L ℂ e f = h)
    (p : aux_sym_1028 D.L ℂ h e = 2 • e) (q : aux_sym_1028 D.L ℂ h f = -(2 • f)) : aux_sym_8668 (aux_sym_1028 D.L ℂ) x (x - h) := by
  refine ((Relation.ReflTransGen.single (b := x + e) (.inl ?_)).tail (c := x - h + f) (.inr ?_)).tail (.inl ?_) <;>
    unfold aux_sym_1028 at * <;> simp only [aux_sym_5935, aux_sym_6328, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, aux_sym_6513, aux_eq_lem_10312 e x, aux_eq_lem_10312 e h,
      aux_eq_lem_10312 f x, aux_eq_lem_10312 f h, aux_eq_lem_10312 h x, a, b, c, d, p, q] <;> module
theorem aux_sym_9805 {c : ℂ} {x y : aux_sym_3583 D.n ℂ} (a : aux_sym_8878 D.L x) (z : y ≠ 0) (h : aux_sym_1028 D.L ℂ x y = c • y) : c = 0 ∨ c = 1 ∨ c = -1 := by
  have := congrArg (· *ᵥ y) a
  simp only [pow_three, ← mulVec_mulVec, show ad D.L ℂ x *ᵥ y = _ from h, mulVec_smul, smul_smul] at this
  simpa only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using
    (by linear_combination smul_left_injective ℂ z this : c * ((c - 1) * (c + 1)) = 0)

theorem aux_sym_3790 : auxDef_13544 := fun aux_sym_4255 _ aux_sym_6015 D E r A P n x x' a a' s => by
  obtain ⟨μ₀, u⟩ := aux_sym_6015 r A P.aux_sym_1814.1 n
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, p, rfl, aux_sym_9285, aux_sym_7167, aux_sym_4350, aux_sym_725, p1, p2⟩ := aux_decl_11 P D.mem
  replace aux_sym_7167 : ∀ x y, aux_sym_1028 D.L ℂ (j x) (j y) = j ⁅x, y⁆ := fun x y => (aux_sym_7167 x y).symm
  have pr : ∀ x y, aux_sym_1028 D.L ℂ x (p *ᵥ y) = p *ᵥ aux_sym_1028 D.L ℂ x y := fun x y => by rw [aux_sym_1028, aux_sym_1028, mulVec_mulVec, mulVec_mulVec, (p1 x).2]
  have pl : ∀ x y, aux_sym_1028 D.L ℂ (p *ᵥ x) y = p *ᵥ aux_sym_1028 D.L ℂ x y := fun x y =>
    (aux_eq_lem_10312 _ _).trans ((congrArg _ (pr y x)).trans (by rw [aux_sym_1028, aux_eq_lem_10312, mulVec_neg, neg_neg, aux_sym_1028]))
  have pp : ∀ x, p *ᵥ p *ᵥ x = p *ᵥ x := fun x => p2 _ (p1 x).1
  have aux_sym_9445 : ∀ d, (∀ i, aux_sym_1028 D.L ℂ d (P.e i) = 0 ∧ aux_sym_1028 D.L ℂ d (P.f i) = 0) ↔ p *ᵥ d = 0 := fun d => ⟨fun h => aux_eq_zero_lem_300 D.mem
    (ext_iff_mulVec.2 fun v => (pl d v).trans ((pr d v).symm.trans ((LT.A.aux_le_lem_4531 (W := LinearMap.ker (ad D.L ℂ d).mulVecLin)
      (fun y k z l => (aux_sym_211 d y z).trans (by
        rw [show _ *ᵥ y = 0 from k, show ad D.L ℂ d *ᵥ z = 0 from l, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero])) h (p1 v).1).trans
          (zero_mulVec v).symm))), fun h i => by
    rw [← p2 _ (LT.A.aux_mem_lem_1976 i), ← p2 _ (LT.A.aux_mem_lem_1644 i), pr, pr, ← pl, ← pl, h, aux_sym_1028, aux_sym_1028, aux_eq_zero_lem_1359]; simp⟩
  have he : ∀ (z : H) i, aux_sym_1028 D.L ℂ (j z) (P.e i) = b.baseSupp i z • P.e i ∧ aux_sym_1028 D.L ℂ (j z) (P.f i) = -b.baseSupp i z • P.f i :=
    fun z i => by
      rw [← (aux_sym_4350 i).1, ← (aux_sym_4350 i).2, aux_sym_7167, aux_sym_7167, neg_smul, ← map_smul, ← map_smul, b.baseSupp_apply_smul_e, b.baseSupp_apply_smul_f, map_neg,
        neg_neg]
      exact ⟨rfl, rfl⟩
  have h0 : ∀ z : H, (∀ i, b.baseSupp i z = 0) → j z = 0 := fun z h =>
    (p2 _ (aux_sym_725.le ⟨z, rfl⟩)).symm.trans ((aux_sym_9445 _).1 fun i => by simpa [h] using he z i)
  have aux_sym_8325 : ∀ a : 𝔤, aux_sym_8878 D.L (j a) → j a ≠ 0 → ∃ z : H, aux_sym_8668 (aux_sym_1028 D.L ℂ) (j a) (j z) ∧ ∀ i, b.baseSupp i z = μ₀ i := fun a g a0 => by
    let := b.isCartanSubalgebra
    have jp : ∀ (e : 𝔤) (i : ℕ) y, ad D.L ℂ (j e) ^ i *ᵥ j y = j ((LieAlgebra.ad ℂ 𝔤 e ^ i) y) := fun e i => i.rec (by simp) fun i h y => by
      rw [pow_succ, pow_succ, ← mulVec_mulVec, show _ *ᵥ j y = _ from aux_sym_7167 e y, h]; rfl
    obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_4255 𝔤 H a (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ 3 - X) aux_sym_4915
      (LinearMap.ext fun y => aux_sym_9285 (by simp [← jp, show ad D.L ℂ (j a) ^ 3 = _ from g, ← aux_sym_7167, aux_sym_1028])))
    have c : aux_sym_8668 (aux_sym_1028 D.L ℂ) (j a) (j (⟨_, aux_sym_2416⟩ : H)) := by
      dsimp only
      clear aux_sym_2416
      induction w with
      | nil => exact .refl
      | cons e w i =>
        replace i := i fun e m => aux_sym_3055 e (.tail _ m)
        refine i.trans ((congrArg _ ?_).mp (complex_exp_lem (aux_sym_4780 i g).1 (j e)))
        rw [exp_lem_50 (N := Module.finrank ℂ 𝔤) (by
          rw [jp, ← aeval_X_pow (R := ℂ), ← (aux_sym_3055 e (.head _)).charpoly_eq_X_pow_finrank, LinearMap.aeval_self_charpoly]; simp)]
        simp [jp]
    generalize (⟨_, aux_sym_2416⟩ : H) = z at c
    choose μ m using fun i => show ∃ k : ℤ, b.baseSupp i z = k from (aux_sym_9805 (aux_sym_4780 c g).1 (P.mem i).1 (he z i).1).elim
      (⟨0, by simpa using ·⟩) (·.elim (⟨1, by simpa using ·⟩) (⟨-1, by simpa using ·⟩))
    obtain ⟨s, o, rfl⟩ := u μ (fun v r => by
      obtain ⟨y, aux_sym_3129, e⟩ := LT.sum_ne_zero_lem_13 b id r
      have := aux_sym_9805 (aux_sym_4780 c g).1 ((map_ne_zero_iff j aux_sym_9285).2 aux_sym_3129) ((aux_sym_7167 _ _).trans ((congrArg j (e z)).trans (map_smul _ _ _)))
      rw [show ∑ k, v k * b.baseSupp (id k) z = (v ⬝ᵥ μ : ℤ) by simp [m, dotProduct]] at this
      norm_cast at this
      rcases this with e | e | e <;> simp [e]) fun e => a0 (mem_of_submodule_complex_lem_2 (K := ⊥) (fun x y k => by rw [show y = 0 from k]; exact mulVec_zero _)
        c (h0 z (by simp [m, e])))
    clear u
    induction o with
    | z => exact ⟨z, c, by simpa using m⟩
    | s s i _ h =>
      obtain ⟨y, c, m⟩ := h
      refine ⟨y - b.baseSupp i y • b.h' i, c.trans ?_, fun k => by
        simp [m, b.baseSupp_apply_h', vecMul_transpose, mulVec_add, sub_sub, mul_comm]⟩
      have q := he y i
      have q0 : aux_sym_1028 D.L ℂ (j y) (j (b.h i)) = 0 := (aux_sym_7167 _ _).trans ((congrArg j (congrArg Subtype.val
        (b.isLieAbelian_cartan.trivial y (b.h' i)))).trans (map_zero j))
      have aux_sym_1323 := (aux_sym_7167 _ _).trans (congrArg j (b.sl2 i).lie_e_f)
      have aux_sym_1492 := (aux_sym_7167 _ _).trans ((congrArg j (b.sl2 i).lie_h_e_nsmul).trans (map_nsmul _ _ _))
      have aux_sym_4257 := (aux_sym_7167 _ _).trans ((congrArg j (b.sl2 i).lie_h_f_nsmul).trans ((map_neg _ _).trans (congrArg _ (map_nsmul _ _ _))))
      simp only [aux_sym_4350] at aux_sym_1323 aux_sym_1492 aux_sym_4257
      change aux_sym_8668 _ _ (j (y - _ • b.h i))
      rcases aux_sym_9805 (aux_sym_4780 c g).1 (P.mem i).1 q.1 with e | e | e <;>
        simp only [e, zero_smul, sub_zero, neg_smul, one_smul, neg_neg, map_sub, map_neg] at q ⊢
      exacts [.refl, aux_sym_169 q.1 q.2 q0 aux_sym_1323 aux_sym_1492 aux_sym_4257, aux_sym_169 q.2 q.1 ((mulVec_neg _ _).trans (neg_eq_zero.2 q0)) ((aux_eq_lem_10312 _ _).trans
        (congrArg _ aux_sym_1323)) (by rw [aux_sym_1028, aux_eq_lem_14178, neg_mulVec]; exact neg_eq_iff_eq_neg.2 aux_sym_4257) (by
          rw [aux_sym_1028, aux_eq_lem_14178, neg_mulVec]; exact congrArg _ aux_sym_1492)]
  have one : ∀ x x', aux_sym_8878 D.L x → aux_sym_8878 D.L x' → (p *ᵥ x = 0 ↔ p *ᵥ x' = 0) → aux_sym_8668 (aux_sym_1028 D.L ℂ) x (p *ᵥ x' + (x - p *ᵥ x)) := fun x x' a a' s => by
    have g : ∀ x, aux_sym_8878 D.L x → ∃ y, j y = p *ᵥ x ∧ aux_sym_8878 D.L (j y) := fun x a => (aux_sym_725.ge (p1 x).1).imp fun y e => ⟨e, ext_iff_mulVec.2 fun v => by
      simpa only [e, pow_three, ← mulVec_mulVec, ← aux_sym_1028.eq_1, pl, pr, pp] using congrArg (p *ᵥ · *ᵥ v) a⟩
    simpa only [pp, add_sub_cancel] using aux_lem_29561 (B' := aux_sym_1028 D.L ℂ) (p *ᵥ · + (x - p *ᵥ x)) (p *ᵥ ·) (fun _ _ => by
      rw [add_sub_add_right_eq_sub, mulVec_sub]) (fun c d => by
        have : p *ᵥ (x - p *ᵥ x) = 0 := by rw [mulVec_sub, pp, sub_self]
        rw [aux_sym_1028, aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, aux_sym_6513, aux_eq_lem_10312 (x - _)]
        have k : ∀ c, aux_sym_1028 D.L ℂ (p *ᵥ c) (x - p *ᵥ x) = 0 := fun c => by rw [pl, ← pr, this, aux_sym_1028, mulVec_zero]
        simp only [← aux_sym_1028.eq_1, k, pl c (p *ᵥ d), pr c d, pp, neg_zero, add_zero]) (show aux_sym_8668 (aux_sym_1028 D.L ℂ) (p *ᵥ x) (p *ᵥ x') from by
      by_cases z : p *ᵥ x = 0
      · rw [z, s.1 z]; exact .refl
      obtain ⟨⟨y, e, c⟩, y', e', c'⟩ := g x a, g x' a'
      obtain ⟨⟨w, d, f⟩, w', d', f'⟩ := aux_sym_8325 y c (e ▸ z), aux_sym_8325 y' c' (e' ▸ mt s.2 z)
      exact e ▸ e' ▸ d.trans ((sub_eq_zero.1 ((map_sub j _ _).symm.trans (h0 (w' - w) (by simp [f, f']))) :) ▸ aux_lem_2776 d'))
  have aux_sym_6682 : ∀ (σ : ℂ ≃+* ℂ) y z, aux_sym_1028 D.L ℂ (σ ∘ y) (σ ∘ z) = σ ∘ aux_sym_1028 D.L ℂ y z := fun σ y z => funext fun i => by
    simp [aux_sym_1028, ad, mulVec, dotProduct, Matrix.sum_apply]
  have aux_sym_9323 : ∀ (σ : ℂ ≃+* ℂ) (y : aux_sym_3583 D.n ℂ), σ ∘ σ.symm ∘ y = y := fun σ y => funext fun _ => σ.apply_symm_apply _
  have s0 : ∀ (σ : ℂ ≃+* ℂ) (y : aux_sym_3583 D.n ℂ), σ ∘ y = 0 ↔ y = 0 := fun σ y => by simp [funext_iff]
  have aux_sym_6786 : ∀ (σ : ℂ ≃+* ℂ) (y z : aux_sym_3583 D.n ℂ), σ ∘ y - σ ∘ z = σ ∘ (y - z) := fun σ y z => funext fun _ => (map_sub σ _ _).symm
  have aux_sym_7356 : ∀ (σ : ℂ ≃+* ℂ) y, aux_sym_8878 D.L y → aux_sym_8878 D.L (σ ∘ y) := fun σ y a => ext_iff_mulVec.2 fun v => by
    rw [← aux_sym_9323 σ v]
    simpa only [pow_three, ← mulVec_mulVec, ← aux_sym_1028.eq_1, aux_sym_6682] using congrArg (fun M => σ ∘ (M *ᵥ σ.symm ∘ v)) a
  have h_step_386 : ∀ (σ : ℂ ≃+* ℂ) d, aux_sym_4529 D.L P.e P.f σ d ↔ p *ᵥ σ.symm ∘ d = 0 := fun σ d => by
    rw [← aux_sym_9445, ← congrArg (aux_sym_4529 D.L P.e P.f σ) (aux_sym_9323 σ d)]; simp only [aux_sym_4529, aux_sym_6682, s0]
  obtain ⟨y, c, aux_sym_4537⟩ := exists_maximalFor_of_wellFoundedGT (aux_sym_8668 (aux_sym_1028 D.L ℂ) x) (fun y => LinearMap.ker (ad D.L ℂ (y - x')).mulVecLin)
    ⟨x, .refl⟩
  refine sub_eq_zero.1 (aux_lem_4078 P D.mem (x := y - x') fun σ i => ?_) ▸ c
  have k := aux_lem_29561 (σ.symm ∘ ·) _ (aux_sym_6786 _) (aux_sym_6682 _) c
  have id : ∀ x, ∀ y ∈ LinearMap.ker p.mulVecLin, aux_sym_1028 D.L ℂ x y ∈ LinearMap.ker p.mulVecLin := fun x y h =>
    (pr x y).symm.trans (by rw [show p *ᵥ y = 0 from h, aux_sym_1028, mulVec_zero])
  have c' := aux_lem_29561 (σ ∘ ·) _ (aux_sym_6786 _) (aux_sym_6682 _) (one _ _ (aux_sym_7356 σ.symm _ (aux_sym_4780 c a).1) (aux_sym_7356 _ _ a') (Iff.trans ⟨mem_of_submodule_complex_lem_2 id k,
    mem_of_submodule_complex_lem_2 id (aux_lem_2776 k)⟩ ((h_step_386 σ x).symm.trans ((s σ).trans (h_step_386 σ x')))))
  have e : ∀ v, ad D.L ℂ (σ ∘ (p *ᵥ σ.symm ∘ x' + (σ.symm ∘ y - p *ᵥ σ.symm ∘ y)) - x') *ᵥ σ ∘ v =
      σ ∘ (aux_sym_1028 D.L ℂ (σ.symm ∘ (y - x')) v - p *ᵥ aux_sym_1028 D.L ℂ (σ.symm ∘ (y - x')) v) := fun v => by
    rw [← pl, aux_sym_1028, aux_sym_1028, ← sub_mulVec, ← aux_sym_6328, ← aux_sym_1028.eq_1, ← aux_sym_1028.eq_1, ← aux_sym_6682, ← aux_sym_6786 σ.symm, mulVec_sub]
    exact congrArg (aux_sym_1028 D.L ℂ · _) (funext fun i => by simp; ring)
  refine aux_sym_4537 (c.trans (aux_sym_9323 σ y ▸ c' :)) (fun v h => ?_) ((e _).trans ((s0 _ _).2 ?_))
  · rw [← aux_sym_9323 σ v]
    exact (e _).trans (by rw [aux_sym_6682, show aux_sym_1028 D.L ℂ _ v = 0 from h, (s0 _ _).2 rfl, mulVec_zero, sub_zero, s0])
  rw [← pr, p2 _ (LT.A.aux_mem_lem_1976 i), sub_self]

end aux_sym_6671.aux_sym_10769.K
