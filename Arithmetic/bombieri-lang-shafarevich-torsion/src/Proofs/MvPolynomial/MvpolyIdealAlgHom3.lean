import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMap2
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal21
set_option autoImplicit false

namespace AuxNs6005.M.AuxNs6554
end AuxNs6005.M.AuxNs6554
namespace AuxNs3345.M.AuxNs6554
open AuxNs6005 AuxNs6005.M.AuxNs6554
variable [AuxNs51]
open MvPolynomial aux_sym_10583 AuxNs AuxNs5267 AuxNs3482
open AuxNs3482.C (aux_sym_7649)
variable {M κ : ℕ} {K : Type} [Field K] (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K)
theorem aux_lem_13700 {P : AuxStruct153 (κ + 1) K} {m : ℕ} (h : P.IsHomogeneous m) : (aux_decl_188 e n P).IsHomogeneous m :=
  one_mul m ▸ h.aeval _ fun i => by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
    exacts [isHomogeneous_X _ _, .sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i, isHomogeneous_X _ _]
theorem eval_sum_eq_lem_4 (x : Fin (M + 1) → K) (P : AuxStruct153 (κ + 1) K) :
    eval x (aux_decl_188 e n P) = eval (Fin.cons (x (e 0)) (Fin.cons (∑ i, n i * x i) fun j => x (e j.succ))) P :=
  (aeval_bind₁ x _ P).trans (congrArg (aeval · P) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun _ => by simp))))
theorem aux_eq_lem_1660 (w : Fin (κ + 1) → K) (P : AuxStruct153 (κ + 1) K) : eval w (aux_sym_1602 P) = eval (Fin.cons 1 w) P :=
  (aeval_bind₁ w _ P).trans (congrArg (aeval · P) (_root_.funext (Fin.cases (by simp) fun _ => by simp)))
theorem aux_decl_390 {I : Ideal (AuxStruct153 M K)} (h : ∀ P : AuxStruct153 κ K, rename e P ∈ I → P = 0) : X (e 0) ∉ I := fun m =>
  X_ne_zero 0 (h (X 0) (by rwa [rename_X]))
theorem aux_sym_4921 (fr : auxDef_12162) : evalDef_28 := fun M κ δ D σ b ⟨one, p, a, a0, sp⟩ => by
  obtain ⟨L, _, _, x, hx⟩ := aux_sym_340.gen D.prime
  have hf := fun N d u => ((fr aux_sym_7787 N d).1 u).1
  have h0 := aux_decl_390 _ p.ind
  have hA := fun i => aux_lem_13700 σ.e (b ∘ σ.n) (hf _ _ (b ∘ σ.a i))
  have hE := fun i => ((hA i).mul (isHomogeneous_X _ (σ.e 0))).sub ((hA (σ.e 0)).mul (isHomogeneous_X _ i))
  have hH := (p.key _ _ (hf _ _ _)).2 dvd_rfl
  have x1 : x (σ.e 0) ≠ 0 := fun z => h0 ((hx _).1 ((aeval_X _ _).trans z))
  have mem : ∀ {P m}, P.IsHomogeneous m → (σ.auxDef_76 b P ↔ P ∈ D.I) := fun {P m} h => by
    rw [AuxStruct242.auxDef_76, show bind₁ (fun i => aux_sym_1602 (σ.A b i)) P = aux_sym_1602 (aeval (σ.A b) P) from (comp_aeval_apply _ aux_sym_1602 P).symm,
      ← p.key _ _ (h.aeval _ fun _ => hf _ _ _), ← hx, ← hx, comp_aeval_apply, comp_aeval_apply,
      show (fun i => aeval x (aux_decl_188 σ.e (b ∘ σ.n) (σ.A b i))) = (aeval x (σ.π b (σ.A b (σ.e 0))) / x (σ.e 0)) • x from _root_.funext fun i => by
        have := (hx _).2 (p.eq i)
        rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← this, mul_div_cancel_right₀ _ x1],
      aux_sym_340.aux_sym_2955 h, mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero (mt (hx _).1 p.off) x1))]
  have mF : ∀ {P m}, P.IsHomogeneous m → (σ.auxDef_76 b (bind₁ (σ.F b) P) ↔ P ∈ D.I) := fun {P m} h => by
    refine (mem (h.aeval _ fun _ => hf _ _ _)).trans (Iff.trans ?_ ⟨aux_sym_340.aux_sym_94 D.prime D.hom D.aux_sym_2222 (two_pos.trans_le D.two).ne' D.maps D.nd,
      D.maps P⟩)
    rw [← hx, ← hx, comp_aeval_apply, aeval_bind₁, show (fun i => aeval x (σ.F b i)) = algebraMap aux_sym_7787 L a • fun i => aeval x (D.F i) from
      _root_.funext fun i => by simpa [sub_eq_zero] using (hx _).2 (sp i).1, aux_sym_340.aux_sym_2955 h,
      mul_eq_zero_iff_left (pow_ne_zero _ ((map_ne_zero _).2 a0))]
  refine ⟨⟨one, p.aux_sym_4779, mt (mem (isHomogeneous_X _ _)).1 h0, fun j => ?_, (mF (aux_lem_13700 _ _ (hf _ _ _))).2 hH, fun i => (mF (hE i)).2 (p.eq i),
    fun m => (D.prime.mem_or_mem ((mF ((isHomogeneous_X _ _).mul (hA _))).1 m)).elim h0 p.off, fun i => (mem ((isHomogeneous_X_pow _ _).sub
      (.sum _ _ _ fun l _ => (hf _ _ _).mul (hf _ _ _)))).2 (sp i).2⟩, hA _, fun z m aux_sym_7014 z0 => ?_⟩
  · simpa [aux_sym_1602] using (p.key (σ.A b (σ.e j.succ) * X 0 - σ.A b (σ.e 0) * X j.succ.succ) _ (((hf _ _ _).mul (isHomogeneous_X _ _)).sub
      ((hf _ _ _).mul (isHomogeneous_X _ _)))).1 (by simpa [aux_decl_188] using p.eq (σ.e j.succ))
  have v : ∀ R, eval (Fin.cons (∑ i, (b ∘ σ.n) i * z i) fun j => z (σ.e j.succ)) (aux_sym_1602 R) = eval z (σ.π b R) := fun R => by
    rw [aux_eq_lem_1660, eval_sum_eq_lem_4, aux_sym_7014]
  refine ⟨_, (v _).trans (aux_sym_340.aux_sym_7508.ev m hH), (v _).trans_ne z0, fun i => ?_⟩
  have := aux_sym_340.aux_sym_7508.ev m (p.eq i)
  rwa [map_sub, map_mul, map_mul, eval_X, eval_X, aux_sym_7014, mul_one, sub_eq_zero, ← v, ← v] at this
end AuxNs3345.M.AuxNs6554
