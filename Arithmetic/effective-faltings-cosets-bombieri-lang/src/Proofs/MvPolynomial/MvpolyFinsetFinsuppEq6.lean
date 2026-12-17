import Proofs.MvPolynomial.Mvpoly

noncomputable section

namespace aux_sym_5167.AuxNs1607

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem eval_eq_lem_43 {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ)
    (a : F) (x : Fin 2 → F) : eval (a • x) p = a ^ δ * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = δ := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem AuxNs2124.aux_lem_128 (f : AuxNs2124 F δ) (a : F) (x : Fin 2 → F) :
    f.lift (a • x) = a ^ δ • f.lift x := by
  funext e
  simp only [AuxNs2124.lift, Pi.smul_apply, smul_eq_mul]
  exact eval_eq_lem_43 (f.homogeneous e) a x

private theorem AuxNs2124.aux_eq_lem_6780 (f : AuxNs2124 F δ) (a : F) (x : Fin 2 → F) (n : ℕ) :
    f.lift^[n] (a • x) = a ^ (δ ^ n) • f.lift^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, f.aux_lem_128, ← pow_mul, pow_succ]

private theorem aux_eq_lem_5250 (b c : F) (u v : Fin 2 → F) :
    aux_decl_39 (b • u) (c • v) = b * c * aux_decl_39 u v := by
  simp only [aux_decl_39, Pi.smul_apply, smul_eq_mul]
  ring

theorem aux_lem_17527 : auxDef_13398 := by
  intro F _ δ f a x ha
  have key : ∀ i j : ℕ, aux_decl_39 (f.lift^[i] (a • x)) (f.lift^[j] (a • x)) = 0 ↔
      aux_decl_39 (f.lift^[i] x) (f.lift^[j] x) = 0 := by
    intro i j
    rw [f.aux_eq_lem_6780, f.aux_eq_lem_6780, aux_eq_lem_5250]
    simp [ha]
  simp only [AuxNs2124.auxDef_7416, key, smul_ne_zero_iff_right ha]
end aux_sym_5167.AuxNs1607
