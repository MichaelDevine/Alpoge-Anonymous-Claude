module
public import Proofs.MvPolynomial.Mvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem eval_eq_lem_43 {σ : Type} [Fintype σ] {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous δ) (c : F) (v : σ → F) : eval (c • v) p = c ^ δ * eval v p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 := hp (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hw : Finsupp.weight 1 d = ∑ i ∈ d.support, d i := by simp [Finsupp.weight_apply, Finsupp.sum]
  rw [← aux_sym_8921, hw]
  ring

private theorem aux_eq_lem_12264 {u v : Fin 2 → F} (hu : u ≠ 0) (h : aux_decl_39 u v = 0) :
    ∃ c : F, v = c • u := by
  unfold aux_decl_39 at h
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (funext fun i => by fin_cases i <;> simp [h0, h1])
    have aux_sym_10642 : v 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    refine ⟨v 1 / u 1, funext fun i => ?_⟩
    fin_cases i <;> simp [aux_sym_10642, h0, h1]
  · refine ⟨v 0 / u 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · show v 1 = v 0 / u 0 * u 1
      field_simp
      linear_combination h

namespace AuxNs2124

variable (f : AuxNs2124 F δ)

private theorem aux_lem_128 (c : F) (x : Fin 2 → F) : f.lift (c • x) = c ^ δ • f.lift x := by
  funext e
  simp [lift, eval_eq_lem_43 (f.homogeneous e)]

private theorem aux_ne_zero_lem_106 {x : Fin 2 → F} (hx : x ≠ 0) : f.lift x ≠ 0 := by
  intro h
  apply hx
  have hz := f.coprime (fun i => algebraMap F (AlgebraicClosure F) (x i)) fun e => by
    have he := congrFun h e
    simp only [lift, Pi.zero_apply] at he
    have hc := eval₂_comp_left (algebraMap F (AlgebraicClosure F)) (RingHom.id F) x (f.form e)
    rw [RingHom.comp_id] at hc
    rw [aeval_eq_eval₂Hom, coe_eval₂Hom]
    calc _ = algebraMap F (AlgebraicClosure F) (eval x (f.form e)) := hc.symm
      _ = 0 := by rw [he, map_zero]
  funext i
  have := congrFun hz i
  simpa using this

private theorem aux_eq_zero_lem_1621 {u v : Fin 2 → F} (hu : u ≠ 0) (h : aux_decl_39 u v = 0) :
    aux_decl_39 (f.lift u) (f.lift v) = 0 := by
  obtain ⟨c, rfl⟩ := aux_eq_lem_12264 hu h
  rw [aux_lem_128]
  simp only [aux_decl_39, Pi.smul_apply, smul_eq_mul]
  ring

private theorem aux_ne_zero_lem_420 {x : Fin 2 → F} (hx : x ≠ 0) (n : ℕ) : f.lift^[n] x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact f.aux_ne_zero_lem_106 ih

end AuxNs2124

theorem aux_lem_33174 : auxDef_9831 := by
  intro F _ δ f x ⟨hx, i, j, hij, h⟩
  refine ⟨f.aux_ne_zero_lem_106 hx, i, j, hij, ?_⟩
  rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
    Function.iterate_succ_apply']
  exact f.aux_eq_zero_lem_1621 (f.aux_ne_zero_lem_420 hx i) h

end aux_sym_5167.AuxNs1607
