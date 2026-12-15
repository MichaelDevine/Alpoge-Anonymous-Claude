module
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct344

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem mvpoly_poly_eq_lem_864 {σ : Type} [Fintype σ] {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous δ) (c : F) (v : σ → F) : eval (c • v) p = c ^ δ * eval v p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 := hp (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hw : Finsupp.weight 1 d = ∑ i ∈ d.support, d i := by simp [Finsupp.weight_apply, Finsupp.sum]
  rw [← IsPolyCoeffNatDegLePred6, hw]
  ring

private theorem polynomial_rings_eq_lem_5502 {u v : Fin 2 → F} (hu : u ≠ 0) (h : abelianHeightsDef_2 u v = 0) :
    ∃ c : F, v = c • u := by
  unfold abelianHeightsDef_2 at h
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (funext fun i => by fin_cases i <;> simp [h0, h1])
    have abs_sum_le_lem_246 : v 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    refine ⟨v 1 / u 1, funext fun i => ?_⟩
    fin_cases i <;> simp [abs_sum_le_lem_246, h0, h1]
  · refine ⟨v 0 / u 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · show v 1 = v 0 / u 0 * u 1
      field_simp
      linear_combination h

namespace AbelianHeightsNs180

variable (f : AbelianHeightsNs180 F δ)

private theorem matrix_linear_prop_lem_6 (c : F) (x : Fin 2 → F) : f.lift (c • x) = c ^ δ • f.lift x := by
  funext e
  simp [lift, mvpoly_poly_eq_lem_864 (f.homogeneous e)]

private theorem polynomial_rings_ne_zero_lem_46 {x : Fin 2 → F} (hx : x ≠ 0) : f.lift x ≠ 0 := by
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

private theorem polynomial_rings_eq_zero_lem_380 {u v : Fin 2 → F} (hu : u ≠ 0) (h : abelianHeightsDef_2 u v = 0) :
    abelianHeightsDef_2 (f.lift u) (f.lift v) = 0 := by
  obtain ⟨c, rfl⟩ := polynomial_rings_eq_lem_5502 hu h
  rw [matrix_linear_prop_lem_6]
  simp only [abelianHeightsDef_2, Pi.smul_apply, smul_eq_mul]
  ring

private theorem abs_ne_zero_lem_120 {x : Fin 2 → F} (hx : x ≠ 0) (n : ℕ) : f.lift^[n] x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact f.polynomial_rings_ne_zero_lem_46 ih

end AbelianHeightsNs180

theorem polynomial_rings_eq_lem_7374 : PolynomialRingsStruct310 := by
  intro F _ δ f x ⟨hx, i, j, hij, h⟩
  refine ⟨f.polynomial_rings_ne_zero_lem_46 hx, i, j, hij, ?_⟩
  rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
    Function.iterate_succ_apply']
  exact f.polynomial_rings_eq_zero_lem_380 (f.abs_ne_zero_lem_120 hx i) h

end Arithmetic2.PolynomialRingsNs518
