module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero6
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField17
public import Proofs.Weierstrass.WeierstrassMod5

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem aux_eq_lem_13931 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 v (x * y) = aux_sym_7900 v x + aux_sym_7900 v y := by
  simp only [aux_sym_7900, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem aux_eq_lem_11676 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : aux_sym_7900 v (x ^ n) = n * aux_sym_7900 v x := by
  simp only [aux_sym_7900, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private theorem sum_prod_eq_of_number_field_lem {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ≠ 0) : aux_sym_7900 v (∏ i ∈ s, f i) = ∑ i ∈ s, aux_sym_7900 v (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [aux_sym_7900]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      aux_eq_lem_13931 v (hf a (Finset.mem_cons_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

open Classical in
private theorem eq_of_weierstrass_zmod_lem_11 {F : Type} [Field F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (he : weierstrassZmodDef_3 W p e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, aux_sym_5431 W σ (e a) = e (c • a)) (c : Option (ZMod p)) :
    addOrderOf (e (zmodOptionDef_5 p c)) = p ∧
      ∀ σ, aux_sym_5431 W σ (e (zmodOptionDef_5 p c)) ∈ AddSubgroup.zmultiples (e (zmodOptionDef_5 p c)) := by
  refine ⟨addOrderOf_eq_prime ?_ ?_, fun σ => ?_⟩
  · rw [← map_nsmul]
    have h : p • zmodOptionDef_5 p c = 0 := by
      ext i
      simp
    rw [h, map_zero]
  · intro h
    have h0 : zmodOptionDef_5 p c = 0 := he.1 (h.trans (map_zero e).symm)
    cases c with
    | none => simpa [zmodOptionDef_5] using congrFun h0 1
    | some t => simpa [zmodOptionDef_5] using congrFun h0 0
  · obtain ⟨c', hc'⟩ := hs σ
    rw [hc', ← ZMod.natCast_zmod_val c', Nat.cast_smul_eq_nsmul, map_nsmul]
    exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _
open Classical in
theorem alg_hom_zmod_eq_of_weierstrass_lem_3 (h_step_39657 : weierstrassNumberFieldZmodDef) {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (he : weierstrassZmodDef_3 W p e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, aux_sym_5431 W σ (e a) = e (c • a)) :
    ∃ ρ : Option (ZMod p) → F, (∀ c, algebraMap F (AlgebraicClosure F) (ρ c) =
      weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p (e (zmodOptionDef_5 p c))) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), ∑ c, aux_sym_7900 v (ρ c) = -12 * aux_sym_7900 v (p : F) := by
  have hpp : p.Prime := Fact.out
  choose ρ hρ using fun c => aux_lem_30688 aux_lem_33330 aux_lem_3722 F W p
    _ hpp (eq_of_weierstrass_zmod_lem_11 W p e he hs c).1 (eq_of_weierstrass_zmod_lem_11 W p e he hs c).2
  refine ⟨ρ, hρ, fun v => ?_⟩
  have aux_sym_8200 := zmod_option_eq_of_weierstrass_lem h_step_39657 W p hΔ hp e he
  simp only [← hρ] at aux_sym_8200
  have hF : (p : F) ^ (12 * (p - 1)) * ∏ c, ρ c ^ (p - 1) = 1 := by
    apply (algebraMap F (AlgebraicClosure F)).injective
    rw [map_mul, map_pow, map_natCast, map_prod, map_one]
    simpa only [map_pow] using aux_sym_8200
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have hP : ∏ c, ρ c ^ (p - 1) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hF
    exact zero_ne_one hF
  have aux_sym_8036 : ∀ c, ρ c ^ (p - 1) ≠ 0 := fun c => Finset.prod_ne_zero_iff.mp hP c (Finset.mem_univ _)
  have h_step_26621 := congrArg (aux_sym_7900 v) hF
  rw [aux_eq_lem_13931 v (pow_ne_zero _ hp0) hP, aux_eq_lem_11676,
    sum_prod_eq_of_number_field_lem v _ _ fun c _ => aux_sym_8036 c] at h_step_26621
  simp only [aux_eq_lem_11676, ← Finset.mul_sum] at h_step_26621
  have h1 : ((p - 1 : ℕ) : ℤ) ≠ 0 := by have := hpp.two_le; omega
  have h2 : ((p - 1 : ℕ) : ℤ) * (12 * aux_sym_7900 v (p : F) + ∑ c, aux_sym_7900 v (ρ c)) = 0 := by
    have h3 : aux_sym_7900 v (1 : F) = 0 := by simp [aux_sym_7900]
    rw [h3] at h_step_26621
    rw [← h_step_26621]
    push_cast
    ring
  have h4 := (mul_eq_zero.mp h2).resolve_left h1
  linarith

end AuxNs3019
