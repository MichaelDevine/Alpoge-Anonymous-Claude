module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.NumberField.NumberFieldMvpolyPoly74
import Proofs.PowerSeries.PowerSeriesZmodPrime2
import Proofs.PowerSeries.PowerSeriesSubringZmodMem
import Proofs.Matrix.MatrixZmodPrime18
import Proofs.Complex.ComplexEq2
import Proofs.PowerSeries.PowerSeriesComplexDeriv2
import Proofs.MvPolynomial.MvpolyPolySubmodule36
import Proofs.Topology.ComplexFilter2

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix
open scoped MatrixGroups Manifold

section Helpers

private lemma zmod_eq_lem_252 (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

@[instance_reducible]
private noncomputable def auxDef_12444 (p : ℕ) :
    MulAction SL(2, ℤ) ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) where
  smul g x := ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1, (g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2)
  one_smul x := by
    show (((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1,
      ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) = x
    simp
  mul_smul g h x := by
    show (((g * h).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1, ((g * h).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) =
      ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ ((h.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1),
        (g.1.map ((↑) : ℤ → ZMod p)) *ᵥ ((h.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2))
    rw [zmod_eq_lem_252, mulVec_mulVec, mulVec_mulVec]

private lemma zmod_injective_lem_9 (p : ℕ) (g : SL(2, ℤ)) :
    Function.Injective ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ ·) := by
  intro u w h
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simp only at h'
  rwa [mulVec_mulVec, mulVec_mulVec, ← zmod_eq_lem_252, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec,
    one_mulVec] at h'

private lemma zmod_eq_of_prime_lem_8 (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    zmodComplexDef_13 p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ a) ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ b)
      (g • τ) = zmodComplexDef_13 p a b τ := by
  have hΔ := (aux_eq_lem_6740 g τ).2.2
  have hF : complexDef_63 g τ ≠ 0 := by
    intro h
    have := aux_ne_zero_lem_948 (g • τ)
    rw [hΔ, h] at this
    simp at this
  have hD := aux_ne_zero_lem_948 τ
  simp only [zmodComplexDef_13, matrix_zmod_lem_6, hΔ]
  field_simp

private lemma complex_of_zmod_prime_lem_4 (hS : mvpolyPolyRingHomDef) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) {τ : ℍ}
    (hτ : aux_sym_10519 τ ∈ aux_sym_540 p) :
    IsIntegral (aux_sym_540 p) ((p : ℂ) ^ 24 * zmodComplexDef_13 p a b τ) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let _ := auxDef_12444 p
  set R := aux_sym_540 p with hR
  let good : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → Prop :=
    fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => if good x then (p : ℂ) ^ 24 * zmodComplexDef_13 p x.1 x.2 σ else 0
  have aux_sym_4200 : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ R) ∧ AuxNs6518 p (2 * p) (f x) β := by
    intro x
    by_cases hx : good x
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
      obtain ⟨β, -, -, -, hβ, h_step_46198, -⟩ := power_series_complex_eq_zero_of_zmod_lem_2 p x.1 x.2 h₁ h₂ h₃ h₄
      have e : f x = fun σ => (p : ℂ) ^ 24 * zmodComplexDef_13 p x.1 x.2 σ :=
        funext fun σ => ite_eq_left (⟨h₁, h₂, h₃, h₄⟩)
      rw [e]
      exact ⟨fun n => PowerSeries.coeff n β, hβ, h_step_46198.aux_sym_7205 hp, h_step_46198⟩
    · have e : f x = fun _ => 0 := funext fun σ => ite_eq_right (hx)
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
  have h_step_52168 : ∀ (g : SL(2, ℤ)) x, good (g • x) ↔ good x := by
    intro g x
    set G := g.1.map ((↑) : ℤ → ZMod p) with hG
    have hi : Function.Injective (G *ᵥ ·) := zmod_injective_lem_9 p g
    have h0 : ∀ u, G *ᵥ u = 0 ↔ u = 0 := fun u =>
      ⟨fun h => hi (h.trans (mulVec_zero _).symm), fun h => by rw [h, mulVec_zero]⟩
    have h1 : ∀ u u', G *ᵥ u = G *ᵥ u' ↔ u = u' := fun u u' => hi.eq_iff
    have h2 : ∀ u u', G *ᵥ u = -(G *ᵥ u') ↔ u = -u' := fun u u' => by
      rw [← mulVec_neg]
      exact hi.eq_iff
    change good (G *ᵥ x.1, G *ᵥ x.2) ↔ _
    simp only [good, ne_eq, h0, h1, h2]
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    by_cases hx : good x
    · simp only [f]
      rw [ite_eq_left (((h_step_52168 g x).2 hx)), ite_eq_left (hx)]
      change (p : ℂ) ^ 24 * zmodComplexDef_13 p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1)
        ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) (g • σ) = _
      rw [zmod_eq_of_prime_lem_8]
    · simp only [f]
      rw [ite_eq_right ((mt (h_step_52168 g x).1 hx)), ite_eq_right (hx)]
  obtain ⟨H, hH⟩ := hS R ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) p (2 * p) f hp aux_sym_4200 hinv
  set x₀ : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) := (a, b) with hx₀
  let ψ : Polynomial R →+* R := Polynomial.eval₂RingHom (RingHom.id R) ⟨aux_sym_10519 τ, hτ⟩
  have hψ : R.subtype.comp ψ = Polynomial.eval₂RingHom R.subtype (aux_sym_10519 τ) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  let aux_sym_533 : Option ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) → Polynomial R :=
    fun o => o.elim Polynomial.X fun y => if y = x₀ then 1 else 0
  let aux_sym_2037 : Option ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun y => if y = x₀ then 1 else 0
  let Q : Polynomial R := MvPolynomial.eval₂Hom Polynomial.C aux_sym_533 (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) R,
      (MvPolynomial.eval₂Hom Polynomial.C aux_sym_533 Hc).map R.subtype =
        MvPolynomial.eval₂Hom Polynomial.C aux_sym_2037 (MvPolynomial.map R.subtype Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [aux_sym_533, aux_sym_2037]
      | some y => by_cases h : y = x₀ <;> simp [aux_sym_533, aux_sym_2037, h]
  have hfac : ∀ e : Equiv.Perm ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)),
      MvPolynomial.eval₂Hom Polynomial.C aux_sym_2037 (MvPolynomial.X none -
        ∑ y, MvPolynomial.X (some y) * MvPolynomial.C (f (e y) τ)) =
        Polynomial.X - Polynomial.C (f (e x₀) τ) := by
    intro e
    simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, aux_sym_2037,
      Option.elim, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hQ := key (MvPolynomial.map ψ H)
  rw [MvPolynomial.map_map, hψ, ← hH τ, map_prod] at hQ
  simp only [hfac] at hQ
  have h_step_16576 : (Q.map R.subtype).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have h_step_30683 : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective h_step_16576
  have aux_sym_5102 : (Q.map R.subtype).eval (f x₀ τ) = 0 := by
    rw [hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨1, fun y => one_smul _ y⟩
  have hfx : f x₀ τ = (p : ℂ) ^ 24 * zmodComplexDef_13 p a b τ :=
    ite_eq_left (⟨ha, hb, hab, hab'⟩)
  refine ⟨Q, h_step_30683, ?_⟩
  rw [← hfx, ← Polynomial.eval_map]
  exact aux_sym_5102

end Helpers

theorem complex_exists_of_zmod_prime_lem (h_step_8187 : polyIdealAlgHomDef_3) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) {τ : ℍ}
    (hτ : aux_sym_10519 τ ∈ aux_sym_540 p) :
    ∃ m : ℕ, IsIntegral (aux_sym_540 p) ((p : ℂ) ^ m / zmodComplexDef_13 p a b τ) := by
  classical
  have hS := aux_lem_20579 h_step_8187
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨s, k, m, c, y, aux_sym_10975, hk, hs, hc0, hy, h_step_52055, aux_sym_8200⟩ :=
    zmod_complex_ne_zero_lem_4 hS aux_lem_7194 p a b ha hb hab hab'
  set t : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℂ :=
    fun x => (p : ℂ) ^ 24 * zmodComplexDef_13 p x.1 x.2 τ with ht
  have hpτ : (∏ x ∈ s, t x) ^ k = c := aux_sym_8200 τ
  have hint : ∀ x ∈ s, IsIntegral (aux_sym_540 p) (t x) := fun x hx => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs x hx
    exact complex_of_zmod_prime_lem_4 hS h₁ h₂ h₃ h₄ hτ
  have hsplit : ∏ x ∈ s, t x = t (a, b) * ∏ x ∈ s.erase (a, b), t x :=
    (Finset.mul_prod_erase s t aux_sym_10975).symm
  have h_step_24489 : t (a, b) ≠ 0 := by
    intro h0
    apply hc0
    rw [← hpτ, hsplit, h0, zero_mul, zero_pow hk.ne']
  have h_step_2030 : (p : ℂ) ^ m / t (a, b) ^ k = y * (∏ x ∈ s.erase (a, b), t x) ^ k := by
    rw [div_eq_iff (pow_ne_zero _ h_step_24489), ← h_step_52055, ← hpτ, hsplit, mul_pow]
    ring
  have hyI : IsIntegral (aux_sym_540 p) y := isIntegral_algebraMap (x := (⟨y, hy⟩ : aux_sym_540 p))
  have hI1 : IsIntegral (aux_sym_540 p) ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [h_step_2030]
    exact hyI.mul ((IsIntegral.prod _ fun x hx => hint x (Finset.mem_of_mem_erase hx)).pow k)
  have hpI : ∀ n : ℕ, IsIntegral (aux_sym_540 p) ((p : ℂ) ^ n) := fun n => by
    exact_mod_cast isIntegral_natCast (R := aux_sym_540 p) (B := ℂ) (p ^ n)
  have aux_sym_5406 : ((p : ℂ) ^ m / t (a, b)) ^ k = ((p : ℂ) ^ m) ^ (k - 1) * ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [div_pow, mul_div_assoc', ← pow_succ, Nat.sub_add_cancel hk]
  have hz : IsIntegral (aux_sym_540 p) ((p : ℂ) ^ m / t (a, b)) := by
    refine IsIntegral.of_pow hk ?_
    rw [aux_sym_5406, ← pow_mul]
    exact (hpI _).mul hI1
  have hU : zmodComplexDef_13 p a b τ ≠ 0 := fun h => h_step_24489 (by simp [ht, h])
  refine ⟨m, ?_⟩
  have e : (p : ℂ) ^ m / zmodComplexDef_13 p a b τ = (p : ℂ) ^ 24 * ((p : ℂ) ^ m / t (a, b)) := by
    simp only [ht]
    field_simp
  rw [e]
  exact (hpI 24).mul hz

end AuxNs3019
