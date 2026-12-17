import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly52

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.M.AuxNs2872

open Polynomial

noncomputable section

section Field

variable {aux_sym_10288 K : Type} [Field aux_sym_10288] [Field K] [Algebra aux_sym_10288 K]

theorem of_derivation_lem_6 [CharZero aux_sym_10288] (aux_sym_4684 : Derivation aux_sym_10288 K K) (l : K) (hdl : aux_sym_4684 l ≠ 0) :
    Transcendental aux_sym_10288 l := by
  intro halg
  have hint : IsIntegral aux_sym_10288 l := halg.isIntegral
  have hsep : (minpoly aux_sym_10288 l).Separable := (minpoly.irreducible hint).separable
  have h1 := aux_sym_4684.map_aeval (minpoly aux_sym_10288 l) l
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
  exact hdl ((mul_eq_zero.mp h1.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval aux_sym_10288 l)))

open IntermediateField.algebraAdjoinAdjoin in
theorem of_intermediate_field_lem_17 (s l : K)
    (hfin : Module.Finite (IntermediateField.adjoin aux_sym_10288 {s}) K) (hl : Transcendental aux_sym_10288 l)
    (r : K) : IsAlgebraic (Algebra.adjoin aux_sym_10288 {l}) r := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin aux_sym_10288 {s}) K := by
    have : Algebra.IsAlgebraic (IntermediateField.adjoin aux_sym_10288 {s}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin aux_sym_10288 {s}) (IntermediateField.adjoin aux_sym_10288 {s}) K
  have h2 : Algebra.trdeg aux_sym_10288 K ≤ 1 := by
    have := Algebra.IsAlgebraic.trdeg_le_cardinalMk aux_sym_10288 ({s} : Set K)
    simpa using this
  have h3 : ¬ AlgebraicIndependent aux_sym_10288 (fun o : Option Unit => o.elim r (fun _ => l)) := by
    intro hx
    have h4 := hx.cardinalMk_le_trdeg
    have h5 : Cardinal.mk (Option Unit) = 2 := by simp
    rw [h5] at h4
    have := h4.trans h2
    norm_num at this
  rw [AlgebraicIndependent.option_iff] at h3
  have h4 : AlgebraicIndependent aux_sym_10288 (fun _ : Unit => l) := algebraicIndependent_unique_type_iff.mpr hl
  have h5 : ¬ Transcendental (Algebra.adjoin aux_sym_10288 (Set.range fun _ : Unit => l)) r :=
    fun h => h3 ⟨h4, h⟩
  rw [Set.range_const] at h5
  exact not_not.mp h5


def ev (l r : K) (G : (aux_sym_10288[X])[X]) : K := G.eval₂ (aeval l : aux_sym_10288[X] →ₐ[aux_sym_10288] K).toRingHom r

def aux_sym_2727 (G : (aux_sym_10288[X])[X]) : (aux_sym_10288[X])[X] :=
  ∑ i ∈ Finset.range (G.natDegree + 1), monomial i (derivative (G.coeff i))

omit [Field K] [Algebra aux_sym_10288 K] in
theorem coeff_eq_of_poly_lem_60 (G : (aux_sym_10288[X])[X]) (i : ℕ) : (aux_sym_2727 G).coeff i = derivative (G.coeff i) := by
  simp only [aux_sym_2727, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem aux_lem_6943 (l r : K) (c : aux_sym_10288[X]) : ev l r (C c) = aeval l c := by simp [ev]

theorem aux_lem_23598 (l r : K) : ev l r (X : (aux_sym_10288[X])[X]) = r := by simp [ev]

theorem aux_sym_3258 (l r : K) (G H : (aux_sym_10288[X])[X]) : ev l r (G + H) = ev l r G + ev l r H := by
  simp [ev]

theorem aux_sym_3137 (l r : K) (G H : (aux_sym_10288[X])[X]) : ev l r (G * H) = ev l r G * ev l r H := by
  simp [ev, eval₂_mul]

theorem aux_lem_20678 (l r : K) (G H : (aux_sym_10288[X])[X]) : ev l r (G - H) = ev l r G - ev l r H := by
  simp [ev, eval₂_sub]

theorem poly_eq_lem_183 (l r : K) : ev l r ((X : (aux_sym_10288[X])[X]) ^ 2) = r ^ 2 := by simp [ev]

theorem aux_lem_29723 (l r : K) (n : ℕ) (c : aux_sym_10288[X]) : ev l r (monomial n c) = aeval l c * r ^ n := by
  simp [ev]

theorem eq_of_derivation_poly_lem_6 (aux_sym_4684 : Derivation aux_sym_10288 K K) (l r : K) (G : (aux_sym_10288[X])[X]) :
    aux_sym_4684 (ev l r G) = ev l r (aux_sym_2727 G) * aux_sym_4684 l + ev l r (derivative G) * aux_sym_4684 r := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    have : aux_sym_2727 (p + q) = aux_sym_2727 p + aux_sym_2727 q := by ext i; simp [coeff_eq_of_poly_lem_60]
    rw [aux_sym_3258, map_add, hp, hq, this, derivative_add, aux_sym_3258, aux_sym_3258]; ring
  | monomial n c =>
    have : aux_sym_2727 (monomial n c) = monomial n (derivative c) := by
      ext i; simp only [coeff_eq_of_poly_lem_60, coeff_monomial]; split_ifs <;> simp
    rw [this, derivative_monomial, aux_lem_29723, aux_lem_29723, aux_lem_29723, Derivation.leibniz,
      Derivation.leibniz_pow, aux_sym_4684.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def polyDef_4 (G : (aux_sym_10288[X])[X]) : (aux_sym_10288[X])[X] :=
  C (2 * X * (X - 1)) * aux_sym_2727 G - (C (X ^ 2 - X) + X ^ 2) * derivative G

theorem eq_zero_of_derivation_poly_lem [CharZero aux_sym_10288] (aux_sym_4684 : Derivation aux_sym_10288 K K) (l r : K) (hdl : aux_sym_4684 l ≠ 0)
    (h_step_44236 : 2 * l * (l - 1) * aux_sym_4684 r + aux_sym_4684 l * (l ^ 2 - l + r ^ 2) = 0) (G : (aux_sym_10288[X])[X])
    (hG : ev l r G = 0) : ev l r (polyDef_4 G) = 0 := by
  have hE := eq_of_derivation_poly_lem_6 aux_sym_4684 l r G
  rw [hG, map_zero] at hE
  have h1 : ev l r (polyDef_4 G) = 2 * l * (l - 1) * ev l r (aux_sym_2727 G)
      - (l ^ 2 - l + r ^ 2) * ev l r (derivative G) := by
    rw [polyDef_4, aux_lem_20678, aux_sym_3137, aux_sym_3137, aux_sym_3258, aux_lem_6943, aux_lem_6943, poly_eq_lem_183]
    simp only [map_mul, map_sub, map_pow, aeval_X, map_ofNat, map_one]
  have h2 : aux_sym_4684 l * ev l r (polyDef_4 G) = 0 := by
    rw [h1]; linear_combination (-(2 * l * (l - 1))) * hE - ev l r (derivative G) * h_step_44236
  exact (mul_eq_zero.mp h2).resolve_left hdl

theorem aux_ne_zero_lem_520 (l r : K) (hl : Transcendental aux_sym_10288 l) (hr : IsAlgebraic (Algebra.adjoin aux_sym_10288 {l}) r) :
    ∃ G : (aux_sym_10288[X])[X], G ≠ 0 ∧ ev l r G = 0 := by
  have hinj : Function.Injective (aeval l : aux_sym_10288[X] →ₐ[aux_sym_10288] K) := transcendental_iff_injective.mp hl
  let e := AlgEquiv.ofInjective (aeval l : aux_sym_10288[X] →ₐ[aux_sym_10288] K) hinj
  have heq : Algebra.adjoin aux_sym_10288 {l} = (aeval l : aux_sym_10288[X] →ₐ[aux_sym_10288] K).range :=
    Algebra.adjoin_singleton_eq_range_aeval aux_sym_10288 l
  let ψ : Algebra.adjoin aux_sym_10288 {l} →+* aux_sym_10288[X] :=
    (e.symm.toRingHom).comp (Subalgebra.equivOfEq _ _ heq).toRingHom
  have key : ∀ c, aeval l (ψ c) = (c : K) := by
    intro c
    have h := congrArg Subtype.val (e.apply_symm_apply (Subalgebra.equivOfEq _ _ heq c))
    simp only [e, AlgEquiv.ofInjective_apply] at h
    simpa [ψ] using h
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have := congrArg (aeval l) hxy
    rw [key, key] at this
    exact Subtype.ext this
  obtain ⟨p, hp0, hp⟩ := hr
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).mpr hp0, ?_⟩
  rw [ev, eval₂_map]
  have : ((aeval l : aux_sym_10288[X] →ₐ[aux_sym_10288] K).toRingHom).comp ψ = algebraMap (Algebra.adjoin aux_sym_10288 {l}) K := by
    ext c; simp [key]
  rw [this, ← aeval_def, hp]

end Field

section Poly

variable {aux_sym_10288 : Type} [Field aux_sym_10288]

theorem aux_sym_3533 (G : (aux_sym_10288[X])[X]) (hprim : ∀ c : aux_sym_10288[X], C c ∣ G → IsUnit c) (g : aux_sym_10288[X]) :
    g ≠ 0 → ∀ h : aux_sym_10288[X], C g ∣ C h * G → g ∣ h := by
  refine UniqueFactorizationMonoid.induction_on_prime g ?_ ?_ ?_
  · intro h0; exact absurd rfl h0
  · intro x hx _ h _; exact hx.dvd
  · intro a p ha hp ih _ h hd
    have h_step_7780 : C p ∣ C h * G := dvd_trans ⟨C a, by rw [C_mul]⟩ hd
    have h_step_20161 : Prime (C p) := Polynomial.prime_C_iff.mpr hp
    rcases h_step_20161.dvd_or_dvd h_step_7780 with h1 | h1
    · obtain ⟨h₁, rfl⟩ : p ∣ h := by simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h1 0
      have : C a ∣ C h₁ * G := by
        rw [C_mul, C_mul, mul_assoc] at hd
        exact (mul_dvd_mul_iff_left (by simpa using hp.ne_zero)).mp hd
      exact mul_dvd_mul_left p (ih ha h₁ this)
    · exact absurd (hprim p h1) hp.not_isUnit

theorem aux_eq_lem_15533 (e : ℕ) :
    derivative ((X + C (1 : aux_sym_10288)) ^ e) * (X + C 1) = C (e : aux_sym_10288) * (X + C 1) ^ e := by
  cases e with
  | zero => simp
  | succ e => rw [derivative_X_add_C_pow]; simp [pow_succ]; ring

theorem of_poly_lem_27 (A : aux_sym_10288[X]) (hA : A ≠ 0) (c₁ c₂ : aux_sym_10288)
    (h : (X + C 1) ^ 2 * derivative A = (C c₁ + C c₂ * X) * A) (hc : c₁ - c₂ ≠ 0) : False := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA (-1)
  have hX : (X - C (-1) : aux_sym_10288[X]) = X + C 1 := by simp [sub_eq_add_neg]
  rw [hX] at hq hnd
  set e := rootMultiplicity (-1) A
  have aux_sym_1386 : q.eval (-1) ≠ 0 := by
    intro h0; apply hnd
    have := (dvd_iff_isRoot (p := q) (a := -1)).mpr h0
    simpa [sub_eq_add_neg] using this
  have aux_sym_8036 : ((X + C 1 : aux_sym_10288[X]) ^ e) ≠ 0 := pow_ne_zero _ (X_add_C_ne_zero 1)
  have key : (X + C 1) ^ e * ((X + C 1) * (C (e : aux_sym_10288) * q + (X + C 1) * derivative q)) =
      (X + C 1) ^ e * ((C c₁ + C c₂ * X) * q) := by
    have h2 : (X + C 1) ^ 2 * derivative A =
        (X + C 1) ^ e * ((X + C 1) * (C (e : aux_sym_10288) * q + (X + C 1) * derivative q)) := by
      rw [hq, derivative_mul]
      linear_combination (X + C 1) * q * aux_eq_lem_15533 (aux_sym_10288 := aux_sym_10288) e
    rw [← h2, h, hq]; ring
  have aux_sym_5555 := congrArg (eval (-1)) (mul_left_cancel₀ aux_sym_8036 key)
  simp at aux_sym_5555
  rcases aux_sym_5555 with aux_sym_5555 | aux_sym_5555
  · exact hc (by linear_combination aux_sym_5555)
  · exact aux_sym_1386 aux_sym_5555

end Poly

end

end aux_sym_8266.M.AuxNs2872
