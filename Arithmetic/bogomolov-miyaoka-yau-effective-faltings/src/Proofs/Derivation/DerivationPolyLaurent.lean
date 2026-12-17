import Proofs.Derivation.DerivationPolyPowerSeriesEq2
import Proofs.Polynomial.PolyLaurentLinearMapEq

noncomputable section

open Set Filter Topology Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs5222
open AuxNs5282

private def polyComplexSumDef_5 (G : ℂ[X][X]) : ℂ[X][X] := G.sum fun n p => monomial n (derivative p)

private theorem eq_of_poly_complex_lem_10 (G H : ℂ[X][X]) : polyComplexSumDef_5 (G + H) = polyComplexSumDef_5 G + polyComplexSumDef_5 H :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

private theorem eq_of_poly_complex_lem_3 (n : ℕ) (p : ℂ[X]) : polyComplexSumDef_5 (monomial n p) = monomial n (derivative p) :=
  Polynomial.sum_monomial_index _ _ (by simp)

private theorem aeval_eval_of_poly_lem_5 (G : ℂ[X][X]) (φ₀ y : ℂ⸨X⸩) :
    aux_sym_1508 (G.eval₂ (aeval φ₀).toRingHom y) =
      (polyComplexSumDef_5 G).eval₂ (aeval φ₀).toRingHom y * aux_sym_1508 φ₀ +
        (derivative G).eval₂ (aeval φ₀).toRingHom y * aux_sym_1508 y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add, eq_of_poly_complex_lem_10, ← aux_eq_lem_3718, map_add] at hp hq ⊢
    rw [hp, hq]; ring
  | monomial n p =>
    simp only [eval₂_monomial, eq_of_poly_complex_lem_3, derivative_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [eq_of_laurent_complex_lem_2, aeval_lem_44, ← aux_eq_lem_3718, ← aux_eq_lem_3718, Derivation.leibniz_pow, aux_eq_lem_3718,
      aux_eq_lem_3718, map_mul, map_natCast]
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring

private theorem deriv_eval_of_poly_lem (G : ℂ[X][X]) {h : ℂ → ℂ} {h' t : ℂ} (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => G.eval₂ (evalRingHom s) (h s))
      ((polyComplexSumDef_5 G).eval₂ (evalRingHom t) (h t) +
        (derivative G).eval₂ (evalRingHom t) (h t) * h') t := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add, eq_of_poly_complex_lem_10, derivative_add]
    convert hp.add hq using 1; ring
  | monomial n p =>
    simp only [eval₂_monomial, eq_of_poly_complex_lem_3, derivative_monomial, coe_evalRingHom,
      eval_mul, eval_natCast]
    convert (p.hasDerivAt t).mul (hh.pow n) using 1
    simp only [Pi.pow_apply]; ring

private theorem eval_eq_zero_of_poly_complex_lem (G : ℂ[X][X]) {h : ℂ → ℂ} {h' t : ℂ} (hh : HasDerivAt h h' t)
    (hz : ∀ᶠ s in 𝓝 t, G.eval₂ (evalRingHom s) (h s) = 0) :
    (polyComplexSumDef_5 G).eval₂ (evalRingHom t) (h t) +
      (derivative G).eval₂ (evalRingHom t) (h t) * h' = 0 :=
  (deriv_eval_of_poly_lem G hh).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hz)

private theorem aeval_eq_of_poly_laurent_lem_2 {φ₀ ψ ψ' a a' P Q P' Q' ω : ℂ⸨X⸩} {D D' : ℂ[X]} (h0 : aux_sym_1508 φ₀ ≠ 0)
    (hr : a * aux_sym_1508 ψ = aeval ψ D * ω) (hr' : a' * aux_sym_1508 ψ' = aeval ψ' D' * ω)
    (hP : P * aux_sym_1508 ψ = Q * aux_sym_1508 φ₀) (hP' : P' * aux_sym_1508 ψ' = Q' * aux_sym_1508 φ₀) :
    a * aeval ψ' D' * P' * Q = a' * aeval ψ D * P * Q' := by
  apply mul_right_cancel₀ h0
  calc a * aeval ψ' D' * P' * Q * aux_sym_1508 φ₀ = aeval ψ' D' * P' * P * (a * aux_sym_1508 ψ) := by
        rw [mul_assoc _ Q, ← hP]; ring
    _ = aeval ψ D * P * P' * (a' * aux_sym_1508 ψ') := by rw [hr, hr']; ring
    _ = a' * aeval ψ D * P * Q' * aux_sym_1508 φ₀ := by rw [mul_assoc _ Q', ← hP']; ring

private theorem aux_ne_zero_lem_520 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : AuxNs146 φ₀ b)
    (y : A) : ∃ G : ℂ[X][X], G ≠ 0 ∧ G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := by
  classical
  choose q hq using fun i : Fin (k + 1) => (hb (y ^ (i : ℕ))).exists
  have hli : ¬ LinearIndependent ℂ[X] q := by
    intro hl
    have := hl.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨∑ j : Fin (k + 1), monomial (j : ℕ) (g j), ?_, ?_⟩
  · intro h0
    apply hi
    have := congrArg (fun G : ℂ[X][X] => G.coeff i) h0
    simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using this
  · rw [eval₂_finsetSum]
    simp only [eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have e : ∀ j : Fin (k + 1), y.1 ^ (j : ℕ) = ∑ a, aeval φ₀.1 (q j a) * (b a).1 := by
      intro j
      have := congrArg A.val (hq j)
      simp only [map_pow, map_sum, map_mul, ← Polynomial.aeval_algHom_apply] at this
      exact this
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have ga := congrFun hg a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ga
    calc ∑ j, aeval φ₀.1 (g j) * (aeval φ₀.1 (q j a) * (b a).1)
        = aeval φ₀.1 (∑ j, g j * q j a) * (b a).1 := by
          rw [map_sum, Finset.sum_mul]; simp [map_mul, mul_assoc]
      _ = 0 := by rw [ga, map_zero, zero_mul]

private theorem aux_lem_4896 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : AuxNs146 φ₀ b)
    (hφ : φ₀.1.order < 0) (y : A) : ∃ G : ℂ[X][X], G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 ∧
      (derivative G).eval₂ (aeval φ₀.1).toRingHom y.1 ≠ 0 := by
  classical
  have ex : ∃ n, ∃ G : ℂ[X][X], G ≠ 0 ∧ G.natDegree = n ∧
      G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := by
    obtain ⟨G, h1, h2⟩ := aux_ne_zero_lem_520 hb y
    exact ⟨_, G, h1, rfl, h2⟩
  obtain ⟨G, h_step_41509, h_step_49339, h_step_23409⟩ := Nat.find_spec ex
  refine ⟨G, h_step_23409, fun hd => ?_⟩
  have aux_sym_1930 : G.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at h_step_23409
    have hc : G.coeff 0 ≠ 0 := by
      intro hc; apply h_step_41509; rw [eq_C_of_natDegree_eq_zero h0, hc, C_0]
    exact aeval_ne_zero_lem_27 hφ hc h_step_23409
  have hlt := natDegree_derivative_lt aux_sym_1930
  have aux_sym_6653 : derivative G ≠ 0 := by
    rw [Ne, derivative_eq_zero]; exact aux_sym_1930
  have := Nat.find_min' ex ⟨_, aux_sym_6653, rfl, hd⟩
  omega

private theorem aux_lem_4793 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : AuxNs146 φ₀ b)
    (hφ : φ₀.1.order < 0) (y : A) : ∃ G : ℂ[X][X], G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 ∧
      (derivative G).eval₂ (aeval φ₀.1).toRingHom y.1 ≠ 0 ∧
      (derivative G).eval₂ (aeval φ₀.1).toRingHom y.1 * aux_sym_1508 y.1 =
        -(polyComplexSumDef_5 G).eval₂ (aeval φ₀.1).toRingHom y.1 * aux_sym_1508 φ₀.1 := by
  obtain ⟨G, h0, h1⟩ := aux_lem_4896 hb hφ y
  refine ⟨G, h0, h1, ?_⟩
  have := aeval_eval_of_poly_lem_5 G φ₀.1 y.1
  have hz : aux_sym_1508 (0 : ℂ⸨X⸩) = 0 := map_zero (LaurentSeries.derivative ℂ)
  rw [h0, hz] at this
  linear_combination -this

private theorem aux_sym_1245 {A : Subalgebra ℂ ℂ⸨X⸩} (G : ℂ[X][X]) (φ₀ y : A) :
    (G.eval₂ (aeval φ₀).toRingHom y).1 = G.eval₂ (aeval φ₀.1).toRingHom y.1 := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, Subalgebra.coe_add, hp, hq]
  | monomial n p =>
    simp only [eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_mul,
      SubmonoidClass.coe_pow, Polynomial.aeval_subalgebra_coe]

private theorem hom_eval₂ {A : Subalgebra ℂ ℂ⸨X⸩} (x : A →ₐ[ℂ] ℂ) (G : ℂ[X][X]) (φ₀ y : A) :
    x (G.eval₂ (aeval φ₀).toRingHom y) = G.eval₂ (evalRingHom (x φ₀)) (x y) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | monomial n p =>
    simp only [eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow,
      coe_evalRingHom, ← Polynomial.aeval_algHom_apply, coe_aeval_eq_eval]

private theorem aeval_eval_of_poly_lem_4 {A : Subalgebra ℂ ℂ⸨X⸩} {φ₀ : A} (G : ℂ[X][X]) (y : A)
    (he : G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0) (w : ℂ → A →ₐ[ℂ] ℂ) {t h' : ℂ}
    (hw0 : ∀ᶠ s in 𝓝 t, w s φ₀ = s) (hd : HasDerivAt (fun s => w s y) h' t) :
    w t ((derivative G).eval₂ (aeval φ₀).toRingHom y) * h' =
      -w t ((polyComplexSumDef_5 G).eval₂ (aeval φ₀).toRingHom y) := by
  have hA : G.eval₂ (aeval φ₀).toRingHom y = 0 := Subtype.val_injective (by rw [aux_sym_1245, he]; rfl)
  have hz : ∀ᶠ s in 𝓝 t, G.eval₂ (evalRingHom s) (w s y) = 0 := by
    filter_upwards [hw0] with s hs
    have := hom_eval₂ (w s) G φ₀ y
    rw [hs, hA, map_zero] at this
    exact this.symm
  have key := eval_eq_zero_of_poly_complex_lem G hd hz
  have ht : w t φ₀ = t := hw0.self_of_nhds
  rw [hom_eval₂, hom_eval₂, ht]
  linear_combination key

theorem aeval_ne_zero_of_poly_laurent_lem {A : Subalgebra ℂ ℂ⸨X⸩} {ψ : A} (hψ : ψ.1.order < 0) {D : ℂ[X]} (hD : D ≠ 0) :
    aeval ψ D ≠ 0 := fun h => aeval_ne_zero_lem_27 hψ hD (by rw [← aeval_eq_lem_38, h]; rfl)

theorem alg_hom_complex_ne_zero_of_poly_lem {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : AuxNs146 φ₀ b)
    (hφ : φ₀.1.order < 0) {ψ a ψ' a' : A} {D D' : ℂ[X]} {ω : ℂ⸨X⸩} (hψ : ψ.1.order < 0) (hψ' : ψ'.1.order < 0)
    (hr : AuxNs5071 ψ a D ω) (hr' : AuxNs5071 ψ' a' D' ω) : ∃ P : A, P ≠ 0 ∧
      ∀ (w : ℂ → A →ₐ[ℂ] ℂ) (t J J' : ℂ), (∀ᶠ s in 𝓝 t, w s φ₀ = s) →
        HasDerivAt (fun s => w s ψ) J t → HasDerivAt (fun s => w s ψ') J' t → w t P ≠ 0 →
        J * (w t a / D.eval (w t ψ)) = J' * (w t a' / D'.eval (w t ψ')) := by
  obtain ⟨G, hG, h_step_15831, h_step_44704⟩ := aux_lem_4793 hb hφ ψ
  obtain ⟨G', hG', h_step_21589, h_step_50261⟩ := aux_lem_4793 hb hφ ψ'
  have h0 : aux_sym_1508 φ₀.1 ≠ 0 := by
    refine aux_ne_zero_lem_700 ?_ hφ.ne
    intro h; rw [h, HahnSeries.order_zero] at hφ; exact lt_irrefl _ hφ
  have e1 : a.1 * aux_sym_1508 ψ.1 = aeval ψ.1 D * ω := by
    rw [hr.2, Polynomial.aeval_subalgebra_coe]
  have e2 : a'.1 * aux_sym_1508 ψ'.1 = aeval ψ'.1 D' * ω := by
    rw [hr'.2, Polynomial.aeval_subalgebra_coe]
  have hq : ((derivative G).eval₂ (aeval φ₀).toRingHom ψ).1 * aux_sym_1508 ψ.1 =
      (-(polyComplexSumDef_5 G).eval₂ (aeval φ₀).toRingHom ψ).1 * aux_sym_1508 φ₀.1 := by
    rw [Subalgebra.coe_neg, aux_sym_1245, aux_sym_1245]; exact h_step_44704
  have hq' : ((derivative G').eval₂ (aeval φ₀).toRingHom ψ').1 * aux_sym_1508 ψ'.1 =
      (-(polyComplexSumDef_5 G').eval₂ (aeval φ₀).toRingHom ψ').1 * aux_sym_1508 φ₀.1 := by
    rw [Subalgebra.coe_neg, aux_sym_1245, aux_sym_1245]; exact h_step_50261
  have aux_sym_8526 : a * aeval ψ' D' * (derivative G').eval₂ (aeval φ₀).toRingHom ψ' *
      -(polyComplexSumDef_5 G).eval₂ (aeval φ₀).toRingHom ψ =
      a' * aeval ψ D * (derivative G).eval₂ (aeval φ₀).toRingHom ψ *
      -(polyComplexSumDef_5 G').eval₂ (aeval φ₀).toRingHom ψ' := by
    apply Subtype.val_injective
    have := aeval_eq_of_poly_laurent_lem_2 h0 e1 e2 hq hq'
    simp only [Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe] at this ⊢
    exact this
  refine ⟨(derivative G).eval₂ (aeval φ₀).toRingHom ψ * (derivative G').eval₂ (aeval φ₀).toRingHom ψ' *
    (aeval ψ D * aeval ψ' D'), mul_ne_zero (mul_ne_zero ?_ ?_)
      (mul_ne_zero (aeval_ne_zero_of_poly_laurent_lem hψ hr.1) (aeval_ne_zero_of_poly_laurent_lem hψ' hr'.1)), ?_⟩
  · intro h; apply h_step_15831; rw [← aux_sym_1245, h]; rfl
  · intro h; apply h_step_21589; rw [← aux_sym_1245, h]; rfl
  · intro w t J J' hw hd hd' hP
    rw [map_mul, map_mul, map_mul, aeval_eval_eq_of_poly_lem_20, aeval_eval_eq_of_poly_lem_20, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at hP
    obtain ⟨⟨hp, hp'⟩, hD, hD'⟩ := hP
    have aux_sym_5952 := aeval_eval_of_poly_lem_4 G ψ hG w hw hd
    have hJ' := aeval_eval_of_poly_lem_4 G' ψ' hG' w hw hd'
    have h_step_16967 := congrArg (w t) aux_sym_8526
    simp only [map_mul, map_neg, ← Polynomial.aeval_algHom_apply, coe_aeval_eq_eval] at h_step_16967
    rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hD hD']
    apply mul_left_cancel₀ (mul_ne_zero hp hp')
    linear_combination h_step_16967 +
      (w t a * D'.eval (w t ψ') * w t ((derivative G').eval₂ (aeval φ₀).toRingHom ψ')) * aux_sym_5952 -
      (w t a' * D.eval (w t ψ) * w t ((derivative G).eval₂ (aeval φ₀).toRingHom ψ)) * hJ'

private theorem poly_complex_ne_zero_of_laurent_lem {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A}
    (hb : AuxNs146 φ₀ b) (y : A) (hy : y ≠ 0) :
    ∃ G : ℂ[X][X], G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 ∧ G.coeff 0 ≠ 0 := by
  classical
  have ex : ∃ n, ∃ G : ℂ[X][X], G ≠ 0 ∧ G.natDegree = n ∧
      G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := by
    obtain ⟨G, h1, h2⟩ := aux_ne_zero_lem_520 hb y
    exact ⟨_, G, h1, rfl, h2⟩
  obtain ⟨G, h_step_41509, h_step_49339, h_step_23409⟩ := Nat.find_spec ex
  refine ⟨G, h_step_23409, fun hc => ?_⟩
  obtain ⟨G₁, rfl⟩ := X_dvd_iff.mpr hc
  have hG₁ : G₁ ≠ 0 := by rintro rfl; exact h_step_41509 (mul_zero _)
  have hy1 : y.1 ≠ 0 := fun h => hy (Subtype.val_injective h)
  rw [eval₂_mul, eval₂_X] at h_step_23409
  have he : G₁.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := (mul_eq_zero.mp h_step_23409).resolve_left hy1
  have hd : (X * G₁).natDegree = G₁.natDegree + 1 := by
    rw [natDegree_mul X_ne_zero hG₁, natDegree_X]; ring
  have := Nat.find_min' ex ⟨_, hG₁, rfl, he⟩
  omega

theorem aux_sym_8168 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A}
    (hb : AuxNs146 φ₀ b) (hfin : ∀ T, (aux_sym_8060 φ₀ T).Finite) (y : A) (hy : y ≠ 0) :
    {w : A →ₐ[ℂ] ℂ | w y = 0}.Finite := by
  classical
  obtain ⟨G, he, hc⟩ := poly_complex_ne_zero_of_laurent_lem hb y hy
  have hA : G.eval₂ (aeval φ₀).toRingHom y = 0 :=
    Subtype.val_injective (by rw [aux_sym_1245, he]; rfl)
  refine ((G.coeff 0).roots.toFinset.finite_toSet.biUnion fun T _ => hfin T).subset ?_
  intro w hw
  have hw : w y = 0 := hw
  have := hom_eval₂ w G φ₀ y
  rw [hA, map_zero, hw, eval₂_at_zero, coe_evalRingHom] at this
  simp only [mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
  exact ⟨w φ₀, (mem_roots hc).mpr this.symm, rfl⟩

end aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs5222
