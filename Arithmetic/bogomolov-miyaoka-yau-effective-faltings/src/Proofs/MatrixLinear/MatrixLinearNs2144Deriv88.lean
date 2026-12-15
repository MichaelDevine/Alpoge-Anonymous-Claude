import Proofs.CoreArithmetic.MatrixLinearNs2144CoeffLe108
import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10

noncomputable section

open Set Filter Topology Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2.MatrixLinearNs2144
open LinearRecurrenceNs130

private def derivDef_88 (G : ℂ[X][X]) : ℂ[X][X] := G.sum fun n p => monomial n (derivative p)

private theorem poly_deriv_eq_lem_58 (G H : ℂ[X][X]) : derivDef_88 (G + H) = derivDef_88 G + derivDef_88 H :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

private theorem poly_deriv_eq_lem (n : ℕ) (p : ℂ[X]) : derivDef_88 (monomial n p) = monomial n (derivative p) :=
  Polynomial.sum_monomial_index _ _ (by simp)

private theorem deriv_eq_lem_522 (G : ℂ[X][X]) (φ₀ y : ℂ⸨X⸩) :
    deriv_sum_eq_of_coeff_lem (G.eval₂ (aeval φ₀).toRingHom y) =
      (derivDef_88 G).eval₂ (aeval φ₀).toRingHom y * deriv_sum_eq_of_coeff_lem φ₀ +
        (derivative G).eval₂ (aeval φ₀).toRingHom y * deriv_sum_eq_of_coeff_lem y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add, poly_deriv_eq_lem_58, ← matrix_linear_eq_lem_3016, map_add] at hp hq ⊢
    rw [hp, hq]; ring
  | monomial n p =>
    simp only [eval₂_monomial, poly_deriv_eq_lem, derivative_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [matrix_linear_eq_lem_5100, deriv_eq_lem_508, ← matrix_linear_eq_lem_3016, ← matrix_linear_eq_lem_3016, Derivation.leibniz_pow, matrix_linear_eq_lem_3016,
      matrix_linear_eq_lem_3016, map_mul, map_natCast]
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring

private theorem has_deriv_deriv_eq_of_mvpoly_poly_lem (G : ℂ[X][X]) {h : ℂ → ℂ} {h' t : ℂ} (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => G.eval₂ (evalRingHom s) (h s))
      ((derivDef_88 G).eval₂ (evalRingHom t) (h t) +
        (derivative G).eval₂ (evalRingHom t) (h t) * h') t := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add, poly_deriv_eq_lem_58, derivative_add]
    convert hp.add hq using 1; ring
  | monomial n p =>
    simp only [eval₂_monomial, poly_deriv_eq_lem, derivative_monomial, coe_evalRingHom,
      eval_mul, eval_natCast]
    convert (p.hasDerivAt t).mul (hh.pow n) using 1
    simp only [Pi.pow_apply]; ring

private theorem deriv_eq_zero_of_has_deriv_lem (G : ℂ[X][X]) {h : ℂ → ℂ} {h' t : ℂ} (hh : HasDerivAt h h' t)
    (hz : ∀ᶠ s in 𝓝 t, G.eval₂ (evalRingHom s) (h s) = 0) :
    (derivDef_88 G).eval₂ (evalRingHom t) (h t) +
      (derivative G).eval₂ (evalRingHom t) (h t) * h' = 0 :=
  (has_deriv_deriv_eq_of_mvpoly_poly_lem G hh).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hz)

private theorem matrix_linear_eq_lem_2816 {φ₀ ψ ψ' a a' P Q P' Q' ω : ℂ⸨X⸩} {D D' : ℂ[X]} (h0 : deriv_sum_eq_of_coeff_lem φ₀ ≠ 0)
    (hr : a * deriv_sum_eq_of_coeff_lem ψ = aeval ψ D * ω) (hr' : a' * deriv_sum_eq_of_coeff_lem ψ' = aeval ψ' D' * ω)
    (hP : P * deriv_sum_eq_of_coeff_lem ψ = Q * deriv_sum_eq_of_coeff_lem φ₀) (hP' : P' * deriv_sum_eq_of_coeff_lem ψ' = Q' * deriv_sum_eq_of_coeff_lem φ₀) :
    a * aeval ψ' D' * P' * Q = a' * aeval ψ D * P * Q' := by
  apply mul_right_cancel₀ h0
  calc a * aeval ψ' D' * P' * Q * deriv_sum_eq_of_coeff_lem φ₀ = aeval ψ' D' * P' * P * (a * deriv_sum_eq_of_coeff_lem ψ) := by
        rw [mul_assoc _ Q, ← hP]; ring
    _ = aeval ψ D * P * P' * (a' * deriv_sum_eq_of_coeff_lem ψ') := by rw [hr, hr']; ring
    _ = a' * aeval ψ D * P * Q' * deriv_sum_eq_of_coeff_lem φ₀ := by rw [mul_assoc _ Q', ← hP']; ring

private theorem mvpoly_poly_tot_deg_ne_zero_lem_24 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : LinearRecurrenceNs4 φ₀ b)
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

private theorem mvpoly_poly_sum_exists_lem_16 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : LinearRecurrenceNs4 φ₀ b)
    (hφ : φ₀.1.order < 0) (y : A) : ∃ G : ℂ[X][X], G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 ∧
      (derivative G).eval₂ (aeval φ₀.1).toRingHom y.1 ≠ 0 := by
  classical
  have ex : ∃ n, ∃ G : ℂ[X][X], G ≠ 0 ∧ G.natDegree = n ∧
      G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := by
    obtain ⟨G, h1, h2⟩ := mvpoly_poly_tot_deg_ne_zero_lem_24 hb y
    exact ⟨_, G, h1, rfl, h2⟩
  obtain ⟨G, h_ne_zero_hyp_1506, h_step_hyp_55716, h_step_hyp_26470⟩ := Nat.find_spec ex
  refine ⟨G, h_step_hyp_26470, fun hd => ?_⟩
  have core_arithmetic_le_lem_1142 : G.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at h_step_hyp_26470
    have hc : G.coeff 0 ≠ 0 := by
      intro hc; apply h_ne_zero_hyp_1506; rw [eq_C_of_natDegree_eq_zero h0, hc, C_0]
    exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hφ hc h_step_hyp_26470
  have hlt := natDegree_derivative_lt core_arithmetic_le_lem_1142
  have core_arithmetic_exists_lem_828 : derivative G ≠ 0 := by
    rw [Ne, derivative_eq_zero]; exact core_arithmetic_le_lem_1142
  have := Nat.find_min' ex ⟨_, core_arithmetic_exists_lem_828, rfl, hd⟩
  omega

private theorem mvpoly_poly_exists_lem_32 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : LinearRecurrenceNs4 φ₀ b)
    (hφ : φ₀.1.order < 0) (y : A) : ∃ G : ℂ[X][X], G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 ∧
      (derivative G).eval₂ (aeval φ₀.1).toRingHom y.1 ≠ 0 ∧
      (derivative G).eval₂ (aeval φ₀.1).toRingHom y.1 * deriv_sum_eq_of_coeff_lem y.1 =
        -(derivDef_88 G).eval₂ (aeval φ₀.1).toRingHom y.1 * deriv_sum_eq_of_coeff_lem φ₀.1 := by
  obtain ⟨G, h0, h1⟩ := mvpoly_poly_sum_exists_lem_16 hb hφ y
  refine ⟨G, h0, h1, ?_⟩
  have := deriv_eq_lem_522 G φ₀.1 y.1
  have hz : deriv_sum_eq_of_coeff_lem (0 : ℂ⸨X⸩) = 0 := map_zero (LaurentSeries.derivative ℂ)
  rw [h0, hz] at this
  linear_combination -this

private theorem matrix_linear_eq_lem_1340 {A : Subalgebra ℂ ℂ⸨X⸩} (G : ℂ[X][X]) (φ₀ y : A) :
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

private theorem deriv_eq_of_has_deriv_lem_4 {A : Subalgebra ℂ ℂ⸨X⸩} {φ₀ : A} (G : ℂ[X][X]) (y : A)
    (he : G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0) (w : ℂ → A →ₐ[ℂ] ℂ) {t h' : ℂ}
    (hw0 : ∀ᶠ s in 𝓝 t, w s φ₀ = s) (hd : HasDerivAt (fun s => w s y) h' t) :
    w t ((derivative G).eval₂ (aeval φ₀).toRingHom y) * h' =
      -w t ((derivDef_88 G).eval₂ (aeval φ₀).toRingHom y) := by
  have hA : G.eval₂ (aeval φ₀).toRingHom y = 0 := Subtype.val_injective (by rw [matrix_linear_eq_lem_1340, he]; rfl)
  have hz : ∀ᶠ s in 𝓝 t, G.eval₂ (evalRingHom s) (w s y) = 0 := by
    filter_upwards [hw0] with s hs
    have := hom_eval₂ (w s) G φ₀ y
    rw [hs, hA, map_zero] at this
    exact this.symm
  have key := deriv_eq_zero_of_has_deriv_lem G hd hz
  have ht : w t φ₀ = t := hw0.self_of_nhds
  rw [hom_eval₂, hom_eval₂, ht]
  linear_combination key

theorem matrix_linear_ne_zero_lem_842 {A : Subalgebra ℂ ℂ⸨X⸩} {ψ : A} (hψ : ψ.1.order < 0) {D : ℂ[X]} (hD : D ≠ 0) :
    aeval ψ D ≠ 0 := fun h => polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hψ hD (by rw [← mvpoly_poly_exists_lem_72, h]; rfl)

theorem has_deriv_eventually_lem_2 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : LinearRecurrenceNs4 φ₀ b)
    (hφ : φ₀.1.order < 0) {ψ a ψ' a' : A} {D D' : ℂ[X]} {ω : ℂ⸨X⸩} (hψ : ψ.1.order < 0) (hψ' : ψ'.1.order < 0)
    (hr : MatrixLinearCommNs ψ a D ω) (hr' : MatrixLinearCommNs ψ' a' D' ω) : ∃ P : A, P ≠ 0 ∧
      ∀ (w : ℂ → A →ₐ[ℂ] ℂ) (t J J' : ℂ), (∀ᶠ s in 𝓝 t, w s φ₀ = s) →
        HasDerivAt (fun s => w s ψ) J t → HasDerivAt (fun s => w s ψ') J' t → w t P ≠ 0 →
        J * (w t a / D.eval (w t ψ)) = J' * (w t a' / D'.eval (w t ψ')) := by
  obtain ⟨G, hG, h_eq_hyp_2758, h_mem_hyp_3442⟩ := mvpoly_poly_exists_lem_32 hb hφ ψ
  obtain ⟨G', hG', h_ideal_mem_hyp_34, h_step_hyp_56772⟩ := mvpoly_poly_exists_lem_32 hb hφ ψ'
  have h0 : deriv_sum_eq_of_coeff_lem φ₀.1 ≠ 0 := by
    refine polynomial_rings_iff_lem_322 ?_ hφ.ne
    intro h; rw [h, HahnSeries.order_zero] at hφ; exact lt_irrefl _ hφ
  have e1 : a.1 * deriv_sum_eq_of_coeff_lem ψ.1 = aeval ψ.1 D * ω := by
    rw [hr.2, Polynomial.aeval_subalgebra_coe]
  have e2 : a'.1 * deriv_sum_eq_of_coeff_lem ψ'.1 = aeval ψ'.1 D' * ω := by
    rw [hr'.2, Polynomial.aeval_subalgebra_coe]
  have hq : ((derivative G).eval₂ (aeval φ₀).toRingHom ψ).1 * deriv_sum_eq_of_coeff_lem ψ.1 =
      (-(derivDef_88 G).eval₂ (aeval φ₀).toRingHom ψ).1 * deriv_sum_eq_of_coeff_lem φ₀.1 := by
    rw [Subalgebra.coe_neg, matrix_linear_eq_lem_1340, matrix_linear_eq_lem_1340]; exact h_mem_hyp_3442
  have hq' : ((derivative G').eval₂ (aeval φ₀).toRingHom ψ').1 * deriv_sum_eq_of_coeff_lem ψ'.1 =
      (-(derivDef_88 G').eval₂ (aeval φ₀).toRingHom ψ').1 * deriv_sum_eq_of_coeff_lem φ₀.1 := by
    rw [Subalgebra.coe_neg, matrix_linear_eq_lem_1340, matrix_linear_eq_lem_1340]; exact h_step_hyp_56772
  have coreArithmeticDef_2274 : a * aeval ψ' D' * (derivative G').eval₂ (aeval φ₀).toRingHom ψ' *
      -(derivDef_88 G).eval₂ (aeval φ₀).toRingHom ψ =
      a' * aeval ψ D * (derivative G).eval₂ (aeval φ₀).toRingHom ψ *
      -(derivDef_88 G').eval₂ (aeval φ₀).toRingHom ψ' := by
    apply Subtype.val_injective
    have := matrix_linear_eq_lem_2816 h0 e1 e2 hq hq'
    simp only [Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe] at this ⊢
    exact this
  refine ⟨(derivative G).eval₂ (aeval φ₀).toRingHom ψ * (derivative G').eval₂ (aeval φ₀).toRingHom ψ' *
    (aeval ψ D * aeval ψ' D'), mul_ne_zero (mul_ne_zero ?_ ?_)
      (mul_ne_zero (matrix_linear_ne_zero_lem_842 hψ hr.1) (matrix_linear_ne_zero_lem_842 hψ' hr'.1)), ?_⟩
  · intro h; apply h_eq_hyp_2758; rw [← matrix_linear_eq_lem_1340, h]; rfl
  · intro h; apply h_ideal_mem_hyp_34; rw [← matrix_linear_eq_lem_1340, h]; rfl
  · intro w t J J' hw hd hd' hP
    rw [map_mul, map_mul, map_mul, core_arithmetic_eq_lem_20908, core_arithmetic_eq_lem_20908, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at hP
    obtain ⟨⟨hp, hp'⟩, hD, hD'⟩ := hP
    have matrix_eq_zero_lem_168 := deriv_eq_of_has_deriv_lem_4 G ψ hG w hw hd
    have hJ' := deriv_eq_of_has_deriv_lem_4 G' ψ' hG' w hw hd'
    have h_eq_hyp_2952 := congrArg (w t) coreArithmeticDef_2274
    simp only [map_mul, map_neg, ← Polynomial.aeval_algHom_apply, coe_aeval_eq_eval] at h_eq_hyp_2952
    rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hD hD']
    apply mul_left_cancel₀ (mul_ne_zero hp hp')
    linear_combination h_eq_hyp_2952 +
      (w t a * D'.eval (w t ψ') * w t ((derivative G').eval₂ (aeval φ₀).toRingHom ψ')) * matrix_eq_zero_lem_168 -
      (w t a' * D.eval (w t ψ) * w t ((derivative G).eval₂ (aeval φ₀).toRingHom ψ)) * hJ'

private theorem coeff_ne_zero_lem_34 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A}
    (hb : LinearRecurrenceNs4 φ₀ b) (y : A) (hy : y ≠ 0) :
    ∃ G : ℂ[X][X], G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 ∧ G.coeff 0 ≠ 0 := by
  classical
  have ex : ∃ n, ∃ G : ℂ[X][X], G ≠ 0 ∧ G.natDegree = n ∧
      G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := by
    obtain ⟨G, h1, h2⟩ := mvpoly_poly_tot_deg_ne_zero_lem_24 hb y
    exact ⟨_, G, h1, rfl, h2⟩
  obtain ⟨G, h_ne_zero_hyp_1506, h_step_hyp_55716, h_step_hyp_26470⟩ := Nat.find_spec ex
  refine ⟨G, h_step_hyp_26470, fun hc => ?_⟩
  obtain ⟨G₁, rfl⟩ := X_dvd_iff.mpr hc
  have hG₁ : G₁ ≠ 0 := by rintro rfl; exact h_ne_zero_hyp_1506 (mul_zero _)
  have hy1 : y.1 ≠ 0 := fun h => hy (Subtype.val_injective h)
  rw [eval₂_mul, eval₂_X] at h_step_hyp_26470
  have he : G₁.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := (mul_eq_zero.mp h_step_hyp_26470).resolve_left hy1
  have hd : (X * G₁).natDegree = G₁.natDegree + 1 := by
    rw [natDegree_mul X_ne_zero hG₁, natDegree_X]; ring
  have := Nat.find_min' ex ⟨_, hG₁, rfl, he⟩
  omega

theorem deriv_abs_eq_zero_lem {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A}
    (hb : LinearRecurrenceNs4 φ₀ b) (hfin : ∀ T, (matrix_linear_nonempty_lem_12 φ₀ T).Finite) (y : A) (hy : y ≠ 0) :
    {w : A →ₐ[ℂ] ℂ | w y = 0}.Finite := by
  classical
  obtain ⟨G, he, hc⟩ := coeff_ne_zero_lem_34 hb y hy
  have hA : G.eval₂ (aeval φ₀).toRingHom y = 0 :=
    Subtype.val_injective (by rw [matrix_linear_eq_lem_1340, he]; rfl)
  refine ((G.coeff 0).roots.toFinset.finite_toSet.biUnion fun T _ => hfin T).subset ?_
  intro w hw
  have hw : w y = 0 := hw
  have := hom_eval₂ w G φ₀ y
  rw [hA, map_zero, hw, eval₂_at_zero, coe_evalRingHom] at this
  simp only [mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
  exact ⟨w φ₀, (mem_roots hc).mpr this.symm, rfl⟩

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2.MatrixLinearNs2144
