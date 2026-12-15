import Proofs.CoreArithmetic.ArtinGaloisNs1208Lt84
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.ArtinGaloisNs1208
open MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs PureShimura.TensorLiouvilleNs16.T
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext

theorem coreArithmeticDef_94 (ge : PolynomialRingsNs1888) (mvpolyPolyDef_720 : IsDetExistsPred2) (artin_galois_le_lem_2234 : IsMatrixLinearEqPred912) (mvpolyPolyAbsDef_78 : AbsStruct34) : IsCoeffValLtPred := by
  intro T m V p G Δ x I τ K k H
  have key : ∀ F ∈ m.A V ⊤, PolynomialRingsNs2168 V Δ x F → ∀ η ∈ Δ, ∀ t : ℂˣ, V.valuation t.1 = 1 → ∀ τ', IsMvpolyPolyPropPred34 m V (t • η • x) I τ' →
      ∀ b, V.valuation (coeff (.single b 1) (τ' F)) < 1 := fun F a h η u t v τ' k' b => by
    have v' : V.valuation t⁻¹.1 = 1 := by rw [Units.val_inv_eq_inv_val, map_inv₀, v, inv_one]
    obtain ⟨σ, s1, s2⟩ := matrix_eq_lem_1402 k'.2.2.1
    rw [← artin_galois_eq_lem_9130 F, Polynomial.eval_eq_sum_range, map_sum, map_sum]
    refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
    have h' : PolynomialRingsNs2168 V Δ x ((T.artinGaloisDef_1432 F).coeff j) := fun g o s r => by
      have := matrix_linear_le_lem_16 (V := V) (P := (T.artinGaloisDef_1432 F).map (T.ev (s • g • x) : T.R →+* ℂ)) (fun j => by
        rw [Polynomial.coeff_map]; exact m.artin_galois_mem_lem_456 (abelian_heights_le_lem_94 K k.1 o r).1 _ (m.coeff_mem_lem_6 a j)) (fun s' r' => by
        rw [Polynomial.eval_map, artin_galois_eq_lem_920, ← mul_smul]; exact h g o _ (by rw [Units.val_mul, map_mul, r, r', one_mul])) j
      rwa [Polynomial.coeff_map] at this
    have := (matrix_linear_eq_lem_120 artin_galois_le_lem_2234 G k (σ.comp (T.ρ η : T.R →ₐ[AlgebraicNumbers] T.R)) (fun f => (s1 _).trans (T.matrix_linear_eq_lem_3452 ..)) (fun b => (s2 1 _ (artin_galois_eq_lem_2514 (m.matrix_linear_mem_lem_1776 _))).symm ▸
      (coeff_iff_lem_56 (S := V.toSubring)).1 (mul_mem (coeff_iff_lem_56.2 ((K η u).2 _ _ _ k' _)) (poly_coeff_prod_mem_lem (pow_mem ((V.valuation_le_one_iff _).1 v'.le) _))))
      _).2 (H j _ (((K _ (inv_mem u)).1.1 _).2 (m.artin_galois_le_lem_568 bot_le (m.coeff_mem_lem_6 a j))) (artin_galois_eq_lem_2514 (coeff_eq_lem_306 F j)) (fun y I τ c =>
        core_arithmetic_eq_lem_7934 (τ.comp (T.ρ η⁻¹ : T.R →ₐ[AlgebraicNumbers] T.R)) ((K _ (inv_mem u)).2 y I τ c) (m.coeff_mem_lem_6 a j)) (core_arithmetic_mem_lem_462 h' (inv_mem u))) b
    change V.valuation (coeff _ (σ (T.ρ η _))) < 1 at this
    rwa [artin_galois_eq_lem_12, s2 j _ (coeff_eq_lem_306 F j), coeff_mul_C, map_mul, map_pow, v', one_pow, mul_one, ← mul_one ((T.artinGaloisDef_1432 F).coeff j),
      ← one_pow j (M := T.R)] at this
  obtain ⟨c, hc, u⟩ := k.2.1
  obtain ⟨Θ, hΘ⟩ := mvpolyPolyDef_720 T m V p G c hc I fun e => by simp [e] at u
  let S := {s : Δ × ℂˣ // V.valuation s.2.1 = 1 ∧ V.valuation (T.ev (s.2 • s.1.1 • x) (complexAnalyticDef_2 m c I)) = 1}
  choose P p1 p2 core_arithmetic_ne_zero_lem_70 using fun s : S => cen (abelian_heights_le_lem_94 K k.1 s.1.1.2 s.2.1)
  obtain ⟨L, _, χ, c1, c2⟩ := mvpoly_poly_coeff_eq_zero_lem_46 G.1 (fun b => zmodZmodDef_140 m V (I b)) (I := ⨅ s, P s) (Ideal.mem_iInf.2 fun s => (core_arithmetic_ne_zero_lem_70 s _).2 (by
      obtain ⟨_, _, _, _, -, g⟩ := G
      simpa using g.polynomial_rings_eq_zero_of_inj_lem_4.1))
    (ne_top_of_le_ne_top (p1 ⟨(1, 1), by simp, by simpa using u⟩).ne_top (iInf_le _ _))
    (fun a h => Ideal.mem_iInf.2 fun s => (p1 s).mem_of_pow_mem _ (Ideal.mem_iInf.1 h s)) fun i Q h => Ideal.mem_iInf.2 fun s => by
      obtain ⟨τ', t, -⟩ := hΘ.ev (s.1.2 • s.1.1.1 • x) fun e => by simpa [e] using s.2.2
      have k' : IsMvpolyPolyPropPred34 m V _ I τ' := ⟨abelian_heights_le_lem_94 K k.1 s.1.1.2 s.2.1, ⟨c, hc, s.2.2⟩, t⟩
      have := key _ (mul_mem (core_arithmetic_mem_lem_310 G c I) (MvPolynomial.aeval (fun b => zmodZmodDef_140 m V (I b)) Q).2) (fun g o s r => by
        have a := m.artin_galois_mem_lem_456 (abelian_heights_le_lem_94 K k.1 o r).1 _ (core_arithmetic_mem_lem_310 G c I)
        rw [map_mul]
        by_cases e : V.valuation (T.ev (s • g • x) (complexAnalyticDef_2 m c I)) < 1
        · exact core_arithmetic_eq_of_matrix_lem_334 V e (m.artin_galois_mem_lem_456 (abelian_heights_le_lem_94 K k.1 o r).1 _ (Subtype.prop _))
        · exact core_arithmetic_eq_of_matrix_lem_628 V a ((core_arithmetic_ne_zero_lem_70 ⟨(⟨g, o⟩, s), r, (mvpoly_poly_tot_deg_iff_lem_10 V a).2 e⟩ _).1 (Ideal.mem_iInf.1 h _))) _ s.1.1.2 _ s.2.1 τ' k' i
      rw [map_mul, core_arithmetic_prop_lem_942, t.1, t.1] at this
      have := V.valuation.map_sub_lt this (core_arithmetic_eq_of_matrix_lem_628 V (((mvpolyPolyAbsDef_78 T m V p G _).2 I τ' k' ⟨_, core_arithmetic_mem_lem_310 G c I⟩).1 (.single i 1))
        ((core_arithmetic_ne_zero_lem_70 s _).1 (Ideal.mem_iInf.1 h s)))
      rw [add_sub_cancel_right, map_mul, s.2.2, one_mul] at this
      refine (core_arithmetic_ne_zero_lem_70 s _).2 ((congrArg _ ?_).trans_lt this)
      rw [← t.1]
      exact (mvpoly_poly_deriv_eq_lem_224 ((τ' : T.R →+* PolynomialRingsNs8 T ℂ).comp (m.A V ⊤).subtype) (y := fun b => zmodZmodDef_140 m V (I b)) t.2 i Q).symm
  exact fun a h => ge T m V p G L χ _ I (fun _ => rfl) (fun a h => c1 a (le_iInf p2 h)) c2 a
    (c1 a (Ideal.mem_iInf.2 fun s => (core_arithmetic_ne_zero_lem_70 s _).2 (h _ s.1.1.2 _ s.2.1)))

end PureShimura.MatrixLinearNs832.ArtinGaloisNs1208
