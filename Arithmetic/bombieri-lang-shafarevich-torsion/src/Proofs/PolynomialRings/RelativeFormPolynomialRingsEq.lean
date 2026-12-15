import Proofs.WittSubspace.RelativeFormDefsCoeff90
import Proofs.CoreArithmetic.CoreArithmeticNs138CoreArithmetic2602
import Proofs.CoreArithmetic.RelativeFormCoreArithmeticLePart2

noncomputable section
namespace Arithmetic2.RelativeForm
open Polynomial NumberField Arithmetic2.One

namespace PolynomialRingsNs794

theorem polynomial_rings_eq_of_mvpoly_poly_lem_352 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval γ f) =
      MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem mvpoly_poly_deriv_eq_lem_80 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) (MvPolynomial.pderiv l f) *
        PowerSeries.coeff 1 (γ l) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp [PowerSeries.coeff_one]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, PowerSeries.coeff_mul]
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.map_singleton,
      Finset.sum_cons, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff_apply, polynomial_rings_eq_of_mvpoly_poly_lem_352]
    simp [hp, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
    simp only [mul_add, Finset.sum_add_distrib, apply_ite (MvPolynomial.aeval _), map_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf

theorem mvpoly_poly_coeff_exists_lem_52 (hS : PolynomialRingsNs2050) {k L : Type} [Field k] [NumberField k] [Field L] [CharZero L] [Algebra k L]
    {d : ℕ} {t u : Fin d → k} {γ : Fin d → PowerSeries k} (hγ : IsMvpolyPolyCoeffEqZeroPred2 t u γ) {s : PowerSeries L}
    (hs : s ∈ linearRecurrenceDef_122 (fun l => PowerSeries.map (algebraMap k L) (γ l))) :
    ∃ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ PowerSeries.coeff 0 s = algebraMap k L (MvPolynomial.aeval t f) ∧
        coeffDef_40 s = algebraMap k L (polynomialRingsDef_630 t u f) := by
  have h₁ := hS.1 _ _ (PowerSeries.map (algebraMap k L)).toRatAlgHom d γ
  have h₂ := hS.1 (MvPolynomial (Fin d) ℚ) (PowerSeries k) (MvPolynomial.aeval γ) d MvPolynomial.X
  have hX : ⇑(MvPolynomial.aeval γ) ∘ (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) = γ :=
    funext fun l => MvPolynomial.aeval_X γ l
  rw [hX] at h₂
  have hγ' : ((PowerSeries.map (algebraMap k L)).toRatAlgHom ∘ γ) =
      fun l => PowerSeries.map (algebraMap k L) (γ l) := rfl
  rw [← hγ', h₁] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
  have hs₁ := hs₀
  rw [h₂] at hs₁
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs₁
  have hc : (fun l => PowerSeries.constantCoeff (γ l)) = t :=
    funext fun l => by simpa using (hγ.1 l).1
  have hu : ∀ l, PowerSeries.coeff 1 (γ l) = u l := fun l => (hγ.1 l).2
  have h_deriv_hyp_28 : PowerSeries.coeff 0 (MvPolynomial.aeval γ f) = MvPolynomial.aeval t f := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, polynomial_rings_eq_of_mvpoly_poly_lem_352, hc]
  have h_eq_hyp_8490 : PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l := by
    rw [mvpoly_poly_deriv_eq_lem_80, hc]
    simp only [hu]
  have hm : ∀ n, PowerSeries.coeff n ((PowerSeries.map (algebraMap k L)).toRatAlgHom (MvPolynomial.aeval γ f)) =
      algebraMap k L (PowerSeries.coeff n (MvPolynomial.aeval γ f)) := fun n => PowerSeries.coeff_map _ _ _
  refine ⟨f, hf, fun h0 => ?_, ?_, ?_⟩
  · rw [hm, h_deriv_hyp_28, map_eq_zero_iff _ (algebraMap k L).injective] at h0
    rw [hγ.2 _ hs₀ (h_deriv_hyp_28.trans h0), map_zero]
  · rw [hm, h_deriv_hyp_28]
  · rw [coeffDef_40, hm, hm, h_deriv_hyp_28, h_eq_hyp_8490, polynomialRingsDef_630, map_div₀]

theorem nat_deg_prod_eq_zero_lem {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (a : Fin d → R) :
    (∏ i, (X - C (a i))).Monic ∧ (∏ i, (X - C (a i))).natDegree = d ∧
      ∀ i, (∏ j, (X - C (a j))).eval (a i) = 0 := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i), ?_, fun i => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
    simp
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem prod_eq_lem_134 {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) :
    (-1) ^ d * (∏ i, (X - C (a i))).comp (1 - X) = ∏ i, (X - C (1 - a i)) := by
  rw [prod_comp]
  have : ((-1) ^ d : R[X]) = ∏ _i : Fin d, (-1) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, X_comp, C_comp, map_sub, map_one]
  ring

theorem core_arithmetic_eq_lem_266 (hE : Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138.CoreArithmeticNs3512) {F : Type} [Field F] [NumberField F]
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
      (∀ z, w' (ι z) = w z) ∧ (IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n) := by
  rcases hw with hw | ⟨τ, hτ⟩
  · obtain ⟨L, i₁, i₂, i₃, ι, w', hw', h⟩ := hE F w hw
    exact ⟨L, i₁, i₂, i₃, ι, w', h, Or.inl hw'⟩
  · refine ⟨ℂ, inferInstance, inferInstance, inferInstance, τ, NormedField.toAbsoluteValue ℂ, fun z => ?_,
      Or.inr fun n => ?_⟩
    · rw [NormedField.toAbsoluteValue_apply, hτ]
    · rw [hτ, map_natCast]
      simp

theorem polynomial_rings_prop_of_finrank_lem (hS : PolynomialRingsNs2050) (hA : FinrankCoeffProdStruct) (hR : PrimeCoeffNatDegStruct) (hT : CoeffNatDegStruct4)
    (hC : PrimeCoeffNatDegStruct2) {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (w : AbsoluteValue F ℝ) {d : ℕ} (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k)
    (hd : Module.finrank k F = d) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (h_step_hyp_44144 : IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) u γ)
    {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (ι : F →+* L) (w' : AbsoluteValue L ℝ)
    (schemes_curves_eq_lem_3492 : ∀ z, w' (ι z) = w z) (hna : IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n)
    (diff_on_diff_exists_lem_8 : ∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (polynomialRingsDef_630 (coeffDef_90 k d x₀) u f)) ≤ 1) :
    w (MatrixLinearNs108 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (MatrixLinearNs108 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
        (∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 →
          ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (coeffDef_90 k d x₀) f)) = N ^ (-e) ∧
            w (algebraMap k F (polynomialRingsDef_630 (coeffDef_90 k d x₀) u f - ρ * e)) < 1) →
        w x₀ = 1 → w (MatrixLinearNs108 x₀ u) < 1 := by
  let : Algebra k L := (ι.comp (algebraMap k F)).toAlgebra
  have hk : ∀ z : k, w' (algebraMap k L z) = w (algebraMap k F z) := fun z => schemes_curves_eq_lem_3492 _
  let h_step_hyp_7100 : F →ₐ[k] L := { ι with commutes' := fun _ => rfl }
  have hcard : Fintype.card (F →ₐ[k] L) = d := (AlgHom.card k F L).trans hd
  obtain ⟨η, hη, h_step_hyp_33820⟩ := hA k F L d x₀ (Fintype.equivFinOfCardEq hcard).symm u γ hd h_step_hyp_44144
  set i₀ := Fintype.equivFinOfCardEq hcard h_step_hyp_7100
  have hσ : ∀ z, (Fintype.equivFinOfCardEq hcard).symm i₀ z = ι z := fun z => by simp [i₀, h_step_hyp_7100]
  have h_lt_hyp_1032 : PowerSeries.coeff 0 (η i₀) = ι x₀ := by rw [(h_step_hyp_33820 i₀).1, hσ]
  have h_le_hyp_6070 : PowerSeries.coeff 1 (η i₀) = ι (MatrixLinearNs108 x₀ u) := by rw [(h_step_hyp_33820 i₀).2, hσ]
  have hsym : ∀ s ∈ linearRecurrenceDef_122 (fun l => PowerSeries.map (algebraMap k L) (γ l)),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w' (coeffDef_40 s) ≤ 1 := by
    intro s hs
    obtain ⟨f, hf, h0, -, hj⟩ := mvpoly_poly_coeff_exists_lem_52 hS h_step_hyp_44144 hs
    exact ⟨h0, by rw [hj, hk]; exact diff_on_diff_exists_lem_8 f hf⟩
  obtain ⟨hm₁, hn₁, he₁⟩ := nat_deg_prod_eq_zero_lem η
  obtain ⟨hm₂, hn₂, he₂⟩ := nat_deg_prod_eq_zero_lem fun i => 1 - η i
  rw [← hη] at hm₁ hn₁ he₁
  rw [← prod_eq_lem_134, ← hη] at hm₂ hn₂ he₂
  have h_eq_hyp_8620 := fun s hs => hsym s (List.mem_append_left _ hs)
  have h_eq_hyp_5972 := fun s hs => hsym s (List.mem_append_right _ hs)
  have hy0 : PowerSeries.coeff 0 (1 - η i₀) = ι (1 - x₀) := by
    have h : PowerSeries.constantCoeff (η i₀) = ι x₀ := by simpa using h_lt_hyp_1032
    simp [h]
  have hy1 : PowerSeries.coeff 1 (1 - η i₀) = -ι (MatrixLinearNs108 x₀ u) := by simp [h_le_hyp_6070, PowerSeries.coeff_one]
  have hx : η i₀ ≠ 0 := fun h => hx0 (ι.injective (by rw [← h_lt_hyp_1032, h, map_zero, map_zero]))
  have hy : 1 - η i₀ ≠ 0 := fun h => sub_ne_zero.2 hx1.symm (ι.injective (by rw [← hy0, h, map_zero, map_zero]))
  have hj₁ : w' (coeffDef_40 (η i₀)) = w (MatrixLinearNs108 x₀ u) / w x₀ := by rw [coeffDef_40, h_lt_hyp_1032, h_le_hyp_6070, map_div₀, schemes_curves_eq_lem_3492, schemes_curves_eq_lem_3492]
  have hj₂ : w' (coeffDef_40 (1 - η i₀)) = w (MatrixLinearNs108 x₀ u) / w (1 - x₀) := by
    rw [coeffDef_40, hy0, hy1, map_div₀, AbsoluteValue.map_neg, schemes_curves_eq_lem_3492, schemes_curves_eq_lem_3492]
  have hw0 : 0 < w x₀ := w.pos hx0
  have hw1 : 0 < w (1 - x₀) := w.pos (sub_ne_zero.2 hx1.symm)
  have hfac : w' (d.factorial : L) = w (d.factorial : F) := by rw [← map_natCast ι, schemes_curves_eq_lem_3492]
  refine ⟨?_, fun q hq h_diff_hyp_96 hwq => ?_⟩
  · have h₁ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx h_eq_hyp_8620).1
    have h₂ := (hR L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hy h_eq_hyp_5972).1
    rw [hj₁, hfac, div_le_iff₀ hw0] at h₁
    rw [hj₂, hfac, div_le_iff₀ hw1] at h₂
    exact (le_min h₁ h₂).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
  have h_step_hyp_61462 : w' (q : L) < 1 := by rw [← map_natCast ι, schemes_curves_eq_lem_3492]; exact hwq
  have h_step_hyp_52752 : IsNonarchimedean w' := by
    refine hna.resolve_right fun h => ?_
    have h1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    rw [h q] at hwq
    linarith
  have h_step_hyp_42144 : w' (d.factorial : L) = 1 :=
    core_arithmetic_le_lem_3974 L w' q d.factorial hq h_step_hyp_52752 h_step_hyp_61462 fun h => absurd (hq.dvd_factorial.1 h) (not_le.2 h_diff_hyp_96)
  have t₁ := hT L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) h_step_hyp_52752 h_step_hyp_42144 h_eq_hyp_8620
  have t₂ := hT L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) h_step_hyp_52752 h_step_hyp_42144 h_eq_hyp_5972
  rw [hj₁, div_le_one hw0] at t₁
  rw [hj₂, div_le_one hw1] at t₂
  refine ⟨le_min t₁ t₂, fun N ρ hN hρ hcong h_ne_zero_hyp_1472 => ?_⟩
  have h_le_hyp_10960 : w' (algebraMap k L ρ) ≤ 1 := by rw [hk]; exact hρ
  have hc : ∀ s ∈ coeffAbsDef d (sumDef_18 fun l => PowerSeries.map (algebraMap k L) (γ l)), s ≠ 0 →
      ∃ e : ℤ, w' (PowerSeries.coeff 0 s) = N ^ (-e) ∧ w' (coeffDef_40 s - algebraMap k L ρ * e) < 1 := by
    intro s hs hs0
    obtain ⟨f, hf, h0, hc0, hj⟩ := mvpoly_poly_coeff_exists_lem_52 hS h_step_hyp_44144 (List.mem_append_left _ hs)
    have core_arithmetic_eq_lem_15176 : MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 := fun core_arithmetic_eq_lem_15176 => hs0 (h0 (by rw [hc0, core_arithmetic_eq_lem_15176, map_zero]))
    obtain ⟨e, he0, he1⟩ := hcong f hf core_arithmetic_eq_lem_15176
    refine ⟨e, by rw [hc0, hk]; exact he0, ?_⟩
    rw [hj, ← map_intCast (algebraMap k L), ← map_mul, ← map_sub, hk]
    exact he1
  obtain ⟨e, -, he0, he1⟩ := hC L w' d d q N (algebraMap k L ρ) _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx h_eq_hyp_8620 hq h_diff_hyp_96
    h_step_hyp_52752 h_step_hyp_61462 hN h_le_hyp_10960 hc
  rw [h_lt_hyp_1032, schemes_curves_eq_lem_3492, h_ne_zero_hyp_1472] at he0
  have he : e = 0 := by
    have h := congrArg Real.log he0
    rw [Real.log_one, Real.log_rpow (by linarith)] at h
    have h_log_ne_zero_hyp : Real.log N ≠ 0 := (Real.log_pos hN).ne'
    have : (e : ℝ) = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact neg_eq_zero.1 h'
      · exact absurd h' h_log_ne_zero_hyp
    exact_mod_cast this
  rw [he, Rat.cast_zero, mul_zero, sub_zero, hj₁, h_ne_zero_hyp_1472, div_one] at he1
  exact he1

end PolynomialRingsNs794

theorem polynomial_rings_eq_lem_2130 : PolynomialRingsNs794 := by
  intro hS hA hR hT hC k F _ _ _ _ _ w d x₀ u γ hd hx0 hx1 h_step_hyp_44144 hw 𝒮 diff_on_diff_exists_lem_8
  obtain ⟨L, _, _, _, ι, w', schemes_curves_eq_lem_3492, hna⟩ :=
    PolynomialRingsNs794.core_arithmetic_eq_lem_266 Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138.core_arithmetic_eq_lem_21528 w hw
  exact PolynomialRingsNs794.polynomial_rings_prop_of_finrank_lem hS hA hR hT hC w x₀ u γ hd hx0 hx1 h_step_hyp_44144 ι w' schemes_curves_eq_lem_3492 hna diff_on_diff_exists_lem_8

end Arithmetic2.RelativeForm
