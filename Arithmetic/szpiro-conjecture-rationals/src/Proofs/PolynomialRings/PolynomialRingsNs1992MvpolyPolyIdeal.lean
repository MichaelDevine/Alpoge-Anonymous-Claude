import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart2

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def mvpolyPolyIdealDef_166 (q : Ideal (CoreArithmeticNs16 K (primeDef_54 r n))) :
    CoreArithmeticNs16 K (primeDef_54 r n) →+* MvPolynomial (ConvexMeasureNs106 (primeDef_54 r n)) (CoreArithmeticNs16 K (primeDef_54 r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K).toRingHom

private theorem supp_iff_of_ideal_lem_8 (q : Ideal (CoreArithmeticNs16 K (primeDef_54 r n))) (F : CoreArithmeticNs16 K (primeDef_54 r n)) (I : CombinatoricsGraphNs4 (primeDef_54 r n)) :
    I ∈ (mvpolyPolyIdealDef_166 p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def IsSuppIdealExistsPred (q : Ideal (CoreArithmeticNs16 K (primeDef_54 r n))) (F : CoreArithmeticNs16 K (primeDef_54 r n)) : Prop :=
  ∃ I ∈ (mvpolyPolyIdealDef_166 p K q F).support, ∃ a ∈ F.support, deg_ne_lem p 1 I ≤ deg_ne_lem p 1 a / p

theorem polynomial_rings_lt_lem_214 : IsPolynomialRingsEqPred738 := by
  intro ext p _ K _ r n q R θ hq hR IsPolyCoeffNatDegLePred6 hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : ConvexMeasureNs106 (primeDef_54 r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * val_iff_lem_160 p v
  have hw : ∀ a : CombinatoricsGraphNs4 (primeDef_54 r n), deg_ne_lem p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : CoreArithmeticNs16 K (primeDef_54 r n), x ≠ 0 → x ∣ R → IsSuppIdealExistsPred p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have h_step_hyp_5396 : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (supp_iff_of_ideal_lem_8 q _ 0).2 ?_, 0, ?_, by simp [deg_ne_lem]⟩
      · have hcop : core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih matrix_eq_lem_2288 log_height_le_lem_26
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans log_height_le_lem_26)
      obtain ⟨a₁, ha₁, h_step_hyp_23802⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans log_height_le_lem_26)
      unfold IsIdealPrimePropPred at h_step_hyp_23802
      push Not at h_step_hyp_23802
      obtain ⟨I₁, hle₁, hI₁⟩ := h_step_hyp_23802
      rw [← supp_iff_of_ideal_lem_8] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', h_step_hyp_47724⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : deg_ne_lem p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 IsPolyCoeffNatDegLePred6) ha
  have hθ : deg_ne_lem p 1 I ≤ θ := by
    calc deg_ne_lem p 1 I ≤ deg_ne_lem p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (supp_iff_of_ideal_lem_8 q R I).1 hI (hind I hθ)

end Arithmetic2.PolynomialRingsNs1992
