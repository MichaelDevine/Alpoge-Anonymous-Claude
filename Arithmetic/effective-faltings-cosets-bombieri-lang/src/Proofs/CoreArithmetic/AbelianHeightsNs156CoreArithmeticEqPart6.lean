module
public import Proofs.CoreArithmetic.AbelianHeightsNs156PolynomialRingsNs942
public import Proofs.CoreArithmetic.AbelianHeightsNs156CoreArithmeticNs274
public import Proofs.PolynomialRings.CorollariesMvpolyPolyMvpoly

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField Module AbcStatement Arithmetic2.V.EffectiveForm

def IsCoreArithmeticEqPred478 (G : ℕ → ℕ) : Prop := IsMvpolyPolyIdealNePred2 G fun g d => G (g + d)

def IsCardNePred4 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L) (A : Finset (Fin N)),
    N ≤ g → (∀ a, ht (e a) ≤ g) → Set.InjOn e A → ∀ x : L, (∀ a ∈ A, x ≠ e a) →
      ((A.card : ℝ) - 1) * ht x ≤ ArtinGaloisNs490.logHeightFinrankDef (AbelianHeightsDefsNs.abelianHeightsDef_600 A e x) + G g

def IsCoreArithmeticEqPred66 : Prop := ∀ G G', Lift G G' → IsLogHeightLogAbsNeZeroPred → IsCardNePred4 G'

def IsCoreArithmeticEqPred1996 : Prop :=
  ∀ G G', Lift G G' → IsLogHeightLogAbsNeZeroPred → PrimeSpectrumCardValStruct → IsFinrankExistsPred170 G → IsCardNePred4 G →
    IsCoreArithmeticEqPred478 G → PolynomialRingsNs942 G'

def IsCoreArithmeticExistsPred80 : Prop := ∃ g S p, IsEuclidPropPred g S p

theorem abelian_heights_prop_lem_178 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : Exceptional e t)
    (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, h₀, hb, core_arithmetic_eq_lem_15176⟩ := h
  exact ⟨H, h₀, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, core_arithmetic_eq_lem_15176⟩

theorem core_arithmetic_prop_lem_1696 {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : IsMvpolyPolyIdealNePred2 B C)
    {G : ℕ → ℕ} (hG : ∀ b, IsAbsExistsPred38 (fun e _ d _ => B e + C e d) b ≤ G b) : IsCoreArithmeticEqPred478 G := by
  intro g N k m P I hN hP hB S hS L _ _ e x hz hf hx
  refine (h g N k m P I hN hP hB S hS L e x hz hf hx).imp (fun h₁ => abelian_heights_prop_lem_178 h₁ ?_)
    fun h₂ => h₂.trans ?_
  · exact (Nat.le_add_right _ _).trans ((complex_analytic_le_lem_6 (fun e _ d _ => B e + C e d) le_rfl le_rfl
      le_rfl le_rfl).trans (hG g))
  · have h₃ := (Nat.le_add_left _ _).trans ((complex_analytic_le_lem_6 (fun e _ d _ => B e + C e d)
      (Nat.le_add_right g (finrank ℚ L)) le_rfl (Nat.le_add_left _ g) le_rfl).trans (hG _))
    have h₄ : 0 ≤ Real.log |(discr L : ℝ)| := by
      rw [← Int.cast_abs]
      exact Real.log_intCast_nonneg _
    gcongr

theorem core_arithmetic_eq_lem_10504 (h_step_hyp_57748 : AbelianHeightsStruct112) (h_step_hyp_11438 : PrimeSpectrumCardValStruct)
    (h_step_hyp_10270 : IsAbelianHeightsEqPred460) (h_step_hyp_39082 : IsAbelianHeightsEqPred278)
    (h_step_hyp_55242 : IsAbelianHeightsEqPred1180) (h_step_hyp_37102 : IsLogHeightLogAbsNeZeroPred)
    (h_step_hyp_5726 : IsCoreArithmeticEqPred66) (h_step_hyp_40240 : IsCoreArithmeticEqPred1996)
    (h_step_hyp_60144 : IsCoreArithmeticEqPred1950)
    (h_step_hyp_25254 : IsCoreArithmeticEqPred272) (h_step_hyp_50342 : IsCoreArithmeticEqPred2656)
    (h_step_hyp_34360 : IsCoreArithmeticEqPred1404)
    {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : IsMvpolyPolyIdealNePred2 B C) :
    CoreArithmeticFieldNs12 (sumDef_630 fun e _ d _ => B e + C e d) := by
  have hG := abelian_heights_subset_lem_12 fun e _ d _ => B e + C e d
  have l₀ := core_arithmetic_prop_lem_772 hG (by norm_num : 0 < 1)
  have l₁ := core_arithmetic_prop_lem_772 hG (by norm_num : 1 < 2)
  have l₂ := core_arithmetic_prop_lem_772 hG (by norm_num : 2 < 3)
  have a₂ := h_step_hyp_40240 _ _ l₁ h_step_hyp_37102 h_step_hyp_11438 (h_step_hyp_10270 _ _ l₀)
    (h_step_hyp_5726 _ _ l₀ h_step_hyp_37102)
    (core_arithmetic_prop_lem_1696 h (tensor_liouville_le_lem_134 hG 1))
  exact h_step_hyp_34360 _ _ (core_arithmetic_prop_lem_772 hG (by norm_num : 3 < 12)) h_step_hyp_57748
    (h_step_hyp_25254 _ _ l₂ a₂ (h_step_hyp_60144 _ _ l₁ h_step_hyp_11438))
    (h_step_hyp_50342 _ _ l₂ h_step_hyp_57748 (h_step_hyp_39082 _ _ l₁)
      (h_step_hyp_55242 _ _ l₁))

end Corollaries.AbelianHeightsNs156
