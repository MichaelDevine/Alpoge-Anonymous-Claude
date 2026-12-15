module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154ZmodZmod22
public import Proofs.LinearRecurrence.LinearRecurrenceNs154Abs56
public import Proofs.LinearRecurrence.LinearRecurrenceNs154TendstoLogPrime
public import Proofs.AbelianHeights.LinearRecurrenceNs154FieldMvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial NumberField

theorem linear_recurrence_prop_lem_6 (hH : IsNatDegEqPred2) (hS : PolynomialRingsNs2244) (hC : PolynomialRingsNs562) (hE : IsLinearRecurrenceEqPred188)
    (hT : AbelianHeightsNs184) (hR : AbelianHeightsNs62) (hQ : IsLinearRecurrenceNeZeroPred) {n : ℕ} {δ A : ℝ} (hn : 1 ≤ n)
    (hF : Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 1 (n + 1) δ A) : IsLogCoprimeSeparableNeZeroPred n δ A := by
  intro g hg hsep B hB a b hab coeff_ne_zero_of_val_lem h_step_hyp_7972
  have hb : b ≠ 0 := left_ne_zero_of_mul coeff_ne_zero_of_val_lem
  have key := hF ℚ (Module.finrank_self ℚ) (zmodZmodDef_22 g) (hg ▸ hH g) (hS g (hg ▸ hn) hsep) B (hC g B hB)
    (a : 𝓞 ℚ) (b : 𝓞 ℚ) (hQ.2 b hb) (by rw [hE]; exact hQ.2 _ coeff_ne_zero_of_val_lem)
    (by rw [hQ.1, hR a b hab hb]; exact h_step_hyp_7972)
  rw [hR a b hab hb] at key
  have hc := hT (n + 1) (zmodZmodDef_22 g) a b _ hab coeff_ne_zero_of_val_lem (hE g a b)
  push_cast at key
  linarith

theorem nat_deg_le_of_separable_lem_6 (hS : LinearRecurrenceNs132) (h3 : IsSeparableNatDegAbsExistsPred4) (hW : CombinatoricsGraphNs94) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hL : IsLogCoprimeSeparableNeZeroPred (3 * f.natDegree) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, (primeSpectrumIdealNormIdealDef_4 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - absDef_56 f.natDegree A) := by
  obtain ⟨l₀, hl⟩ := hS f hsep
  obtain ⟨M, hM⟩ := h3 f A l₀ hsep hr hL hl
  have hη : 0 < absDef_56 f.natDegree A := by unfold absDef_56; positivity
  have h_step_hyp_33804 : absDef_56 f.natDegree A ≤ 1 / 2 := (val_fld_5856 hr).trans (by norm_num)
  obtain ⟨C, hC⟩ := hW (IsPrimeExistsPred164 f) _ l₀ M hη h_step_hyp_33804 hM
  exact ⟨C, fun X => hC X⟩
where
  val_fld_5856 {r : ℕ} {A : ℝ} (hr : 1 ≤ r) : absDef_56 r A ≤ 1 / 8 := by
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h_dvd_hyp_98 : (8 : ℝ) ≤ 8 * r * (|A| + 1) := by nlinarith [abs_nonneg A]
    unfold absDef_56
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

theorem nat_deg_le_of_separable_lem_2 (hH : IsNatDegEqPred2) (hS : PolynomialRingsNs2244) (hC : PolynomialRingsNs562) (hE : IsLinearRecurrenceEqPred188)
    (hT : AbelianHeightsNs184) (hR : AbelianHeightsNs62) (hQ : IsLinearRecurrenceNeZeroPred) (val_fld_6544 : LinearRecurrenceNs132) (h3 : IsSeparableNatDegAbsExistsPred4) (hW : CombinatoricsGraphNs94)
    {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, (primeSpectrumIdealNormIdealDef_4 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - absDef_56 f.natDegree A) :=
  nat_deg_le_of_separable_lem_6 val_fld_6544 h3 hW hsep hr (linear_recurrence_prop_lem_6 hH hS hC hE hT hR hQ (by omega) hF)

theorem nat_deg_abs_le_of_separable_lem (hH : IsNatDegEqPred2) (hS : PolynomialRingsNs2244) (hC : PolynomialRingsNs562) (hE : IsLinearRecurrenceEqPred188)
    (hT : AbelianHeightsNs184) (hR : AbelianHeightsNs62) (hQ : IsLinearRecurrenceNeZeroPred) (val_fld_6544 : LinearRecurrenceNs132) (h3 : IsSeparableNatDegAbsExistsPred4) (hW : CombinatoricsGraphNs94)
    (hM : IsSeparableNatDegAbsExistsPred2) {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {k : ℕ}
    (hk : 2 ≤ k) {A : ℝ} (hF : Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, |(cardAbsDef_2 f k X : ℝ) - sumDef_456 f k * X| ≤ C * (X : ℝ) ^ (1 - absDef_56 f.natDegree A / 2) :=
  hM f k _ hsep hr hk (by unfold absDef_56; positivity) (nat_deg_le_of_separable_lem_6.val_fld_5856 hr)
    (nat_deg_le_of_separable_lem_2 hH hS hC hE hT hR hQ val_fld_6544 h3 hW hsep hr hF)

theorem prime_abs_prop_of_separable_nat_deg_lem_4 (hH : IsNatDegEqPred2) (hS : PolynomialRingsNs2244) (hC : PolynomialRingsNs562)
    (hE : IsLinearRecurrenceEqPred188) (hT : AbelianHeightsNs184) (hR : AbelianHeightsNs62) (hQ : IsLinearRecurrenceNeZeroPred) (val_fld_6544 : LinearRecurrenceNs132) (h3 : IsSeparableNatDegAbsExistsPred4)
    (hW : CombinatoricsGraphNs94) (hP : IsPrimeSeparableNatDegExistsPred) {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : 1 ≤ f.natDegree) (hl : IsPrimeExistsPred162 f) {A : ℝ}
    (hF : Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 1 (3 * f.natDegree + 1) (1 / 4) A) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  hP f _ hsep hr hl (by unfold absDef_56; positivity) (nat_deg_le_of_separable_lem_6.val_fld_5856 hr)
    (nat_deg_le_of_separable_lem_2 hH hS hC hE hT hR hQ val_fld_6544 h3 hW hsep hr hF)

theorem linear_recurrence_prop_lem_58 (hH : NatDegStruct18) (hS : PolynomialRingsNs1972) (hC : PolynomialRingsNs1268)
    (hE : NatDegStruct36) (hT : AbelianHeightsNs114) (hB : AbelianHeightsNs218) {d n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1)
    (hA : 0 ≤ A) (hF : Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 d (n + 1) δ A) : FinrankSeparableCoeffStruct d n δ A := by
  intro F _ _ hd g hg hsep B h_step_hyp_16512 x hx
  obtain ⟨hz, hD, hrep⟩ := hB F
  obtain ⟨a, b, hb, rfl⟩ := hrep x
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (h_step_hyp_16512 0)
  have hn' : (0 : ℝ) ≤ (n : ℝ) - 1 - δ := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  by_cases h_step_hyp_7972 : A * (Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + B) ≤ AbcStatement.ht ((a : F) / b)
  · have zmodDef_48 : Arithmetic2.WittSubspaceNs82.coeffSumDef_4 (mvpolyPolyCoeffDef_26 g) a b ≠ 0 := by
      intro h0
      have h1 := hE F g a b hb
      rw [h0] at h1
      have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
      have h2 : (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g ≠ 0 := mul_ne_zero (pow_ne_zero _ hb') hx
      exact h2 (by rw [← h1]; rfl)
    have key := hF F hd (mvpolyPolyCoeffDef_26 g) (hg ▸ hH F g) (hS F g (by omega) hsep) B (hC F g B h_step_hyp_16512) a b hb zmodDef_48 h_step_hyp_7972
    have ht := hT F g a b hb hx
    rw [hg] at ht
    push_cast at key
    have : 0 ≤ ((n : ℝ) - 1 - δ) * A * (Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + B) := by positivity
    linarith
  · have h2 : ((n : ℝ) - 1 - δ) * AbcStatement.ht ((a : F) / b) ≤ ((n : ℝ) - 1 - δ) * (A * (Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + B)) :=
      mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp h_step_hyp_7972)) hn'
    have := hz g ((a : F) / b)
    linarith

theorem tendsto_lt_of_separable_nat_deg_lem (hH : IsNatDegEqPred2) (hS : PolynomialRingsNs2244) (hC : PolynomialRingsNs562)
    (hE : IsLinearRecurrenceEqPred188) (hT : AbelianHeightsNs184) (hR : AbelianHeightsNs62) (hQ : IsLinearRecurrenceNeZeroPred) (val_fld_6544 : LinearRecurrenceNs132) (h3 : IsSeparableNatDegAbsExistsPred4)
    (hW : CombinatoricsGraphNs94) (hD : CombinatoricsGraphNs110) (hA : CombinatoricsGraphNs1048) (h_step_hyp_52874 : IsTendstoLogPrimeLePred) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ c : ℝ, (IsPrimeExistsPred162 f → 0 < c) ∧ Filter.Tendsto (cardDef_32 f) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun X : ℕ => (primeCardAbsDef f X : ℝ) * Real.log X / X) Filter.atTop (nhds c) := by
  obtain ⟨c, h1, h2⟩ := hD h_step_hyp_52874 f _ hsep hr (by unfold absDef_56; positivity) (nat_deg_le_of_separable_lem_6.val_fld_5856 hr)
    (nat_deg_le_of_separable_lem_2 hH hS hC hE hT hR hQ val_fld_6544 h3 hW hsep hr hF)
  refine ⟨c, fun hl => ?_, h1, h2⟩
  obtain ⟨c₀, hc₀, hle⟩ := hA f hsep hr hl
  have hpos : ∀ z, 0 < ((zetaLseriesDef_20 z).totient : ℝ) := fun z => by
    have : 0 < zetaLseriesDef_20 z := pow_pos (primorial_pos z) 2
    exact_mod_cast Nat.totient_pos.mpr this
  have IsSumExistsPred28 : ∀ z, c₀ ≤ cardDef_32 f z := fun z => by
    unfold cardDef_32
    rw [le_div_iff₀ (hpos z)]
    exact hle z
  exact lt_of_lt_of_le hc₀ (ge_of_tendsto' h1 IsSumExistsPred28)

end Arithmetic2.LinearRecurrenceNs154
