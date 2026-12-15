import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 CoreArithmeticNs82)

namespace CoreArithmeticNs1594

variable {A : ConvexMeasureReductionNs} {n : ℕ}

theorem artin_galois_prop_lem_1888 {S : CoreArithmeticNs106 A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → convexMeasureDef_52}
    {p p' : ℝ} (h : S.ConvexMeasureNs1988 Z p) (hp : p ≤ p') : S.ConvexMeasureNs1988 Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem card_eq_lem_8 (K : CoreArithmeticNs104 A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem exp_le_lem_184 {K : CoreArithmeticNs104 A n} (h : K.CoreArithmeticNs1444) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.artinGaloisDef_1300 - K.val_fld_6270)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.witt_subspace_le_of_submodule_lem_4 (i := 60) (j := 80) (by norm_num), h.core_arithmetic_le_lem_4584 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) * 4 = 8 * c * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) := by ring
    _ ≤ K.π := h.normDef_24.2

theorem exp_le_lem_572 {K : CoreArithmeticNs104 A n} (h : K.CoreArithmeticNs1444) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.val_fld_6270) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.artinGaloisDef_1300 := mul_nonneg (Nat.cast_nonneg n) h.IsSchemesCurvesNeZeroPred10.2.1
  have he : Real.exp (-K.val_fld_6270) ≤ Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.val_fld_6270)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.witt_subspace_le_of_submodule_lem_4 (i := 35) (j := 80) (by norm_num), h.core_arithmetic_le_lem_4584 35]
  rw [le_div_iff₀ (h.core_arithmetic_le_lem_4584 20)]
  calc 2 * c * Real.exp (-K.val_fld_6270) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) * (K.Q : ℝ) ^ 20 := by
          have := h.core_arithmetic_le_lem_4584 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) := by ring
    _ ≤ K.π := h.normDef_24.2

theorem core_arithmetic_le_lem_358 {K : CoreArithmeticNs104 A n} (h : K.CoreArithmeticNs1444) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.normDef_24.1.le (by norm_num)
    (by linarith [h.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 20) (by norm_num)])

end CoreArithmeticNs1594

open CoreArithmeticNs1594 in
theorem card_le_lem_226 : IsCoreArithmeticEqPred490 := by
  intro hB A n K hK
  have sumDef_588 : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → convexMeasureDef_52) (z : 𝒜 → ℝ) (i : ℕ),
      ConvexMeasureNs2086 Z z 0 → (∀ α, K.val_fld_6270 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.ConvexMeasureNs1988 Z (i * K.π) ∧ K.S.ConvexMeasureNs1988 Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i IsConvexMeasureExistsPred82 hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := artin_galois_prop_lem_1888 ((hB Z z K.val_fld_6270 IsConvexMeasureExistsPred82).1 K.S hz) (exp_le_lem_184 hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨artin_galois_prop_lem_1888 h4 ?_, h4⟩
    nlinarith [hK.normDef_24.1]
  refine ⟨sumDef_588, ?_⟩
  intro σ _ _ Z z IsConvexMeasureExistsPred82 hσ
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [card_eq_lem_8]
    push_cast
    gcongr
    exact_mod_cast hσ
  suffices wittSubspaceDef_454 : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), CoreArithmeticNs82 top bot → (∀ β, K.val_fld_6270 ≤ z (bot β)) →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + K.val_fld_6270) ≤ Real.exp (z (top β) - K.IsTensorLiouvilleLtPred I)) →
      ∃ g : SchemesCurvesNs400, MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 (coreArithmeticDef_2272 top bot c) Z) (K.π / (K.Q : ℝ) ^ 20) by
    refine ⟨fun _ i hi => (sumDef_588 Z (K.IsMatrixLinearLePred z) i IsConvexMeasureExistsPred82 (fun _ => le_max_left _ _) ?_ hi).1, fun α γ u hαγ hγ hu => ?_,
      fun top bot c hs hz hc => (wittSubspaceDef_454 top bot c hs hz hc).imp fun _ hg => hg.trans (core_arithmetic_le_lem_358 hK)⟩
    · rw [card_eq_lem_8]
      exact Nat.mul_le_mul_right _ (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.prop_fld_278]) (by norm_num)))
    · have he : coreArithmeticDef_2272 (fun _ : Unit => α) (fun _ => γ) (fun _ => (Pi.single ∅ u : K.C → ℤ)) = coreArithmeticDef_2408 (coreArithmeticDef_478 α γ u) := by
        funext v ⟨a, I⟩
        by_cases hI : I = ∅ <;> by_cases hl : a = α <;> simp [coreArithmeticDef_2272, coreArithmeticDef_2408, coreArithmeticDef_478, hI, hl, eq_comm (a := α)]
      refine he ▸ wittSubspaceDef_454 _ _ _ ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩ (fun _ => hγ) fun _ I => ?_
      by_cases hI : I = ∅
      · simpa [hI, CoreArithmeticNs104.IsTensorLiouvilleLtPred] using hu
      · simpa [hI] using (Real.exp_pos _).le
  · intro B _ top bot c hs hz hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have h_lin_indep_not_hyp : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.IsMatrixLinearLePred z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.IsMatrixLinearLePred z l - K.val_fld_6270) := by
      intro v core_arithmetic_eq_lem_15176 l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := core_arithmetic_eq_lem_15176 (bot β₀, ∅)
        have hcb := hc β₀ l.2
        rw [show K.IsMatrixLinearLePred z (bot β₀, ∅) = z (bot β₀) by simp [CoreArithmeticNs104.IsMatrixLinearLePred, CoreArithmeticNs104.IsTensorLiouvilleLtPred, hz β₀]] at hb
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀)) := by gcongr
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + K.val_fld_6270) * Real.exp (-K.val_fld_6270) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right]
          _ ≤ Real.exp (z (top β₀) - K.IsTensorLiouvilleLtPred l.2) * Real.exp (-K.val_fld_6270) := by gcongr
          _ ≤ Real.exp (K.IsMatrixLinearLePred z l - K.val_fld_6270) := by
              rw [← Real.exp_add, h₀]
              exact Real.exp_le_exp.2 (sub_le_sub_right (le_max_right _ _) _)
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.IsMatrixLinearLePred z) K.val_fld_6270 IsConvexMeasureExistsPred82).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) h_lin_indep_not_hyp
      (fun v l hl => hnone v l hl) supp_coeff_le_of_mvpoly_poly_lem_80
    exact ⟨g, hg.trans (exp_le_lem_572 hK hcard)⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
