import Proofs.CoreArithmetic.CoreArithmeticNs4020DefsMatrixLinearNs1420
import Proofs.CoreArithmetic.CoreArithmeticNs4020Tower
import Proofs.ConvexMeasure.MatrixLinearNs370AbsEventuallyPred8
import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmetic2600

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred coreArithmeticDef_1504 MatrixLinearNs108 convex_measure_le_lem_1798 mono_eq_lem_2 convex_measure_le_lem_308)

variable (num : IsCoreArithmeticLePred426) (zero : IsCoreArithmeticLePred92) (succ : IsCoreArithmeticLePred458) (small : IsAbsExistsPred244)
include num zero succ small

section WittSubspaceNs138
variable [K : ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n : ℕ} [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C]
theorem core_arithmetic_prop_lem_1112 (hA : d.IsLogLePred30 C) (hn : 1 ≤ n) (matrix_linear_ne_zero_lem_686 : (108 * n + 72) * (n + 1) + 9 ≤ K.al) {j a c : ℕ} (hj : j ≤ n)
    (ha : a ≤ 9 * n + 5) (hc : 256 ≤ c) : IsAbsEventuallyPred8 d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, IsCoreArithmeticExistsPred474 (𝒮 p)) j a c := by
  have h_le_hyp_5280 : (12 * (9 * n + 5) + 12) * (n + 1) + 9 ≤ K.al := by rwa [show 12 * (9 * n + 5) + 12 = 108 * n + 72 by ring]
  filter_upwards [convex_measure_le_lem_1798.2 fun _ h => h, mono_eq_lem_2 ha hc, Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518] with s hs m pos 𝒮 h_mem_hyp_212 V hV sz
  have e : ((s.idealNormIdealDiscrDef_2 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have adm : MatrixLinearNs106 n (9 * n + 5) s := ⟨hn, by omega, h_le_hyp_5280, hs⟩
  have low : ∀ p, ∃ (D : ConvexMeasureNs90 (𝒮 p).W) (L : WittSubspaceNs138 D (IsConvexMeasureLePred s) s.idealNormIdealDiscrDef_2), ∀ j, (𝒮 p).T.G j = (L.G j).up n := fun p => by
    rw [e]; exact h_mem_hyp_212 p
  choose D L link using low
  let T : CoreArithmeticStruct144 (9 * n + 5) 𝒮 := ⟨D, L, fun p => (tensor_liouville_exists_lem_56 (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → IsCoreArithmeticExistsPred14 d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  obtain ⟨y, hy, hl⟩ := small T hA adm j hj (all j j le_rfl hj) V hV sz
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem core_arithmetic_le_lem_1830 (hA : d.IsLogLePred30 C) (hn : 1 ≤ n) (C₁ : ℝ) [ConvexMeasureBoxNs.AbelianHeightsNs314 C₁] (matrix_linear_ne_zero_lem_686 : (108 * n + 72) * (n + 1) + 9 ≤ K.al)
    {c : ℕ} (hc : 530 + 224 * n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ j : Fin n,
    ∀ 𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s, (∀ p, IsCoreArithmeticExistsPred474 (𝒮 p)) → ∀ z : ℝ, 10 * s.CoreArithmeticNs2686 n 10 ≤ z → z ≤ C₁ * s.J →
      Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (coreArithmeticDef_1504 s 5) (MatrixLinearNs108 s * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 108 * n + 72 ≤ K.al := by nlinarith
  have all : ∀ j ≤ n, ∀ a, a + 9 * j ≤ 9 * n + 5 →
      IsConvexMeasureEventuallyPred4 d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, IsCoreArithmeticExistsPred474 (𝒮 p)) C₁ j a (256 + 224 * j) := fun j => by
    induction j with
    | zero =>
      exact fun _ a _ => Filter.Eventually.mono
        ((Arithmetic2.ConvexMeasureBoxNs.convex_measure_eq_lem_3430 hA le_rfl C₁ a).mono (Nat.zero_le _)) fun s h 𝒮 _ => h 𝒮
    | succ j ih =>
      intro hj a' ha
      obtain ⟨a, matrix_linear_eq_lem_13958, h⟩ := convex_measure_exists_lem_94 (𝒢 := fun _ 𝒮 => ∀ p, IsCoreArithmeticExistsPred474 (𝒮 p)) hA le_rfl C₁ hj a' (by omega)
      obtain ⟨c, mvpoly_poly_eq_lem_1066, hc⟩ := h (256 + 224 * j) (by omega)
      rw [show 256 + 224 * (j + 1) = c by omega]
      exact hc (core_arithmetic_prop_lem_1112 num zero succ small hA hn matrix_linear_ne_zero_lem_686 hj (by omega) (by omega)) (ih (by omega) a (by omega))
  refine eventually_all.2 fun j => ?_
  filter_upwards [all (j + 1) j.2 5 (by omega), mono_eq_lem_2 (le_refl 5) (show 256 + 224 * ((j : ℕ) + 1) ≤ c by omega)]
    with s H m 𝒮 h_mem_hyp_212 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 h_mem_hyp_212 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
end WittSubspaceNs138

theorem convex_measure_eq_of_log_lem_6 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {C : ℝ} (h : d.IsLogLePred30 C) {n m b c : ℕ} {C₁ J t : ℝ} (hn : 1 ≤ n)
    (mvpolyPolySumDef_62 : n ≤ m) (val_fld_5118 : 10 ≤ m) (h_le_hyp_7118 : C₁ ≤ m) (polynomialRingsDef_1172 : C ≤ m) (hb : (108 * n + 72) * (n + 1) + m + 10 ≤ b) (hc : 530 + 224 * n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (h_step_hyp_47216 : t ^ (b * c) ≤ J) (diff_on_diff_exists_lem_8 : Real.log J ≤ t) :
    Arithmetic2.ConvexMeasureBoxNs.ArtinGaloisNs1272 d (fun p _ _ _ 𝒥 => MatrixLinearNs1650.CoreArithmeticPrimeNs (p := p) 𝒥) n 10 C₁ b
      (max (b * c) (10 * ((n + 4) * 10 + 21))) J t := by
  let K : ConvexMeasureSitesNs := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ) := ⟨Nat.cast_le.2 mvpolyPolySumDef_62⟩
  have : ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 val_fld_5118⟩
  have : ConvexMeasureBoxNs.AbelianHeightsNs314 C₁ := ⟨h_le_hyp_7118⟩
  have : ConvexMeasureBoxNs.AbelianHeightsNs314 C := ⟨polynomialRingsDef_1172⟩
  have all := convex_measure_le_lem_1798.1 ((core_arithmetic_le_lem_1830 num zero succ small h hn C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (C₀ := 10) (by omega)).and (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518.and (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 2 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))))))
  have computable_eq_lem_80 : (7 : ℝ) ≤ t := (convex_measure_le_lem_308 (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have matrix_eq_zero_lem_168 : (7 : ℝ) ≤ J :=
    computable_eq_lem_80.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans h_step_hyp_47216)
  have ok : ∀ l : ℝ, t ^ b / 2 ≤ l → l ≤ t ^ b → ConvexMeasureSitesNs.ConvexMeasureSitesNs2 ⟨J, l⟩ := fun l hl hl' => by
    have deriv_coeff_nat_deg_le_lem_6 : t ^ (b - 1) ≤ l :=
      calc t ^ (b - 1) = t ^ (b - 1) * 2 / 2 := by ring
        _ ≤ t ^ (b - 1) * t / 2 := by gcongr; linarith
        _ = t ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, deriv_coeff_nat_deg_le_lem_6, ?_, diff_on_diff_exists_lem_8⟩
    calc l ^ c ≤ (t ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) deriv_coeff_nat_deg_le_lem_6) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT h_step_hyp_47216 computable_eq_lem_80
  have e_t : ∀ s : Sc, coeff_abs_eq_zero_lem s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have val_fld_128 : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    core_arithmetic_eq_lem_924 (p := p) (A.res p) n _ Λ hη val_fld_128 (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (matrix_eq_zero_lem_168.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' log_height_finrank_log_le_lem_8 => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.CoreArithmeticNs2686 ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * 10 + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  obtain ⟨y, hy, schemes_curves_prop_lem_1272, h_step_hyp_23802, h_step_hyp_58940⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) (fun p => hL p.1 p.2.1 p.2.2 l) z hz₀ hz' L log_height_finrank_log_le_lem_8
  refine ⟨y, schemes_curves_prop_lem_1272, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, h_step_hyp_23802, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * 10 + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108, Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred, e_t]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_lin_indep_not_hyp : DependsOn (fun ω => E ω ≠ matrixLinearDef_666 _ L ω) (I : Set CombinatoricsGraphNs16) := fun ω ω' hω => by
      simp only [matrixLinearDef_666, convex_measure_iff_lem_274.2 hI hω, convex_measure_iff_lem_274.2 hI' hω]
    have := h_step_hyp_58940 ⟨p, h₁, h₂⟩ hp E ⟨hE, (abs_eq_lem_698 h_lin_indep_not_hyp).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504, e_t]; linarith)

theorem core_arithmetic_le_lem_3940 : IsLogLePred72 := by
  intro A d h n J t hn hT matrix_eq_zero_lem_168 diff_on_diff_exists_lem_8
  have m₁ : n ≤ coreArithmeticDef_1512 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ coreArithmeticDef_1512 2000 n := le_max_right _ _
  have H := convex_measure_eq_of_log_lem_6 num zero succ small d h (C₁ := 2) (b := coreArithmeticDef_2600 n) (c := coreArithmeticDef_388 n) hn m₁ (by omega)
    (by exact_mod_cast (show 2 ≤ coreArithmeticDef_1512 2000 n by omega)) (by exact_mod_cast m₂) le_rfl le_rfl hT matrix_eq_zero_lem_168 diff_on_diff_exists_lem_8
  have e : 10 * ((n + 4) * 10 + 21) ≤ coreArithmeticDef_2600 n * coreArithmeticDef_388 n :=
    le_trans (by unfold coreArithmeticDef_388; omega) (Nat.mul_le_mul_right _ (show 2 ≤ coreArithmeticDef_2600 n by unfold coreArithmeticDef_2600; omega))
  rwa [max_eq_left e] at H

end Arithmetic2.E.CoreArithmeticNs4020
