module
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe
public import Proofs.WittSubspace.CurveReductionWittSubspaceMvpoly
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart8
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart7
public import Proofs.CoreArithmetic.CurveReductionNcardLe114
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart6
public import Proofs.CombinatoricsGraph.CurveReductionCombinatoricsGraph956
public import Proofs.CoreArithmetic.CurveReductionCoreArithmetic476
public import Proofs.ArtinGalois.CurveReductionArtinGalois2630Part2
public import Proofs.ArtinGalois.CurveReductionArtinGalois2630

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction
open Arithmetic2.WittSubspaceNs70 (discrLogAbsDef_6)

variable {Γ : ℕ → ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} {b : ℕ} {s : ArtinGaloisNs502} {ψ φ : Type} [Finite ψ]
  [Finite φ]

theorem CoreArithmeticNs970.witt_subspace_prop_of_inf_place_fin_place_lem (hΓ : IsMvpolyPolyInfPlaceLePred4 Γ) (hb : 0 < b) (hd : finrank ℚ F ≤ b) (matrix_eq_zero_lem_168 : 1 ≤ J)
    (hs : s.CoreArithmeticNs3446 b) (hφ : Nat.card φ ≤ b) {c : CoreArithmeticNs3926 s φ} (hc : c.CoreArithmeticNs3446 b) {t : CoreArithmeticNs970 s φ F}
    (ht : t.ArtinGaloisNs2492 c) (IsPolyCoeffNatDegLePred6 : t.CoreArithmeticNs3446 (coreArithmeticDef_2662 F) b)
    (h_eq_hyp_5580 : ∀ f, ∀ z ∈ t.core_arithmetic_le_lem_12 c f, (coreArithmeticDef_1356 F J).size z ≤ b) (h_step_hyp_6248 : ∀ f, (coreArithmeticDef_1356 F J).size (t.sumDef_10 c f) ≤ b)
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : discrLogAbsDef_6 F ≤ J / jump^[3] Γ b)
    (hw : ∀ l, ∀ z ∈ t.core_arithmetic_le_lem_12 c (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ t.core_arithmetic_le_lem_12 c (u v), v z ≤ Real.exp (J / jump^[3] Γ b)) :
    infPlaceFinPlaceDef_2 (t.sumDef_10 c) u w < J / b := by
  have hG : CoreArithmeticNs3170 Γ := hΓ.1
  have h_step_hyp_46212 : (jump Γ b : ℝ) ≤ (jump^[3] Γ b : ℕ) :=
    Nat.cast_le.2 (hG.core_arithmetic_le_lem_5392 (k := 1) le_rfl (by norm_num))
  have hpos : (0 : ℝ) < jump Γ b := Nat.cast_pos.2 ((Nat.zero_le b).trans_lt (hG.jump.core_arithmetic_le_lem_36 b))
  have h_eq_hyp_5164 : J / (jump^[3] Γ b : ℕ) ≤ J / jump Γ b := div_le_div_of_nonneg_left (by linarith) hpos h_step_hyp_46212
  obtain ⟨W, hW, hreach⟩ := IsPolyCoeffNatDegLePred6.core_arithmetic_eq_of_ncard_lem hG (i := 0) hs hφ
  refine witt_subspace_prop_of_finrank_card_lem hΓ (i := 100) hb (hG.core_arithmetic_le_lem_78 100 hd) matrix_eq_zero_lem_168 (hG.core_arithmetic_le_lem_78 100 hφ)
    (hW.trans (by exact_mod_cast hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
    (fun f => (IsPolyCoeffNatDegLePred6.ncard_le_lem_80 hG (i := 0) hs c f).trans (by exact_mod_cast hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
    (fun f z hz => hG.core_arithmetic_le_lem_78 100 (h_eq_hyp_5580 f z hz)) (fun f => hG.core_arithmetic_le_lem_78 100 (h_step_hyp_6248 f))
    (fun f => (ht.core_arithmetic_eq_lem_24712 f).ne_zero) (fun R _ ν ρ hR => ?_) u w (hD.trans h_eq_hyp_5164) (by norm_num) hw
    fun v z hz => (hu v z hz).trans (Real.exp_le_exp.2 h_eq_hyp_5164)
  obtain ⟨t₀, heq, ht₀⟩ := hreach R ν ρ hR
  have h_step_hyp_49056 : t₀.CoreArithmeticNs3446 ν (Γ^[5] b) := ht₀.mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)
  have h_step_hyp_5996 : s.CoreArithmeticNs3446 (Γ^[5] b) := hs.mono (hG.core_arithmetic_le_lem_78 5 le_rfl)
  have h_step_hyp_29520 : c.CoreArithmeticNs3446 (Γ^[5] b) := hc.mono (hG.core_arithmetic_le_lem_78 5 le_rfl)
  refine ⟨t₀.core_arithmetic_le_lem_12 c, t₀.sumDef_10 c, fun f => by rw [← heq, CoreArithmeticNs970.core_arithmetic_eq_lem_1530],
    fun f => by rw [← heq, CoreArithmeticNs970.core_arithmetic_exists_lem_1304], fun f z hz => hG.up (h_step_hyp_49056.core_arithmetic_le_lem_2910 hG c f z hz) (by omega),
    fun f => hG.up (h_step_hyp_49056.abs_eventually_lem_52 hG c f) (by omega), fun A _ π hK => ?_⟩
  have h_eq_hyp_6184 : (t₀.schemesCurvesDef_528 π).ArtinGaloisNs2492 c :=
    WittSubspaceNs516.combinatorics_graph_prop_lem_956 hG (i := 5) (hK.ideal_prime_eq_zero_lem hG (by omega)) h_step_hyp_5996 h_step_hyp_29520 h_step_hyp_49056 (heq ▸ ht)
  have h_step_hyp_44314 := (h_eq_hyp_6184.artin_galois_prop_lem_2630 hG (i := 5) h_step_hyp_5996 h_step_hyp_29520 (h_step_hyp_49056.core_arithmetic_prop_lem_476 π)).mono
    (hG.core_arithmetic_le_lem_2330 (j := 100) (by omega) le_rfl)
  have e₁ : (t₀.schemesCurvesDef_528 π).core_arithmetic_le_lem_12 c = fun f => π '' t₀.core_arithmetic_le_lem_12 c f := funext fun f => by rw [CoreArithmeticNs970.core_arithmetic_eq_lem_1530]
  have e₂ : (t₀.schemesCurvesDef_528 π).sumDef_10 c = fun f => π (t₀.sumDef_10 c f) := funext fun f => by rw [CoreArithmeticNs970.core_arithmetic_exists_lem_1304]
  rwa [e₁, e₂] at h_step_hyp_44314

theorem CoreArithmeticNs2456.witt_subspace_prop_of_inf_place_fin_place_lem (hΓ : IsMvpolyPolyInfPlaceLePred4 Γ) (hT : CoreArithmeticStruct80) (hb : 0 < b) (hd : finrank ℚ F ≤ b)
    (matrix_eq_zero_lem_168 : 1 ≤ J) (hs : s.CoreArithmeticNs3446 b) (hψ : Nat.card ψ ≤ b) (hφ : Nat.card φ ≤ b) {c : CoreArithmeticNs2900 s ψ φ} (hc : c.CoreArithmeticNs3446 b)
    {t : CoreArithmeticNs2456 s ψ φ F} (ht : t.ArtinGaloisNs2492 c) (IsPolyCoeffNatDegLePred6 : t.CoreArithmeticNs3446 (coreArithmeticDef_2662 F) b)
    (h_eq_hyp_5580 : ∀ f, ∀ z ∈ t.core_arithmetic_le_lem_12 c f, (coreArithmeticDef_1356 F J).size z ≤ b) (h_step_hyp_6248 : ∀ f, (coreArithmeticDef_1356 F J).size (t.sumDef_10 c f) ≤ b)
    (u : InfinitePlace F → ψ ⊕ φ) (w : FinitePlace F → ψ ⊕ φ) (hD : discrLogAbsDef_6 F ≤ J / jump^[3] Γ b)
    (hw : ∀ l, ∀ z ∈ t.core_arithmetic_le_lem_12 c (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ t.core_arithmetic_le_lem_12 c (u v), v z ≤ Real.exp (J / jump^[3] Γ b)) :
    infPlaceFinPlaceDef_2 (t.sumDef_10 c) u w < J / b := by
  have hG : CoreArithmeticNs3170 Γ := hΓ.1
  have h_step_hyp_46212 : (jump Γ b : ℝ) ≤ (jump^[3] Γ b : ℕ) :=
    Nat.cast_le.2 (hG.core_arithmetic_le_lem_5392 (k := 1) le_rfl (by norm_num))
  have hpos : (0 : ℝ) < jump Γ b := Nat.cast_pos.2 ((Nat.zero_le b).trans_lt (hG.jump.core_arithmetic_le_lem_36 b))
  have h_eq_hyp_5164 : J / (jump^[3] Γ b : ℕ) ≤ J / jump Γ b := div_le_div_of_nonneg_left (by linarith) hpos h_step_hyp_46212
  obtain ⟨W, hW, hreach⟩ := IsPolyCoeffNatDegLePred6.core_arithmetic_eq_of_ncard_lem hG (i := 0) hs hψ hφ
  refine witt_subspace_prop_of_finrank_card_lem hΓ (i := 100) hb (hG.core_arithmetic_le_lem_78 100 hd) matrix_eq_zero_lem_168 (hG.up (hG.card_le_lem_396 (i := 0) hψ hφ) (by omega))
    (hW.trans (by exact_mod_cast hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
    (fun f => (IsPolyCoeffNatDegLePred6.ncard_le_lem_80 hG (i := 0) hs hc f).trans (by exact_mod_cast hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
    (fun f z hz => hG.core_arithmetic_le_lem_78 100 (h_eq_hyp_5580 f z hz)) (fun f => hG.core_arithmetic_le_lem_78 100 (h_step_hyp_6248 f))
    (fun f => (ht.core_arithmetic_eq_lem_24712 f).ne_zero) (fun R _ ν ρ hR => ?_) u w (hD.trans h_eq_hyp_5164) (by norm_num) hw
    fun v z hz => (hu v z hz).trans (Real.exp_le_exp.2 h_eq_hyp_5164)
  obtain ⟨t₀, heq, ht₀⟩ := hreach R ν ρ hR
  have h_step_hyp_49056 : t₀.CoreArithmeticNs3446 ν (Γ^[5] b) := ht₀.mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)
  have h_step_hyp_5996 : s.CoreArithmeticNs3446 (Γ^[5] b) := hs.mono (hG.core_arithmetic_le_lem_78 5 le_rfl)
  have h_step_hyp_29520 : c.CoreArithmeticNs3446 (Γ^[5] b) := hc.mono (hG.core_arithmetic_le_lem_78 5 le_rfl)
  refine ⟨t₀.core_arithmetic_le_lem_12 c, t₀.sumDef_10 c, fun f => by rw [← heq, CoreArithmeticNs2456.core_arithmetic_eq_lem_1530],
    fun f => by rw [← heq, CoreArithmeticNs2456.core_arithmetic_exists_lem_1304], fun f z hz => hG.up (h_step_hyp_49056.core_arithmetic_le_lem_2910 hG h_step_hyp_5996 h_step_hyp_29520 f z hz) (by omega),
    fun f => hG.up (h_step_hyp_49056.abs_eventually_lem_52 hG c f) (by omega), fun A _ π hK => ?_⟩
  have h_eq_hyp_6184 : (t₀.schemesCurvesDef_528 π).ArtinGaloisNs2492 c :=
    WittSubspaceNs516.combinatorics_graph_prop_lem_370 hG (i := 5) (hK.ideal_prime_eq_zero_lem hG (by omega)) h_step_hyp_5996 h_step_hyp_29520 h_step_hyp_49056 (heq ▸ ht)
  have h_step_hyp_44314 := (h_eq_hyp_6184.artin_galois_prop_lem_2630 hG (i := 5) hT h_step_hyp_5996 h_step_hyp_29520 (h_step_hyp_49056.core_arithmetic_prop_lem_476 π)).mono
    (hG.core_arithmetic_le_lem_2330 (j := 100) (by omega) le_rfl)
  have e₁ : (t₀.schemesCurvesDef_528 π).core_arithmetic_le_lem_12 c = fun f => π '' t₀.core_arithmetic_le_lem_12 c f := funext fun f => by rw [CoreArithmeticNs2456.core_arithmetic_eq_lem_1530]
  have e₂ : (t₀.schemesCurvesDef_528 π).sumDef_10 c = fun f => π (t₀.sumDef_10 c f) := funext fun f => by rw [CoreArithmeticNs2456.core_arithmetic_exists_lem_1304]
  rwa [e₁, e₂] at h_step_hyp_44314

end Arithmetic2.CurveReduction
