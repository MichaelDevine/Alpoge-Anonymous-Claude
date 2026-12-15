module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs36ExpLe562
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs2898ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs832

def wittSubspaceDef_102 {ν : Type} [DecidableEq ν] (C : ν → Type) (Γ : Type) (i₀ : ν) :
    Γ × (∀ i, C i) ≃ C i₀ × (Γ × ∀ j : {i // i ≠ i₀}, C j.1) where
  toFun p := (p.2 i₀, p.1, fun j => p.2 j.1)
  invFun r := (r.2.1, fun i => if h : i = i₀ then cast (congrArg C h.symm) r.1 else r.2.2 ⟨i, h⟩)
  left_inv p := by
    obtain ⟨g, f⟩ := p
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  right_inv r := by
    obtain ⟨x, g, f⟩ := r
    refine Prod.ext (by simp) (Prod.ext rfl (funext fun j => ?_))
    simp [j.2]

theorem artin_galois_le_lem_1096 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y : X) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3988 x y
  have h2 := CoreArithmeticNs3666.abs_le_lem_606 x y
  have h3 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 x
  have h4 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 y
  have h5 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (x ⊞₂ y)
  have core_arithmetic_eq_lem_23628 : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 ≤ (norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y) ^ 2 := by nlinarith [le_abs_self (tensorLiouvilleDef_126 x y)]
  exact (pow_le_pow_iff_left₀ h5 (by positivity) two_ne_zero).1 core_arithmetic_eq_lem_23628

theorem artin_galois_prop_lem_1478 {h : Ext L} {ρ ρ' o o' : ℝ} {z : h.W.M.F} (hz : PolynomialRingsNs1660 h ρ o z) (hρ : ρ ≤ ρ') (ho : o ≤ o') :
    PolynomialRingsNs1660 h ρ' o' z := by
  obtain ⟨z', hz', hd⟩ := hz
  exact ⟨z', hz'.mono hρ, hd.trans ho⟩

end ArtinGaloisNs832

open ArtinGaloisNs832

theorem card_le_lem_68 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (b : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (CombinatoricsGraphNs270 : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) {Γ : Type} [Fintype Γ] (T' : towerBound → Γ) (v : E.S.R.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (b i) (q i)) →
      MatrixLinearNs1134 (fun ω => (T' ω, fun i => CombinatoricsGraphNs270 i ω)) → ConvexMeasureConeNs2 T' v →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 b q CombinatoricsGraphNs270)) v ≤ norm_integral_eq_of_measurable_lem v * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cS, hS⟩ := sqrt_eq_zero_lem (L := L) (κ + 3) (k + κ)
  obtain ⟨matrixDef_284, hR⟩ := sqrt_prop_lem_2 (L := L)
  obtain ⟨convexMeasureDef_830, hT⟩ := card_le_lem_46 (L := L) κ
  obtain ⟨cN, hN⟩ := ArtinGaloisNs2898.artin_galois_le_lem_1068 (L := L)
  refine ⟨cS + matrixDef_284 + convexMeasureDef_830 + cN + κ + 2, ?_⟩
  intro E hE ν _ _ m b q _ CombinatoricsGraphNs270 Γ _ T' v hν hb hU core_arithmetic_eq_lem_15176
  have ok : ∀ c' : ℕ, c' ≤ cS + matrixDef_284 + convexMeasureDef_830 + cN + κ + 2 → E.ConvexMeasureSitesNs2 c' := fun c' h => SchemesCurvesNs564.ConvexMeasureSitesNs2.mono h hE
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have hZT : E.Z ^ κ ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ val_fld_588 (by omega : κ ≤ cS + matrixDef_284 + convexMeasureDef_830 + cN + κ + 2)) hE.2.1
  have h_step_hyp_17126 : E.S.zmodZmodDef (0 : E.w.W.M.F) = 0 := by
    have h : E.S.zmodZmodDef ((0 : ℝ≥0) • (0 : E.w.W.M.F)) = (0 : ℝ≥0) • E.S.zmodZmodDef 0 :=
      ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.matrix_linear_eq_lem_886 E.S _ _
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at h
    exact h
  have key : ∀ n : ℕ, ∀ (μ : Type) [Fintype μ] [DecidableEq μ], Fintype.card μ = n →
      ∀ (b : μ → ConvexMeasureNs884 L) (q : μ → ℕ) [∀ i, NeZero (q i)] (CombinatoricsGraphNs270 : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)),
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (b i) (q i)) →
      MatrixLinearNs1134 (fun ω => (T' ω, fun i => CombinatoricsGraphNs270 i ω)) →
      norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 b q CombinatoricsGraphNs270) ≤ Fintype.card μ * E.Z ^ 2 ∧
      (0 < Fintype.card μ → PolynomialRingsNs1660 E.w.toExt (Fintype.card μ * Real.sqrt E.sc.T)
        (Fintype.card μ * (E.sc.T ^ 3)⁻¹) (E.artinGaloisDef_332 b q CombinatoricsGraphNs270)) ∧
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 b q CombinatoricsGraphNs270)) v ≤ Fintype.card μ * (norm_integral_eq_of_measurable_lem v * (E.Z ^ (k + κ))⁻¹) := by
    intro n
    induction n with
    | zero =>
      intro μ _ _ hμ b q _ CombinatoricsGraphNs270 _ _ _
      have h_step_hyp_4904 : E.artinGaloisDef_332 b q CombinatoricsGraphNs270 = 0 := by
        have h := Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 hμ)
        simp [SchemesCurvesNs564.artinGaloisDef_332, core_arithmetic_prop_lem_1546, h]
      refine ⟨?_, fun h => by omega, ?_⟩
      · rw [h_step_hyp_4904, hμ]; simp
      · rw [h_step_hyp_4904, h_step_hyp_17126, hμ]; simp
    | succ n ih =>
      intro μ _ _ hμ b q _ CombinatoricsGraphNs270 hcard hb hU
      obtain ⟨i₀⟩ : Nonempty μ := Fintype.card_pos_iff.1 (by omega)
      have h_card_le_hyp_198 : Fintype.card {i : μ // i ≠ i₀} = n := by
        have h := Fintype.card_congr (Equiv.optionSubtypeNe i₀)
        rw [Fintype.card_option] at h
        omega
      have h_card_le_hyp_260 : (Fintype.card {i : μ // i ≠ i₀} : ℝ) ≤ E.Z ^ κ := by
        refine le_trans ?_ hcard
        rw [h_card_le_hyp_198, hμ]
        push_cast
        linarith
      have h_eq_hyp_1204 : ∀ i, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (b i) := fun i =>
        ⟨(hb i).1, (hb i).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (hb i).2.2.2.1⟩
      have core_arithmetic_eq_lem_7230 : MatrixLinearNs1134 (fun ω i => CombinatoricsGraphNs270 i ω) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := T') hU
      have h_step_hyp_61630 : ∀ i, MatrixLinearNs1134 (CombinatoricsGraphNs270 i) := fun i => (convex_measure_iff_lem_316.1 core_arithmetic_eq_lem_7230).1 i
      have hy : ∀ i, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (b i) (q i) (CombinatoricsGraphNs270 i)) := fun i =>
        E.ℛ.coreArithmeticDef_824 (CombinatoricsGraphNs270 i) (h_eq_hyp_1204 i) (hb i).2.2.2.2 (h_step_hyp_61630 i)
      have hf : ∀ i, ConvexMeasureConeNs2 (CombinatoricsGraphNs270 i) (E.ℛ.matrix_linear_exists_lem_470 (b i) (q i) (CombinatoricsGraphNs270 i)) := fun i =>
        E.ℛ.fix (CombinatoricsGraphNs270 i) (h_eq_hyp_1204 i) (hb i).2.2.2.2 (h_step_hyp_61630 i)
      let e : Option {i : μ // i ≠ i₀} ≃ μ := Equiv.optionSubtypeNe i₀
      have hA : MatrixLinearNs1134 (fun o (j : Option {i : μ // i ≠ i₀}) => CombinatoricsGraphNs270 (e j) o) :=
        CombinatoricsGraphNs104.convex_measure_eq_lem_4042 core_arithmetic_eq_lem_7230 (Equiv.piCongrLeft' (fun i => convexMeasureDef_696 E.w.D (q i)) e.symm)
      have hC : MatrixLinearNs1134 (fun ω => (CombinatoricsGraphNs270 i₀ ω, (T' ω, fun j : {i : μ // i ≠ i₀} => CombinatoricsGraphNs270 j.1 ω))) :=
        CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU (wittSubspaceDef_102 (fun i => convexMeasureDef_696 E.w.D (q i)) Γ i₀)
      have hB : MatrixLinearNs1134 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => CombinatoricsGraphNs270 j.1 ω)) :=
        CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hC
      obtain ⟨z, h_step_hyp_5108⟩ : ∃ z, z = E.artinGaloisDef_332 (fun j : {i : μ // i ≠ i₀} => b j.1) (fun j => q j.1)
          (fun j => CombinatoricsGraphNs270 j.1) := ⟨_, rfl⟩
      have hsplit : E.artinGaloisDef_332 b q CombinatoricsGraphNs270 = E.ℛ.matrix_linear_exists_lem_470 (b i₀) (q i₀) (CombinatoricsGraphNs270 i₀) ⊞₂ z := by
        rw [h_step_hyp_5108]
        unfold SchemesCurvesNs564.artinGaloisDef_332
        rw [← ArtinGaloisNs36.artin_galois_eq_lem_2438 core_arithmetic_eq_lem_7230 (fun i => E.ℛ.matrix_linear_exists_lem_470 (b i) (q i) (CombinatoricsGraphNs270 i)) hy hf e]
        rw [ArtinGaloisNs36.artin_galois_eq_lem_3760 (X := fun j o => CombinatoricsGraphNs270 (e j) o) hA ((fun i => E.ℛ.matrix_linear_exists_lem_470 (b i) (q i) (CombinatoricsGraphNs270 i)) ∘ e)
          (fun j => hy (e j)) (fun j => hf (e j))]
        all_goals rfl
      obtain ⟨h_step_hyp_50356, h_step_hyp_54888, h_step_hyp_17458⟩ := ih {i : μ // i ≠ i₀} h_card_le_hyp_198 (fun j => b j.1) (fun j => q j.1)
        (fun j => CombinatoricsGraphNs270 j.1) h_card_le_hyp_260 (fun j => hb j.1) hB
      rw [← h_step_hyp_5108] at h_step_hyp_50356 h_step_hyp_54888 h_step_hyp_17458
      have h_step_hyp_21172 : Fintype.card {i : μ // i ≠ i₀} = 0 → z = 0 := fun h0 => by
        have h := Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 h0)
        rw [h_step_hyp_5108]
        simp [SchemesCurvesNs564.artinGaloisDef_332, core_arithmetic_prop_lem_1546, h]
      have hR₀ := hR E (ok _ (by omega)) m (q i₀) (b i₀) (CombinatoricsGraphNs270 i₀) (hb i₀) (h_step_hyp_61630 i₀)
      have h_ne_hyp_258 := hT E (ok _ (by omega)) (ν := {i : μ // i ≠ i₀}) (μ := Empty) m (fun j => b j.1)
        (fun j => q j.1) (fun j => CombinatoricsGraphNs270 j.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
        h_card_le_hyp_260 (by rw [Fintype.card_eq_zero]; simpa using pow_nonneg h_diff_hyp.le κ) (fun j => hb j.1)
        (fun j => h_step_hyp_61630 j.1) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      have h_step_hyp_17190 : E.CoreArithmeticNs236 z := by
        rw [h_step_hyp_5108]
        simpa [core_arithmetic_prop_lem_1546, SchemesCurvesNs564.artinGaloisDef_332, one_smul] using h_ne_hyp_258
      have h_le_hyp_13008 : norm_integral_eq_of_measurable_lem z ≤ E.Z ^ (κ + 3) := by
        calc norm_integral_eq_of_measurable_lem z ≤ _ := h_step_hyp_50356
          _ ≤ E.Z ^ κ * E.Z ^ 2 := mul_le_mul_of_nonneg_right h_card_le_hyp_260 (by positivity)
          _ ≤ E.Z ^ (κ + 3) := by rw [← pow_add]; exact pow_le_pow_right₀ val_fld_588 (by omega)
      have h_step_hyp_10872 : PolynomialRingsNs1660 E.w.toExt (E.Z ^ (κ + 3) * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z := by
        rcases Nat.eq_zero_or_pos (Fintype.card {i : μ // i ≠ i₀}) with h0 | hpos
        · have h1 := ArtinGaloisNs36.artin_galois_prop_lem_1436 (κ := 0) zero_le_one hR₀
          rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, ← h_step_hyp_21172 h0] at h1
          exact artin_galois_prop_lem_1478 h1 (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ val_fld_588))
            (inv_anti₀ (pow_pos val_fld_2864 2) (pow_le_pow_right₀ val_fld_5822 (by norm_num)))
        · refine artin_galois_prop_lem_1478 (h_step_hyp_54888 hpos) ?_ ?_
          · exact mul_le_mul_of_nonneg_right (le_trans h_card_le_hyp_260 (pow_le_pow_right₀ val_fld_588 (by omega)))
              (Real.sqrt_nonneg _)
          · have hc : (Fintype.card {i : μ // i ≠ i₀} : ℝ) ≤ E.sc.T := le_trans h_card_le_hyp_260 hZT
            have h3 : E.sc.T * (E.sc.T ^ 3)⁻¹ = (E.sc.T ^ 2)⁻¹ := by
              field_simp
            rw [← h3]
            exact mul_le_mul_of_nonneg_right hc (inv_nonneg.2 (pow_nonneg val_fld_2864.le 3))
      have h_step_hyp_12016 : MatrixLinearNs1134 (fun ω (j : {i : μ // i ≠ i₀}) => CombinatoricsGraphNs270 j.1 ω) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hB
      have hfz : ConvexMeasureConeNs2 (fun ω (j : {i : μ // i ≠ i₀}) => CombinatoricsGraphNs270 j.1 ω) z := by
        rw [h_step_hyp_5108]
        exact ArtinGaloisNs36.artin_galois_eq_lem_2052 h_step_hyp_12016 (fun j => E.ℛ.matrix_linear_exists_lem_470 (b j.1) (q j.1) (CombinatoricsGraphNs270 j.1)) (fun j => hy j.1)
          (fun j => hf j.1)
      have h_step_hyp_10432 : ConvexMeasureConeNs2 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => CombinatoricsGraphNs270 j.1 ω)) z :=
        hfz.mono (fun ω ω' h => congrArg Prod.snd h)
      have h_step_hyp_38258 : ConvexMeasureConeNs2 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => CombinatoricsGraphNs270 j.1 ω)) v :=
        core_arithmetic_eq_lem_15176.mono (fun ω ω' h => congrArg Prod.fst h)
      have core_arithmetic_exists_lem_630 := hS E (ok _ (by omega)) m (q i₀) (b i₀) (CombinatoricsGraphNs270 i₀)
        (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => CombinatoricsGraphNs270 j.1 ω)) z v (hb i₀) hC h_step_hyp_10432 h_step_hyp_38258 h_step_hyp_17190.1.1 h_le_hyp_13008 h_step_hyp_10872
      have h_card_ne_hyp_4 : (Fintype.card μ : ℝ) = Fintype.card {i : μ // i ≠ i₀} + 1 := by
        rw [hμ, h_card_le_hyp_198]; push_cast; ring
      rw [hsplit, h_card_ne_hyp_4]
      refine ⟨?_, fun _ => ?_, ?_⟩
      · calc norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (b i₀) (q i₀) (CombinatoricsGraphNs270 i₀) ⊞₂ z)
            ≤ norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (b i₀) (q i₀) (CombinatoricsGraphNs270 i₀)) + norm_integral_eq_of_measurable_lem z := artin_galois_le_lem_1096 _ _
          _ ≤ E.Z ^ 2 + Fintype.card {i : μ // i ≠ i₀} * E.Z ^ 2 :=
            add_le_add (hN E (ok _ (by omega)) m (q i₀) (b i₀) (CombinatoricsGraphNs270 i₀) (hb i₀) (h_step_hyp_61630 i₀)) h_step_hyp_50356
          _ = (Fintype.card {i : μ // i ≠ i₀} + 1) * E.Z ^ 2 := by ring
      · rcases Nat.eq_zero_or_pos (Fintype.card {i : μ // i ≠ i₀}) with h0 | hpos
        · rw [h_step_hyp_21172 h0, CoreArithmeticNs3666.convex_measure_eq_lem_2852, h0]
          simpa using hR₀
        · exact artin_galois_prop_lem_1478 (ArtinGaloisNs36.artin_galois_prop_lem_3118 hR₀ (h_step_hyp_54888 hpos)) (le_of_eq (by ring)) (le_of_eq (by ring))
      · calc _ ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef z) v + norm_integral_eq_of_measurable_lem v * (E.Z ^ (k + κ))⁻¹ := core_arithmetic_exists_lem_630
          _ ≤ Fintype.card {i : μ // i ≠ i₀} * (norm_integral_eq_of_measurable_lem v * (E.Z ^ (k + κ))⁻¹) + norm_integral_eq_of_measurable_lem v * (E.Z ^ (k + κ))⁻¹ := by
            linarith [h_step_hyp_17458]
          _ = (Fintype.card {i : μ // i ≠ i₀} + 1) * (norm_integral_eq_of_measurable_lem v * (E.Z ^ (k + κ))⁻¹) := by ring
  obtain ⟨-, -, hI⟩ := key _ ν rfl b q CombinatoricsGraphNs270 hν hb hU
  have h_eq_hyp_8556 : 0 ≤ norm_integral_eq_of_measurable_lem v * (E.Z ^ (k + κ))⁻¹ :=
    mul_nonneg (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 v) (inv_nonneg.2 (pow_nonneg h_diff_hyp.le _))
  calc _ ≤ Fintype.card ν * (norm_integral_eq_of_measurable_lem v * (E.Z ^ (k + κ))⁻¹) := hI
    _ ≤ E.Z ^ κ * (norm_integral_eq_of_measurable_lem v * (E.Z ^ (k + κ))⁻¹) := mul_le_mul_of_nonneg_right hν h_eq_hyp_8556
    _ = norm_integral_eq_of_measurable_lem v * (E.Z ^ k)⁻¹ := by
      have h1 := pow_pos h_diff_hyp κ
      have h2 := pow_pos h_diff_hyp k
      rw [pow_add]
      field_simp

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720

end
