module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs686
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_ne_lem_48 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → ConvexMeasureNs884 L)
    (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)) (matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 X)
    (ha : ∀ z, E.ArtinGaloisNs1154 m (a z) (q z)) (x : ι) :
    E.artinGaloisDef_332 a q X = E.ℛ.matrix_linear_exists_lem_470 (a x) (q x) (X x) ⊞₂
      E.artinGaloisDef_332 (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1) := by
  have h_step_hyp_38152 : ∀ z, MatrixLinearNs1134 (X z) := fun z => ((convex_measure_iff_lem_316 (E := X)).1 matrix_eq_zero_lem_168).1 z
  have hT : ∀ z, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a z) :=
    fun z => ⟨(ha z).1, (ha z).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (ha z).2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun z => E.ℛ.matrix_linear_exists_lem_470 (a z) (q z) (X z) with hy
  have hN : ∀ z, ConvexMeasureConeNs14 (y z) := fun z => E.ℛ.coreArithmeticDef_824 (X z) (hT z) (ha z).2.2.2.2 (h_step_hyp_38152 z)
  have hF : ∀ z, ConvexMeasureConeNs2 (X z) (y z) := fun z => E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (h_step_hyp_38152 z)
  let e : Option {z // z ≠ x} ≃ ι := Equiv.optionSubtypeNe x
  have h_step_hyp_48280 : MatrixLinearNs1134 (fun o (i : Option {z // z ≠ x}) => X (e i) o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 matrix_eq_zero_lem_168 (Equiv.piCongrLeft (fun z => convexMeasureDef_696 E.w.D (q z)) e).symm
  have h1 := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_2438 matrix_eq_zero_lem_168 y hN hF e
  have h2 := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_3760 h_step_hyp_48280 (y ∘ e) (fun i => hN (e i)) (fun i => hF (e i))
  unfold SchemesCurvesNs564.artinGaloisDef_332
  rw [← h1, h2]
  rfl

theorem card_le_lem_944 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) {Γ : Type} [Fintype Γ] (V : towerBound → Γ) (z : E.w.W.M.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) →
      MatrixLinearNs1134 (fun ω => ((fun i => X i ω), V ω)) → E.CoreArithmeticNs236 z → ConvexMeasureConeNs2 V z →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (E.S.zmodZmodDef z) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := SchemesCurvesNs564.ideal_exists_lem (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := SchemesCurvesNs564.card_le_lem_46 (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ν _ _ m a q _ X Γ _ V z hν h_step_hyp_23190 h_step_hyp_5732 hz hzV
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_max_right _ _)
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.prop_fld_1142
  have h_sqrt_le_hyp_14 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg h_diff_hyp.le κ
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  suffices H : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → ConvexMeasureNs884 L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X' : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a' i) (q' i)) →
      MatrixLinearNs1134 (fun ω => ((fun i => X' i ω), V ω)) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a' q' X')) (E.S.zmodZmodDef z) ≤ (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := H _ a q X le_rfl hν h_step_hyp_23190 h_step_hyp_5732
    have h2 : (Fintype.card ν : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hν hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ h_diff_hyp.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X' hc _ _ _
    have h0 : Fintype.card ν' = 0 := Nat.le_zero.mp hc
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp h0
    have hs : E.artinGaloisDef_332 a' q' X' = 0 := by
      unfold SchemesCurvesNs564.artinGaloisDef_332
      simp [core_arithmetic_prop_lem_1546]
    have hr : E.S.zmodZmodDef (0 : E.w.W.M.F) = 0 := by
      have h := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 (S := E.S) (0 : E.w.W.M.F)
      simp only [norm_integral_eq_of_measurable_lem, dist_self] at h
      exact dist_eq_zero.mp h
    rw [hs, hr, h0, Nat.cast_zero, zero_mul]
    simp only [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, dist_self]
    rw [dist_comm]
    norm_num
  | succ n ih =>
    intro ν' _ _ a' q' _ X' hc hν' hF hU
    rcases isEmpty_or_nonempty ν' with hem | coeff_ne_zero_of_val_lem
    · exact ih a' q' X' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF hU
    obtain ⟨x⟩ := coeff_ne_zero_of_val_lem
    have matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 X' := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun ω i => X' i ω) (E' := V) hU
    have h_eq_hyp_310 := artin_galois_ne_lem_48 E m a' q' X' matrix_eq_zero_lem_168 hF x
    let T' : towerBound → ∀ z : {z // z ≠ x}, convexMeasureDef_696 E.w.D (q' z.1) := fun ω z => X' z.1 ω
    have hP : MatrixLinearNs1134 (fun ω => (X' x ω, (T' ω, V ω))) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => convexMeasureDef_696 E.w.D (q' z)))
        (Equiv.refl Γ)).trans (Equiv.prodAssoc _ _ _))
    have hU' : MatrixLinearNs1134 (fun ω => ((fun z : {z // z ≠ x} => X' z.1 ω), V ω)) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := X' x) (E' := fun ω => (T' ω, V ω)) hP
    have hJs : E.IsArtinGaloisPropPred54 (fun z : {z // z ≠ x} => X' z.1) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := T') (E' := V) hU'
    have hXs : ∀ z : {z // z ≠ x}, MatrixLinearNs1134 (X' z.1) :=
      fun z => ((convex_measure_iff_lem_316 (E := fun z : {z // z ≠ x} => X' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have h_mem_hyp_962 := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1) (by omega) hcs
      (fun z => hF z.1) hU'
    have hT : ∀ z, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (hF z).2.2.2.1⟩
    have h_step_hyp_49276 : ConvexMeasureConeNs2 (fun ω => (T' ω, V ω))
        (E.artinGaloisDef_332 (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1)) :=
      (ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_2052 hJs _
        (fun z => E.ℛ.coreArithmeticDef_824 (X' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have h_step_hyp_43712 : ConvexMeasureConeNs2 (fun ω => (T' ω, V ω)) z := hzV.mono (fun o o' h => congrArg Prod.snd h)
    have htS : E.CoreArithmeticNs236 (E.artinGaloisDef_332 (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1)) := by
      have ht := hTS E h_step_hyp_29610 (μ := Empty) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X' z.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hcs
        (by simpa using h_sqrt_le_hyp_14) (fun z => hF z.1) hXs (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl)
        (fun j => j.elim)
      have h0 : ∀ u : Empty → E.w.W.M.F, core_arithmetic_prop_lem_1546 Finset.univ u = 0 := fun u => by simp [core_arithmetic_prop_lem_1546]
      simp only [one_smul, h0, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at ht
      exact ht
    have hs := hST E h_step_hyp_23638 m (q' x) (a' x) (X' x) (fun ω => (T' ω, V ω)) _ z (hF x) hP h_step_hyp_49276 h_step_hyp_43712 htS hz
    rw [h_eq_hyp_310]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs686

end
