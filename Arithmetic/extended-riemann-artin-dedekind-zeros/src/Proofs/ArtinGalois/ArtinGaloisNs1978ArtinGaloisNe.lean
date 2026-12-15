module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1978
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_ne_lem_144 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → ConvexMeasureNs884 L)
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

theorem log_card_le_lem_36 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (κ r : ℕ)
    (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) (hr : (r : ℝ) ≤ E.Z ^ 3) :
    Real.log (Fintype.card (ι → convexMeasureDef_696 E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hD : Nonempty E.w.D := E.w.ω.index_nonempty
  have hP2 : (2 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.two_le
  have h_eq_hyp_4996 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hP : (E.P : ℝ) ≤ E.Z := (le_self_pow₀ (by linarith) Fintype.card_ne_zero).trans h_eq_hyp_4996
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) hP2 _
    linarith
  have h_log_le_hyp_12 : Real.log E.P ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcard : (Fintype.card (ι → convexMeasureDef_696 E.w.D (E.P ^ r)) : ℝ) =
      ((E.P : ℝ) ^ r) ^ (Fintype.card E.w.D * Fintype.card ι) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_mul]
    push_cast
    ring
  rw [hcard, Real.log_pow, Real.log_pow]
  have h_log_le_hyp_998 : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have h_diff_hyp : 0 ≤ E.Z := by linarith
  calc ((Fintype.card E.w.D * Fintype.card ι : ℕ) : ℝ) * (r * Real.log E.P)
      = (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * ((r : ℝ) * Real.log E.P)) := by push_cast; ring
    _ ≤ E.Z ^ κ * (E.Z * (E.Z ^ 3 * E.Z)) := by
        gcongr
    _ = E.Z ^ (κ + 5) := by ring

theorem card_le_lem_190 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b : ι → ConvexMeasureNs884 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (E.P ^ r))
      (H : ∀ i, towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.ArtinGaloisNs1154 m (b i) (q i)) → (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      MatrixLinearNs1134 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 b q X)) (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω (i : ι) => D i ω))) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := SchemesCurvesNs564.ideal_exists_lem (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := SchemesCurvesNs564.card_le_lem_46 (L := L) (κ + 5)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r b q _ X D H hι hr hb _ _ hU
  haveI : E.w.W.IsDense := Ext.artin_galois_eq_lem_1964 E.w.toExt
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_max_right _ _)
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  have h0 : ∀ u : Empty → E.w.W.M.F, core_arithmetic_prop_lem_1546 Finset.univ u = 0 := fun u => by simp [core_arithmetic_prop_lem_1546]
  have h_step_hyp_17126 : E.S.zmodZmodDef (0 : E.w.W.M.F) = 0 := by
    have h := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 (S := E.S) (0 : E.w.W.M.F)
    simp only [norm_integral_eq_of_measurable_lem, dist_self] at h
    exact dist_eq_zero.mp h
  set prop_fld_668 : towerBound → (ι → convexMeasureDef_696 E.w.D (E.P ^ r)) × (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with h_le_hyp_12488
  obtain ⟨-, h_step_hyp_20882, -⟩ := convex_measure_iff_lem_102.1 hU
  obtain ⟨h_step_hyp_36800, -, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_20882
  set MatrixLinearNs1232 := IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω (i : ι) => D i ω) with h_finite_hyp_38
  have h_step_hyp_1596 : ConvexMeasureConeNs2 prop_fld_668 MatrixLinearNs1232 := (convex_measure_eq_lem_6708 h_step_hyp_36800.1).mono (fun o o' h => congrArg Prod.fst h)
  have h_step_hyp_16334 : E.CoreArithmeticNs236 MatrixLinearNs1232 := by
    have ht := hTS E h_step_hyp_29610 (ν := Empty) (μ := Unit) m (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
      (fun _ => ι → convexMeasureDef_696 E.w.D (E.P ^ r)) (fun _ ω i => D i ω) (fun _ => 0) (fun _ => 1)
      (by simp; positivity) (by simp; exact one_le_pow₀ val_fld_588) (fun j => j.elim) (fun j => j.elim)
      (fun _ => h_step_hyp_36800) (fun _ => log_card_le_lem_36 E κ r hι hr) (fun j => j.elim) (fun _ => le_rfl)
    simp only [one_smul, h0, CoreArithmeticNs3666.convex_measure_eq_lem_2438, MatrixLinearNs370.card_eq_lem_654, Finset.card_univ, Fintype.card_unit,
      Nat.cast_one] at ht
    rw [h_finite_hyp_38]
    exact ht
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → ConvexMeasureNs884 L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a' i) (q' i)) →
      MatrixLinearNs1134 (fun ω => ((fun i => X'' i ω), prop_fld_668 ω)) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a' q' X'')) (E.S.zmodZmodDef MatrixLinearNs1232) ≤ (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ b q X le_rfl hι hb hU
    have h2 : (Fintype.card ι : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hι hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ h_diff_hyp.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X'' hcd _ _ _
    have hc0 : Fintype.card ν' = 0 := Nat.le_zero.mp hcd
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp hc0
    have hs : E.artinGaloisDef_332 a' q' X'' = 0 := by
      unfold SchemesCurvesNs564.artinGaloisDef_332
      simp [core_arithmetic_prop_lem_1546]
    rw [hs, h_step_hyp_17126, hc0, Nat.cast_zero, zero_mul]
    simp only [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, dist_self]
    rw [dist_comm]
    norm_num
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF h_ideal_norm_ideal_hyp_2
    rcases isEmpty_or_nonempty ν' with hem | coeff_ne_zero_of_val_lem
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF h_ideal_norm_ideal_hyp_2
    obtain ⟨x⟩ := coeff_ne_zero_of_val_lem
    have matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 X'' := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun ω i => X'' i ω) (E' := prop_fld_668) h_ideal_norm_ideal_hyp_2
    have h_eq_hyp_310 := artin_galois_ne_lem_144 E m a' q' X'' matrix_eq_zero_lem_168 hF x
    let T' : towerBound → (∀ z : {z // z ≠ x}, convexMeasureDef_696 E.w.D (q' z.1)) × _ := fun ω => ((fun z => X'' z.1 ω), prop_fld_668 ω)
    have hP : MatrixLinearNs1134 (fun ω => (X'' x ω, T' ω)) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_ideal_norm_ideal_hyp_2 ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => convexMeasureDef_696 E.w.D (q' z)))
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
    have polynomial_rings_le_lem_644 : MatrixLinearNs1134 (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), prop_fld_668 ω)) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := X'' x) (E' := T') hP
    have hJs : E.IsArtinGaloisPropPred54 (fun z : {z // z ≠ x} => X'' z.1) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun ω (z : {z // z ≠ x}) => X'' z.1 ω) (E' := prop_fld_668) polynomial_rings_le_lem_644
    have hXs : ∀ z : {z // z ≠ x}, MatrixLinearNs1134 (X'' z.1) :=
      fun z => ((convex_measure_iff_lem_316 (E := fun z : {z // z ≠ x} => X'' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have h_mem_hyp_962 := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) (by omega) hcs
      (fun z => hF z.1) polynomial_rings_le_lem_644
    have hT : ∀ z, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (hF z).2.2.2.1⟩
    set IsCombinatoricsGraphLtPred14 := E.artinGaloisDef_332 (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) with h_prod_mem_hyp_4
    have h_step_hyp_49276 : ConvexMeasureConeNs2 T' IsCombinatoricsGraphLtPred14 :=
      (ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_2052 hJs _
        (fun z => E.ℛ.coreArithmeticDef_824 (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have h_step_hyp_23296 : ConvexMeasureConeNs2 T' MatrixLinearNs1232 := h_step_hyp_1596.mono (fun o o' h => congrArg Prod.snd h)
    have h_step_hyp_18114 : E.CoreArithmeticNs236 IsCombinatoricsGraphLtPred14 := by
      have ht := hTS E h_step_hyp_29610 (μ := Empty) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X'' z.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0)
        (hcs.trans (pow_le_pow_right₀ val_fld_588 (by omega))) (by simp; positivity)
        (fun z => hF z.1) hXs (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      simp only [one_smul, h0, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at ht
      rw [h_prod_mem_hyp_4]
      unfold SchemesCurvesNs564.artinGaloisDef_332
      exact ht
    have hs := hST E h_step_hyp_23638 m (q' x) (a' x) (X'' x) T' IsCombinatoricsGraphLtPred14 MatrixLinearNs1232 (hF x) hP h_step_hyp_49276 h_step_hyp_23296 h_step_hyp_18114 h_step_hyp_16334
    rw [h_eq_hyp_310]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1978

end
