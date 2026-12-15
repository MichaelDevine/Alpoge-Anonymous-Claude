module

public import Proofs.ArtinGalois.ArtinGaloisNs3140MatrixLinearNs708
public import Proofs.ConvexMeasure.ConvexMeasureNs288DisjointLe12
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_68 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x y : X) : tensorLiouvilleDef_126 x y = tensorLiouvilleDef_126 y x := by
  unfold tensorLiouvilleDef_126
  rw [dist_comm]
  ring

theorem artin_galois_eq_zero_lem_384 (E : SchemesCurvesNs564 L) : E.IsSubmoduleIffPred 0 = 0 := by
  funext τ k μ
  simp [SchemesCurvesNs564.IsSubmoduleIffPred]

theorem artin_galois_prop_lem_1162 (E : SchemesCurvesNs564 L) {m r i : ℕ} {G : ℕ → ArtinGaloisNs950 L} (hG : E.CoreArithmeticNs114 m r G) (hi : i ≤ r) :
    E.Chain2 m i (G i) :=
  ⟨G, ⟨hG.1, fun j hj => hG.2.1 j (lt_of_lt_of_le hj hi), fun j hj => hG.2.2 j (le_trans hj hi)⟩, rfl⟩

theorem artin_galois_ne_lem_44 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → ConvexMeasureNs884 L)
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

theorem card_le_lem_450 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) →
      (∀ i, MatrixLinearNs1134 (X i)) → E.CoreArithmeticNs236 (E.artinGaloisDef_332 a q X) := by
  intro κ
  obtain ⟨c, h⟩ := SchemesCurvesNs564.card_le_lem_46 (L := L) κ
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m a q _ X hν ha hX
  have IsConvexMeasureExistsPred82 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (le_trans (by norm_num) E.prop_fld_1142) κ
  have ht := h E hE (μ := Empty) m a q X (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hν
    (by simpa using IsConvexMeasureExistsPred82) ha hX (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
  have h0 : ∀ u : Empty → E.w.W.M.F, core_arithmetic_prop_lem_1546 Finset.univ u = 0 := fun u => by simp [core_arithmetic_prop_lem_1546]
  simp only [one_smul, h0, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at ht
  exact ht

theorem card_eq_zero_lem_30 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → ArtinGaloisNs950 L) (t : ι → ℕ × ℕ)
      (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)) (x : ι),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → MatrixLinearNs708 E m r₁ r₂ F F' → WittSubspaceNs360 E m r₁ r₂ t q → E.IsArtinGaloisPropPred54 X →
      ((t x).1 = 0 ∨ (t x).2 = 0) →
      E.artinGaloisDef_130 F F' t q X ≤
        E.artinGaloisDef_130 F F' (fun z : {z // z ≠ x} => t z.1) (fun z => q z.1) (fun z => X z.1) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h_step_hyp_15028⟩ := SchemesCurvesNs564.ideal_exists_lem (L := L) k
  obtain ⟨c₂, h_step_hyp_62602⟩ := card_le_lem_450 (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q _ X x hcard hS hP matrix_eq_zero_lem_168 hx
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_max_right _ _)
  have h_eq_hyp_5914 : ∀ {G : ℕ → ArtinGaloisNs950 L} {r i : ℕ}, E.CoreArithmeticNs114 m r G → i ≤ r → ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (G i)) (q z) :=
    fun hG hi z => ⟨hS.1, hS.2.2.1, hS.2.1, ConvexMeasureNs288.convex_measure_eq_lem_7096 E (artin_galois_prop_lem_1162 E hG hi), hP.2.2 z⟩
  have ha : ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F (t z).1)) (q z) := fun z => h_eq_hyp_5914 hS.2.2.2.2.1 (hP.1 z).1 z
  have hb : ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F' (t z).2)) (q z) := fun z => h_eq_hyp_5914 hS.2.2.2.2.2.1 (hP.1 z).2 z
  let T' : towerBound → ∀ z : {z // z ≠ x}, convexMeasureDef_696 E.w.D (q z.1) := fun ω z => X z.1 ω
  have h_step_hyp_16184 : MatrixLinearNs1134 (fun ω => (X x ω, T' ω)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 matrix_eq_zero_lem_168 (Equiv.piSplitAt x (fun z => convexMeasureDef_696 E.w.D (q z)))
  have hJs : E.IsArtinGaloisPropPred54 (fun z : {z // z ≠ x} => X z.1) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := X x) (E' := T') h_step_hyp_16184
  have hXs : ∀ z : {z // z ≠ x}, MatrixLinearNs1134 (X z.1) :=
    fun z => ((convex_measure_iff_lem_316 (E := fun z : {z // z ≠ x} => X z.1)).1 hJs).1 z
  have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hcard
  have hfix : ∀ a : ι → ConvexMeasureNs884 L, (∀ z, E.ArtinGaloisNs1154 m (a z) (q z)) →
      ConvexMeasureConeNs2 T' (E.artinGaloisDef_332 (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1)) := fun a ha' =>
    ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_2052 hJs _
      (fun z => E.ℛ.coreArithmeticDef_824 (X z.1) ⟨(ha' z.1).1, (ha' z.1).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (ha' z.1).2.2.2.1⟩
        (ha' z.1).2.2.2.2 (hXs z))
      (fun z => E.ℛ.fix (X z.1) ⟨(ha' z.1).1, (ha' z.1).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (ha' z.1).2.2.2.1⟩
        (ha' z.1).2.2.2.2 (hXs z))
  have core_arithmetic_eq_lem_3266 : ∀ a : ι → ConvexMeasureNs884 L, (∀ z, E.ArtinGaloisNs1154 m (a z) (q z)) →
      E.CoreArithmeticNs236 (E.artinGaloisDef_332 (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1)) :=
    fun a ha' => h_step_hyp_62602 E h_step_hyp_29610 m _ _ _ hcs (fun z => ha' z.1) hXs
  let a₁ : ι → ConvexMeasureNs884 L := fun z => E.IsSubmoduleIffPred (F (t z).1)
  let b₁ : ι → ConvexMeasureNs884 L := fun z => E.IsSubmoduleIffPred (F' (t z).2)
  unfold SchemesCurvesNs564.artinGaloisDef_130
  rw [artin_galois_ne_lem_44 E m a₁ q X matrix_eq_zero_lem_168 ha x, artin_galois_ne_lem_44 E m b₁ q X matrix_eq_zero_lem_168 hb x]
  rcases hx with h1 | h2
  · have h0 : E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F (t x).1)) (q x) (X x) = 0 := by
      rw [h1, hS.2.2.2.2.1.1, artin_galois_eq_zero_lem_384, E.ℛ.zero]
    rw [h0, CoreArithmeticNs3666.convex_measure_eq_lem_2438, artin_galois_eq_zero_lem_68]
    refine (h_step_hyp_15028 E h_step_hyp_23638 m (q x) (E.IsSubmoduleIffPred (F' (t x).2)) (X x) T' _ _ (hb x) h_step_hyp_16184 (hfix b₁ hb) (hfix a₁ ha)
      (core_arithmetic_eq_lem_3266 b₁ hb) (core_arithmetic_eq_lem_3266 a₁ ha)).trans (le_of_eq ?_)
    rw [artin_galois_eq_zero_lem_68]
  · have h0 : E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F' (t x).2)) (q x) (X x) = 0 := by
      rw [h2, hS.2.2.2.2.2.1.1, artin_galois_eq_zero_lem_384, E.ℛ.zero]
    rw [h0, CoreArithmeticNs3666.convex_measure_eq_lem_2438]
    exact h_step_hyp_15028 E h_step_hyp_23638 m (q x) (E.IsSubmoduleIffPred (F (t x).1)) (X x) T' _ _ (ha x) h_step_hyp_16184 (hfix a₁ ha) (hfix b₁ hb)
      (core_arithmetic_eq_lem_3266 a₁ ha) (core_arithmetic_eq_lem_3266 b₁ hb)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140

end
