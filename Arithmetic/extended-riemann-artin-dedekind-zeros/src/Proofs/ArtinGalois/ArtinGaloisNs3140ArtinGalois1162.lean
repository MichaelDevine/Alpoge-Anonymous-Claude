module

public import Proofs.ArtinGalois.ArtinGaloisNs3140MatrixLinearNs708
public import Proofs.ArtinGalois.ArtinGaloisNs720ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs288DisjointLe12
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1960

theorem artin_galois_prop_lem_1162 (E : SchemesCurvesNs564 L) {m r i : ℕ} {G : ℕ → ArtinGaloisNs950 L} (hG : E.CoreArithmeticNs114 m r G) (hi : i ≤ r) :
    E.Chain2 m i (G i) :=
  ⟨G, ⟨hG.1, fun j hj => hG.2.1 j (by omega), fun j hj => hG.2.2 j (by omega)⟩, rfl⟩

theorem artin_galois_prop_lem_1480 (E : SchemesCurvesNs564 L) {m r i q : ℕ} {G : ℕ → ArtinGaloisNs950 L} (hm : 1 ≤ m) (hmn : m ≤ E.sc.n)
    (h_mem_hyp_2948 : (m : ℝ) ≤ E.Z) (hG : E.CoreArithmeticNs114 m r G) (hi : i ≤ r) (hq : ConvexMeasureNs1540 E.w E.sc m q) :
    E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (G i)) q :=
  ⟨hm, hmn, h_mem_hyp_2948, ConvexMeasureNs288.convex_measure_eq_lem_7096 E (artin_galois_prop_lem_1162 E hG hi), hq⟩

end ArtinGaloisNs1960

theorem bound (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r₁ r₂ : ℕ) (F F' : ℕ → ArtinGaloisNs950 L), MatrixLinearNs708 E m r₁ r₂ F F' → ∃ C : ℝ,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)]
        (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → WittSubspaceNs360 E m r₁ r₂ t q → E.IsArtinGaloisPropPred54 X →
        E.artinGaloisDef_130 F F' t q X ≤ C := by
  intro κ
  obtain ⟨c, hc⟩ := ArtinGaloisNs720.card_le_lem_780 (L := L)
  refine ⟨c, fun E hE m r₁ r₂ F F' hS => ⟨(E.Z ^ κ * |E.Z * E.sc.T|) * (E.Z ^ κ * |E.Z * E.sc.T|), ?_⟩⟩
  intro ι _ _ t q _ X hcard hP hX
  have h_step_hyp_22070 : ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F (t z).1)) (q z) := fun z =>
    ArtinGaloisNs1960.artin_galois_prop_lem_1480 E hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.2.1 (hP.1 z).1 (hP.2.2 z)
  have h_step_hyp_58886 : ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F' (t z).2)) (q z) := fun z =>
    ArtinGaloisNs1960.artin_galois_prop_lem_1480 E hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.2.2.1 (hP.1 z).2 (hP.2.2 z)
  have h1 := hc E hE m (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X h_step_hyp_22070 hX
  have h2 := hc E hE m (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X h_step_hyp_58886 hX
  have h_lt_hyp_1880 : (0 : ℝ) ≤ E.Z ^ κ := (Nat.cast_nonneg _).trans hcard
  have hB : (Fintype.card ι : ℝ) * (E.Z * E.sc.T) ≤ E.Z ^ κ * |E.Z * E.sc.T| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hcard (abs_nonneg _))
  unfold SchemesCurvesNs564.artinGaloisDef_130
  calc tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X))
        (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X))
      ≤ |tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X))
          (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X))| := le_abs_self _
    _ ≤ norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)) *
          norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X)) := abs_le_lem_606 _ _
    _ ≤ (E.Z ^ κ * |E.Z * E.sc.T|) * (E.Z ^ κ * |E.Z * E.sc.T|) :=
        mul_le_mul (h1.trans hB) (h2.trans hB) (by unfold norm_integral_eq_of_measurable_lem; exact dist_nonneg) (mul_nonneg h_lt_hyp_1880 (abs_nonneg _))

theorem artin_galois_eq_zero_lem_66 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [IsEmpty ι] (F F' : ℕ → ArtinGaloisNs950 L)
    (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)) :
    E.artinGaloisDef_130 F F' t q X = 0 := by
  have hu : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty
  have h0 : ∀ a : ι → ConvexMeasureNs884 L, norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) = 0 := fun a => by
    rw [ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544]
    simp [SchemesCurvesNs564.artinGaloisDef_332, hu, core_arithmetic_prop_lem_1546, norm_integral_eq_of_measurable_lem]
  unfold SchemesCurvesNs564.artinGaloisDef_130
  have h := abs_le_lem_606 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X))
    (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X))
  rw [h0, h0, zero_mul] at h
  exact abs_nonpos_iff.mp h

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140

end
