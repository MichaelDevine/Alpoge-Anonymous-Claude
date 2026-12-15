module

public import Proofs.ArtinGalois.CoreArithmeticNs1014ArtinGaloisLt
public import Proofs.ArtinGalois.ConvexMeasureNs1312ArtinGaloisLe
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.CoreArithmeticNs1014
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L}

private theorem artin_galois_prop_lem_220 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    ConvexMeasurePermNs E.w.toExt E.sc.T F.B := by
  obtain ⟨c, hc⟩ := card_le_lem_46 (L := L) 0
  refine ⟨c, fun E hE F => ?_⟩
  have hu0 := F.X.matrix_linear_eq_of_zmod_lem_106 0 (Nat.zero_le _)
  have hu1 : MatrixLinearNs1134 fun ω => ((fun i : Fin (F.S.r + 1 - 0) => F.X.X (0 + (i : ℕ)) ω), F.X.U ω) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := fun ω (i : Fin 0) => F.X.X' (i : ℕ) ω) hu0
  have hu2 : MatrixLinearNs1134 fun ω (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)) ω :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := F.X.U) hu1
  have hu3 := (convex_measure_iff_lem_316
    (E := fun (i : Fin (F.S.r + 1 - 0)) ω => F.X.X (0 + (i : ℕ)) ω)).1 hu2 |>.1 ⟨0, by omega⟩
  have h_step_hyp_61424 : MatrixLinearNs1134 (F.X.X 0) := by simpa using hu3
  have h := hc E hE (ν := Unit) (μ := Fin 0) F.m (fun _ => E.convex_measure_ne_zero_lem_166 F.v) (fun _ => F.S.N 0)
    (fun _ => F.X.X 0) (fun _ => Unit) (fun _ _ => ()) (fun _ => 1) (fun _ => 0)
    (by simp) (by simp) (fun _ => F.artin_galois_le_lem_3760) (fun _ => h_step_hyp_61424) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ => le_refl _) (fun _ => zero_le_one)
  simpa [core_arithmetic_prop_lem_1546, ArtinGaloisNs662.B] using h.1

theorem small (hH : Quantitative.IsExpGaloisExistsPred L) : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    ConvexMeasurePermNs E.w.toExt E.sc.T F.B ∧ ∀ j < F.S.r, ConvexMeasurePermNs E.w.toExt E.sc.T (wt F j) := by
  obtain ⟨c₁, h₁⟩ := artin_galois_prop_lem_220 (L := L)
  obtain ⟨c₂, h₂⟩ := ConvexMeasureNs1312.artin_galois_lt_lem_10 hH
  exact ⟨max c₁ c₂, fun E hE F =>
    ⟨h₁ E (hE.mono (le_max_left _ _)) F, h₂ E (hE.mono (le_max_right _ _)) F⟩⟩

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.CoreArithmeticNs1014

end
