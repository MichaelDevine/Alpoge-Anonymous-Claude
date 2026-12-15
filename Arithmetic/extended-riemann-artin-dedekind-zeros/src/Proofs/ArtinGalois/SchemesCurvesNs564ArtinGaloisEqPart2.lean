module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs802

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem artin_galois_eq_lem_7372 (t : ℝ≥0) (l : List X) :
    t • l.foldr (· ⊞₂ ·) 0 = (l.map (t • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show t • (0 : X) = 0
    rw [← CoreArithmeticNs3666.zero_smul' (0 : X), smul_smul, mul_zero]
  | cons x l ih => rw [List.foldr_cons, List.map_cons, List.foldr_cons, convex_measure_eq_lem_5054, ih]

theorem artin_galois_eq_lem_8328 {σ : Type} (t : ℝ≥0) (s : Finset σ) (u : σ → X) :
    t • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun i => t • u i := by
  unfold core_arithmetic_prop_lem_1546
  rw [artin_galois_eq_lem_7372, List.map_map]
  rfl

theorem abs_eq_zero_lem_450 (l : List X) (h : ∀ x ∈ l, x = 0) : l.foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, h x (by simp), ih fun y hy => h y (by simp [hy]), convex_measure_eq_lem_2438]

theorem abelian_heights_mem_lem_74 {σ : Type} (u : σ → X) (a : σ) (l : List σ) (hl : l.Nodup) (ha : a ∈ l)
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) : (l.map u).foldr (· ⊞₂ ·) 0 = u a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.map_cons, List.foldr_cons]
    rw [List.nodup_cons] at hl
    by_cases hx : x = a
    · subst hx
      rw [abs_eq_zero_lem_450 _ fun y hy => ?_, convex_measure_eq_lem_2852]
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hu i (by simp [hi]) fun h => hl.1 (h ▸ hi)
    · rw [hu x (by simp) hx, convex_measure_eq_lem_2438]
      exact ih hl.2 ((List.mem_cons.1 ha).resolve_left (Ne.symm hx)) fun i hi => hu i (by simp [hi])

end ArtinGaloisNs802

namespace ArtinGaloisNs3050

variable {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050)

def CoreArithmeticNs1612 (w : Fin F.M → ℝ≥0) : E.w.W.M.F := core_arithmetic_prop_lem_1546 Finset.univ fun j => w j • F.coreArithmeticDef_926 j

theorem artin_galois_eq_lem_10104 : F.CoreArithmeticNs1612 1 = F.C := by
  unfold CoreArithmeticNs1612 C
  exact convex_measure_eq_lem_5068 fun j _ => by rw [Pi.one_apply, one_smul]

theorem artin_galois_eq_lem_3200 : F.CoreArithmeticNs1612 (fun _ => (F.M : ℝ≥0)⁻¹) = F.CoreArithmeticNs782 := by
  unfold CoreArithmeticNs1612 CoreArithmeticNs782 C
  rw [ArtinGaloisNs802.artin_galois_eq_lem_8328]

theorem artin_galois_eq_lem_7368 (j : Fin F.M) : F.CoreArithmeticNs1612 (Pi.single j 1) = F.coreArithmeticDef_926 j := by
  unfold CoreArithmeticNs1612
  unfold core_arithmetic_prop_lem_1546
  refine (ArtinGaloisNs802.abelian_heights_mem_lem_74 _ j _ (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ _))
    fun i _ hi => ?_).trans ?_
  · rw [Pi.single_eq_of_ne hi, CoreArithmeticNs3666.zero_smul']
  · rw [Pi.single_eq_same, one_smul]

theorem artin_galois_eq_lem_10480 (t : ℝ≥0) (w : Fin F.M → ℝ≥0) : t • F.CoreArithmeticNs1612 w = F.CoreArithmeticNs1612 (t • w) := by
  unfold CoreArithmeticNs1612
  rw [ArtinGaloisNs802.artin_galois_eq_lem_8328]
  exact convex_measure_eq_lem_5068 fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

end ArtinGaloisNs3050

end ArtinDedekindLSeries.SchemesCurvesNs564

end
