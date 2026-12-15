module

public import Proofs.ArtinGalois.ArtinGaloisNs1214CoreArithmetic1216

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L}

abbrev Spec (k r : ℕ) : Type := Fin k ⊕ Fin (r - k - 1)

def nat_deg_exists_lem_2 (k r : ℕ) : Option (Spec k r ⊕ Unit) → ℕ
  | none => k
  | some (.inr _) => k + 1
  | some (.inl (.inl i)) => i
  | some (.inl (.inr i)) => k + (i + 2)

def artinGaloisDef_864 (F : E.ArtinGaloisNs662) (k j : ℕ) : towerBound → convexMeasureDef_696 E.w.D (F.S.N j) :=
  if j < k then F.X.X' j else F.X.X j

abbrev ArtinGaloisStruct514 (F : E.ArtinGaloisNs662) (k : ℕ) : Type :=
  ((i : Fin k) → convexMeasureDef_696 E.w.D (F.S.N i)) × ((i : Fin (F.S.r - k - 1)) → convexMeasureDef_696 E.w.D (F.S.N (k + (i + 2))))

def T₀ (F : E.ArtinGaloisNs662) (k : ℕ) : towerBound → ArtinGaloisStruct514 F k :=
  fun ω => ((fun i => F.X.X' i ω), fun i => F.X.X (k + (i + 2)) ω)

def AlgebraicNumbers (F : E.ArtinGaloisNs662) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : ℕ := F.S.N (nat_deg_exists_lem_2 k F.S.r (some γ))

instance h_step_hyp_10026 (F : E.ArtinGaloisNs662) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : NeZero (AlgebraicNumbers F k γ) := by
  unfold AlgebraicNumbers; infer_instance

def combinatoricsGraphDef_338 (F : E.ArtinGaloisNs662) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : towerBound → convexMeasureDef_696 E.w.D (AlgebraicNumbers F k γ) :=
  artinGaloisDef_864 F k (nat_deg_exists_lem_2 k F.S.r (some γ))

def matrix_linear_le_lem_32 (F : E.ArtinGaloisNs662) (k : ℕ) : Option (Spec k F.S.r ⊕ Unit) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun p => F.e (nat_deg_exists_lem_2 k F.S.r p.1) p.2

def IsExpLePred12 (E : SchemesCurvesNs564 L) (i : ℕ) : ℝ := E.g.β * Real.exp ((((i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η)

theorem core_arithmetic_le_lem_4280 (F : E.ArtinGaloisNs662) {k : ℕ} (hk : k < F.r) (α : Option (Spec k F.S.r ⊕ Unit)) :
    nat_deg_exists_lem_2 k F.S.r α ≤ F.r := by
  have hr := F.r_eq
  rcases α with _ | ((i | i) | u)
  · exact hk.le
  · have := i.isLt; simp only [nat_deg_exists_lem_2]; omega
  · have := i.isLt; simp only [nat_deg_exists_lem_2]; omega
  · simp only [nat_deg_exists_lem_2]; omega

theorem artin_galois_eq_lem_7946 (F : E.ArtinGaloisNs662) (k : ℕ) : artinGaloisDef_864 F k k = F.X.X k := by
  simp [artinGaloisDef_864]

theorem artin_galois_eq_lem_2110 (F : E.ArtinGaloisNs662) (k : ℕ) : artinGaloisDef_864 F (k + 1) k = F.X.X' k := by
  simp [artinGaloisDef_864]

theorem artin_galois_eq_lem_9040 (F : E.ArtinGaloisNs662) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) :
    artinGaloisDef_864 F (k + 1) (nat_deg_exists_lem_2 k F.S.r (some γ)) = artinGaloisDef_864 F k (nat_deg_exists_lem_2 k F.S.r (some γ)) := by
  rcases γ with (i | i) | u
  · have h1 : (i : ℕ) < k := i.isLt
    have h2 : (i : ℕ) < k + 1 := by omega
    simp only [nat_deg_exists_lem_2, artinGaloisDef_864, h1, h2, if_true]
  · have h1 : ¬ k + ((i : ℕ) + 2) < k := by omega
    have h2 : ¬ k + ((i : ℕ) + 2) < k + 1 := by omega
    simp only [nat_deg_exists_lem_2, artinGaloisDef_864, h1, h2, if_false]
  · have h1 : ¬ k + 1 < k := by omega
    have h2 : ¬ k + 1 < k + 1 := by omega
    simp only [nat_deg_exists_lem_2, artinGaloisDef_864, h1, h2, if_false]

theorem artin_galois_lt_lem_194 (F : E.ArtinGaloisNs662) (k : ℕ) : combinatoricsGraphDef_338 F k (.inr ()) = F.X.X (k + 1) := by
  have h1 : ¬ k + 1 < k := by omega
  simp only [combinatoricsGraphDef_338, nat_deg_exists_lem_2, artinGaloisDef_864, h1, if_false] <;> rfl

theorem artin_galois_lt_lem_746 (F : E.ArtinGaloisNs662) (k : ℕ) (i : Fin k) : combinatoricsGraphDef_338 F k (.inl (.inl i)) = F.X.X' i := by
  have h1 : (i : ℕ) < k := i.isLt
  simp only [combinatoricsGraphDef_338, nat_deg_exists_lem_2, artinGaloisDef_864, h1, if_true] <;> rfl

theorem artin_galois_eq_lem_5114 (F : E.ArtinGaloisNs662) (k : ℕ) (i : Fin (F.S.r - k - 1)) :
    combinatoricsGraphDef_338 F k (.inl (.inr i)) = F.X.X (k + ((i : ℕ) + 2)) := by
  have h1 : ¬ k + ((i : ℕ) + 2) < k := by omega
  simp only [combinatoricsGraphDef_338, nat_deg_exists_lem_2, artinGaloisDef_864, h1, if_false] <;> rfl

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776

end
