import Proofs.ArtinGalois.SchemesCurvesNs640ArtinGalois688Part2

noncomputable section

open Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.SchemesCurvesNs640.CoreArithmeticNs3794

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ArtinGaloisNs80 k K} (G : CoreArithmeticNs3794 Y)

def index : Fin (Y.M + 1) × Fin (G.R + 1) ≃ Fin (G.convexMeasureDef_26.M + 1) := G.artinGaloisDef_52

abbrev polynomialRingsDef_72 (j : Fin (G.convexMeasureDef_26.M + 1)) : Fin (Y.M + 1) := (G.index.symm j).1

abbrev coreArithmeticDef_208 (j : Fin (G.convexMeasureDef_26.M + 1)) : Fin (G.R + 1) := (G.index.symm j).2

@[simp]
theorem core_arithmetic_eq_lem_21556 (p : Fin (Y.M + 1) × Fin (G.R + 1)) : G.polynomialRingsDef_72 (G.index p) = p.1 := by
  simp [polynomialRingsDef_72]

@[simp]
theorem core_arithmetic_eq_zero_lem_976 (p : Fin (Y.M + 1) × Fin (G.R + 1)) : G.coreArithmeticDef_208 (G.index p) = p.2 := by
  simp [coreArithmeticDef_208]

theorem core_arithmetic_eq_zero_lem_588 : G.index (0, 0) = 0 := G.artin_galois_eq_zero_lem_976

theorem core_arithmetic_le_lem_1126 (j : Fin (G.convexMeasureDef_26.M + 1)) : Y.artin_galois_eq_lem_7100 (G.polynomialRingsDef_72 j) ≤ G.convexMeasureDef_26.artin_galois_eq_lem_7100 j := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  simp only [core_arithmetic_eq_lem_21556]
  exact G.artin_galois_le_lem_702 p.1 p.2

theorem core_arithmetic_mem_lem_460 (j : Fin (G.convexMeasureDef_26.M + 1)) (m : Fin (G.R + 1)) :
    G.g m / G.g (G.coreArithmeticDef_208 j) ∈ G.convexMeasureDef_26.artin_galois_eq_lem_7100 j := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  simp only [core_arithmetic_eq_zero_lem_976]
  exact G.polynomial_rings_mem_of_val_lem_8 p.1 p.2 m

theorem core_arithmetic_eq_lem_9238 (j j' : Fin (G.convexMeasureDef_26.M + 1)) :
    G.convexMeasureDef_26.x j' / G.convexMeasureDef_26.x j =
      Y.x (G.polynomialRingsDef_72 j') / Y.x (G.polynomialRingsDef_72 j) * (G.g (G.coreArithmeticDef_208 j') / G.g (G.coreArithmeticDef_208 j)) := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  obtain ⟨p', rfl⟩ := G.index.surjective j'
  simp only [core_arithmetic_eq_lem_21556, core_arithmetic_eq_zero_lem_976]
  exact G.artin_galois_eq_lem_9960 p.1 p'.1 p.2 p'.2

theorem core_arithmetic_mem_lem_54 (j : Fin (G.convexMeasureDef_26.M + 1)) :
    ∀ y ∈ G.convexMeasureDef_26.artin_galois_eq_lem_7100 j,
      y ∈ Algebra.adjoin (Y.artin_galois_eq_lem_7100 (G.polynomialRingsDef_72 j))
        (Set.range fun m => G.g m / G.g (G.coreArithmeticDef_208 j)) := by
  set S := Algebra.adjoin (Y.artin_galois_eq_lem_7100 (G.polynomialRingsDef_72 j)) (Set.range fun m => G.g m / G.g (G.coreArithmeticDef_208 j))
  have hgen : ∀ j', G.convexMeasureDef_26.x j' / G.convexMeasureDef_26.x j ∈ S := by
    intro j'
    rw [core_arithmetic_eq_lem_9238]
    have h1 : G.g (G.coreArithmeticDef_208 j') / G.g (G.coreArithmeticDef_208 j) ∈ S := Algebra.subset_adjoin ⟨G.coreArithmeticDef_208 j', rfl⟩
    have hm : Y.x (G.polynomialRingsDef_72 j') / Y.x (G.polynomialRingsDef_72 j) ∈ Y.artin_galois_eq_lem_7100 (G.polynomialRingsDef_72 j) :=
      Algebra.subset_adjoin ⟨G.polynomialRingsDef_72 j', rfl⟩
    have h2 : Y.x (G.polynomialRingsDef_72 j') / Y.x (G.polynomialRingsDef_72 j) ∈ S :=
      S.algebraMap_mem (⟨_, hm⟩ : Y.artin_galois_eq_lem_7100 (G.polynomialRingsDef_72 j))
    exact S.mul_mem h2 h1
  have hle : G.convexMeasureDef_26.artin_galois_eq_lem_7100 j ≤ S.restrictScalars k :=
    Algebra.adjoin_le (by rintro _ ⟨j', rfl⟩; exact hgen j')
  exact fun y hy => hle hy

end Arithmetic2.Hyperbolic.SchemesCurvesNs640.CoreArithmeticNs3794
