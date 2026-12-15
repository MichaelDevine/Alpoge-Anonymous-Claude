module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogPrimeInj

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs158
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs620

theorem artin_galois_le_lem_1390 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, coreArithmeticDef_198 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [coreArithmeticDef_198], by omega⟩
  · exact ⟨-c, by simp [coreArithmeticDef_198], by simp⟩
  · exact ⟨0, by simp [coreArithmeticDef_198], by omega⟩
  · exact ⟨1, by simp [coreArithmeticDef_198], by omega⟩

theorem artin_galois_eq_lem_3020 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

def artinGaloisDef_506 (w : CombinatoricsGraphNs232 L) {k : ℕ} (cN : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.W.M k)
    (hg : ∀ v, D.g v = toF (coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.ConvexMeasureReductionNs2 (D.z v)) (hk : 1 ≤ k) :
    w.ArtinGaloisNs1830 k where
  toData2 := D
  submoduleZmodDef_2 v := coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [coreArithmeticDef_198, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := artin_galois_le_lem_1390 (L := L) (cN v) i l
    rw [hx, artin_galois_eq_lem_3020]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

end ArtinGaloisNs620

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs158
