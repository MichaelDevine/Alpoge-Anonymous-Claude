module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogPrimeInj
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois660
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618MatrixLinearEq
import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogCardSum
import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs788

theorem artin_galois_le_lem_2338 {A B C : towerBound → Prop} {a c : ℝ} (h : ∀ o, A o → B o ∨ C o) (hB : card_abs_prod_le_lem B ≤ a)
    (hC : card_abs_prod_le_lem C ≤ c) : card_abs_prod_le_lem A ≤ a + c :=
  (AnalyticZeroFree.prime_zmod_le_lem_10 h).trans ((AnalyticZeroFree.ConvexMeasureNs1740.abs_le_lem_1824 B C).trans (add_le_add hB hC))

theorem artin_galois_le_lem_1390 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, coreArithmeticDef_198 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [coreArithmeticDef_198], by omega⟩
  · exact ⟨-c, by simp [coreArithmeticDef_198], by simp⟩
  · exact ⟨0, by simp [coreArithmeticDef_198], by omega⟩
  · exact ⟨1, by simp [coreArithmeticDef_198], by omega⟩

theorem artin_galois_eq_lem_4672 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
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
    rw [hx, artin_galois_eq_lem_4672]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

theorem artin_galois_eq_of_prime_zmod_lem_36 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) C Z r) = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (C.map (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)))
      (fun s => (w.core P).convexMeasureDef_4 (Z (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) s))) (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) r)) := by
  rw [← ((w.core P).convex_measure_eq_lem_6734 (zmodDef_6 (P : ℕ) C Z r) 0).2]
  unfold zmodDef_6 Core.convexMeasureDef_4
  rw [convex_measure_prop_lem_1358]

open Classical in
theorem artin_galois_exists_lem_36 {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁} {convexMeasureDef_462 : L ≃ₐ[ℚ] L}
    {α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)} (h : α ∈ artinGaloisDef_660 A₀ j convexMeasureDef_462) :
    (∃ γ ∈ A₀, α.1 = some γ) ∨ (α.1 = some (.inr j) ∧ α.2 ≠ convexMeasureDef_462) := by
  unfold artinGaloisDef_660 at h
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.1 (Finset.mem_product.1 h).1
    exact Or.inl ⟨γ, hγ, he.symm⟩
  · obtain ⟨τ₂, hτ₂, rfl⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨rfl, (Finset.mem_filter.1 hτ₂).2⟩

theorem artin_galois_prop_lem_680 {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁)
    (convexMeasureDef_462 : L ≃ₐ[ℚ] L) : ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) ∉ artinGaloisDef_660 A₀ j convexMeasureDef_462 := fun h => by
  rcases artin_galois_exists_lem_36 h with ⟨γ, -, he⟩ | ⟨he, -⟩ <;> simp at he

theorem artin_galois_prop_lem_2270 {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁}
    (h_inj_hyp_84 : .inr j ∉ A₀) (convexMeasureDef_462 : L ≃ₐ[ℚ] L) :
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) ∉ artinGaloisDef_660 A₀ j convexMeasureDef_462 := fun h => by
  rcases artin_galois_exists_lem_36 h with ⟨γ, hγ, he⟩ | ⟨-, hl⟩
  · exact h_inj_hyp_84 (Option.some_injective _ he ▸ hγ)
  · exact hl rfl

end ArtinGaloisNs788

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2156
