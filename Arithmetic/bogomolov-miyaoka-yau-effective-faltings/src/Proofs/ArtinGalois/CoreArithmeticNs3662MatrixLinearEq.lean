import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2
import Proofs.ArtinGalois.CoreArithmeticNs3662CoreArithmetic2498
import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleNeFinrank

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField Module

namespace ArtinGaloisNs1894

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem matrix_linear_eq_lem_11656 (N : CoreArithmeticNs172 L t) {b b' : ArtinGaloisDefsNs6 L t} (h : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b') :
    b.tensor_liouville_prop_lem_2 N = b'.tensor_liouville_prop_lem_2 N := by
  unfold ArtinGaloisDefsNs6.tensor_liouville_prop_lem_2
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, he⟩
    exact ⟨hs, w, hw, by rw [← h w hw, he]⟩
  · rintro ⟨hs, w, hw, he⟩
    exact ⟨hs, w, hw, by rw [h w hw, he]⟩

theorem artin_galois_iff_lem_824 (N : CoreArithmeticNs172 L t) (c : ArtinGaloisDefsNs6 L t) {b b' : ArtinGaloisDefsNs6 L t} (h : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b') :
    ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N c b ↔ ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N c b' := by
  constructor
  · intro hc a ha
    rw [hc a ha, h a ha]
  · intro hc a ha
    rw [hc a ha, h a ha]

theorem artin_galois_eq_lem_6946 {φ : ArtinGaloisDefsNs6 L t → ℝ} (hφ : ConvexMeasureNs18 φ) (c : ℝ) : ConvexMeasureNs18 (c • φ) := by
  obtain ⟨⟨N, h⟩, a, ha, hp⟩ := hφ
  exact ⟨⟨N, fun b b' hs => by simp [h b b' hs]⟩, a, ha, fun b hb => by simp [hp b hb]⟩

open Classical in
theorem convex_measure_prop_lem_1544 (hO : ∀ (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t), WittSubspaceNs266 fun b' => ¬ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b')
    (N : CoreArithmeticNs172 L t) (c : ArtinGaloisDefsNs6 L t) :
    ConvexMeasureNs18 fun b => if ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N c b then c.tensor_liouville_prop_lem_2 N else 0 := by
  classical
  refine ⟨⟨N, fun b b' hs => ?_⟩, ?_⟩
  · simp only [propext (artin_galois_iff_lem_824 N c hs)]
  · obtain ⟨a, ha, hp⟩ := hO N c
    exact ⟨a, ha, fun b hb => by simp [hp b hb]⟩

theorem artin_galois_prop_lem_786 (hA : ∀ p q : ArtinGaloisDefsNs6 L t → Prop, WittSubspaceNs266 p → WittSubspaceNs266 q → WittSubspaceNs266 fun b => p b ∧ q b)
    (hI : MatrixLinearLocalNs12 (integrable_integral_eq_of_tendsto_lem (L := L) (t := t)))
    (hO : ∀ (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t), WittSubspaceNs266 fun b' => ¬ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b')
    (N : CoreArithmeticNs172 L t) (π : ArtinGaloisDefsNs6 L t → Place L N.1) (hπ : IsArtinGaloisPropPred56 N π) (ψ : Place L N.1 →₀ ℝ) :
    ConvexMeasureNs18 (fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 N) ∧
      integrable_integral_eq_of_tendsto_lem (fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1 := by
  classical
  obtain ⟨hsurj, hiff, -⟩ := hπ
  choose σ hσ using hsurj
  have ideal_mem_lem_130 : ∀ b, ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N (σ (π b)) b := fun b => (hiff _ _).mp (hσ (π b))
  let ι : Place L N.1 → ArtinGaloisDefsNs6 L t → ℝ := fun P b => if ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N (σ P) b then (σ P).tensor_liouville_prop_lem_2 N else 0
  have hι : ∀ P, ConvexMeasureNs18 (ι P) := fun P => convex_measure_prop_lem_1544 hO N (σ P)
  have heq : (fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 N) = ∑ P ∈ ψ.support, ψ P • ι P := by
    funext b
    rw [Finset.sum_apply]
    by_cases hb : π b ∈ ψ.support
    · rw [Finset.sum_eq_single (π b)]
      · simp [ι, ideal_mem_lem_130 b, matrix_linear_eq_lem_11656 N (ideal_mem_lem_130 b)]
      · intro P _ hP
        have hn : ¬ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N (σ P) b := fun hs => hP (by rw [← (hiff _ _).mpr hs, hσ P])
        simp [ι, hn]
      · exact fun h => absurd hb h
    · rw [Finsupp.notMem_support_iff.mp hb, zero_mul]
      refine (Finset.sum_eq_zero fun P hP => ?_).symm
      have hn : ¬ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N (σ P) b := fun hs => hb (by rw [← (hiff _ _).mpr hs, hσ P]; exact hP)
      simp [ι, hn]
  obtain ⟨hs, hm⟩ := hI.core_arithmetic_prop_lem_8 hA ψ.support (fun P => ψ P • ι P)
    fun P _ => artin_galois_eq_lem_6946 (hι P) (ψ P)
  refine ⟨heq ▸ hs, ?_⟩
  rw [heq, hm, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [hI.smul (ψ P) (ι P) (hι P), hI.place N (σ P), mul_one_div]

end ArtinGaloisNs1894

theorem artin_galois_eq_lem_804 : CoreArithmeticNs2392 := by
  intro c hR hU hO hM L Ω _ _ _ t hb N π hπ ψ
  exact ArtinGaloisNs1894.artin_galois_prop_lem_786 (artin_galois_eq_lem_7728 c coreArithmeticDef_2498 hR hU L Ω t hb) (hM L Ω t hb) (hO L Ω t hb) N π hπ ψ

end Arithmetic2.CoreArithmeticNs3662
