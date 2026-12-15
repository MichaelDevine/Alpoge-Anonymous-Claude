import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82
import Proofs.ArtinGalois.DeductionAbsLt232
import Proofs.ArtinGalois.DeductionProdMem18

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem prod_le_of_ideal_lem_4 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : ℕ) :
    (idealDef_82 K n ⊔ idealIdealDef_50 K S k).index ≤
      ∏ p ∈ S, (idealDef_82 K n ⊔ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p k).index := by
  classical
  have hle : (⨅ p ∈ S, (idealDef_82 K n ⊔ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p k)) ≤ idealDef_82 K n ⊔ idealIdealDef_50 K S k := by
    intro x hx
    have hx' : ∀ p ∈ S, x ∈ idealDef_82 K n ⊔ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p k := by
      intro p hp
      exact (Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp hx) p)) hp
    have hw : ∀ p : Ideal (𝓞 K), ∃ w : Kˣ,
        p ∈ S → x * (w ^ n)⁻¹ ∈ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p k := by
      intro p
      by_cases hp : p ∈ S
      · obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp (hx' p hp)
        obtain ⟨w, rfl⟩ := hy
        refine ⟨w, fun _ => ?_⟩
        rw [← hyz]
        have e : (powMonoidHom n : Kˣ →* Kˣ) w * z * (w ^ n)⁻¹ = z := by
          rw [powMonoidHom_apply, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
        rw [e]
        exact hz
      · exact ⟨1, fun h => absurd h hp⟩
    choose w hw using hw
    obtain ⟨b, hb, -⟩ := ArtinGaloisNs1706.WittSubspaceNs1036.witt_subspace_le_of_matrix_zmod_lem S hS (fun _ => k) w (fun _ => 1)
    have hc : x * (b ^ n)⁻¹ ∈ idealIdealDef_50 K S k := by
      refine Subgroup.mem_iInf.mpr fun p => Subgroup.mem_iInf.mpr fun hp => ?_
      have h1 := hw p hp
      have h2 : (b * (w p)⁻¹) ^ n ∈ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p k := Subgroup.pow_mem _ (hb p hp) n
      have e : x * (b ^ n)⁻¹ = (x * (w p ^ n)⁻¹) * ((b * (w p)⁻¹) ^ n)⁻¹ := by
        rw [mul_pow, inv_pow, mul_inv, inv_inv, mul_assoc, mul_left_comm ((w p ^ n)⁻¹),
          inv_mul_cancel, mul_one]
      rw [e]
      exact mul_mem h1 (inv_mem h2)
    have e : x = b ^ n * (x * (b ^ n)⁻¹) := by
      rw [mul_comm x, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [e]
    exact Subgroup.mul_mem_sup ⟨b, rfl⟩ hc
  have IsSumExistsPred28 : idealDef_82 K n ⊔ idealIdealDef_50 K S k ≤ ⨅ p ∈ S, (idealDef_82 K n ⊔ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p k) :=
    le_iInf₂ fun p hp => sup_le_sup_left (iInf₂_le p hp) _
  rw [le_antisymm IsSumExistsPred28 hle]
  refine (ArtinGaloisNs1706.WittSubspaceNs1036.prod_mem_lem_18 S _ ?_).le
  intro g
  obtain ⟨b, hb, -⟩ := ArtinGaloisNs1706.WittSubspaceNs1036.witt_subspace_le_of_matrix_zmod_lem S hS (fun _ => k) g (fun _ => 1)
  exact ⟨b, fun p hp => Subgroup.mem_sup_right (hb p hp)⟩

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
