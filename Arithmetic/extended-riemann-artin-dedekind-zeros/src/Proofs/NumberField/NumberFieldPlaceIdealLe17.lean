import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14
import Proofs.Galois.GaloisNumberFieldPlaceLt
import Proofs.Galois.GaloisNumberFieldPlaceEq34

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem prod_le_of_ideal_finset_lem_2 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : ℕ) :
    (subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k).index ≤
      ∏ p ∈ S, (subgroupDef_19 K n ⊔ AuxNs3766.AuxNs5869.idealSubgroupDef K p k).index := by
  classical
  have hle : (⨅ p ∈ S, (subgroupDef_19 K n ⊔ AuxNs3766.AuxNs5869.idealSubgroupDef K p k)) ≤ subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k := by
    intro x hx
    have hx' : ∀ p ∈ S, x ∈ subgroupDef_19 K n ⊔ AuxNs3766.AuxNs5869.idealSubgroupDef K p k := by
      intro p hp
      exact (Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp hx) p)) hp
    have hw : ∀ p : Ideal (𝓞 K), ∃ w : Kˣ,
        p ∈ S → x * (w ^ n)⁻¹ ∈ AuxNs3766.AuxNs5869.idealSubgroupDef K p k := by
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
    obtain ⟨b, hb, -⟩ := AuxNs3766.AuxNs5869.aux_lem_14989 S hS (fun _ => k) w (fun _ => 1)
    have hc : x * (b ^ n)⁻¹ ∈ idealSubgroupFinsetDef_4 K S k := by
      refine Subgroup.mem_iInf.mpr fun p => Subgroup.mem_iInf.mpr fun hp => ?_
      have h1 := hw p hp
      have h2 : (b * (w p)⁻¹) ^ n ∈ AuxNs3766.AuxNs5869.idealSubgroupDef K p k := Subgroup.pow_mem _ (hb p hp) n
      have e : x * (b ^ n)⁻¹ = (x * (w p ^ n)⁻¹) * ((b * (w p)⁻¹) ^ n)⁻¹ := by
        rw [mul_pow, inv_pow, mul_inv, inv_inv, mul_assoc, mul_left_comm ((w p ^ n)⁻¹),
          inv_mul_cancel, mul_one]
      rw [e]
      exact mul_mem h1 (inv_mem h2)
    have e : x = b ^ n * (x * (b ^ n)⁻¹) := by
      rw [mul_comm x, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [e]
    exact Subgroup.mul_mem_sup ⟨b, rfl⟩ hc
  have aux_sym_1561 : subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k ≤ ⨅ p ∈ S, (subgroupDef_19 K n ⊔ AuxNs3766.AuxNs5869.idealSubgroupDef K p k) :=
    le_iInf₂ fun p hp => sup_le_sup_left (iInf₂_le p hp) _
  rw [le_antisymm aux_sym_1561 hle]
  refine (AuxNs3766.AuxNs5869.i_inf_prod_eq_of_subgroup_lem S _ ?_).le
  intro g
  obtain ⟨b, hb, -⟩ := AuxNs3766.AuxNs5869.aux_lem_14989 S hS (fun _ => k) g (fun _ => 1)
  exact ⟨b, fun p hp => Subgroup.mem_sup_right (hb p hp)⟩

end

end AuxNs288.AuxNs3937.AuxNs1215
