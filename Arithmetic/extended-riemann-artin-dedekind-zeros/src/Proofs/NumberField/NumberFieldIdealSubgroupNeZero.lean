import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14
import Proofs.NumberField.NumberFieldPlaceIdealNeZero7
import Proofs.Galois.GaloisNumberFieldPlaceLt

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem ne_zero_of_ideal_finset_lem {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (k : ℕ)
    (hk : ∀ p ∈ S, AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k).index ≠ 0 := by
  classical
  set H : Subgroup Kˣ := ⨅ p ∈ S, (subgroupDef_19 K n ⊔ AuxNs3766.AuxNs5869.idealSubgroupDef K p k) with hH
  have h1 : ∀ T : Finset (Ideal (𝓞 K)), T ⊆ S →
      (⨅ p ∈ T, (subgroupDef_19 K n ⊔ AuxNs3766.AuxNs5869.idealSubgroupDef K p k)).index ≠ 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T h_step_22780 ih =>
      intro hT
      rw [Finset.iInf_insert]
      have ha : a ∈ S := hT (Finset.mem_insert_self a T)
      exact Subgroup.index_inf_ne_zero
        (ideal_ne_zero_lem_8 hn hζ a (hS a ha) k (hk a ha)).1
        (ih (fun q hq => hT (Finset.mem_insert_of_mem hq)))
  have h2 : H ≤ subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k := by
    intro x hx
    have hx' : ∀ p ∈ S, ∃ w : Kˣ, ∃ z : Kˣ, z ∈ AuxNs3766.AuxNs5869.idealSubgroupDef K p k ∧ w ^ n * z = x := by
      intro p hp
      have hxp : x ∈ subgroupDef_19 K n ⊔ AuxNs3766.AuxNs5869.idealSubgroupDef K p k := by
        rw [hH] at hx
        exact (Subgroup.mem_iInf.mp hx p |> Subgroup.mem_iInf.mp) hp
      obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hxp
      obtain ⟨w, rfl⟩ := hy
      exact ⟨w, z, hz, hyz⟩
    choose w z hz hwz using hx'
    let a : Ideal (𝓞 K) → Kˣ := fun p => if h : p ∈ S then w p h else 1
    obtain ⟨b, hb, -⟩ := AuxNs3766.AuxNs5869.aux_lem_14989 S hS (fun _ => k) a (fun _ => 1)
    have hc : x * (b ^ n)⁻¹ ∈ idealSubgroupFinsetDef_4 K S k := by
      unfold idealSubgroupFinsetDef_4
      refine Subgroup.mem_iInf.mpr (fun p => Subgroup.mem_iInf.mpr (fun hp => ?_))
      have aux_sym_6233 : b * (w p hp)⁻¹ ∈ AuxNs3766.AuxNs5869.idealSubgroupDef K p k := by
        have := hb p hp
        simpa [a, hp] using this
      have aux_sym_5406 := Subgroup.pow_mem _ aux_sym_6233 n
      have heq : x * (b ^ n)⁻¹ = z p hp * ((b * (w p hp)⁻¹) ^ n)⁻¹ := by
        rw [← hwz p hp, mul_pow, inv_pow, mul_inv, inv_inv]
        simp only [mul_comm, mul_left_comm, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
      rw [heq]
      exact Subgroup.mul_mem _ (hz p hp) (Subgroup.inv_mem _ aux_sym_5406)
    have aux_sym_9715 : b ^ n ∈ subgroupDef_19 K n := ⟨b, rfl⟩
    have : x = b ^ n * (x * (b ^ n)⁻¹) := by simp
    rw [this]
    exact Subgroup.mul_mem_sup aux_sym_9715 hc
  intro h0
  exact h1 S subset_rfl (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le h2))

end

end AuxNs288.AuxNs3937.AuxNs1215
