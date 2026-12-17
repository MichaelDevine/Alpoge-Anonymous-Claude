module
public import Proofs.Derivation.DerivationMvpolyMatrix54

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

private theorem AuxNs1965.eq_zero_of_ring_hom_lem {p : ℕ} {B A : Type} [CommRing B] [CommRing A]
    {ρ : B →+* A} {h : B → A} (hh : AuxNs1965 p ρ 0 h) (n : ℤ) : h n = 0 := by
  let G : B →+ A := AddMonoidHom.mk' h fun a b => by simp [hh.map_add]
  have : G.comp (Int.castAddHom B) = 0 := AddMonoidHom.ext_int (by simpa [G] using hh.aux_lem_78)
  simpa [G] using DFunLike.congr_fun this n

theorem aux_lem_5185 : auxDef_14183 := by
  intro hTK p _ B R σ _ _ _ _ _ f W F π δ hδ
  have hp := (Fact.out : p.Prime).ne_zero
  have aux_sym_11019 : ∀ i, AuxNs1965 p π 0 (F.ringHomDef_48 p π i) := fun i => of_derivation_ring_hom_lem_4 π (F.part i)
  refine ⟨?_, aux_sym_11019, fun j => ?_, fun i j => ?_, fun A _ _ x ε δ' aux_sym_5513 b => ?_⟩
  · convert (hδ.aux_lem_188 (π W ^ p)).aux_sym_60
      (AuxNs1965.aux_sym_39 Finset.univ (fun i => δ (f i)) 0 _ fun i _ => aux_sym_11019 i) using 1
    · simp
    · rfl
  · simp [AuxNs1260.ringHomSumDef_5, AuxNs1260.ringHomDef_48, F.aux_sym_4559, apply_ite, zero_pow hp, mul_comm]
  · simp only [AuxNs1260.ringHomDef_48, F.aux_sym_4559]
    split_ifs <;> simp [zero_pow hp]
  · have hh := aux_sym_5513.aux_sym_60 ((hδ.map x).aux_lem_188 ε)
    rw [map_one, mul_one, sub_self] at hh
    obtain ⟨Λ, hΛ, h_step_52916⟩ := hTK p ℤ B A (x.comp π) _ hh fun n => hh.eq_zero_of_ring_hom_lem n
    have key := congrArg Λ (F.expand b)
    simp only [map_sum, hΛ, h_step_52916, RingHom.comp_apply] at key
    have hsum : ∑ i, x (π (F.part i b)) ^ p * (δ' (f i) - ε * x (δ (f i))) =
        ∑ i, δ' (f i) * x (π (F.part i b)) ^ p - ε * ∑ i, x (δ (f i)) * x (π (F.part i b)) ^ p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [AuxNs1260.ringHomSumDef_5, AuxNs1260.ringHomDef_48, map_sub, map_mul, map_pow, map_sum]
    linear_combination key + hsum

end aux_sym_5167.aux_sym_6953.AuxNs60
