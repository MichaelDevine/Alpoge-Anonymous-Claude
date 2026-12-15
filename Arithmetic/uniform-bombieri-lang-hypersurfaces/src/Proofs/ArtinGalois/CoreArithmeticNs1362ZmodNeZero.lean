module
public import Proofs.ArtinGalois.CoreArithmeticNs1362AbelianHeightsNs574

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs1362

open AbcStatement Matrix
open scoped Classical

namespace ArtinGaloisNs656

theorem zmod_ne_zero_of_matrix_prime_lem {p : ℕ} [Fact p.Prime] {ν : Fin 2 → ZMod p}
    {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hν : ν ≠ 0) (hg : g ∈ IsMatrixAbsZmodExistsPred2 ν) (hu : IsUnit g) :
    ∃ c : ZMod p, c ≠ 0 ∧ ν ᵥ* g = c • ν := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨c, ?_, hc⟩
  rintro rfl
  obtain ⟨w, rfl⟩ := hu
  apply hν
  have h0 : ν ᵥ* (w * w⁻¹ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ).val = 0 := by
    rw [Units.val_mul, ← Matrix.vecMul_vecMul, hc, zero_smul, Matrix.zero_vecMul]
  simpa using h0

theorem zmod_prop_of_prime_sum_lem_4 {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M] (ν : Fin 2 → ZMod p)
    (c : ZMod p) (hc : c ≠ 0) (f : (Fin 2 → ZMod p) → M) :
    ∑ t : ZMod p, f (t • c • ν) = ∑ t : ZMod p, f (t • ν) := by
  refine Fintype.sum_equiv (Equiv.mulRight₀ c hc) _ _ fun t => ?_
  simp [smul_smul]

end ArtinGaloisNs656

open ArtinGaloisNs656 in
theorem artin_galois_eq_lem_2700 : ArtinGaloisNs656 := by
  intro p _ L j Λ ν h hν hG
  obtain ⟨-, -, ⟨u, -, hu, -⟩, x, y, hxy, hσ⟩ := hG
  set s : Algebraic2 := ∑ t : ZMod p, (6 * x h (t • ν) ^ 2 - (u : Algebraic2) / 2) with h_step_hyp_21154
  have hs : s ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
    intro σ h_step_hyp_33240
    obtain ⟨g, hgA, hgu, hg⟩ := hσ σ h_step_hyp_33240
    obtain ⟨c, hc, h_step_hyp_44990⟩ := zmod_ne_zero_of_matrix_prime_lem hν hgA hgu
    have h_step_hyp_52930 : σ (u : Algebraic2) = u := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h_step_hyp_33240 _ u.2
    have h_step_hyp_32424 : ∀ t : ZMod p, σ (x h (t • ν)) = x h (t • c • ν) := fun t => by
      rw [(hg h _).1, Matrix.smul_vecMul, h_step_hyp_44990]
    simp only [h_step_hyp_21154, map_sum, map_sub, map_mul, map_pow, map_div₀, map_ofNat, h_step_hyp_52930, h_step_hyp_32424]
    exact zmod_prop_of_prime_sum_lem_4 ν c hc fun a => 6 * x h a ^ 2 - (u : Algebraic2) / 2
  refine ⟨⟨s, hs⟩, ?_⟩
  simp only [h_step_hyp_21154]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(hxy h _).1, hu]
  rfl

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs1362
