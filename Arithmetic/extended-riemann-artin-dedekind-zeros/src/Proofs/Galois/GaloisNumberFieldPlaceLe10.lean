import Mathlib
import Proofs.Galois.GaloisNumberFieldPlaceEq14
import Proofs.NumberField.NumberFieldPlaceValuationLe11

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private theorem valuation_le_lem (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (j : ℤ)
    (c : ℕ → v.adicCompletion K)
    (hc : ∀ r : ℕ, Valued.v (c (r + 1) - c r) ≤ auxDef_6222 (j + r)) :
    ∃ s : v.adicCompletion K, ∀ r : ℕ, Valued.v (s - c r) ≤ auxDef_6222 (j + r) := by
  obtain ⟨π₀, hπ₀⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer K v
  set π : v.adicCompletion K := (π₀ : v.adicCompletion K) with h_step_19126
  have hπ : Valued.v π = WithZero.exp (-1 : ℤ) := by
    rw [← hπ₀]
    exact IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v π₀
  have aux_sym_5293 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have h_step_27208 : ∀ n : ℤ, Valued.v (π ^ n) = WithZero.exp (-n) := by
    intro n
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    congr 1
    simp
  obtain ⟨s', hs'⟩ := aux_lem_376 v (fun r => π ^ (-j) * c r) (by
    intro r
    rw [← mul_sub, map_mul, h_step_27208]
    calc WithZero.exp (-(-j)) * Valued.v (c (r + 1) - c r)
        ≤ WithZero.exp (-(-j)) * auxDef_6222 (j + r) := by have h := hc r; gcongr
      _ = WithZero.exp (-(r : ℤ)) := by
        rw [auxDef_6222, ← WithZero.exp_eq_coe_ofAdd, ← WithZero.exp_add]
        congr 1
        ring)
  refine ⟨π ^ j * s', fun r => ?_⟩
  have hsplit : π ^ j * s' - c r = π ^ j * (s' - π ^ (-j) * c r) := by
    rw [mul_sub, ← mul_assoc, ← zpow_add₀ aux_sym_5293]
    simp
  rw [hsplit, map_mul, h_step_27208]
  calc WithZero.exp (-j) * Valued.v (s' - π ^ (-j) * c r)
      ≤ WithZero.exp (-j) * WithZero.exp (-(r : ℤ)) := by have h := hs' r; gcongr; exact h
    _ = auxDef_6222 (j + r) := by
      rw [auxDef_6222, ← WithZero.exp_eq_coe_ofAdd, ← WithZero.exp_add]
      congr 1
      ring

theorem mem_of_lin_indep_lem (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (j : ℤ)
    (a : ℕ → (v.adicCompletion K ⊗[K] M)) (ha : ∀ r : ℕ, a (r + 1) - a r ∈ aux_sym_5846 K M v α (j + r)) :
    ∃ s : (v.adicCompletion K ⊗[K] M), ∀ r : ℕ, s - a r ∈ aux_sym_5846 K M v α (j + r) := by
  obtain ⟨B, -, h_step_6662⟩ := valuation_iff_of_lin_indep_lem (v := v) α hα
  have hd : ∀ τ : Gal(M/K), ∀ r : ℕ,
      Valued.v (B.repr (a (r + 1)) τ - B.repr (a r) τ) ≤ auxDef_6222 (j + r) := by
    intro τ r
    have h := (h_step_6662 _ _).1 (ha r) τ
    rwa [map_sub, Finsupp.sub_apply] at h
  choose s hs using fun τ : Gal(M/K) =>
    valuation_le_lem v j (fun r => B.repr (a r) τ) (hd τ)
  refine ⟨B.equivFun.symm s, fun r => (h_step_6662 _ _).2 fun τ => ?_⟩
  rw [map_sub, Finsupp.sub_apply, ← B.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact hs τ r

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
