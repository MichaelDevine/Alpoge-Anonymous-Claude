import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Finset.FinsetCardSum87
import Proofs.Galois.GaloisNumberFieldPlace42

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace AuxNs220

open NumberField NumberField.InfinitePlace AuxNs3193

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem place_log_lt_lem (w₀ : InfinitePlace M) :
    ∃ u : (𝓞 M)ˣ, (∀ w : InfinitePlace M, w ≠ w₀ → Real.log (w ((u : 𝓞 M) : M)) < 0) ∧
      ∀ g : Gal(M/K), g • w₀ = w₀ → g ((u : 𝓞 M) : M) = ((u : 𝓞 M) : M) := by
  classical
  have hfin : Module.Finite K M := Module.Finite.of_restrictScalars_finite ℚ K M
  obtain ⟨u₁, hu₁⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit M w₀
  let φ : Gal(M/K) → (𝓞 M)ˣ := fun g =>
    Units.map (RingOfIntegers.mapRingEquiv (g : M ≃+* M)).toMonoidHom u₁
  have hφ : ∀ g : Gal(M/K), (((φ g : 𝓞 M)) : M) = g ((u₁ : 𝓞 M) : M) := fun g => rfl
  let D : Finset Gal(M/K) := Finset.univ.filter (fun g => g • w₀ = w₀)
  have hD : ∀ g : Gal(M/K), g ∈ D ↔ g • w₀ = w₀ := fun g => by simp [D]
  have hcoe : (((∏ g ∈ D, φ g : (𝓞 M)ˣ) : 𝓞 M) : M) = ∏ g ∈ D, g ((u₁ : 𝓞 M) : M) := by
    rw [Units.coe_prod]
    exact (map_prod (algebraMap (𝓞 M) M) _ _).trans (Finset.prod_congr rfl fun g _ => hφ g)
  refine ⟨∏ g ∈ D, φ g, ?_, ?_⟩
  · intro w hw
    rw [hcoe, map_prod, Real.log_prod]
    · have aux_sym_8036 : D.Nonempty := ⟨1, (hD 1).2 (one_smul _ _)⟩
      have hlt := Finset.sum_lt_sum_of_nonempty aux_sym_8036 (g := fun _ => (0 : ℝ))
        (f := fun g => Real.log (w (g ((u₁ : 𝓞 M) : M)))) (fun g hg => by
          have hg' := (hD g).1 hg
          have hne' : g⁻¹ • w ≠ w₀ := by
            intro h
            apply hw
            calc w = g • (g⁻¹ • w) := (smul_inv_smul g w).symm
              _ = g • w₀ := by rw [h]
              _ = w₀ := hg'
          have := hu₁ (g⁻¹ • w) hne'
          simpa [InfinitePlace.smul_apply, AlgEquiv.aut_inv] using this)
      simpa using hlt
    · intro g _
      exact (map_ne_zero w).2 ((map_ne_zero g).2 (NumberField.Units.coe_ne_zero u₁))
  · intro g hg
    rw [hcoe, map_prod]
    refine Finset.prod_nbij' (fun d => g * d) (fun d => g⁻¹ * d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_coe, hD] at hd ⊢
      rw [mul_smul, hd, hg]
    · intro d hd
      simp only [Finset.mem_coe, hD] at hd ⊢
      rw [mul_smul, hd]
      calc g⁻¹ • w₀ = g⁻¹ • (g • w₀) := by rw [hg]
        _ = w₀ := inv_smul_smul g w₀
    · intro d _
      simp
    · intro d _
      simp
    · intro d _
      rfl

end AuxNs220

end AuxNs5869

end AuxNs3766

end AuxNs288
