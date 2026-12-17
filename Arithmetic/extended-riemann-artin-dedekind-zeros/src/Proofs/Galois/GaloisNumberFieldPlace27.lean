import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem of_galois_lem_3 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    [IsGalois K L] {w : Kˣ} (h : numberFieldAlgHomDef_20 K n L {w}) : IsCyclic Gal(L/K) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨α, hα⟩ := h.1 w (Set.mem_singleton w)
  have hw0 : (algebraMap K L (w : K)) ≠ 0 := by
    rw [map_ne_zero]; exact w.ne_zero
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hα
    exact hw0 hα.symm
  have h_step_50794 : IsPrimitiveRoot (algebraMap K L ζ) n := hζ.map_of_injective (algebraMap K L).injective
  have aux_sym_5102 : ∀ β : L, β ^ n = algebraMap K L (w : K) → ∃ c : K, β = algebraMap K L c * α := by
    intro β hβ
    have h1 : (β / α) ^ n = 1 := by
      rw [div_pow, hβ, hα, div_self hw0]
    obtain ⟨i, -, hi⟩ := h_step_50794.eq_pow_of_pow_eq_one h1
    refine ⟨ζ ^ i, ?_⟩
    rw [map_pow, hi, div_mul_cancel₀ _ hα0]
  have hσ : ∀ σ : Gal(L/K), ∃ c : K, σ α = algebraMap K L c * α := by
    intro σ
    apply aux_sym_5102
    rw [← map_pow, hα, AlgEquiv.commutes]
  let f : Gal(L/K) →* L :=
    { toFun := fun σ => σ α / α
      map_one' := by
        simp only [AlgEquiv.one_apply]
        exact div_self hα0
      map_mul' := by
        intro σ τ
        obtain ⟨c, hc⟩ := hσ τ
        obtain ⟨d, hd⟩ := hσ σ
        simp only [AlgEquiv.mul_apply]
        rw [hc, map_mul, AlgEquiv.commutes, hd]
        field_simp }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro σ hσ1
    have hfix : σ α = α := by
      have : σ α / α = 1 := hσ1
      rwa [div_eq_one_iff_eq hα0] at this
    apply h.2 σ
    rintro β ⟨u, hu, hβ⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    obtain ⟨c, hc⟩ := aux_sym_5102 β hβ
    rw [hc, map_mul, AlgEquiv.commutes, hfix]
  exact isCyclic_of_injective_ringHom f hf

end

end AuxNs288.AuxNs3937.AuxNs1215
