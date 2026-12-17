import Proofs.Polynomial.PolyLaurentFilterDefs

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem laurent_ring_hom_eq_zero_lem {R : Type} [CommRing R] {k : ℕ} {φ f : R⸨X⸩} (hφ : AuxNs2916 k φ) (hf : AuxNs2916 (k + 1) f) :
    ∃ e : AuxStruct7 k → R, ∀ (ρ : R →+* ℂ) (A : Subalgebra ℂ ℂ⸨X⸩) (φ' f' : A) (c : AuxStruct7 k → ℂ), φ'.1 = φ.map ρ →
      f'.1 = f.map ρ → aux_decl_124 c φ' f' = 0 → c = ρ ∘ e := by
  obtain ⟨e, he⟩ := coeff_sum_eq_zero_of_laurent_lem (s := Finset.univ) aux_injective_lem_258.injOn
    (fun p _ => aux_lem_30659 hφ hf p) (f ^ k - φ ^ (k + 1))
  refine ⟨e, fun ρ A φ' f' c h₁ h₂ h₃ => funext fun p => (sub_eq_zero.1 ?_).symm⟩
  have h₄ := (laurent_sum_of_subalgebra_lem c φ' f').symm.trans (congrArg Subtype.val h₃)
  rw [h₁, h₂] at h₄
  refine eq_zero_of_coeff_sum_lem (s := Finset.univ) (m := -1) (c := fun p => (ρ ∘ e) p - c p) aux_injective_lem_258.injOn
    (fun p _ => aux_lem_30659 (hφ.map ρ) (hf.map ρ) p) (fun q hq _ => ?_) p (Finset.mem_univ p) (by omega)
  have h₅ : ∑ j : AuxStruct7 k, ((ρ ∘ e) j - c j) • (φ.map ρ ^ (j.1.1 : ℕ) * f.map ρ ^ (j.1.2 : ℕ)) =
      aux_decl_402 ρ (f ^ k - φ ^ (k + 1) + ∑ j : AuxStruct7 k, e j • (φ ^ (j.1.1 : ℕ) * f ^ (j.1.2 : ℕ))) := by
    simp only [map_add, map_sub, map_sum, eq_of_laurent_ring_hom_lem_6, map_mul, map_pow, sub_smul, Finset.sum_sub_distrib,
      Function.comp_apply]
    simp only [eq_of_laurent_ring_hom_lem]
    rw [eq_neg_of_add_eq_zero_left h₄]
    abel
  rw [h₅, eq_of_laurent_ring_hom_lem, HahnSeries.map_coeff, he q hq, map_zero]

end aux_sym_5167.aux_sym_7962.AuxNs5282
