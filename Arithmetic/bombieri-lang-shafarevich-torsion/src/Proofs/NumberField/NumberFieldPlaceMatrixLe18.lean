import Proofs.NumberField.NumberFieldPlaceMatrix5

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix
open scoped Classical

namespace AuxNs3061

variable {F ι : Type} [Field F] {n : ℕ}

theorem sum_le_of_number_field_place_lem_4 [NumberField F] (w : FinitePlace F) (c b : Fin n → F) (hc : ∀ r, w (c r) ≤ 1)
    (hb : ∀ r, w (b r) ≤ 1) : w (∑ r, c r * b r) ≤ 1 := by
  refine Finset.sum_induction _ (fun x => w x ≤ 1) (fun x y hx hy => ?_) (by simp) ?_
  · exact (FinitePlace.add_le w x y).trans (max_le hx hy)
  · intro r _
    rw [map_mul]
    simpa using mul_le_mul (hc r) (hb r) (by positivity) zero_le_one

theorem sum_eq_of_matrix_lem (N : Matrix ι (Fin n) F) (τ : Fin n → ι) (l : ι) (c : Fin n → F)
    (hc : ∀ k, N l k = ∑ r, c r * N (τ r) k) (a : Fin n → F) :
    (N *ᵥ a) l = ∑ r, c r * (N.submatrix τ id *ᵥ a) r := by
  simp only [mulVec, dotProduct, submatrix_apply, id, hc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring

end AuxNs3061

open AuxNs3061 in
theorem aux_lem_8839 : AuxNs3061 := by
  intro hInj h_step_42618 F ι _ _ _ _ n M Φ w hM aux_sym_6395 hint
  have hN : Function.Injective (Φ w * M).mulVec := by
    intro a b hab
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hab
    exact hM ((mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit aux_sym_6395))) hab)
  obtain ⟨τ, hτ, hmax, hrows⟩ := h_step_42618 F ι w.1 n (Φ w * M) (hInj F ι n _ hN)
  refine ⟨τ, hτ, hmax, ?_⟩
  ext a
  simp only [placeMatrixFinsetDef_2, Finset.mem_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r => h1 w rfl (τ r), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    intro v aux_sym_6589 l
    rw [aux_sym_6589]
    obtain ⟨c, hc, aux_sym_446⟩ := hrows l
    rw [sum_eq_of_matrix_lem _ τ l c aux_sym_446 a]
    exact sum_le_of_number_field_place_lem_4 w c _ hc h1

end aux_sym_5167.AuxNs1036
