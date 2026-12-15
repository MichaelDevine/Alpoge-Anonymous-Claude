import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.MatrixLinear.MatrixLinearNs878DetCardMem

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties.E
open MatrixLinearNs878
theorem coeff_eq_lem_540 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisSubsetPred := by
  intro _ _ s N c d e K L _ _ φ F mu
  refine ⟨fun Z ⟨h1, z, m, h2, h3, h4⟩ => ⟨fun α => ⟨_, h1 α, (coeff_map φ F α).symm⟩, fun t => φ ∘ z t, fun u t => φ (m u t),
    fun t => ⟨fun q => ⟨_, (h2 t).1 q, rfl⟩, fun u => ⟨_, (h2 t).2 u, rfl⟩⟩, matrix_sum_iff_lem.2 fun u r => (sum_iff_lem_76 φ u r).2 (congrArg φ (matrix_sum_iff_lem.1 h3 u r)), fun l => ?_⟩,
    fun O Z sub ⟨h1, z, m, h2, h3, h4⟩ => ?_⟩
  · obtain ⟨q, a, b⟩ := h4 l
    exact ⟨fun j => map φ (q j), fun j => ⟨(Finset.sup_mono (support_map_subset φ (q j))).trans (a j).1, fun α => ⟨_, (a j).2 α, (coeff_map φ _ α).symm⟩⟩,
      (polynomial_rings_iff_lem_6 φ l e q).2 (congrArg (map φ) b)⟩
  let ψ : O →+* L := φ.comp O.subtype
  have inj : Function.Injective ψ := φ.injective.comp O.subtype_injective
  have artin_galois_le_lem_2234 : Z ⊆ Set.range ψ := fun x a => (sub a).elim fun y b => ⟨⟨y, b.1⟩, b.2⟩
  obtain ⟨F₀, e0⟩ := artin_galois_eq_lem_6632 ψ fun α => artin_galois_le_lem_2234 (h1 α)
  have e1 : map O.subtype F₀ = F := map_injective φ φ.injective ((map_map _ _ _).trans e0)
  choose z₀ complexAnalyticDef_58 using fun t q => artin_galois_le_lem_2234 ((h2 t).1 q)
  choose m₀ em using fun u t => artin_galois_le_lem_2234 ((h2 t).2 u)
  obtain rfl : (fun t => ψ ∘ z₀ t) = z := funext₂ complexAnalyticDef_58
  obtain rfl : (fun u t => ψ (m₀ u t)) = m := funext₂ em
  rw [← e0] at h3 h4
  refine ⟨F₀, e1, inj_exists_of_matrix_lem (z := z₀) (e := e) (fun α a => mu (e1 ▸ (support_map_of_injective F₀ O.subtype_injective).ge a)) fun l => ?_,
    tensor_liouville_prop_lem_2 (z := z₀) (m := m₀) fun u r => inj ((sum_iff_lem_76 ψ u r).1 (matrix_sum_iff_lem.1 h3 u r))⟩
  obtain ⟨q, a, b⟩ := h4 l
  choose q₀ eq using fun j => artin_galois_eq_lem_6632 ψ fun α => artin_galois_le_lem_2234 ((a j).2 α)
  obtain rfl : (fun j => map ψ (q₀ j)) = q := funext eq
  exact ⟨q₀, map_injective ψ inj ((polynomial_rings_iff_lem_6 ψ l e q₀).1 b)⟩
end ProjectiveVarieties.E
