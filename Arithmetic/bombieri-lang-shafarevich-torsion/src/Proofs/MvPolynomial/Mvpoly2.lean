import Proofs.Derivation.DerivationMvpolyPoly21
import Proofs.Valuation.ValuationMvpolyAlgHomEq

noncomputable section

open MvPolynomial aux_sym_4033 aux_sym_7646.GeneralTypeCaseInternal

namespace aux_sym_7646.G

open aux_sym_9435 in
theorem aux_lem_7613 : AuxStruct148 → AuxNs3464 := by
  intro _ N K R _ _ _ x O x0 o
  obtain ⟨l₀, n0, aux_sym_4537⟩ := top O x0
  obtain ⟨B, h, d, k⟩ := ring (K := K) o n0 aux_sym_4537
  refine ⟨B, Set.ext fun a => (h a).trans ⟨?_, ?_⟩, d, ⟨l₀, n0, fun j => (aux_sym_3308 n0).2 (aux_sym_4537 j)⟩, fun l n =>
    ⟨fun q => (k l (aux_decl_282 aux_sym_4537 n q)).1, fun B' d' q => (k l (aux_decl_282 aux_sym_4537 n fun j => (d' _ (q j)).1)).2 B' (fun a m => (d' a m).2) q⟩⟩
  · rintro ⟨f, g, m, a, b, e, r⟩
    exact ⟨f, g, m, l₀, a, b, n0, fun j => (aux_sym_3308 n0).2 (aux_sym_4537 j), (aux_sym_9242 (pow_ne_zero _ n0)).2 e, r⟩
  · rintro ⟨f, g, m, l, a, b, n, q, e, r⟩
    exact ⟨f, g, m, a, b, ((aux_sym_9242 (pow_ne_zero _ n)).1 e).trans (by rw [map_pow, map_pow, aux_decl_282 aux_sym_4537 n q]), r⟩

end aux_sym_7646.G
