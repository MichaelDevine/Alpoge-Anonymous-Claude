import Proofs.Galois.GaloisIntermediateFieldNumberField14
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealLe7

noncomputable section

open MvPolynomial NumberField Module

namespace aux_sym_4033

theorem aux_lem_23356 : intermediateFieldNumberFieldMvpolyDef_13 → AuxStruct92 := fun st n d r d3 => by
  obtain ⟨S, s1, s2, aux_sym_7098⟩ := aux_sym_8796.AuxNs334 (Φ := fun P u => ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (y : finsetDef_141 n d → F), finrank ℚ F = r → 0 < N →
    aux_decl_507 N (aux_decl_791 y) → (∀ Q ∈ P, aeval y Q = 0) → aeval y u ≠ 0 → numberFieldFinrankAlgHomDef_33 c N (aux_decl_791 y)) fun K _ _ x t => (st n d K x d3 t).imp fun u h => ⟨h.1, h.2 r⟩
  choose! c hc using s2
  obtain ⟨c', b⟩ := (s1.image c).bddAbove
  refine ⟨c', fun K _ _ e N F aux_sym_3759 hF g => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : finsetDef_141 n d → K, aux_decl_791 y = F := ⟨_, aux_sym_8796.aux_sym_198 hF⟩
  obtain ⟨q, m, a, a'⟩ := aux_sym_7098 K y
  obtain ⟨L, _, _, _, γ, l, z⟩ := hc q m K N y e aux_sym_3759 g a a'
  have le := b ⟨q, m, rfl⟩
  have t : (1 : ℝ) ≤ N * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 aux_sym_3759) (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have w := mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le) (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg
  exact ⟨L, _, ‹_›, _, γ, l.trans le, fun α => ⟨(z α).1.imp fun _ h => ⟨h.1, h.2.1.trans w, h.2.2⟩, fun ι => ((z α).2 ι).trans w⟩⟩

end aux_sym_4033
