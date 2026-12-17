import Proofs.Matrix.MatrixSubmoduleLinearMapEq6
import Proofs.Computability.PrimeComputableFinset

namespace AuxNs4304

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

theorem AuxNs5113.mono (h : AuxNs5113 j N) (le : N ≤ k) : AuxNs5113 j k := by
  intro F hF
  obtain ⟨a, b, ne, h⟩ := h (fun i => F (i.castLE (Nat.succ_le_succ le))) fun i => hF _
  exact ⟨_, _, fun h => ne (Fin.castLE_injective _ h), h⟩

theorem AuxNs4926.mono (h : AuxNs4926 j E t) (le : t ≤ k) : AuxNs4926 j E k := by
  intro T hT
  obtain ⟨n, hn, h⟩ := h T hT
  refine ⟨n, hn, AddSubgroup.closure_mono (fun S hS => ?_) h⟩
  exact ⟨hS.1, hS.2.trans (by exact_mod_cast le)⟩

theorem aux_lem_12448 (c : matrixComplexComputableDef_4) (s : matrix_card_aux) (f : AuxNs169) : computableDef_162 := by
  obtain ⟨C, hC, c⟩ := c
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨F, hF, f⟩ := f
  refine ⟨fun n => F (S (C n + 16 * n) + 16 * n), by fun_prop, fun n K _ A σ U t u hK hd good hu => ?_⟩
  obtain ⟨Ω, fac, aux_sym_3750⟩ := c n K A σ U t u hK hd good hu
  obtain ⟨j, aux_sym_5201, pr⟩ := exists_of_matrix_complex_lem_16 fac.1
  have card : Fintype.card (Fin (8 * SchemeGaloisNs.dim A) ⊕ Fin (8 * SchemeGaloisNs.dim A)) ≤ 16 * n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have span := s _ j _ (C n + 16 * n) (card.trans (Nat.le_add_left _ _)) pr
    ((aux_sym_3750 j aux_sym_5201).mono (Nat.le_add_right _ _))
  exact fac.of_matrix_complex_lem_43 aux_sym_5201 (Nat.factorial_ne_zero _)
    (f _ j _ _ (card.trans (Nat.le_add_left _ _)) pr (span.mono (Nat.le_add_right _ _)))

theorem aux_lem_32446 (p : computableDef_162) (c : auxDef_3656) : complexComputableFinsetDef := by
  obtain ⟨H, hH, p⟩ := p
  obtain ⟨B, hB, c⟩ := c
  have ex : ∀ n g, ∃ S : Finset (AddSubgroup (Fin g → ℂ)), S.card ≤ B (n + H n) ∧ (g ≤ n →
      ∀ Λ, numberFieldMatrixDetDef_4 (n + H n) Λ → ∃ Λ' ∈ S, linearMapComplexDef_27 Λ Λ') := by
    intro n g
    by_cases h : g ≤ n
    · obtain ⟨S, h1, h2⟩ := c (n + H n) g (h.trans (Nat.le_add_right _ _))
      exact ⟨S, h1, fun _ => h2⟩
    · exact ⟨∅, Nat.zero_le _, fun h' => absurd h' h⟩
  choose S card all using ex
  refine ⟨fun n => B (n + H n), by fun_prop, fun n => ⟨S n, card n, fun K _ A σ U t u hK hd good hu => ?_⟩⟩
  obtain ⟨Ω, N, sg, det, h1, h2⟩ := p n K A σ U t u hK hd good hu
  refine all n _ hd _ ⟨K, inferInstance, A, σ, U, t, u, Ω, N, rfl,
    ⟨hK.1.trans (Nat.le_add_right _ _), hK.2.trans (Nat.le_add_right _ _)⟩,
    fun w E h => good w E (lt_of_le_of_lt (Nat.le_add_right _ _) h), hu, sg, det, h1, fun z hz => ?_, rfl⟩
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (H n) n)
  have h3 : u ((H n).factorial • N *ᵥ z) = 0 := h2 z hz
  rw [map_nsmul] at h3
  rw [hq, mul_nsmul, h3, nsmul_zero]

end AuxNs4304
