import Proofs.Derivation.DerivationAlgHom2

noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs4238
open AuxNs6291 AuxNs3716
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (L : AuxNs2638)

omit [AuxNs699 k K] in
theorem alg_hom_ne_lem_8 (X : Frame k K) : ∀ c : k, X.x ≠ algebraMap k K c := by
  intro c h
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

omit [AuxNs699 k K] in
theorem aux_ne_zero_lem_23 (X : Frame k K) : X.x ≠ 0 := by
  have := alg_hom_ne_lem_8 X 0
  rwa [map_zero] at this

include L

theorem derivation_eq_lem_10 (X : Frame k K) (P : aux_sym_9762 k K) : ∃ (z : K) (aux_sym_1382 : Derivation k K K),
    P.aux_sym_61 z = 1 ∧ aux_sym_1382 z = 1 ∧ (∀ f, X.D f = X.D z * aux_sym_1382 f) ∧ X.K P = -P.aux_sym_61 (X.D z) := by
  obtain ⟨z, hz⟩ := L.fld_1474 k K P
  obtain ⟨aux_sym_1382, hDz⟩ := L.aux_sym_4124 k K z (alg_hom_ne_lem_9 L hz)
  refine ⟨z, aux_sym_1382, hz, hDz, fun f => ?_, L.fld_1197 k K X P z hz⟩
  have h := L.fld_949 k K aux_sym_1382 X.D z hDz
  conv_lhs => rw [h]
  rw [Derivation.smul_apply, smul_eq_mul]

theorem aux_lem_603 (P : aux_sym_9762 k K) : P.aux_sym_61 (1 : K) = 0 := by
  have := L.fld_124 k K P 1 one_ne_zero
  rwa [map_one] at this

theorem aux_le_lem_8365 (X : Frame k K) (P : aux_sym_9762 k K) :
    max 0 (-X.K P) ≤ 2 * max 0 (-P.aux_sym_61 X.x) ∧ (X.K P < 0 → P.aux_sym_61 X.x < 0) := by
  obtain ⟨z, aux_sym_1382, hz, hDz, h_step_9062, hK⟩ := derivation_eq_lem_10 L X P
  have h1 : X.D z * aux_sym_1382 X.x = 1 := by rw [← h_step_9062]; exact X.hD
  have ha : X.D z ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hb : aux_sym_1382 X.x ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have h2 := L.aux_sym_7194 k K P _ _ ha hb
  rw [h1, aux_lem_603 L] at h2
  have hx := aux_ne_zero_lem_23 X
  by_cases h0 : 0 ≤ P.aux_sym_61 X.x
  · have h3 := aux_lem_3550 L hz aux_sym_1382 hDz (Or.inr h0 : P.aux_decl_218 0 X.x)
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    refine ⟨?_, fun h => absurd h (by omega)⟩
    simp only [max_def]; split_ifs <;> omega
  · have h3 := of_derivation_lem_39 L hz aux_sym_1382 hDz hx
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    refine ⟨?_, fun _ => by omega⟩
    simp only [max_def]; split_ifs <;> omega

theorem aux_le_lem_6189 (X : Frame k K) (P : aux_sym_9762 k K) {f : K} (hf : f ≠ 0) (hD : X.D f ≠ 0) :
    max 0 (-P.aux_sym_61 (X.D f)) ≤ max 0 (X.K P) + 2 * max 0 (-P.aux_sym_61 f) := by
  obtain ⟨z, aux_sym_1382, hz, hDz, h_step_9062, hK⟩ := derivation_eq_lem_10 L X P
  rw [h_step_9062] at hD ⊢
  have ha : X.D z ≠ 0 := (mul_ne_zero_iff.mp hD).1
  have hb : aux_sym_1382 f ≠ 0 := (mul_ne_zero_iff.mp hD).2
  rw [L.aux_sym_7194 k K P _ _ ha hb]
  by_cases h0 : 0 ≤ P.aux_sym_61 f
  · have h3 := aux_lem_3550 L hz aux_sym_1382 hDz (Or.inr h0 : P.aux_decl_218 0 f)
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    simp only [max_def]; split_ifs <;> omega
  · have h3 := of_derivation_lem_39 L hz aux_sym_1382 hDz hf
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    simp only [max_def]; split_ifs <;> omega

end aux_sym_5167.aux_sym_7037.AuxNs4238
