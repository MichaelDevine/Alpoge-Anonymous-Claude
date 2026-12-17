module
public import Proofs.Galois.GaloisNumberFieldMatrix37
public import Proofs.NumberField.NumberFieldPlaceSubmodule6
public import Proofs.Matrix.MatrixDetPrimeEq4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

structure AuxNs610 (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) where
  ε : ℕ → 𝓞 L
  hε : idealDef_36 P ε
  aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N
  hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → ε N ∈ h_step_53303 ^ N
  u : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  u' : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  hu : auxDef_8472 (h.A.pl P).T h.ω ε u
  hu' : auxDef_8472 (h.A.pl P).T h.ω (fun N => 1 - ε N) u'
  hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ aux_sym_504 L P 𝔓
  aux_sym_10660 : AuxNs521 (h.A.pl P).T h.ω P 𝔓 u (aux_sym_504 L P 𝔓)
  a : aux_sym_10660.T'.AuxStruct247 (aux_sym_4202 aux_sym_247)
  ha : ∀ (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ], ∀ S ∈ aux_sym_10660.T'.C κ,
    aux_sym_10660.J κ (a.app g S) = (h.A.aux_sym_2198 P).app g (aux_sym_10660.J κ S)

theorem aux_lem_16867 {O : Type} [CommRing O] {P : ℕ} {ε : ℕ → O} (hε : idealDef_36 P ε) :
    idealDef_36 P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · have h1 : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
    rw [h1]
    exact (hε N).1
  · have h2 : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
    rw [h2]
    exact neg_mem (hε N).2

theorem AuxNs610.aux_nonempty_lem {P : Nat.Primes} (hP : aux_sym_8606 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h_step_56202 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) : Nonempty (h.AuxNs610 P 𝔓) := by
  obtain ⟨ε, hε, aux_sym_3785, hε0⟩ := ideal_ne_lem_3 hP 𝔓 h_step_56202
  obtain ⟨val, aux_sym_1515, aux_sym_10432⟩ := aux_lem_16876 hP 𝔓 h_step_56202
  obtain ⟨hf, hcard⟩ := card_lt_of_ideal_lem (L := L) 𝔓 h_step_56202
  obtain ⟨u, hu⟩ := aux_exists_lem_66 (h.A.pl P).T h.ω (h.A.aux_lem_13515 P) hε
  obtain ⟨u', hu'⟩ := aux_exists_lem_66 (h.A.pl P).T h.ω (h.A.aux_lem_13515 P) (aux_lem_16867 hε)
  obtain ⟨aux_sym_10660, -⟩ := eq_of_matrix_det_lem_93 (h.A.pl P).T h.ω (h.A.aux_lem_13515 P) hε 𝔓 val aux_sym_1515 aux_sym_10432 aux_sym_3785 hε0 hu
    (aux_sym_504 L P 𝔓) hf hcard (fun p hp => aux_sym_4249.AuxNs2181.det_of_matrix_lem_15 h.A P hp)
  obtain ⟨a, ha⟩ := eq_of_ideal_lem_67 (h.A.aux_lem_13515 P) hε hu aux_sym_10660 (h.A.aux_sym_2198 P)
  exact ⟨⟨ε, hε, aux_sym_3785, hε0, u, u', hu, hu', hcard, aux_sym_10660, a, ha⟩⟩

end Ext

end aux_sym_9833.Field
