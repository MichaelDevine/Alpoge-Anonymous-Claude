import Proofs.MvPolynomial.MvpolyDetLinearMap3
import Proofs.WittVector.WittMvpolyRingHom19

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs5079

private abbrev mvpolySubalgebraDef_2 (K : Type) [Field K] {r n : ℕ} (S : Set (aux_sym_384 (auxDef_2553 r n))) :
    Subalgebra K (AuxStruct4 (AuxStruct4 K (auxDef_2553 r n)) (auxDef_2553 r n)) :=
  (MvPolynomial.mapAlgHom (σ := aux_sym_384 (auxDef_2553 r n)) (supported K S).val).range

private theorem aux_sym_3253 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ} {S : Set (aux_sym_384 (auxDef_2553 r n))}
    (hS : AuxNs311 S) {u : aux_sym_384 (auxDef_2553 r n)} (hu : u ∈ S) :
    aux_sym_1175 p (auxDef_2553 r n) K (X u) ∈ mvpolySubalgebraDef_2 K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ mvpolySubalgebraDef_2 K S := fun t ht =>
    ⟨C ⟨X t, mvpoly_mem_lem_8 ht⟩, by simp⟩
  have hX : ∀ t, (X t : AuxStruct4 (AuxStruct4 K (auxDef_2553 r n)) (auxDef_2553 r n)) ∈ mvpolySubalgebraDef_2 K S := fun t => ⟨X t, by simp⟩
  have hc : aux_decl_454 p K u ∈ mvpolySubalgebraDef_2 K S :=
    mem_of_subring_lem_14 u (mvpolySubalgebraDef_2 K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : aux_sym_1175 p (auxDef_2553 r n) K (X u) = aux_decl_454 p K u + C (X u) + X u := by rw [aux_decl_454]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem aux_lem_5495 : primeDef_154 := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (mvpolySubalgebraDef_2 K S).comap (aux_sym_1175 p (auxDef_2553 r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact aux_sym_3253 p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = aux_sym_1175 p (auxDef_2553 r n) K F := hG
  change ((aux_sym_1175 p (auxDef_2553 r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end aux_sym_5167.aux_sym_9444
