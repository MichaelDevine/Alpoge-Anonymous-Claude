import Proofs.Matrix.MatrixDetIdeal4
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixDetIdealLe6
import Proofs.Matrix.MatrixPrime2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs6655
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_6650
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V T : aux_sym_8950 p W m}
  {β : A →+* B}
def detRingHomDef : Prop := AuxNs3454 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 2)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun p _ _ H μ _ _ => ∀ (A : Type) [CommRing A], AuxNs4262 p A → aux_sym_4504.aux_sym_6424.AuxStruct77 H μ A ∧ ∀ (σ : A →+* A) N, ∀ x ∈ AuxNs420 p H μ σ N,
  AuxNs6441 H μ x ∧ ∀ (B : Type) [CommRing B] (j : A →+* B), IsRegular (p : B) → IsRegular (x.map j).det
theorem aux_sym_5820 : detRingHomDef := fun _ _ H s => (aux_lem_2426 s).aux_lem_508 fun c g => ⟨g.1, fun _ p μ hp l w A _ pa => by
  have G := (g.2 p μ hp l w).2 A _ pa.2 (mem_span_singleton_self _)
  have γ : aux_sym_5566.AuxStruct77 H A := ⟨isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.aux_sym_843),
    isUnit_of_mul_isUnit_left (y := 2) (by norm_num; exact G.aux_sym_843), G.k, fun i hi => by
      have := congrArg (Int.castRingHom A).mapMatrix (s.aux_sym_8728 i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from aux_sym_5566.aux_sym_7816 i] at this
      rw [aux_sym_5566.aux_sym_7816]; exact this⟩
  refine ⟨G, ?_⟩
  rintro σ N _ ⟨ν, k, ⟨h, -⟩, -, rfl⟩
  refine ⟨aux_sym_3805 (aux_lem_29681 _) (aux_sym_8275 fun i j => not_imp_comm.1 ((γ.aux_le_lem_5300 h).2 i j)), fun B _ j r => ?_⟩
  rw [Matrix.map_mul, det_mul, eq_of_ring_hom_lem_414, aux_sym_2809, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact (r.pow _).mul (aux_sym_1904 ((γ.aux_lem_22736 h).1.map j.mapMatrix)).isRegular⟩
end aux_sym_6671.aux_sym_6390.AuxNs6655
