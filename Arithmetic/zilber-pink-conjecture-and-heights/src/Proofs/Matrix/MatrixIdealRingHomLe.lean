import Proofs.Polynomial.PolyMatrixDetDefs6
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealRingHom23
import Proofs.Matrix.MatrixIdealRingHom5
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_10278
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424
open aux_sym_6671.aux_sym_6522 (AuxNs4585 aux_sym_3139 of_ideal_ring_hom_lem_14 aux_lem_4758 of_ring_hom_lem_98 aux_le_lem of_prime_lem_49 aux_lem_8855 aux_sym_9612 eq_zero_of_ideal_lem_4)
open aux_sym_7836 (AuxNs4060)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ Λ' : aux_sym_5566.AuxStruct24 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : AuxStruct76 n m R} {b : AuxStruct76 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : aux_sym_5046 n A}
  {Z Z' : aux_sym_3583 n A}
theorem aux_lem_14530 (s : aux_sym_5566.Std H) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 l).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 H))) (aux_sym_4729.Y.aux_sym_326 3) aux_sym_4729.Y.aux_sym_10453 fun c => 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → AuxStruct224 p H μ := by
  obtain ⟨c, c0, h⟩ := aux_lem_2426 s
  obtain ⟨c1, -, h1⟩ := aux_sym_6671.aux_sym_6522.aux_lem_3331 _ _ H s
  obtain ⟨c2, -, h2⟩ := aux_sym_6671.aux_sym_6522.aux_lem_1726 _ _ H s
  refine ⟨c + c1 + c2, by omega, fun p μ hp u w => ?_⟩
  obtain ⟨o, E⟩ := h p μ hp (by omega) w
  refine ⟨hp, by omega, fun P => E _ _ P.2 (mem_span_singleton_self _), fun {A _ Λ g} P h => ?_, fun ok P aux_sym_4565 f =>
    (((h1 _ p μ hp (by omega) w _ _ _ ok _ _ _ P aux_sym_4565).2 _ f).imp_right And.left), fun ok P z x =>
    (h2 _ p μ hp (by omega) w _ _ _ ok _ _ _ x (of_prime_lem_49 hp (by omega) P)).1 _ z⟩
  have E := E _ _ P.2 (mem_span_singleton_self _)
  have aux_sym_843 : IsUnit (2 * 3 : A) := by convert E.aux_sym_843 using 1; norm_num
  have γ : aux_sym_5566.AuxStruct77 H A := ⟨isUnit_of_mul_isUnit_left aux_sym_843, isUnit_of_mul_isUnit_right aux_sym_843, E.k, fun i hi => by
    have := congrArg (Int.castRingHom A).mapMatrix (s.aux_sym_8728 i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from aux_sym_5566.aux_sym_7816 i] at this
    rw [aux_sym_5566.aux_sym_7816]; exact this⟩
  obtain ⟨g', -, e⟩ := aux_sym_5566.aux_sym_10.aux_lem_3476 γ h
  exact ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse e), aux_sym_5566.aux_sym_10.aux_lem_5962 γ h⟩, fun i j z => by_contra fun c =>
    z (aux_sym_5566.aux_sym_10.aux_mem_lem_1235 h i j c)⟩
theorem aux_lem_10517 {Q : ∀ (_ : ℕ) {n l : ℕ}, AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → ℕ → Prop}
    (h : ∀ p n l (H : AuxNs4060 n l) μ Λ c, AuxStruct224 p H μ → Q p H μ Λ c) : AuxNs3454 (h_step_10426 := (Nat.mul 30 (aux_sym_4729.Y.aux_sym_326 4))) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) Q :=
  fun n l H s => (aux_lem_14530 s).aux_lem_508 fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c (a.2 p μ hp b w)⟩
namespace AuxStruct224
variable (K : AuxStruct224 p H μ) (ok : a.AuxNs149 p H μ Λ) (P : AuxNs4262 p A)
include K ok P
end AuxStruct224
theorem aux_lem_11012 : ringHomDef_61 := aux_sym_6671.aux_sym_4504.AuxNs945.up ( aux_lem_10517 fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ _ _ _ _ _ _ _ _ h_step_33489 fl f c _ _ _ _ P _ => K.aux_lem_22679 ok P h_step_33489 fl f c)
end aux_sym_6671.aux_sym_6390.aux_sym_10278
