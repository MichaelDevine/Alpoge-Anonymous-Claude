import Proofs.Matrix.MatrixDetIdealDefs3
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomLe
import Proofs.Matrix.MatrixIdealLocalRing7
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_10933
open Matrix aux_sym_6424 IsLocalRing
open aux_sym_7836 (AuxNs4060)
section
variable {n l : ℕ} {H : AuxNs4060 n l}
theorem aux_sym_3525 (aux_sym_1524 : aux_sym_5566.localRingSubringFinsetDef) (σ : aux_sym_5566.Std H) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 l).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 H))) (aux_sym_4729.Y.aux_sym_326 2) aux_sym_4729.Y.aux_sym_10453 fun c => aux_sym_2949 H c := by
  obtain ⟨c, -, h⟩ := σ.aux_le_lem_2507
  obtain ⟨c', -, h'⟩ := aux_sym_1524 n l H σ
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have aux_sym_4002 : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → aux_sym_5566.AuxNs149 c' (⊤ : Subring R) := fun u =>
    (aux_sym_4002 u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : aux_sym_5046 n R}, IsUnit ((c + c').factorial : R) → g ∈ aux_sym_5566.G H Λ ⊤ →
      auxDef_3608 H Λ g ∧ g⁻¹ ∈ aux_sym_5566.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.aux_lem_22736 m, fun i j z => by_contra fun k => z (aux_sym_5566.aux_sym_10.aux_mem_lem_1235 m i j k)⟩,
    ((h _ u).1.aux_lem_3476 m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (det_lem_27 a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((aux_lem_28887 a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (of_ring_hom_lem_48 a τ).1
  rw [aux_sym_5566.aux_sym_8422 (h _ u').1.two] at q'
  rw [aux_sym_5566.aux_sym_8422 t] at q
  obtain ⟨δ, ⟨d1, k, aux_sym_5336, aux_sym_5555⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', aux_sym_3657, aux_sym_9236⟩, -⟩ := (q 1).1 (aux_lem_28096 (Λ := ⊤)).1
  have mp : ∀ {δ : aux_sym_5046 n ℤ} {g k : aux_sym_5046 n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, aux_sym_5566.aux_sym_6413 τ t aux_sym_5336, mp aux_sym_5555⟩ ⟨d2, _, mul_mem (aux_sym_5566.aux_sym_6413 τ t aux_sym_3657) m, by
    rw [← mul_assoc, ← mp aux_sym_9236, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from aux_eq_lem_12856 (aux_sym_4002 u).isRegular (by
    rw [aux_sym_5555, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, aux_sym_9236, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_lem_27 (a1 u aux_sym_3657).1)])]
  exact mul_mem (a1 u aux_sym_3657).2 aux_sym_5336
end
variable {p m m' : ℕ} {e : Loc p} {Λ : aux_sym_5566.AuxStruct24 e.l} {R R' : Type} [CommRing R] [CommRing R'] {a : AuxStruct76 e.s.N m R} {b : AuxStruct76 e.s.N m' R'}
  {x x' x'' : R →+* e.w.V} {Y Y' : aux_sym_5046 e.s.N e.w.V} {π s t : e.w.V} {I : Ideal e.w.V} {η : R' →+* R} {Γ : aux_sym_5046 e.s.N R}
variable (v : AuxNs4262 p e.w.V)
include v
variable (K : AuxStruct224 p e.H e.μ Λ)
include K
variable (o : a.AuxNs149 p e.H e.μ Λ)
include o
end aux_sym_6671.aux_sym_4504.aux_sym_10933
