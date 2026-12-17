import Proofs.Matrix.MatrixSubmoduleIdealEq4
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomLe
import Proofs.Matrix.MatrixMod29
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5168
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
open aux_sym_10 (AuxNs1249 aux_sym_10328)
open aux_sym_4504 (AuxNs4262 Lift aux_sym_2935)
open aux_sym_6390 (aux_sym_6695 aux_sym_7783 AuxNs420 aux_sym_7044 aux_sym_2809)
variable {n l p N : ℕ} {H : AuxNs4060 n l} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {μ : Fin l → ℤ} {σ : W →+* W}
theorem local_ring_prime_le_lem (aux_sym_7314 : aux_sym_4504.auxDef_6781) (s : aux_sym_4504.AuxStruct242) (c₁ : ℕ) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 s).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 c₁)) (aux_sym_4729.Y.aux_sym_326 2) aux_sym_4729.Y.aux_sym_10453 fun c => 0 < c ∧ ∀ p (e : aux_sym_4504.Loc p), e.toAuxStruct242 = s → c < p → c₁ < p ∧ p.Prime ∧ AuxNs4262 p e.W ∧
    (aux_sym_6695 p e.W).IsMaximal ∧ Lift p e.ringHomDef_149 ∧ (∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1) ∧ Core p e.H e.μ e.ringHomDef_149 ∧ ∃ c₀, aux_sym_5908 e.H c₀ ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → aux_sym_8465 e.H R ∧ AuxNs1249 e.H R ∧ IsUnit (c₀.factorial : R) := by
  obtain ⟨a, a0, ha⟩ := s.hH.1.aux_le_lem_2507
  obtain ⟨b, -, hb⟩ := aux_lem_4227 _ _ s.H s.hH.1
  refine ⟨a + b + c₁, by omega, ?_⟩
  rintro p e rfl h
  have hp := e.v.hp.1
  obtain ⟨d, P, -, L, -⟩ := aux_sym_7314.2 p e
  have aux_sym_1524 : aux_sym_5908 e.H b := (hb ⊤).imp fun _ x => x.2
  have q : ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → aux_sym_8465 e.H R ∧ AuxNs1249 e.H R ∧ IsUnit (b.factorial : R) :=
    fun R _ _ u => and_assoc.1 ⟨ha a le_rfl R (of_prime_lem_152 hp u (by omega)), of_prime_lem_152 hp u (by omega)⟩
  have M : (aux_sym_6695 p e.W).IsMaximal := by
    obtain ⟨-, x, y⟩ := d
    rw [show (⟨e.ϖ.1, x⟩ : e.W) = p from Subtype.ext e.hϖ] at y
    rw [aux_sym_6695, ← y]
    exact IsLocalRing.maximalIdeal.isMaximal e.W
  have hμ : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega
  have U := aux_sym_10.aux_sym_1959 d
  let c := Rat.castHom e.K
  let ϖ : ℚˣ := .mk0 p (Nat.cast_ne_zero.2 hp.ne_zero)
  have e1 : Units.map c ϖ = e.ϖ := Units.ext ((map_natCast c p).trans e.hϖ.symm)
  let ι : (e.W.comap c).toSubring →+* e.W := (c.comp (Subring.subtype _)).codRestrict e.W fun a => a.2
  have : IsLocalRing (e.W.comap c).toSubring := inferInstanceAs (IsLocalRing (e.W.comap c))
  have aux_sym_1323 := q (e.W.comap c).toSubring fun u => aux_sym_344 M (map_natCast ι p ▸ u.map ι)
  refine ⟨by omega, hp, P, M, L, hμ, aux_sym_216 (ϖ := ϖ) rfl ⟨natCast_mem _ p, fun r => ?_, fun x => ?_⟩ ι
    (fun x => Subtype.ext (map_ratCast e.σ x.1)) aux_sym_1323.2.1 aux_sym_1323.2.2 aux_sym_1524 hμ hp, b, aux_sym_1524, q⟩
  · rw [← U.pow r, ← e1, ← map_zpow]; rfl
  · obtain ⟨r, ε, h1, h2⟩ := U.fac (Units.map c x)
    rw [← e1, ← map_zpow, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at h2
    exact ⟨r, (ϖ ^ r)⁻¹ * x, by subst h2; exact h1, (mul_inv_cancel_left _ _).symm⟩
end aux_sym_6671.AuxNs5168
