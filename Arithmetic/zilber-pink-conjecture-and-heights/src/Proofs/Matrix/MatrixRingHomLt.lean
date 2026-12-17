import Proofs.Matrix.MatrixIdealLocalRing14
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomLe
import Proofs.Matrix.MatrixIdealRingHom23
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs4163
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
open aux_sym_5566 (G AuxStruct242 aux_sym_8465)
variable {n l p c : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B : Type} [CommRing A] [CommRing B] {g g' : aux_sym_5046 n A}
theorem aux_lt_lem_731 (h : aux_sym_5566.localRingSubringFinsetDef) (σ : aux_sym_5566.Std H) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 l).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 H))) (aux_sym_4729.Y.aux_sym_326 2) aux_sym_4729.Y.aux_sym_10453 fun c => 0 < c ∧ aux_sym_3755 H c := by
  obtain ⟨c, c0, hc⟩ := h n l H σ
  obtain ⟨𝒟, -, hD⟩ := hc ⊤
  obtain ⟨c', -, aux_sym_9587⟩ := σ.aux_le_lem_2507
  refine ⟨c + c', by omega, aux_sym_9587 _ (by omega), fun R _ _ u g a F _ f hf => ?_⟩
  have γ := (aux_sym_9587 _ (by omega) R u).1
  have v : IsUnit (c.factorial : R) := aux_lem_14268 (by omega) u
  obtain ⟨δ, ⟨d, k, hk, e⟩, -⟩ := (hD R (aux_decl_7 v) g).1 a
  obtain ⟨δ₁, ⟨d₁, k₁, hk₁, e₁⟩, -⟩ := (hD R (aux_decl_7 v) 1).1 (aux_lem_28096 (Λ := ⊤)).1
  rw [aux_sym_5566.aux_sym_8422 γ.two] at hk hk₁
  have t : ∀ {δ : aux_sym_5046 n ℤ} {g k : aux_sym_5046 n R}, (c.factorial : R) • g = δ.map Int.cast * k →
      (c.factorial : F) • g.map f = δ.map Int.cast * k.map f := fun e => Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg f (congrFun₂ e i j)
  obtain rfl : δ = δ₁ := ((hD F (aux_decl_7 (of_ring_hom_lem_134 v f)) _).1 (aux_lem_16091 a f)).unique
    ⟨d, _, aux_sym_5566.aux_sym_8422 (γ.map f).two ▸ aux_sym_5566.aux_sym_6413 f γ.two hk, t e⟩
    ⟨d₁, _, aux_sym_5566.aux_sym_8422 (γ.map f).two ▸ mul_mem (aux_sym_5566.aux_sym_6413 f γ.two hk₁) hf, by
      rw [RingHom.mapMatrix_apply, ← Matrix.mul_assoc, ← t e₁, Matrix.map_one _ (map_zero f) (map_one f), smul_mul_assoc, one_mul]⟩
  obtain ⟨k', hk', e', -⟩ := γ.toAuxStruct77.aux_lem_3476 hk₁
  have : g = k' * k := aux_eq_lem_12856 v.isRegular (by
    rw [e, ← one_mul (k' * k), ← smul_mul_assoc, e₁, mul_assoc, ← mul_assoc k₁, e', one_mul])
  exact this ▸ mul_mem hk' hk
theorem aux_lem_32176 (h : aux_sym_5566.localRingSubringFinsetDef) : idealRingHomSubringDef_4 := fun _ _ _ σ => let (.intro (b := _) c ⟨c0, κ⟩) := aux_lt_lem_731 h σ
  ⟨c, c0, fun _ _ _ hp hc _ _ _ _ _ j a _ _ f hf =>
    ⟨a, fun _ _ f' => (κ.aux_sym_94 (of_prime_lem_152 hp hc j) a f').2 ((κ.aux_sym_94 (of_prime_lem_152 hp hc j) a f).1 hf)⟩⟩
end aux_sym_6671.aux_sym_6390.AuxNs4163
