import Proofs.MvPolynomial.MvpolyPolyMatrix172
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Derivation.DerivationMatrixIdeal3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54
open Lie (AuxNs120)
open aux_sym_7836 (AuxNs4060)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over auxDef_12172)
open Ideal (mem_span_singleton)
section
variable {P : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → ℕ → Prop}
  {Q : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → Prop}
theorem of_prime_lem_150 (h : ∀ D C p [Fact p.Prime] (e : aux_sym_6649 D C p), Top.auxDef_13952 D → 3 < p → Q e) : AuxNs5550 (h_step_10426 := (Nat.mul 30 (aux_sym_4729.Y.aux_sym_326 1))) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => Q e :=
  fun D C _ s => ⟨3, three_pos, fun p _ e _ l => h D C p e s l⟩
theorem aux_lem_13796 {h_step_30131 h_step_30465 : ℕ} {h_step_29970 h_step_17813 : aux_sym_4729.Y.AuxStruct232} (h : AuxNs5550 (h_step_10426 := h_step_30131) (Sₜ := h_step_29970) P) (k : AuxNs5550 (h_step_10426 := h_step_30465) (Sₜ := h_step_17813) fun e _ => ∀ c, P e c → Q e) : AuxNs5550 (h_step_10426 := (Nat.mul 30 (Nat.add (Nat.add (aux_sym_4729.Y.aux_sym_326 1) h_step_30131) h_step_30465))) (Sₜ := (h_step_29970).aux_decl_400 (h_step_17813)) fun e _ => Q e := fun D C g s =>
  let (.intro (b := _) c ⟨_, h⟩) := h D C g s
  let (.intro (b := _) c' ⟨_, k⟩) := k D C g s
  ⟨c + c', by omega, fun p _ e u l => k p e u (by omega) c (h p e u (by omega))⟩
end
theorem aux_lem_19660 {h_step_30131 : ℕ} {h_step_29970 : aux_sym_4729.Y.AuxStruct232} {P : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : AuxNs6407 (h_step_10426 := h_step_30131) (Sₜ := h_step_29970) P) : AuxNs5550 (h_step_10426 := (Nat.mul 30 (Nat.add (aux_sym_4729.Y.aux_sym_326 1) h_step_30131))) (Sₜ := h_step_29970) fun e c => P e.toLoc c := fun _ _ g _ =>
  (h g.toAuxStruct242).aux_lem_508 fun _ h => ⟨h.1, fun p _ e u l => h.2 p e.toLoc (congrArg AuxStruct292.toAuxStruct242 u) l⟩
theorem aux_lem_30201 {h_step_30131 : ℕ} {h_step_29970 : aux_sym_4729.Y.AuxStruct232} {P : ∀ (_ : ℕ) {n l : ℕ}, AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → ℕ → Prop} (h : AuxNs3454 (h_step_10426 := h_step_30131) (Sₜ := h_step_29970) P) :
    AuxNs6407 (h_step_10426 := (Nat.mul 30 (Nat.add (aux_sym_4729.Y.aux_sym_326 1) h_step_30131))) (Sₜ := h_step_29970) fun {p} e c => P p e.H e.μ ⊤ c := fun s => (h _ _ s.H s.hH.1).aux_lem_508 fun c h => ⟨h.1, fun p e u l => by
  subst u
  exact h.2 ⊤ p e.μ e.v.hp.1 l (aux_sym_8164 e.toAuxStruct242)⟩
variable {p : ℕ}
section
variable {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' T : aux_sym_8950 p W m}
variable (w : aux_sym_4396 p W)
include w
end
section
variable {n l m m' : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  {a : AuxStruct76 n m R} {b : AuxStruct76 n m' R'} {g g' G G' G'' : aux_sym_5046 n A} {φ : A →+* A}
end
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {α β : aux_sym_5046 D.n ℚ} {d L L' N : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {a a' : aux_sym_9729 e L} {b : aux_sym_9729 e L'} {κ : aux_sym_5046 D.n (aux_sym_1633 p)} {y : aux_sym_3583 D.n ℝ}
end aux_sym_6671.aux_sym_6390
