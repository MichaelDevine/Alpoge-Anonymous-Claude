import Proofs.MvPolynomial.MvpolyMatrixDetLt2
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixSubringLe2
import Proofs.PowerSeries.PowerSeriesMatrixIdeal5
import Proofs.Matrix.MatrixIdealRingHom7
import Proofs.Matrix.MatrixIdealLocalRing5
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.X
open Matrix AuxStruct54 K aux_sym_6424 IsLocalRing MvPowerSeries
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121 Over)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p}
theorem aux_lt_lem_309 {h_step_30131 : ℕ} {h_step_29970 : aux_sym_4729.Y.AuxStruct232} {Q : ∀ {n l : ℕ}, aux_sym_7836.AuxNs4060 n l → ℕ → aux_sym_5566.AuxStruct24 l → Prop} (h : aux_sym_5566.AuxNs3516 (h_step_10426 := h_step_30131) (Sₜ := h_step_29970) Q) : AuxNs3010 (h_step_10426 := (Nat.mul 30 (Nat.add (aux_sym_4729.Y.aux_sym_326 1) h_step_30131))) (Sₜ := h_step_29970) fun {_ _ p _} e => ∃ c, c < p ∧ Q e.H c ⊤ :=
  fun _ _ g _ => let (.intro (b := _) c ⟨h0, u⟩) := h _ _ g.H g.hH.1; ⟨c, h0, fun _ _ _ t l => by subst t; exact ⟨c, l, u ⊤⟩⟩
theorem aux_exists_lem_541 {h_step_30131 : ℕ} {h_step_29970 : aux_sym_4729.Y.AuxStruct232} {Q : ∀ (_ : ℕ) {n l : ℕ}, aux_sym_7836.AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → ℕ → Prop} (h : AuxNs3454 (h_step_10426 := h_step_30131) (Sₜ := h_step_29970) Q) :
    AuxNs3010 (h_step_10426 := (Nat.mul 810000 (Nat.add (aux_sym_4729.Y.aux_sym_326 2) h_step_30131))) (Sₜ := h_step_29970) fun {_ _ p _} e => ∃ c, Q p e.H e.μ ⊤ c := aux_sym_6671.aux_sym_4504.X.AuxNs3010.up ( (aux_lt_lem_309 h).mono fun e ⟨c, l, u⟩ => ⟨c, u _ _ aux_decl_168 l (aux_sym_9586 e.toAuxStruct242)⟩)
theorem aux_exists_lem_268 {h_step_30131 : ℕ} {h_step_29970 : aux_sym_4729.Y.AuxStruct232} {Q : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : AuxNs6407 (h_step_10426 := h_step_30131) (Sₜ := h_step_29970) Q) : AuxNs3010 (h_step_10426 := (Nat.mul 30 (Nat.add (aux_sym_4729.Y.aux_sym_326 1) h_step_30131))) (Sₜ := h_step_29970) fun e => ∃ c, Q e.toLoc c :=
  fun _ _ g _ => let (.intro (b := _) c ⟨h0, u⟩) := h g.toAuxStruct242; ⟨c, h0, fun _ _ e t l => by subst t; exact ⟨c, u _ e.toLoc rfl l⟩⟩
theorem exists_of_prime_lem_7 {h_step_30131 : ℕ} {h_step_29970 : aux_sym_4729.Y.AuxStruct232} {Q : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → ℕ → Prop} (h : AuxNs5550 (h_step_10426 := h_step_30131) (Sₜ := h_step_29970) Q) : AuxNs3010 (h_step_10426 := (Nat.mul 30 (Nat.add (aux_sym_4729.Y.aux_sym_326 1) h_step_30131))) (Sₜ := h_step_29970) fun e => ∃ c, Q e c :=
  fun D C g s => let (.intro (b := _) c ⟨h0, u⟩) := h D C g s; ⟨c, h0, fun p _ e t l => ⟨c, u p e t l⟩⟩
theorem aux_lem_14530 (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) (fb : derivationIdealRingHomDef) (w : auxDef_6781) : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 4)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) AuxStruct224 := aux_sym_6671.aux_sym_4504.X.AuxNs3010.up ( ((aux_exists_lem_541 (aux_sym_10933.aux_lem_14530 ty nat aux_sym_7426)).aux_decl_400 ((aux_exists_lem_541 fb).aux_decl_400
  (aux_lt_lem_309 aux_sym_5566.aux_lem_31256))).mono fun _ ⟨⟨_, k⟩, ⟨_, f⟩, _, l, r⟩ => ⟨k, f, w, fun F _ A j h => (r F A (aux_sym_7252 w l j h)).2.1⟩)
variable {L L' d : ℕ} {a : AuxStruct121 e.w 𝒞 e.s L} {b : AuxStruct121 e.w 𝒞 e.s L'} {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {π : A}
  {x x' x'' : a.R →+* A} {Y Y' G G' k : aux_sym_5046 e.s.N A} {φ : A →+* A} {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : aux_sym_5046 D.n ℚ}
namespace AuxStruct224
variable (κ : AuxStruct224 e)
include κ
variable (ha : a ∈ e.𝒜 L)
include ha
section
variable (P : aux_sym_6279 p I π) (m : AuxNs462 (Ideal.span {π}) x x')
include P m
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
end
section
variable (P : AuxNs4262 p A) (l : Lift p φ)
include P l
variable (hb : b ∈ e.𝒜 L') (c : d.Coprime p) (h : aux_sym_10430 D D d α) (o : Over a b η g α)
include hb c h o
end
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
end AuxStruct224
theorem aux_lem_3399 (k : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 4)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) AuxStruct224) : idealRingHomCoprimeDef := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( k.mono fun _ κ _ _ _ ha _ hb _ _ _ _ c h o _ _ _ =>
  ⟨fun _ _ _ P l => κ.aux_iff_lem_173 ha P l hb c h o, fun _ _ _ _ P m => κ.aux_lem_24223 ha P m hb o⟩)
end aux_sym_6671.aux_sym_4504.X
