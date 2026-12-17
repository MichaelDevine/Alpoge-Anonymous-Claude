import Proofs.MvPolynomial.MvpolyComplexComputableDefs
set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.MvpolyComplexNs11
open MvPolynomial aux_sym_4970.AuxStruct245
variable {Γ Δ Θ : AuxStruct232} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {P Q : Γ.α → Prop} {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] {N : Γ.α → ℕ}
theorem aux_decl_314 (h : aux_sym_4950 Γ P) (e : ∀ a, P a ↔ Q a) : aux_sym_4950 Γ Q := h.imp fun _ k => ⟨k.1, fun a => (e a).symm.trans (k.2 a)⟩
theorem aux_sym_2745 (c : ℕ) : aux_sym_4937 Γ fun _ => c := ⟨fun _ => c, Primrec.const c, fun _ => rfl⟩
theorem aux_lem_19778 (h : aux_sym_4937 Γ N) : aux_sym_4937 Γ fun a => N a + 1 := h.elim fun g k => ⟨fun x => g x + 1, Primrec.succ.comp k.1, fun a => congrArg (· + 1) (k.2 a)⟩
variable (K : AuxStruct41)
include K
theorem aux_sym_6 (h : aux_sym_4950 Γ P) : aux_sym_4950 Γ fun a => ¬ P a := (K.aux_sym_8004.1 Γ P P h).1
theorem aux_sym_5420 (h : aux_sym_4950 Γ P) (h' : aux_sym_4950 Γ Q) : aux_sym_4950 Γ fun a => P a ∧ Q a := (K.aux_sym_8004.1 Γ P Q h).2 h'
theorem aux_decl_375 (h : aux_sym_4950 Γ P) (h' : aux_sym_4950 Γ Q) : aux_sym_4950 Γ fun a => P a → Q a := aux_decl_314 (aux_sym_6 K (aux_sym_5420 K h (aux_sym_6 K h'))) fun _ => by tauto
theorem le {M : Γ.α → ℕ} (h : aux_sym_4937 Γ N) (h' : aux_sym_4937 Γ M) : aux_sym_4950 Γ fun a => N a ≤ M a := K.aux_sym_8004.2.1 _ _ ((K.num.1 Γ N M h h').2.2.2 _ Primrec.nat_le)
theorem aux_decl_215 : aux_sym_6522 Γ fun _ => Unit := (K.aux_sym_7902 Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem aux_sym_262 (h : aux_sym_4937 Γ N) : aux_sym_6522 Γ fun a => Fin (N a + 1) := (K.aux_sym_7902 Γ (fun _ => Unit) (fun _ => Unit) _).2.1 (aux_lem_19778 h)
theorem aux_sym_10448 (h : aux_sym_6522 Γ ι) (h' : aux_sym_6522 Γ κ) : aux_sym_6522 Γ fun a => ι a ⊕ κ a := (((K.aux_sym_7902 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem aux_sym_3 : aux_sym_328 Γ (Γ.aux_sym_9982 ι) Sigma.fst := (K.mor Γ ι).2.1
theorem aux_sym_192 : aux_sym_328 Γ (Γ.aux_sym_5049 ι) Sigma.fst := (K.mor Γ ι).2.2.1
theorem aux_sym_4028 : aux_sym_3583 (Γ.aux_sym_5049 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
theorem aux_decl_406 (m : aux_sym_328 Γ Δ σ) (m' : aux_sym_328 Δ Θ τ) : aux_sym_328 Γ Θ fun c => σ (τ c) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem aux_sym_6762 (m : aux_sym_328 Γ Δ σ) (h : aux_sym_4950 Γ P) : aux_sym_4950 Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem aux_decl_176 (m : aux_sym_328 Γ Δ σ) {F : Γ.α → ℂ} (h : aux_sym_2464 Γ F) : aux_sym_2464 Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem aux_decl_309 (m : aux_sym_328 Γ Δ σ) (h : aux_sym_6522 Γ ι) : aux_sym_6522 Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem aux_sym_4826 (m : aux_sym_328 Γ Δ σ) (h : aux_sym_4937 Γ N) : aux_sym_4937 Δ fun b => N (σ b) := ((K.mor Γ fun _ => ℕ).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 N h
theorem aux_sym_10818 (m : aux_sym_328 Γ Δ σ) {A : ∀ a, MvPolynomial (ι a) ℂ} (h : aux_sym_3715 Γ A) : aux_sym_3715 Δ fun b => A (σ b) :=
  ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem aux_sym_9982 (m : aux_sym_328 Γ Δ σ) {v : ∀ b, ι (σ b)} (h : AuxStruct54 Δ v) : aux_sym_328 (Γ.aux_sym_9982 ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v h
variable {S T : ∀ a, Set (ι a → ℂ)} {x y : ∀ a, ι a → ℂ}
theorem aux_sym_212 (m : aux_sym_328 Γ Δ σ) (h : AuxStruct23 Γ S) : AuxStruct23 Δ fun b => S (σ b) := aux_sym_6762 K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h
theorem aux_sym_5049 (m : aux_sym_328 Γ Δ σ) (h : aux_sym_3583 Γ x) : aux_sym_3583 Δ fun b => x (σ b) :=
  aux_decl_176 K (aux_sym_9982 K (aux_decl_406 K m (aux_sym_3 K (ι := fun b => ι (σ b)))) (K.mor Δ fun b => ι (σ b)).2.2.2.1) h
theorem aux_sym_2124 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : aux_sym_3583 Γ p) : aux_sym_3583 Γ fun a => p a ∘ .inl :=
  aux_decl_176 K (aux_sym_9982 K (ι := fun a => ι a ⊕ κ a) (aux_sym_3 K (ι := ι))
    ((K.aux_sym_7902 (Γ.aux_sym_9982 ι) (fun z => ι z.1) (fun z => κ z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ ι).2.2.2.1).2.1) h
theorem aux_sym_379 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : aux_sym_3583 Γ p) : aux_sym_3583 Γ fun a => p a ∘ .inr :=
  aux_decl_176 K (aux_sym_9982 K (ι := fun a => ι a ⊕ κ a) (aux_sym_3 K (ι := κ))
    ((K.aux_sym_7902 (Γ.aux_sym_9982 κ) (fun z => κ z.1) (fun z => ι z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ κ).2.2.2.1).2.2.1) h
theorem aux_sym_3795 {F : Γ.α → ℂ} (h : aux_sym_2464 Γ F) : aux_sym_4950 Γ fun a => F a = 0 :=
  aux_decl_314 (K.aux_sym_8752.1 Γ _ _ h (K.aux_sym_8752.1 Γ F F h h).2.2.2.1).1 fun _ => by rw [sub_self]
variable [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι)
include t
theorem aux_decl_274 {R : ∀ a, (ι a → ℂ) → Prop} (h : aux_sym_4950 (Γ.aux_sym_5049 ι) fun z => R z.1 z.2) : aux_sym_4950 Γ fun a => ∀ x, R a x := ((K.aux_sym_8004.2.2 Γ ι t).2 R h).1
theorem ex {R : ∀ a, (ι a → ℂ) → Prop} (h : aux_sym_4950 (Γ.aux_sym_5049 ι) fun z => R z.1 z.2) : aux_sym_4950 Γ fun a => ∃ x, R a x :=
  aux_decl_314 (aux_sym_6 K (aux_decl_274 K t (R := fun a x => ¬ R a x) (aux_sym_6 K h))) fun _ => not_forall_not
theorem aux_sym_5495 (h : AuxStruct23 Γ S) (v : aux_sym_3583 Γ x) : aux_sym_4950 Γ fun a => x a ∈ S a := ((K.aux_sym_8004.2.2 Γ ι t).2 (fun a x => x ∈ S a) h).2 x v
theorem aux_sym_4032 (h : aux_sym_3583 Γ x) (h' : aux_sym_3583 Γ y) : aux_sym_4950 Γ fun a => x a = y a :=
  aux_decl_314 ((K.aux_sym_8004.2.2 Γ ι t).1 (fun a i => x a i = y a i) (K.aux_sym_8752.1 _ _ _ h h').1) fun _ => funext_iff.symm
theorem nz : AuxStruct23 Γ fun a => {x : ι a → ℂ | x ≠ 0} :=
  aux_sym_6 K (aux_decl_314 ((K.aux_sym_8004.2.2 (Γ.aux_sym_5049 ι) _ (aux_decl_309 K (aux_sym_192 K) t)).1 (fun z i => z.2 i = 0) (aux_sym_3795 K (aux_sym_4028 K))) fun _ => funext_iff.symm)
theorem aux_sym_6682 (h : AuxStruct23 Γ S) (h' : AuxStruct23 Γ T) : aux_sym_4950 Γ fun a => S a ⊆ T a := aux_decl_274 K t (R := fun a x => x ∈ S a → x ∈ T a) (aux_decl_375 K h h')
theorem aux_sym_3644 (h : AuxStruct23 Γ S) (h' : AuxStruct23 Γ T) : aux_sym_4950 Γ fun a => S a = T a := aux_decl_314 (aux_sym_5420 K (aux_sym_6682 K t h h') (aux_sym_6682 K t h' h)) fun _ => Set.Subset.antisymm_iff.symm
theorem aux_sym_241 {z : ∀ a, κ a → ℂ} (h : aux_sym_3583 Γ x) (h' : aux_sym_3583 Γ z) : aux_sym_3583 Γ fun a => Sum.elim (x a) (z a) := (K.aux_sym_8752.2.2.2 Γ ι t x h).2.2.2.1 κ z h'
theorem aux_sym_6690 [∀ a, Fintype (κ a)] (t' : aux_sym_6522 Γ κ) {φ : ∀ a, (ι a → ℂ) → κ a → ℂ} (h : AuxStruct23 Γ S) (v : aux_sym_3583 (Γ.aux_sym_5049 ι) fun z => φ z.1 z.2) :
    AuxStruct23 Γ fun a => φ a '' S a :=
  ex K (Γ := Γ.aux_sym_5049 κ) (aux_decl_309 K (aux_sym_192 K) t) (R := fun z x => x ∈ S z.1 ∧ φ z.1 x = z.2) (aux_sym_5420 K (aux_sym_212 K (aux_sym_192 K) h)
    (aux_sym_4032 K (aux_decl_309 K (aux_decl_406 K (aux_sym_192 K) (aux_sym_192 K)) t') (aux_sym_5049 K ((K.mor Γ ι).2.2.2.2.2 (Γ.aux_sym_5049 κ) _ (aux_sym_192 K)).2.2.1 v) (aux_sym_5049 K (aux_sym_192 K) (aux_sym_4028 K))))
end aux_sym_4970.MvpolyComplexNs11
