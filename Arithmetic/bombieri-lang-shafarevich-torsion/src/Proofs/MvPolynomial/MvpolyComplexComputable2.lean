import Proofs.MvPolynomial.MvpolyComplexComputableDefs
set_option autoImplicit false
noncomputable section
namespace aux_sym_4033.aux_sym_7037.AuxNs6673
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
end aux_sym_4033.aux_sym_7037.AuxNs6673

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace aux_sym_4033.aux_sym_7037.AuxNs6673
open MvPolynomial aux_sym_4970.AuxStruct245
variable {Γ Δ : AuxStruct232} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] {n u : Γ.α → ℕ} {F G : Γ.α → ℂ} {x : ∀ a, ι a → ℂ} {P Q : Γ.α → Prop}
def aux_sym_9930 (Γ : AuxStruct232) {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] (x : ∀ a, κ a → ι a → ℂ) : Prop := aux_sym_3583 Γ fun a (p : κ a × ι a) => x a p.1 p.2
theorem aux_sym_7769 {T : Type} [aux_decl_845 T] (i : T) : AuxStruct54 Γ (ι := fun _ => T) fun _ => i := ⟨fun _ => aux_decl_845.cd i, Primrec.const _, fun _ => rfl⟩
variable (K : aux_sym_4970.AuxStruct245.AuxStruct41)
include K
theorem aux_sym_7666 : aux_sym_328 Γ Γ fun a => a := (K.mor Γ fun _ => Unit).1
theorem aux_lem_31704 : AuxStruct54 (Γ.aux_sym_9982 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.1
theorem aux_lem_16437 (m : aux_sym_328 Γ Δ σ) {v : ∀ a, ι a} (h : AuxStruct54 Γ v) : AuxStruct54 Δ fun b => v (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 v h
theorem aux_sym_415 (m : aux_sym_328 Γ Δ σ) (v : aux_sym_3583 Γ x) {i : ∀ b, ι (σ b)} (h : AuxStruct54 Δ i) : aux_sym_2464 Δ fun b => x (σ b) (i b) := aux_decl_176 K (aux_sym_9982 K m h) v
theorem aux_lem_27635 (v : aux_sym_3583 Γ x) {i : ∀ a, ι a} (h : AuxStruct54 Γ i) : aux_sym_2464 Γ fun a => x a (i a) := aux_sym_415 K (aux_sym_7666 K) v h
theorem aux_lem_29191 (h : aux_sym_4937 Γ n) : aux_sym_6522 Γ fun a => Fin (n a) := (K.aux_sym_7902 Γ (fun _ => Unit) (fun _ => Unit) _).2.1 h
theorem option_lem_11 (h : aux_sym_6522 Γ ι) : aux_sym_6522 Γ fun a => Option (ι a) := ((K.aux_sym_7902 Γ ι ι fun _ => 0).2.2.1 h).1
theorem aux_sym_8804 (h : aux_sym_6522 Γ ι) (h' : aux_sym_6522 Γ κ) : aux_sym_6522 Γ fun a => ι a × κ a := (((K.aux_sym_7902 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').1
theorem aux_lem_26799 (t : aux_sym_6522 Γ ι) (h : aux_sym_4937 Γ n) : aux_sym_6522 Γ fun a => Fin (n a) → ι a := ((K.aux_sym_7902 Γ ι ι n).2.2.1 t).2.1 h
theorem aux_iff_lem_1897 {v : ∀ a, Fin (n a)} : AuxStruct54 Γ v ↔ aux_sym_4937 Γ fun a => (v a).1 := (K.aux_sym_7902 Γ (fun _ => Unit) (fun _ => Unit) n).2.2.2.1 v
theorem aux_iff_lem_1555 {v : ∀ a, ι a × κ a} : AuxStruct54 Γ v ↔ (AuxStruct54 Γ fun a => (v a).1) ∧ AuxStruct54 Γ fun a => (v a).2 := (K.aux_sym_7902 Γ ι κ fun _ => 0).2.2.2.2.1 v
theorem aux_decl_71 {i : ∀ a, ι a} {j : ∀ a, κ a} (h : AuxStruct54 Γ i) (h' : AuxStruct54 Γ j) : AuxStruct54 Γ fun a => (i a, j a) := (aux_iff_lem_1555 K (v := fun a => (i a, j a))).2 ⟨h, h'⟩
theorem aux_lem_20738 {w : ∀ a, Fin (n a) → ι a} {i : ∀ a, Fin (n a)} (h : AuxStruct54 Γ w) (h' : AuxStruct54 Γ i) : AuxStruct54 Γ fun a => w a (i a) :=
  (K.aux_sym_7902 Γ ι ι n).2.2.2.2.2.1 w i h h'
theorem aux_sym_6656 (h : aux_sym_4937 Γ n) (h' : aux_sym_4937 Γ u) : aux_sym_4937 Γ fun a => n a + u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_add
theorem aux_lem_10815 (h : aux_sym_4937 Γ n) (h' : aux_sym_4937 Γ u) : aux_sym_4937 Γ fun a => n a * u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_mul
theorem aux_lem_30180 (h : aux_sym_4937 Γ n) (h' : aux_sym_4937 Γ u) : aux_sym_4937 Γ fun a => n a ^ u a := (K.num.1 Γ n u h h').2.1
theorem aux_eq_lem_7934 (h : aux_sym_2464 Γ F) (h' : aux_sym_2464 Γ G) : aux_sym_4950 Γ fun a => F a = G a := (K.aux_sym_8752.1 Γ F G h h').1
theorem aux_sym_8062 (h : aux_sym_2464 Γ F) (h' : aux_sym_2464 Γ G) : aux_sym_2464 Γ fun a => F a * G a := (K.aux_sym_8752.1 Γ F G h h').2.2.1
theorem aux_lem_27928 (h : aux_sym_2464 Γ F) (h' : aux_sym_4937 Γ n) : aux_sym_2464 Γ fun a => F a ^ n a := (K.aux_sym_8752.1 Γ F F h h).2.2.2.2.1 n h'
theorem aux_lem_1255 (h : aux_sym_4950 Γ P) (h' : aux_sym_4950 Γ Q) : aux_sym_4950 Γ fun a => P a ∨ Q a := aux_decl_314 (aux_decl_375 K (aux_sym_6 K h) h') fun _ => or_iff_not_imp_left.symm
theorem aux_iff_lem_1788 (h : aux_sym_4950 Γ P) (h' : aux_sym_4950 Γ Q) : aux_sym_4950 Γ fun a => P a ↔ Q a := aux_decl_314 (aux_sym_5420 K (aux_decl_375 K h h') (aux_decl_375 K h' h)) fun _ => iff_def.symm
theorem aux_lem_19627 (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i : ∀ b, ι (σ b), AuxStruct54 Δ i → aux_sym_2464 Δ fun b => x (σ b) (i b)) : aux_sym_3583 Γ x := h _ _ (aux_sym_3 K) _ (aux_lem_31704 K)
theorem of_complex_lem_575 {S : ∀ a, Set (ι a → ℂ)} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, aux_sym_3583 Δ x → aux_sym_4950 Δ fun b => x b ∈ S (σ b)) : AuxStruct23 Γ S :=
  h _ _ (aux_sym_192 K) _ (aux_sym_4028 K)
theorem of_complex_lem_812 {x : ∀ a, κ a → ι a → ℂ} (m : aux_sym_328 Γ Δ σ) (h : aux_sym_9930 Γ x) : aux_sym_9930 Δ fun b => x (σ b) := by
  unfold aux_sym_9930 at h ⊢
  exact (aux_sym_5049 K m h :)
theorem of_complex_lem_195 {x : ∀ a, κ a → ι a → ℂ} (h : aux_sym_9930 Γ x) {j : ∀ a, κ a} (hj : AuxStruct54 Γ j) : aux_sym_3583 Γ fun a => x a (j a) := by
  unfold aux_sym_9930 at h
  exact aux_lem_19627 K (x := fun a => x a (j a)) fun _ _ m _ hi => (aux_sym_415 K m h (aux_decl_71 K (aux_lem_16437 K m hj) hi) :)
theorem aux_lem_4264 (hn : aux_sym_4937 Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ m, aux_sym_4937 Δ m → aux_sym_4950 Δ fun b => Φ (σ b) (m b)) : aux_sym_4950 Γ fun a => ∃ m ≤ n a, Φ a m :=
  (K.bdd Γ _ (aux_decl_215 K) n hn).1 Φ (h _ _ (aux_sym_3 K) _ (aux_lem_31704 K))
theorem exists_of_complex_lem_28 {Φ : Γ.α → ℂ → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ c, aux_sym_2464 Δ c → aux_sym_4950 Δ fun b => Φ (σ b) (c b)) : aux_sym_4950 Γ fun a => ∃ c, Φ a c :=
  aux_decl_314 (ex K (aux_decl_215 K) (R := fun a x => Φ a (x ())) (h _ _ (aux_sym_192 K) _ (aux_sym_415 K (aux_sym_7666 K) (aux_sym_4028 K (Γ := Γ) (ι := fun _ => Unit)) (i := fun _ => ())
    ⟨fun _ => 0, Primrec.const 0, fun _ => rfl⟩ :)))
    fun _ => ⟨fun ⟨_, k⟩ => ⟨_, k⟩, fun ⟨c, k⟩ => ⟨fun _ => c, k⟩⟩
theorem aux_lem_8131 {Φ : Γ.α → ℂ → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ c, aux_sym_2464 Δ c → aux_sym_4950 Δ fun b => Φ (σ b) (c b)) : aux_sym_4950 Γ fun a => ∀ c, Φ a c :=
  aux_decl_314 (aux_sym_6 K (exists_of_complex_lem_28 K (Φ := fun a c => ¬ Φ a c) fun Δ σ m c hc => aux_sym_6 K (h Δ σ m c hc))) fun _ => not_exists_not
section
variable [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι)
include t
theorem aux_lem_13968 {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i : ∀ b, ι (σ b), AuxStruct54 Δ i → aux_sym_4950 Δ fun b => Φ (σ b) (i b)) : aux_sym_4950 Γ fun a => ∀ i, Φ a i :=
  (K.aux_sym_8004.2.2 Γ ι t).1 Φ (h _ _ (aux_sym_3 K) _ (aux_lem_31704 K))
theorem aux_decl_477 {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i : ∀ b, ι (σ b), AuxStruct54 Δ i → aux_sym_4950 Δ fun b => Φ (σ b) (i b)) : aux_sym_4950 Γ fun a => ∃ i, Φ a i :=
  aux_decl_314 (aux_sym_6 K (aux_lem_13968 K t (Φ := fun a i => ¬ Φ a i) fun Δ σ m i hi => aux_sym_6 K (h Δ σ m i hi))) fun _ => not_forall_not
theorem aux_sym_8402 {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, aux_sym_3583 Δ x → aux_sym_4950 Δ fun b => Φ (σ b) (x b)) : aux_sym_4950 Γ fun a => ∃ x, Φ a x :=
  ex K t (h _ _ (aux_sym_192 K) _ (aux_sym_4028 K))
theorem aux_lem_8766 {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, aux_sym_3583 Δ x → aux_sym_4950 Δ fun b => Φ (σ b) (x b)) : aux_sym_4950 Γ fun a => ∀ x, Φ a x :=
  aux_decl_274 K t (h _ _ (aux_sym_192 K) _ (aux_sym_4028 K))
theorem aux_lem_21897 {Φ : ∀ a, ι a → ℂ} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i : ∀ b, ι (σ b), AuxStruct54 Δ i → aux_sym_2464 Δ fun b => Φ (σ b) (i b)) : aux_sym_2464 Γ fun a => ∑ i, Φ a i :=
  (K.aux_sym_8752.2.2.2 Γ ι t Φ (aux_lem_19627 K h)).1
theorem aux_lem_27953 {Φ : ∀ a, ι a → ℂ} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i : ∀ b, ι (σ b), AuxStruct54 Δ i → aux_sym_2464 Δ fun b => Φ (σ b) (i b)) : aux_sym_2464 Γ fun a => ∏ i, Φ a i :=
  (K.aux_sym_8752.2.2.2 Γ ι t Φ (aux_lem_19627 K h)).2.1
theorem complex_aux_5 {φ : ∀ a, (ι a → ℂ) → ι a → ℂ} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, aux_sym_3583 Δ x → aux_sym_3583 Δ fun b => φ (σ b) (x b)) (hn : aux_sym_4937 Γ n) (hx : aux_sym_3583 Γ x) :
    aux_sym_3583 Γ fun a => (φ a)^[n a] (x a) := (K.aux_sym_8752.2.2.2 Γ ι t x hx).2.2.2.2.2 φ n (h _ _ (aux_sym_192 K) _ (aux_sym_4028 K)) hn
theorem aux_eq_zero_lem_514 (hx : aux_sym_3583 Γ x) : aux_sym_4950 Γ fun a => x a = 0 :=
  aux_decl_314 (aux_lem_13968 K t (Φ := fun a i => x a i = 0) fun _ _ m _ hi => (aux_sym_3795 K (aux_sym_415 K m hx hi) :)) fun _ => ⟨fun h => _root_.funext h, fun h i => congrFun h i⟩
theorem complex_eq_lem_274 {y : ∀ a, ι a → ℂ} (hx : aux_sym_3583 Γ x) (hy : aux_sym_3583 Γ y) : aux_sym_4950 Γ fun a => ∃ c : ℂ, y a = c • x a :=
  aux_decl_314 (exists_of_complex_lem_28 K (Φ := fun a c => ∀ i, y a i = c * x a i) fun Δ σ m c hc =>
           aux_lem_13968 K (aux_decl_309 K m t) (Φ := fun b i => y (σ b) i = c b * x (σ b) i) fun _ _ m' _ hi =>
             (aux_eq_lem_7934 K (aux_sym_415 K m' (aux_sym_5049 K m hy) hi) (aux_sym_8062 K (aux_decl_176 K m' hc) (aux_sym_415 K m' (aux_sym_5049 K m hx) hi)) :))
    fun _ => exists_congr fun _ => ⟨fun h => _root_.funext h, fun h i => congrFun h i⟩
variable [∀ a, Fintype (κ a)] (t' : aux_sym_6522 Γ κ)
include t'
theorem of_complex_lem_491 {Φ : ∀ a, (κ a → ι a → ℂ) → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    aux_sym_9930 Δ x → aux_sym_4950 Δ fun b => Φ (σ b) (x b)) : aux_sym_4950 Γ fun a => ∀ x, Φ a x :=
  aux_decl_314 (aux_lem_8766 K (aux_sym_8804 K t' t) (Φ := fun a y => Φ a fun j i => y (j, i)) fun Δ σ m y hy => h Δ σ m (fun b j i => y b (j, i)) hy)
    fun _ => ⟨fun H x => H fun p => x p.1 p.2, fun H _ => H _⟩
theorem aux_lem_33366 {Φ : ∀ a, (κ a → ι a → ℂ) → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    aux_sym_9930 Δ x → aux_sym_4950 Δ fun b => Φ (σ b) (x b)) : aux_sym_4950 Γ fun a => ∃ x, Φ a x :=
  aux_decl_314 (aux_sym_6 K (of_complex_lem_491 K t t' (Φ := fun a x => ¬ Φ a x) fun Δ σ m x hx => aux_sym_6 K (h Δ σ m x hx))) fun _ => not_forall_not
end
theorem prod_lem_106 (hn : aux_sym_4937 Γ n) (hx : aux_sym_3583 Γ x) {w : ∀ a, Fin (n a) → ι a} (hw : AuxStruct54 Γ w) : aux_sym_2464 Γ fun a => ∏ i, x a (w a i) :=
  aux_lem_27953 K (aux_lem_29191 K hn) (Φ := fun a i => x a (w a i)) fun _ _ m _ hi => (aux_sym_415 K m hx (aux_lem_20738 K (aux_lem_16437 K m hw) hi) :)
theorem sum_prod_of_complex_lem_5 [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι) (hn : aux_sym_4937 Γ n) (hx : aux_sym_3583 Γ x) {c : ∀ a, (Fin (n a) → ι a) → ℂ} (hc : aux_sym_3583 Γ c) :
    aux_sym_2464 Γ fun a => ∑ w, c a w * ∏ i, x a (w i) :=
  aux_lem_21897 K (aux_lem_26799 K t hn) (Φ := fun a w => c a w * ∏ i, x a (w i)) fun _ _ m _ hw => by
    have h1 := aux_sym_415 K m hc hw
    have h2 := prod_lem_106 K (aux_sym_4826 K m hn) (aux_sym_5049 K m hx) hw
    exact (aux_sym_8062 K h1 h2 :)
theorem of_complex_lem_626 {g : ∀ a, ι a × κ a → ℂ} (v : aux_sym_3583 Γ g) {i : ∀ a, ι a} (h : AuxStruct54 Γ i) : aux_sym_3583 Γ fun a p => g a (i a, p) :=
  of_complex_lem_195 K (x := fun a i p => g a (i, p)) v h
end aux_sym_4033.aux_sym_7037.AuxNs6673
