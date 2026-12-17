import Proofs.MvPolynomial.MvpolyComplexComputableDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.MvpolyComplexNs9
open aux_sym_4970.AuxStruct245 MvPolynomial
variable (K : AuxStruct41) {Γ Δ : AuxStruct232} {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] {P Q : Γ.α → Prop} {F G : Γ.α → ℂ} {n n' : Γ.α → ℕ}
  {x y : ∀ a, ι a → ℂ} {v : ∀ a, ι a} {A B : ∀ a, MvPolynomial (ι a) ℂ}

theorem aux_decl_314 (h : aux_sym_4950 Γ P) (e : ∀ a, Q a ↔ P a) : aux_sym_4950 Γ Q := (funext fun a => propext (e a) : Q = P) ▸ h
theorem aux_lem_26654 (h : aux_sym_2464 Γ F) (e : ∀ a, G a = F a) : aux_sym_2464 Γ G := (funext e : G = F) ▸ h
theorem aux_sym_7769 (Γ : AuxStruct232) {T : Type} [aux_decl_845 T] (c : T) : AuxStruct54 Γ (ι := fun _ => T) fun _ => c := ⟨fun _ => aux_decl_845.cd c, Primrec.const _, fun _ => rfl⟩
include K
variable (Γ ι) in
theorem aux_lem_409 : aux_sym_328 Γ (Γ.aux_sym_9982 ι) Sigma.fst := (K.mor Γ ι).2.1
variable (Γ ι) in
theorem aux_sym_5312 : aux_sym_328 Γ (Γ.aux_sym_5049 ι) Sigma.fst := (K.mor Γ ι).2.2.1
variable (Γ ι) in
theorem aux_decl_434 : AuxStruct54 (Γ.aux_sym_9982 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.1
variable (Γ ι) in
theorem aux_decl_40 : aux_sym_3583 (Γ.aux_sym_5049 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
section
variable {σ : Δ.α → Γ.α} (m : aux_sym_328 Γ Δ σ)
include m
theorem aux_sym_9701 {Θ : AuxStruct232} {τ : Θ.α → Δ.α} (m' : aux_sym_328 Δ Θ τ) : aux_sym_328 Γ Θ (σ ∘ τ) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem aux_sym_6514 (h : aux_sym_4950 Γ P) : aux_sym_4950 Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem aux_sym_5665 (h : aux_sym_2464 Γ F) : aux_sym_2464 Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem aux_sym_9633 (h : aux_sym_6522 Γ ι) : aux_sym_6522 Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem aux_sym_2382 (h : AuxStruct54 Γ v) : AuxStruct54 Δ fun b => v (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 v h
theorem aux_sym_5409 (h : aux_sym_3715 Γ A) : aux_sym_3715 Δ fun b => A (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem aux_sym_2443 (h : aux_sym_3583 Γ x) {v : ∀ b, ι (σ b)} (aux_sym_6589 : AuxStruct54 Δ v) : aux_sym_2464 Δ fun b => x (σ b) (v b) := (aux_sym_5665 K (((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v aux_sym_6589) h :)
theorem aux_sym_1632 (h : aux_sym_3583 Γ x) : aux_sym_3583 Δ fun b => x (σ b) := (aux_sym_2443 K (aux_sym_9701 K m (aux_lem_409 K Δ fun b => ι (σ b))) h (aux_decl_434 K Δ fun b => ι (σ b)) :)
theorem pS {S : ∀ a, Set (ι a → ℂ)} (h : AuxStruct23 Γ S) : AuxStruct23 Δ fun b => S (σ b) := (aux_sym_6514 K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h :)
end
theorem aux_sym_2072 (h : aux_sym_3583 Γ x) (aux_sym_6589 : AuxStruct54 Γ v) : aux_sym_2464 Γ fun a => x a (v a) := (aux_sym_2443 K (K.mor Γ ι).1 h aux_sym_6589 :)
theorem aux_lem_440 (h : aux_sym_4950 Γ P) : aux_sym_4950 Γ fun a => ¬ P a := (K.aux_sym_8004.1 Γ P P h).1
theorem aux_sym_5420 (h : aux_sym_4950 Γ P) (h' : aux_sym_4950 Γ Q) : aux_sym_4950 Γ fun a => P a ∧ Q a := (K.aux_sym_8004.1 Γ P Q h).2 h'
theorem aux_decl_375 (h : aux_sym_4950 Γ P) (h' : aux_sym_4950 Γ Q) : aux_sym_4950 Γ fun a => P a → Q a := aux_decl_314 (aux_lem_440 K (aux_sym_5420 K h (aux_lem_440 K h'))) fun _ => by tauto
theorem aux_lem_6434 (h : aux_sym_4950 Γ P) (h' : aux_sym_4950 Γ Q) : aux_sym_4950 Γ fun a => P a ∨ Q a := aux_decl_314 (aux_decl_375 K (aux_lem_440 K h) h') fun _ => by tauto
theorem aux_sym_1824 (h : aux_sym_4950 Γ P) (h' : aux_sym_4950 Γ Q) : aux_sym_4950 Γ fun a => P a ↔ Q a := aux_decl_314 (aux_sym_5420 K (aux_decl_375 K h h') (aux_decl_375 K h' h)) fun _ => iff_def
theorem eq (h : aux_sym_2464 Γ F) (h' : aux_sym_2464 Γ G) : aux_sym_4950 Γ fun a => F a = G a := (K.aux_sym_8752.1 Γ F G h h').1
theorem ad (h : aux_sym_2464 Γ F) (h' : aux_sym_2464 Γ G) : aux_sym_2464 Γ fun a => F a + G a := (K.aux_sym_8752.1 Γ F G h h').2.1
theorem aux_sym_255 (h : aux_sym_2464 Γ F) (h' : aux_sym_2464 Γ G) : aux_sym_2464 Γ fun a => F a * G a := (K.aux_sym_8752.1 Γ F G h h').2.2.1
theorem aux_sym_6786 (h : aux_sym_2464 Γ F) (h' : aux_sym_2464 Γ G) : aux_sym_2464 Γ fun a => F a - G a := (K.aux_sym_8752.1 Γ F G h h').2.2.2.1
theorem aux_sym_9569 (h : aux_sym_2464 Γ F) (h' : aux_sym_4937 Γ n) : aux_sym_2464 Γ fun a => F a ^ n a := (K.aux_sym_8752.1 Γ F F h h).2.2.2.2.1 n h'
theorem aux_decl_148 (Γ : AuxStruct232) : aux_sym_2464 Γ fun _ => 0 := aux_lem_26654 (K.aux_sym_8752.2.1 Γ _ (aux_sym_7769 Γ (0 : ℤ))) fun _ => Int.cast_zero.symm
theorem aux_decl_162 (Γ : AuxStruct232) : aux_sym_2464 Γ fun _ => 1 := aux_lem_26654 (K.aux_sym_8752.2.1 Γ _ (aux_sym_7769 Γ (1 : ℤ))) fun _ => Int.cast_one.symm
theorem aux_lem_11114 (h : aux_sym_4937 Γ n) (h' : aux_sym_4937 Γ n') : aux_sym_4937 Γ fun a => n a + n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_add
theorem aux_lem_20048 (h : aux_sym_4937 Γ n) (h' : aux_sym_4937 Γ n') : aux_sym_4937 Γ fun a => n a - n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_sub
theorem aux_lem_30096 (h : aux_sym_4937 Γ n) (h' : aux_sym_4937 Γ n') : aux_sym_4937 Γ fun a => n a * n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_mul
theorem aux_sym_10707 (h : aux_sym_4937 Γ n) (h' : aux_sym_4937 Γ n') : aux_sym_4950 Γ fun a => n a ≤ n' a := K.aux_sym_8004.2.1 Γ _ ((K.num.1 Γ n n' h h').2.2.2 _ Primrec.nat_le)
theorem aux_sym_4131 (Γ : AuxStruct232) : aux_sym_6522 Γ fun _ => Unit := (K.aux_sym_7902 Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem aux_sym_7006 (h : aux_sym_4937 Γ n) : aux_sym_6522 Γ fun a => Fin (n a) := (K.aux_sym_7902 Γ (fun _ => Unit) (fun _ => Unit) n).2.1 h
theorem aux_lem_605 (Γ : AuxStruct232) : aux_sym_6522 Γ fun _ => Fin 2 := aux_sym_7006 K (aux_sym_7769 Γ 2)
theorem aux_sym_10172 (h : aux_sym_6522 Γ ι) (h' : aux_sym_6522 Γ κ) : aux_sym_6522 Γ fun a => ι a × κ a := (((K.aux_sym_7902 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').1
theorem aux_sym_2935 {w : ∀ a, κ a} (h : AuxStruct54 Γ v) (h' : AuxStruct54 Γ w) : AuxStruct54 Γ fun a => (v a, w a) := ((K.aux_sym_7902 Γ ι κ fun _ => 0).2.2.2.2.1 _).2 ⟨h, h'⟩
theorem aux_sym_5884 {v : ∀ a, Fin (n a)} (h : AuxStruct54 Γ v) : aux_sym_4937 Γ fun a => (v a).1 := ((K.aux_sym_7902 Γ (fun _ => Unit) (fun _ => Unit) n).2.2.2.1 v).1 h
theorem aux_sym_6275 {w : ∀ a, ι a} (h : AuxStruct54 Γ v) (h' : AuxStruct54 Γ w) : aux_sym_4950 Γ fun a => v a = w a :=
  K.aux_sym_8004.2.1 Γ _ (((K.aux_sym_7902 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 v h).2.2.2.1 w h')
theorem aux_sym_105 (h : aux_sym_2464 Γ F) (h' : aux_sym_2464 Γ G) : aux_sym_3583 Γ fun a => ![F a, G a] :=
  aux_lem_26654 ((K.aux_sym_8752.1 _ _ _ (aux_sym_5665 K (aux_lem_409 K Γ fun _ => Fin 2) h) (aux_sym_5665 K (aux_lem_409 K Γ fun _ => Fin 2) h')).2.2.2.2.2 (fun z => z.2 = 0)
    (aux_sym_6275 K (aux_decl_434 K Γ fun _ => Fin 2) (aux_sym_7769 _ 0))) (by rintro ⟨a, i⟩; fin_cases i <;> rfl)
theorem aux_lem_5593 (h : aux_sym_3715 Γ A) (h' : aux_sym_3715 Γ B) : aux_sym_3715 Γ fun a => A a * B a := by
  obtain ⟨⟨N, n, h⟩, t⟩ := h
  obtain ⟨⟨N', n', h'⟩, t'⟩ := h'
  exact ⟨⟨_, aux_lem_11114 K n n', fun a => (totalDegree_mul _ _).trans (add_le_add (h a) (h' a))⟩, aux_lem_26654 (aux_sym_255 K t t') fun _ => map_mul _ _ _⟩
theorem aux_lem_33098 (h : aux_sym_3715 Γ A) (h' : aux_sym_3715 Γ B) : aux_sym_3715 Γ fun a => A a - B a := by
  obtain ⟨⟨N, n, h⟩, t⟩ := h
  obtain ⟨⟨N', n', h'⟩, t'⟩ := h'
  exact ⟨⟨_, aux_lem_11114 K n n', fun a => (totalDegree_sub _ _).trans (max_le ((h a).trans le_self_add) ((h' a).trans le_add_self))⟩,
    aux_lem_26654 (aux_sym_6786 K t t') fun _ => map_sub _ _ _⟩
variable [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι)
include t
theorem aux_lem_13111 {P : (Σ a, ι a) → Prop} (h : aux_sym_4950 (Γ.aux_sym_9982 ι) P) : aux_sym_4950 Γ fun a => ∀ i, P ⟨a, i⟩ := (K.aux_sym_8004.2.2 Γ ι t).1 (fun a i => P ⟨a, i⟩) h
theorem of_complex_lem_592 {P : (Σ a, ι a → ℂ) → Prop} (h : aux_sym_4950 (Γ.aux_sym_5049 ι) P) : aux_sym_4950 Γ fun a => ∀ i, P ⟨a, i⟩ := ((K.aux_sym_8004.2.2 Γ ι t).2 (fun a i => P ⟨a, i⟩) h).1
theorem aux_sym_8502 {P : (Σ a, ι a) → Prop} (h : aux_sym_4950 (Γ.aux_sym_9982 ι) P) : aux_sym_4950 Γ fun a => ∃ i, P ⟨a, i⟩ := aux_decl_314 (aux_lem_440 K (aux_lem_13111 K t (aux_lem_440 K h))) fun _ => not_forall_not.symm
theorem aux_decl_794 {P : (Σ a, ι a → ℂ) → Prop} (h : aux_sym_4950 (Γ.aux_sym_5049 ι) P) : aux_sym_4950 Γ fun a => ∃ i, P ⟨a, i⟩ := aux_decl_314 (aux_lem_440 K (of_complex_lem_592 K t (aux_lem_440 K h))) fun _ => not_forall_not.symm
theorem aux_sym_208 {S : ∀ a, Set (ι a → ℂ)} (h : AuxStruct23 Γ S) (h' : aux_sym_3583 Γ x) : aux_sym_4950 Γ fun a => x a ∈ S a := ((K.aux_sym_8004.2.2 Γ ι t).2 (fun a i => i ∈ S a) h).2 x h'
theorem aux_lem_8938 (h : aux_sym_3583 Γ x) (h' : aux_sym_3583 Γ y) : aux_sym_4950 Γ fun a => x a = y a := aux_decl_314 (aux_lem_13111 K t (eq K h h')) fun _ => funext_iff
theorem aux_sym_10448 {F : (Σ a, ι a) → ℂ} (h : aux_sym_2464 (Γ.aux_sym_9982 ι) F) : aux_sym_2464 Γ fun a => ∑ i, F ⟨a, i⟩ := (K.aux_sym_8752.2.2.2 Γ ι t (fun a i => F ⟨a, i⟩) h).1
theorem aux_sym_297 {F : (Σ a, ι a) → ℂ} (h : aux_sym_2464 (Γ.aux_sym_9982 ι) F) : aux_sym_2464 Γ fun a => ∏ i, F ⟨a, i⟩ := (K.aux_sym_8752.2.2.2 Γ ι t (fun a i => F ⟨a, i⟩) h).2.1
theorem aux_sym_1783 (h : aux_sym_3715 Γ A) (h' : aux_sym_3583 Γ x) : aux_sym_2464 Γ fun a => eval (x a) (A a) := (K.aux_sym_8752.2.2.2 Γ ι t x h').2.2.2.2.1 (fun a y => eval y (A a)) h.2
theorem mvpoly_lem_192 (h : aux_sym_3715 Γ A) (h' : AuxStruct54 Γ v) : aux_sym_3715 Γ fun a => pderiv (v a) (A a) := ((K.aux_sym_5331 Γ ι t).2 A h).1 v h'
end aux_sym_4970.MvpolyComplexNs9
