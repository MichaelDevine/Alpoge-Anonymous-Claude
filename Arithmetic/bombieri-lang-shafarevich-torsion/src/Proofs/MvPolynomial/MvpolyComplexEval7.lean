import Proofs.MvPolynomial.MvpolyComplex
import Proofs.MvPolynomial.MvpolyComplexComputable6
set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.MvpolyComplexNs3
open MvPolynomial AuxNs5946 aux_sym_10601.A aux_sym_4970.AuxStruct245 aux_sym_4970.AuxNs378
def aux_sym_7729 (Γ : AuxStruct232) {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] (π : ∀ a, κ a → aux_sym_360 (ι a)) : Prop := aux_sym_3715 (Γ.aux_sym_9982 κ) fun z => π z.1 z.2
section
variable (K : AuxStruct41) {Γ Δ : AuxStruct232} {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] {F : Γ.α → ℂ} {n r : Γ.α → ℕ}
  {x : ∀ a, ι a → ℂ} {A : ∀ a, aux_sym_360 (ι a)} {π : ∀ a, κ a → aux_sym_360 (ι a)} {S U : ∀ a, Set (ι a → ℂ)}
include K

theorem aux_lem_11521 {σ : Δ.α → Γ.α} (m : aux_sym_328 Γ Δ σ) (h : aux_sym_7729 Γ π) : aux_sym_7729 Δ fun b => π (σ b) :=
  have h : aux_sym_3715 (Γ.aux_sym_9982 κ) fun z => π z.1 z.2 := h
  (MvpolyComplexNs9.aux_sym_5409 K (((K.mor Γ κ).2.2.2.2.2 _ _ (MvpolyComplexNs9.aux_sym_9701 K m (MvpolyComplexNs9.aux_lem_409 K Δ fun b => κ (σ b)))).2.1 _ (MvpolyComplexNs9.aux_decl_434 K Δ fun b => κ (σ b))) h :)
theorem aux_decl_227 (Γ : AuxStruct232) : aux_sym_2464 (Γ.aux_sym_5049 fun _ => Unit) fun z => z.2 () := (MvpolyComplexNs9.aux_sym_2072 K (MvpolyComplexNs9.aux_decl_40 K Γ fun _ => Unit) (MvpolyComplexNs9.aux_sym_7769 _ ()) :)
theorem aux_lem_9534 {Φ : Γ.α → ℂ → Prop} (h : aux_sym_4950 (Γ.aux_sym_5049 fun _ => Unit) fun z => Φ z.1 (z.2 ())) : aux_sym_4950 Γ fun a => ∀ c, Φ a c :=
  MvpolyComplexNs9.aux_decl_314 (MvpolyComplexNs9.of_complex_lem_592 K (MvpolyComplexNs9.aux_sym_4131 K Γ) h) fun _ => ⟨fun o _ => o _, fun o c => o fun _ => c⟩
theorem aux_lem_3062 (h : aux_sym_2464 Γ F) (h' : aux_sym_3583 Γ x) : aux_sym_3583 Γ fun a => F a • x a := (MvpolyComplexNs9.aux_sym_255 K (MvpolyComplexNs9.aux_sym_5665 K (MvpolyComplexNs9.aux_lem_409 K Γ ι) h) h' :)
theorem aux_sym_2124 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : aux_sym_3583 Γ p) : aux_sym_3583 Γ fun a => p a ∘ .inl :=
  (MvpolyComplexNs9.aux_sym_2443 K (MvpolyComplexNs9.aux_lem_409 K Γ ι) h ((K.aux_sym_7902 (Γ.aux_sym_9982 ι) (fun z => ι z.1) (fun z => κ z.1) fun _ => 0).2.2.2.2.2.2.1 _ (MvpolyComplexNs9.aux_decl_434 K Γ ι)).2.1 :)
theorem aux_sym_379 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : aux_sym_3583 Γ p) : aux_sym_3583 Γ fun a => p a ∘ .inr :=
  (MvpolyComplexNs9.aux_sym_2443 K (MvpolyComplexNs9.aux_lem_409 K Γ κ) h ((K.aux_sym_7902 (Γ.aux_sym_9982 κ) (fun z => κ z.1) (fun z => ι z.1) fun _ => 0).2.2.2.2.2.2.1 _ (MvpolyComplexNs9.aux_decl_434 K Γ κ)).2.2.1 :)
theorem aux_sym_6838 (h : aux_sym_6522 Γ ι) (h' : aux_sym_6522 Γ κ) : aux_sym_6522 Γ fun a => ι a ⊕ κ a := (((K.aux_sym_7902 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2

variable [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι)
include t
theorem aux_sym_2737 {y : ∀ a, κ a → ℂ} (h : aux_sym_3583 Γ x) (h' : aux_sym_3583 Γ y) : aux_sym_3583 Γ fun a => Sum.elim (x a) (y a) := (K.aux_sym_8752.2.2.2 Γ ι t x h).2.2.2.1 κ y h'
theorem aux_ne_zero_lem_560 (h : aux_sym_3583 Γ x) : aux_sym_4950 Γ fun a => x a ≠ 0 := MvpolyComplexNs9.aux_lem_440 K (MvpolyComplexNs9.aux_lem_8938 K t h (y := fun _ => 0) (MvpolyComplexNs9.aux_decl_148 K _))
theorem aux_lem_9391 (h : aux_sym_7729 Γ π) (h' : aux_sym_3583 Γ x) : aux_sym_3583 Γ fun a => ev (π a) (x a) :=
  have h : aux_sym_3715 (Γ.aux_sym_9982 κ) fun z => π z.1 z.2 := h
  (MvpolyComplexNs9.aux_sym_1783 K (MvpolyComplexNs9.aux_sym_9633 K (MvpolyComplexNs9.aux_lem_409 K Γ κ) t) h (MvpolyComplexNs9.aux_sym_1632 K (MvpolyComplexNs9.aux_lem_409 K Γ κ) h') :)
theorem aux_sym_8264 (h : aux_sym_7729 Γ π) : aux_sym_3583 (Γ.aux_sym_5049 ι) fun z => ev (π z.1) z.2 :=
  aux_lem_9391 K (π := fun z : (Γ.aux_sym_5049 ι).α => π z.1) (MvpolyComplexNs9.aux_sym_9633 K (MvpolyComplexNs9.aux_sym_5312 K Γ ι) t) (aux_lem_11521 K (MvpolyComplexNs9.aux_sym_5312 K Γ ι) h) (MvpolyComplexNs9.aux_decl_40 K Γ ι)
theorem aux_ne_zero_lem_706 (h : aux_sym_3715 Γ A) : aux_sym_4950 Γ fun a => A a ≠ 0 :=
  MvpolyComplexNs9.aux_lem_440 K (MvpolyComplexNs9.aux_decl_314 (MvpolyComplexNs9.of_complex_lem_592 K t (MvpolyComplexNs9.eq K h.2 (MvpolyComplexNs9.aux_decl_148 K _))) fun a => ⟨fun o y => by rw [o, map_zero], fun o => MvPolynomial.funext fun y => (o y).trans (map_zero _).symm⟩)
variable (E : auxDef_5456)
include E
theorem aux_sym_8751 (hn : aux_sym_4937 Γ n) (Φ : ∀ a, aux_sym_360 (ι a) → Prop) (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ P : ∀ b, aux_sym_360 (ι (σ b)), aux_sym_3715 Δ P → aux_sym_4950 Δ fun b => Φ (σ b) (P b)) :
    aux_sym_4950 Γ fun a => ∃ P : aux_sym_360 (ι a), P.totalDegree ≤ n a ∧ Φ a P :=
  MvpolyComplexNs9.aux_decl_314 ((E K Γ ι t n hn).2.1 (fun _ => Unit) (fun a P => Φ a (P ())) (MvpolyComplexNs9.aux_sym_4131 K Γ) fun Δ σ m P hP => h Δ σ m _
    (MvpolyComplexNs9.aux_sym_5409 K (((K.mor Δ fun _ => Unit).2.2.2.2.2 Δ id (K.mor Δ fun _ => Unit).1).2.1 (fun _ => ()) (MvpolyComplexNs9.aux_sym_7769 Δ ())) hP :))
    fun _ => ⟨fun ⟨P, a, b⟩ => ⟨fun _ => P, fun _ => a, b⟩, fun ⟨P, a, b⟩ => ⟨P (), a (), b⟩⟩

theorem aux_decl_923 (hn : aux_sym_4937 Γ n) (hr : aux_sym_4937 Γ r) (hS : AuxStruct23 Γ S) : aux_sym_4950 Γ fun a => mvpolyComplexEvalDef_26 (n a) (r a) (S a) := by
  refine MvpolyComplexNs9.aux_decl_314 (MvpolyComplexNs9.aux_lem_440 K ((E K Γ ι t _ (MvpolyComplexNs9.aux_sym_7769 Γ 1)).2.1 (fun a => Fin (r a)) (fun a π => ¬ ∃ A : aux_sym_360 (Fin (r a)), A.totalDegree ≤ n a ∧ A ≠ 0 ∧ ∀ x ∈ S a, eval (ev π x) A = 0)
    (MvpolyComplexNs9.aux_sym_7006 K hr :) fun Δ σ m π hπ => MvpolyComplexNs9.aux_lem_440 K (aux_sym_8751 K (MvpolyComplexNs9.aux_sym_9633 K m (MvpolyComplexNs9.aux_sym_7006 K hr :) :) E (MvpolyComplexNs9.aux_sym_2382 K m hn :) (fun b A => A ≠ 0 ∧ ∀ x ∈ S (σ b), eval (ev (π b) x) A = 0) fun Θ τ m' A hA => ?_)))
    fun a => ⟨fun h ⟨π, a, b⟩ => b ((h π a).imp fun _ o => ⟨o.2.1, o.1, o.2.2⟩), fun h π a => by_contra fun b => h ⟨π, a, fun ⟨A, o⟩ => b ⟨A, o.2.1, o.1, o.2.2⟩⟩⟩
  replace hπ : aux_sym_7729 Δ π := hπ
  have aux_sym_410 := MvpolyComplexNs9.aux_sym_9633 K m' (MvpolyComplexNs9.aux_sym_9633 K m (MvpolyComplexNs9.aux_sym_7006 K hr :) :)
  have h_step_55677 := MvpolyComplexNs9.aux_sym_9633 K m' (MvpolyComplexNs9.aux_sym_9633 K m t :)
  have w := MvpolyComplexNs9.aux_sym_5312 K Θ fun c => ι (σ (τ c))
  exact (MvpolyComplexNs9.aux_sym_5420 K (aux_ne_zero_lem_706 K aux_sym_410 hA) (MvpolyComplexNs9.of_complex_lem_592 K h_step_55677 (MvpolyComplexNs9.aux_decl_375 K (MvpolyComplexNs9.pS K m' (MvpolyComplexNs9.pS K m hS :) :) (MvpolyComplexNs9.eq K (MvpolyComplexNs9.aux_sym_1783 K (MvpolyComplexNs9.aux_sym_9633 K w aux_sym_410 :) (MvpolyComplexNs9.aux_sym_5409 K w hA :) (aux_sym_8264 K h_step_55677 (aux_lem_11521 K m' hπ :) :) :) (MvpolyComplexNs9.aux_decl_148 K _)))) :)

theorem aux_lem_5538 (hn : aux_sym_4937 Γ n) (hr : aux_sym_4937 Γ r) (hS : AuxStruct23 Γ S) : aux_sym_4950 Γ fun a => mvpolyComplexEvalDef_11 (n a) (r a) (S a) := by
  refine MvpolyComplexNs9.aux_decl_314 ((E K Γ ι t _ (MvpolyComplexNs9.aux_sym_7769 Γ 1)).2.1 (fun a => Fin (r a)) (fun a π => ∃ A : aux_sym_360 (Fin (r a)), A.totalDegree ≤ n a ∧ A ≠ 0 ∧ ∀ u, eval u A ≠ 0 → ∃ x ∈ S a, ev π x = u)
    (MvpolyComplexNs9.aux_sym_7006 K hr :) fun Δ σ m π hπ => aux_sym_8751 K (MvpolyComplexNs9.aux_sym_9633 K m (MvpolyComplexNs9.aux_sym_7006 K hr :) :) E (MvpolyComplexNs9.aux_sym_2382 K m hn :) (fun b A => A ≠ 0 ∧ ∀ u, eval u A ≠ 0 → ∃ x ∈ S (σ b), ev (π b) x = u) fun Θ τ m' A hA => ?_)
    fun a => ⟨fun ⟨π, B, a, b, c, d⟩ => ⟨π, a, B, c, b, d⟩, fun ⟨π, a, B, c, b, d⟩ => ⟨π, B, a, b, c, d⟩⟩
  replace hπ : aux_sym_7729 Δ π := hπ
  have aux_sym_410 := MvpolyComplexNs9.aux_sym_9633 K m' (MvpolyComplexNs9.aux_sym_9633 K m (MvpolyComplexNs9.aux_sym_7006 K hr :) :)
  have w := MvpolyComplexNs9.aux_sym_5312 K Θ fun c => Fin (r (σ (τ c)))
  have h_step_55677 := MvpolyComplexNs9.aux_sym_9633 K w (MvpolyComplexNs9.aux_sym_9633 K m' (MvpolyComplexNs9.aux_sym_9633 K m t :) :)
  have w' := MvpolyComplexNs9.aux_sym_5312 K (Θ.aux_sym_5049 fun c => Fin (r (σ (τ c)))) fun c => ι (σ (τ c.1))
  exact (MvpolyComplexNs9.aux_sym_5420 K (aux_ne_zero_lem_706 K aux_sym_410 hA) (MvpolyComplexNs9.of_complex_lem_592 K aux_sym_410 (MvpolyComplexNs9.aux_decl_375 K (MvpolyComplexNs9.aux_lem_440 K (MvpolyComplexNs9.eq K hA.2 (MvpolyComplexNs9.aux_decl_148 K _))) (MvpolyComplexNs9.aux_decl_794 K h_step_55677 (MvpolyComplexNs9.aux_sym_5420 K (MvpolyComplexNs9.pS K w (MvpolyComplexNs9.pS K m' (MvpolyComplexNs9.pS K m hS :) :) :)
    (MvpolyComplexNs9.aux_lem_8938 K (MvpolyComplexNs9.aux_sym_9633 K w' (MvpolyComplexNs9.aux_sym_9633 K w aux_sym_410 :) :) (aux_sym_8264 K h_step_55677 (aux_lem_11521 K w (aux_lem_11521 K m' hπ :) :) :) (MvpolyComplexNs9.aux_sym_1632 K w' (MvpolyComplexNs9.aux_decl_40 K Θ fun c => Fin (r (σ (τ c)))) :) :))))) :)

theorem aux_sym_4779 (hn : aux_sym_4937 Γ n) (hS : AuxStruct23 Γ S) : aux_sym_4950 Γ fun a => auxDef_5201 (n a) (S a) := by
  refine (E K Γ ι t n hn).1 _ fun Δ σ m r hr => (E K Δ _ (MvpolyComplexNs9.aux_sym_9633 K m t :) _ (MvpolyComplexNs9.aux_sym_2382 K m hn :)).1 (fun b a => mvpolyComplexEvalDef_11 (n (σ b)) (r b) (S (σ b)) ∧ mvpolyComplexEvalDef_26 a (r b + 1) (S (σ b)) ∧
    ∀ A : aux_sym_360 (ι (σ b)), A.totalDegree ≤ a → (∀ x ∈ S (σ b), eval x A = 0) ∨ mvpolyComplexEvalDef_26 (n (σ b)) (r b) {x ∈ S (σ b) | eval x A = 0}) fun Θ τ m' a ha => ?_
  have h_step_55677 := MvpolyComplexNs9.aux_sym_9633 K m' (MvpolyComplexNs9.aux_sym_9633 K m t :)
  have h1 := MvpolyComplexNs9.aux_sym_2382 K m' (MvpolyComplexNs9.aux_sym_2382 K m hn :)
  have h2 := MvpolyComplexNs9.aux_sym_2382 K m' hr
  have h3 := MvpolyComplexNs9.pS K m' (MvpolyComplexNs9.pS K m hS :)
  refine MvpolyComplexNs9.aux_sym_5420 K (aux_lem_5538 K h_step_55677 E h1 h2 h3) (MvpolyComplexNs9.aux_sym_5420 K (aux_decl_923 K h_step_55677 E ha (MvpolyComplexNs9.aux_lem_11114 K h2 (MvpolyComplexNs9.aux_sym_7769 Θ 1) :) h3) (MvpolyComplexNs9.aux_decl_314 (MvpolyComplexNs9.aux_lem_440 K (aux_sym_8751 K h_step_55677 E ha
    (fun c A => ¬ ((∀ x ∈ S (σ (τ c)), eval x A = 0) ∨ mvpolyComplexEvalDef_26 (n (σ (τ c))) (r (τ c)) {x ∈ S (σ (τ c)) | eval x A = 0})) fun Ξ ρ m'' A hA => ?_))
    fun _ => ⟨fun h ⟨A, a, b⟩ => b (h A a), fun h A a => by_contra fun b => h ⟨A, a, b⟩⟩))
  have z := MvpolyComplexNs9.eq K hA.2 (MvpolyComplexNs9.aux_decl_148 K _)
  exact (MvpolyComplexNs9.aux_lem_440 K (MvpolyComplexNs9.aux_lem_6434 K (MvpolyComplexNs9.of_complex_lem_592 K (MvpolyComplexNs9.aux_sym_9633 K m'' h_step_55677 :) (MvpolyComplexNs9.aux_decl_375 K (MvpolyComplexNs9.pS K m'' h3 :) z)) (aux_decl_923 K (S := fun c => {x ∈ S (σ (τ (ρ c))) | eval x (A c) = 0}) (MvpolyComplexNs9.aux_sym_9633 K m'' h_step_55677 :) E (MvpolyComplexNs9.aux_sym_2382 K m'' h1 :) (MvpolyComplexNs9.aux_sym_2382 K m'' h2 :)
    (MvpolyComplexNs9.aux_sym_5420 K (MvpolyComplexNs9.pS K m'' h3 :) z :))) :)

theorem aux_sym_13 (hn : aux_sym_4937 Γ n) (hU : AuxStruct23 Γ U) (hS : AuxStruct23 Γ S) : aux_sym_4950 Γ fun a => aux_sym_8737 (n a) (U a) (S a) := by
  refine (E K Γ ι t n hn).2.1 (fun a => Fin (n a)) (fun a A => S a = {x ∈ U a | ∀ i, eval x (A i) = 0}) (MvpolyComplexNs9.aux_sym_7006 K hn :) fun Δ σ m A hA => ?_
  replace hA : aux_sym_7729 Δ A := hA
  have h_step_55677 := MvpolyComplexNs9.aux_sym_9633 K m t
  exact MvpolyComplexNs9.aux_decl_314 (MvpolyComplexNs9.of_complex_lem_592 K h_step_55677 (MvpolyComplexNs9.aux_sym_1824 K (MvpolyComplexNs9.pS K m hS :) (MvpolyComplexNs9.aux_sym_5420 K (MvpolyComplexNs9.pS K m hU :) (MvpolyComplexNs9.aux_lem_13111 K (MvpolyComplexNs9.aux_sym_9633 K (MvpolyComplexNs9.aux_sym_5312 K Δ fun b => ι (σ b)) (MvpolyComplexNs9.aux_sym_9633 K m (MvpolyComplexNs9.aux_sym_7006 K hn :) :) :) (MvpolyComplexNs9.eq K (aux_sym_8264 K h_step_55677 hA :) (MvpolyComplexNs9.aux_decl_148 K _))))) :)
    fun _ => Set.ext_iff
end

theorem aux_lem_11250 (E : auxDef_5456) : complexDef_40 := by
  refine fun K => ⟨fun Γ ι _ _ t n U Z hn hU aux_sym_5944 => ⟨aux_sym_13 K t E hn hU aux_sym_5944, aux_sym_4779 K t E hn aux_sym_5944⟩, fun Γ n N M hn hN hM => ?_⟩
  have aux_sym_10779 := MvpolyComplexNs9.aux_sym_7006 K (MvpolyComplexNs9.aux_lem_11114 K hN (MvpolyComplexNs9.aux_sym_7769 Γ 1) :)
  have aux_sym_4872 := MvpolyComplexNs9.aux_sym_7006 K (MvpolyComplexNs9.aux_lem_11114 K hM (MvpolyComplexNs9.aux_sym_7769 Γ 1) :)
  have aux_sym_569 := aux_sym_6838 K aux_sym_10779 aux_sym_4872
  have w := MvpolyComplexNs9.aux_sym_5312 K Γ fun a => Fin (N a + 1) ⊕ Fin (M a + 1)
  have v := MvpolyComplexNs9.aux_decl_40 K Γ fun a => Fin (N a + 1) ⊕ Fin (M a + 1)
  have pr : AuxStruct23 Γ fun a => aux_sym_1882 ℂ (N a) (M a) := (MvpolyComplexNs9.aux_sym_5420 K (aux_ne_zero_lem_560 K (MvpolyComplexNs9.aux_sym_9633 K w aux_sym_10779 :) (aux_sym_2124 K v :)) (aux_ne_zero_lem_560 K (MvpolyComplexNs9.aux_sym_9633 K w aux_sym_4872 :) (aux_sym_379 K v :)) :)
  refine ⟨fun Z aux_sym_5944 => ?_, pr, fun Z aux_sym_5944 => ?_⟩
  · have w := MvpolyComplexNs9.aux_sym_5312 K Γ fun a => Fin (N a + 1)
    have v := MvpolyComplexNs9.aux_decl_40 K Γ fun a => Fin (N a + 1)
    have w' := MvpolyComplexNs9.aux_sym_5312 K (Γ.aux_sym_5049 fun a => Fin (N a + 1)) fun _ => Unit
    have u := aux_decl_227 K (Γ.aux_sym_5049 fun a => Fin (N a + 1))
    exact (MvpolyComplexNs9.aux_sym_5420 K (aux_sym_13 K (U := fun a => ({x | x ≠ 0} : Set (Fin (N a + 1) → ℂ))) aux_sym_10779 E hn (aux_ne_zero_lem_560 K (MvpolyComplexNs9.aux_sym_9633 K w aux_sym_10779 :) v :) aux_sym_5944) (MvpolyComplexNs9.aux_sym_5420 K (aux_sym_4779 K aux_sym_10779 E hn aux_sym_5944) (MvpolyComplexNs9.of_complex_lem_592 K aux_sym_10779 (MvpolyComplexNs9.aux_decl_375 K aux_sym_5944
      (aux_lem_9534 K (Γ := Γ.aux_sym_5049 fun a => Fin (N a + 1)) (Φ := fun z c => c ≠ 0 → c • z.2 ∈ Z z.1) (MvpolyComplexNs9.aux_decl_375 K (MvpolyComplexNs9.aux_lem_440 K (MvpolyComplexNs9.eq K u (MvpolyComplexNs9.aux_decl_148 K _))) (MvpolyComplexNs9.aux_sym_208 K (MvpolyComplexNs9.aux_sym_9633 K w' (MvpolyComplexNs9.aux_sym_9633 K w aux_sym_10779 :) :) (MvpolyComplexNs9.pS K w' (MvpolyComplexNs9.pS K w aux_sym_5944 :) :) (aux_lem_3062 K u (MvpolyComplexNs9.aux_sym_1632 K w' v :) :) :) :))))) :)
  · have w' := MvpolyComplexNs9.aux_sym_5312 K (Γ.aux_sym_5049 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)) fun _ => Unit
    have w'' := MvpolyComplexNs9.aux_sym_5312 K ((Γ.aux_sym_5049 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).aux_sym_5049 fun _ => Unit) fun _ => Unit
    have u := MvpolyComplexNs9.aux_sym_5665 K w'' (aux_decl_227 K _)
    have u' := aux_decl_227 K ((Γ.aux_sym_5049 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).aux_sym_5049 fun _ => Unit)
    have v' := MvpolyComplexNs9.aux_sym_1632 K w'' (MvpolyComplexNs9.aux_sym_1632 K w' v :)
    have k := MvpolyComplexNs9.aux_decl_375 K (MvpolyComplexNs9.aux_lem_440 K (MvpolyComplexNs9.eq K u (MvpolyComplexNs9.aux_decl_148 K _))) (MvpolyComplexNs9.aux_decl_375 K (MvpolyComplexNs9.aux_lem_440 K (MvpolyComplexNs9.eq K u' (MvpolyComplexNs9.aux_decl_148 K _))) (MvpolyComplexNs9.aux_sym_208 K (MvpolyComplexNs9.aux_sym_9633 K w'' (MvpolyComplexNs9.aux_sym_9633 K w' (MvpolyComplexNs9.aux_sym_9633 K w aux_sym_569 :) :) :) (MvpolyComplexNs9.pS K w'' (MvpolyComplexNs9.pS K w' (MvpolyComplexNs9.pS K w aux_sym_5944 :) :) :)
      (aux_sym_2737 K (MvpolyComplexNs9.aux_sym_9633 K w'' (MvpolyComplexNs9.aux_sym_9633 K w' (MvpolyComplexNs9.aux_sym_9633 K w aux_sym_10779 :) :) :) (aux_lem_3062 K u (aux_sym_2124 K v' :) :) (aux_lem_3062 K u' (aux_sym_379 K v' :) :) :) :))
    exact (MvpolyComplexNs9.aux_sym_5420 K (aux_sym_13 K aux_sym_569 E hn pr aux_sym_5944) (MvpolyComplexNs9.aux_sym_5420 K (aux_sym_4779 K aux_sym_569 E hn aux_sym_5944) (MvpolyComplexNs9.of_complex_lem_592 K aux_sym_569 (MvpolyComplexNs9.aux_decl_375 K aux_sym_5944
      (aux_lem_9534 K (Γ := Γ.aux_sym_5049 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)) (Φ := fun z s => ∀ t : ℂ, s ≠ 0 → t ≠ 0 → Sum.elim (s • (z.2 ∘ .inl)) (t • (z.2 ∘ .inr)) ∈ Z z.1)
        (aux_lem_9534 K (Γ := (Γ.aux_sym_5049 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).aux_sym_5049 fun _ => Unit) (Φ := fun z t => z.2 () ≠ 0 → t ≠ 0 → Sum.elim (z.2 () • (z.1.2 ∘ .inl)) (t • (z.1.2 ∘ .inr)) ∈ Z z.1.1) k))))) :)

end aux_sym_4970.MvpolyComplexNs3
