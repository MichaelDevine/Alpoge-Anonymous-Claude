import Proofs.MvPolynomial.MvpolyComplexComputable6

set_option autoImplicit false
noncomputable section
namespace aux_sym_4033.aux_sym_7037.aux_sym_10384
open MvPolynomial aux_sym_4970 aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9

variable (K : AuxStruct41) {Γ Δ Θ : AuxStruct232} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)]
  {n n' : Γ.α → ℕ} {x : ∀ a, ι a → ℂ} {F : Γ.α → ℂ}

theorem aux_sym_2745 (c : ℕ) : aux_sym_4937 Γ fun _ => c := aux_sym_7769 Γ c
include K
theorem aux_decl_406 (m : aux_sym_328 Γ Δ σ) (m' : aux_sym_328 Δ Θ τ) : aux_sym_328 Γ Θ fun c => σ (τ c) := aux_sym_9701 K m m'
theorem aux_sym_4826 (m : aux_sym_328 Γ Δ σ) (h : aux_sym_4937 Γ n) : aux_sym_4937 Δ fun b => n (σ b) := (aux_sym_2382 K m h :)
theorem aux_sym_6838 (h : aux_sym_6522 Γ ι) (h' : aux_sym_6522 Γ κ) : aux_sym_6522 Γ fun a => ι a ⊕ κ a := (((K.aux_sym_7902 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem aux_sym_10865 (h : aux_sym_6522 Γ ι) : aux_sym_6522 Γ fun a => Option (ι a) := ((K.aux_sym_7902 Γ ι ι fun _ => 0).2.2.1 h).1
theorem aux_sym_4196 (t : aux_sym_6522 Γ ι) (hn : aux_sym_4937 Γ n) : aux_sym_6522 Γ fun a => Fin (n a) → ι a := ((K.aux_sym_7902 Γ ι ι n).2.2.1 t).2.1 hn
theorem aux_sym_8050 {v : ∀ a, ι a × κ a} (h : AuxStruct54 Γ v) : (AuxStruct54 Γ fun a => (v a).1) ∧ AuxStruct54 Γ fun a => (v a).2 :=
  ((K.aux_sym_7902 Γ ι κ fun _ => 0).2.2.2.2.1 _).1 h
theorem aux_decl_316 {w : ∀ a, Fin (n a) → ι a} {i : ∀ a, Fin (n a)} (hw : AuxStruct54 Γ w) (hi : AuxStruct54 Γ i) : AuxStruct54 Γ fun a => w a (i a) :=
  (K.aux_sym_7902 Γ ι (fun _ => Unit) n).2.2.2.2.2.1 w i hw hi
theorem aux_sym_10083 (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i : ∀ b, ι (σ b), AuxStruct54 Δ i → aux_sym_2464 Δ fun b => x (σ b) (i b)) : aux_sym_3583 Γ x :=
  h _ _ (aux_lem_409 K Γ ι) _ (aux_decl_434 K Γ ι)
theorem aux_lem_28074 {p : ∀ a, κ a × ι a → ℂ} {r : ∀ a, κ a} (hp : aux_sym_3583 Γ p) (hr : AuxStruct54 Γ r) : aux_sym_3583 Γ fun a k => p a (r a, k) :=
  aux_sym_10083 K fun _ _ m _ hi => aux_sym_2443 K m hp (aux_sym_2935 K (aux_sym_2382 K m hr) hi)
theorem aux_decl_457 (h : aux_sym_2464 Γ F) : aux_sym_4950 Γ fun a => F a ≠ 0 := aux_lem_440 K (eq K h (aux_decl_148 K Γ))
theorem aux_lem_21138 (h : aux_sym_4937 Γ n) (h' : aux_sym_4937 Γ n') : aux_sym_4937 Γ fun a => n a ^ n' a := (K.num.1 Γ n n' h h').2.1
theorem aux_sym_5630 (h : aux_sym_4937 Γ n) : aux_sym_2464 Γ fun a => (n a : ℂ) :=
  aux_lem_26654 (K.aux_sym_8752.2.1 Γ (fun a => (n a : ℤ)) (K.num.1 Γ n n h h).2.2.1) fun a => (Int.cast_natCast (n a)).symm
theorem aux_decl_227 (Γ : AuxStruct232) : aux_sym_2464 (Γ.aux_sym_5049 fun _ => Unit) fun z => z.2 () :=
  (aux_sym_2072 K (aux_decl_40 K Γ fun _ => Unit) (aux_sym_7769 (Γ.aux_sym_5049 fun _ => Unit) ()) :)
theorem aux_sym_1504 (hn : aux_sym_4937 Γ n) {Φ : Γ.α → ℕ → Prop}
    (h : ∀ (Δ : AuxStruct232) (σ : Δ.α → Γ.α), aux_sym_328 Γ Δ σ → ∀ m : Δ.α → ℕ, aux_sym_4937 Δ m → aux_sym_4950 Δ fun b => Φ (σ b) (m b)) :
    aux_sym_4950 Γ fun a => ∃ m ≤ n a, Φ a m :=
  (K.bdd Γ (fun _ => Unit) (aux_sym_4131 K Γ) n hn).1 Φ
    (h (Γ.aux_sym_9982 fun _ => ℕ) Sigma.fst (aux_lem_409 K Γ fun _ => ℕ) (fun z => z.2) (aux_decl_434 K Γ fun _ => ℕ))
theorem aux_sym_10735 {Φ : Γ.α → ℂ → Prop}
    (h : ∀ (Δ : AuxStruct232) (σ : Δ.α → Γ.α), aux_sym_328 Γ Δ σ → ∀ c : Δ.α → ℂ, aux_sym_2464 Δ c → aux_sym_4950 Δ fun b => Φ (σ b) (c b)) :
    aux_sym_4950 Γ fun a => ∃ c, Φ a c :=
  aux_decl_314 (aux_decl_794 K (aux_sym_4131 K Γ) (P := fun z => Φ z.1 (z.2 ()))
    (h (Γ.aux_sym_5049 fun _ => Unit) Sigma.fst (aux_sym_5312 K Γ fun _ => Unit) (fun z => z.2 ()) (aux_decl_227 K Γ)))
    fun _ => ⟨fun ⟨c, h⟩ => ⟨fun _ => c, h⟩, fun ⟨x, h⟩ => ⟨x (), h⟩⟩

variable [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι)
include t
theorem aux_sym_7835 {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, aux_sym_3583 Δ x → aux_sym_4950 Δ fun b => Φ (σ b) (x b)) :
    aux_sym_4950 Γ fun a => ∀ x, Φ a x :=
  of_complex_lem_592 K t (P := fun z => Φ z.1 z.2) (h _ _ (aux_sym_5312 K Γ ι) _ (aux_decl_40 K Γ ι))
theorem aux_sym_1878 {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, aux_sym_3583 Δ x → aux_sym_4950 Δ fun b => Φ (σ b) (x b)) :
    aux_sym_4950 Γ fun a => ∃ x, Φ a x :=
  aux_decl_794 K t (P := fun z => Φ z.1 z.2) (h _ _ (aux_sym_5312 K Γ ι) _ (aux_decl_40 K Γ ι))
theorem aux_sym_5436 {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i : ∀ b, ι (σ b), AuxStruct54 Δ i → aux_sym_4950 Δ fun b => Φ (σ b) (i b)) :
    aux_sym_4950 Γ fun a => ∀ i, Φ a i :=
  aux_lem_13111 K t (P := fun z => Φ z.1 z.2) (h _ _ (aux_lem_409 K Γ ι) _ (aux_decl_434 K Γ ι))
theorem aux_sym_2737 {z : ∀ a, κ a → ℂ} (hx : aux_sym_3583 Γ x) (hz : aux_sym_3583 Γ z) : aux_sym_3583 Γ fun a => Sum.elim (x a) (z a) :=
  (K.aux_sym_8752.2.2.2 Γ ι t x hx).2.2.2.1 κ z hz
theorem option_lem_3 (hx : aux_sym_3583 Γ x) : aux_sym_3583 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := (K.aux_sym_8752.2.2.2 Γ ι t x hx).2.2.1
theorem option_lem_18 (hx : aux_sym_3583 Γ x) (hu : aux_sym_2464 Γ F) : aux_sym_3583 Γ fun a (o : Option (ι a)) => o.elim (F a) (x a) := by
  have s := ad K (option_lem_3 K t hx) (aux_sym_255 K (aux_sym_5665 K (aux_lem_409 K Γ fun a => Option (ι a)) (aux_sym_6786 K hu (aux_decl_162 K Γ)))
    (option_lem_3 K t (x := fun _ _ => 0) (aux_decl_148 K _)))
  exact aux_lem_26654 s (by rintro ⟨a, _ | i⟩ <;> simp)

end aux_sym_4033.aux_sym_7037.aux_sym_10384
