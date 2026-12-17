import Proofs.Complex.ComplexOptionSum
import Proofs.MvPolynomial.MvpolyComplexFinset3
import Proofs.MvPolynomial.MvpolyMatrixComplexMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.C.aux_sym_10335
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_4033.aux_sym_7037.aux_sym_10384 aux_sym_7646.E

section
variable {N r : ℕ} {J : Type} (Z Z' : Set ℂ) (e k : ℕ) (G : J → aux_sym_123 N ℂ) (χ : aux_sym_123 r ℂ) (a₀ : aux_sym_123 N ℂ) (a : Fin r → aux_sym_123 N ℂ) (f : Fin N → aux_sym_123 r ℂ) (x : Fin N → ℂ) (t : Fin r → ℂ)
def aux_sym_6738 : Prop := aux_sym_3628 G x ∧ eval x a₀ ≠ 0 ∧ ∀ o, eval x (a o) = eval x a₀ * t o
def aux_sym_2406 : Prop := eval t χ = 0 ∧ ∀ u : Fin N × Fin N, x u.1 * eval t (f u.2) = x u.2 * eval t (f u.1)
def aux_sym_5701 : Prop := χ ≠ 0 ∧ AuxStruct101 Z k χ ∧ (a₀.IsHomogeneous e ∧ AuxStruct101 Z' k a₀) ∧ (∀ o, (a o).IsHomogeneous e ∧ AuxStruct101 Z' k (a o)) ∧ (∀ i, AuxStruct101 Z' k (f i)) ∧
  (∀ x t, aux_sym_6738 G a₀ a x t → aux_sym_2406 χ f x t) ∧ ∃ x t, aux_sym_6738 G a₀ a x t ∧ ∃ i, eval t (f i) ≠ 0
def aux_sym_7296 : Prop := ∃ (a : Fin r → aux_sym_123 N ℂ) (f : Fin N → aux_sym_123 r ℂ), aux_sym_5701 Z Z' e k G χ a₀ a f
end

structure aux_sym_10496 (Γ : AuxStruct232) {J : Γ.α → Type} [∀ z, aux_decl_845 (J z)] {N : Γ.α → ℕ} (r e k : Γ.α → ℕ) (Z Z' : Γ.α → Set ℂ) (G : ∀ z, J z → aux_sym_123 (N z) ℂ) : Prop where
  t : aux_sym_6522 Γ J
  N : aux_sym_4937 Γ N
  r : aux_sym_4937 Γ r
  e : aux_sym_4937 Γ e
  k : aux_sym_4937 Γ k
  Z : aux_sym_1601 Γ Z
  Z' : aux_sym_1601 Γ Z'
  G : aux_sym_8188 Γ G

variable (K : AuxStruct41) (aux_sym_2417 : mvpolyComplexCoeffDef_10) (pf : mvpolyMatrixDetDef_26) {Γ Δ : AuxStruct232} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ z, aux_decl_845 (J z)] {N r e k : Γ.α → ℕ} {Z Z' : Γ.α → Set ℂ} {G : ∀ z, J z → aux_sym_123 (N z) ℂ}
  {χ : ∀ z, aux_sym_123 (r z) ℂ} {a₀ : ∀ z, aux_sym_123 (N z) ℂ} {a : ∀ z, Fin (r z) → aux_sym_123 (N z) ℂ} {f : ∀ z, Fin (N z) → aux_sym_123 (r z) ℂ} {x : ∀ z, Fin (N z) → ℂ} {t : ∀ z, Fin (r z) → ℂ}
include K
theorem aux_sym_10496.aux_decl_11 (h : aux_sym_10496 Γ r e k Z Z' G) (w : aux_sym_328 Γ Δ σ) : aux_sym_10496 Δ (fun b => r (σ b)) (fun b => e (σ b)) (fun b => k (σ b)) (fun b => Z (σ b)) (fun b => Z' (σ b)) fun b => G (σ b) :=
  ⟨aux_sym_9633 K w h.t, aux_sym_4826 K w h.N, aux_sym_4826 K w h.r, aux_sym_4826 K w h.e, aux_sym_4826 K w h.k, (pS K w h.Z :), (pS K w h.Z' :), (aux_sym_3149.aux_sym_1208 K w h.G :)⟩
include aux_sym_2417 in
theorem aux_sym_9570 (hN : aux_sym_4937 Γ N) (aux_sym_5944 : aux_sym_1601 Γ Z) (h : aux_sym_3715 Γ a₀) (hk : aux_sym_4937 Γ k) : (aux_sym_4950 Γ fun z => AuxStruct101 (Z z) (k z) (a₀ z)) ∧ (aux_sym_4950 Γ fun z => (a₀ z).IsHomogeneous (k z)) ∧ aux_sym_4950 Γ fun z => a₀ z = 0 :=
  ((aux_sym_2417.1 Γ _ (aux_sym_7006 K hN)).2 Z a₀ k aux_sym_5944 h hk).2
include pf
theorem ev (hN : aux_sym_4937 Γ N) (h : aux_sym_3715 Γ a₀) (hx : aux_sym_3583 Γ x) : aux_sym_2464 Γ fun z => eval (x z) (a₀ z) := ((pf.1 Γ _ (aux_sym_7006 K hN)).2.2.1 a₀ a₀ h h).2.2.2.2 x hx
theorem eval_ne_zero_lem (h : aux_sym_10496 Γ r e k Z Z' G) (hχ : aux_sym_3715 Γ χ) (hf : aux_sym_8188 Γ f) (hx : aux_sym_3583 Γ x) (ht : aux_sym_3583 Γ t) : (aux_sym_4950 Γ fun z => aux_sym_2406 (χ z) (f z) (x z) (t z)) ∧ aux_sym_4950 Γ fun z => ∃ i, eval (t z) (f z i) ≠ 0 := by
  have v : aux_sym_3583 Γ fun z i => eval (t z) (f z i) := aux_sym_10083 K fun _ _ w _ hi => ev K pf (aux_sym_4826 K w h.r) (aux_sym_3149.aux_sym_9366 K w hf hi) (aux_sym_1632 K w ht :)
  exact ⟨aux_sym_5420 K (eq K (ev K pf h.r hχ ht) (aux_decl_148 K Γ)) (aux_sym_5436 K (aux_sym_10172 K (aux_sym_7006 K h.N) (aux_sym_7006 K h.N)) (Φ := fun z u => x z u.1 * eval (t z) (f z u.2) = x z u.2 * eval (t z) (f z u.1))
    fun _ _ w _ hu => eq K (aux_sym_255 K (aux_sym_2443 K w hx (aux_sym_8050 K hu).1 :) (aux_sym_2443 K w v (aux_sym_8050 K hu).2 :)) (aux_sym_255 K (aux_sym_2443 K w hx (aux_sym_8050 K hu).2 :) (aux_sym_2443 K w v (aux_sym_8050 K hu).1 :))),
    aux_sym_10504.aux_sym_6817 K (aux_sym_7006 K h.N) (Φ := fun z i => eval (t z) (f z i) ≠ 0) fun _ _ w _ hi => aux_decl_457 K (aux_sym_2443 K w v hi :)⟩
variable [∀ z, Fintype (J z)]
theorem aux_sym_9077 (h : aux_sym_10496 Γ r e k Z Z' G) (h0 : aux_sym_3715 Γ a₀) (ha : aux_sym_8188 Γ a) (hx : aux_sym_3583 Γ x) (ht : aux_sym_3583 Γ t) : aux_sym_4950 Γ fun z => aux_sym_6738 (G z) (a₀ z) (a z) (x z) (t z) :=
  aux_sym_5420 K (aux_sym_5420 K (aux_lem_440 K (aux_sym_10504.aux_sym_6534 K (aux_sym_7006 K h.N) hx)) (aux_sym_5436 K h.t (Φ := fun z j => eval (x z) (G z j) = 0) fun _ _ w _ hj =>
    eq K (ev K pf (aux_sym_4826 K w h.N) (aux_sym_3149.aux_sym_9366 K w h.G hj) (aux_sym_1632 K w hx :)) (aux_decl_148 K _))) (aux_sym_5420 K (aux_decl_457 K (ev K pf h.N h0 hx))
      (aux_sym_5436 K (aux_sym_7006 K h.r) (Φ := fun z o => eval (x z) (a z o) = eval (x z) (a₀ z) * t z o) fun _ _ w _ ho =>
        eq K (ev K pf (aux_sym_4826 K w h.N) (aux_sym_3149.aux_sym_9366 K w ha ho) (aux_sym_1632 K w hx :)) (aux_sym_255 K (aux_sym_5665 K w (ev K pf h.N h0 hx) :) (aux_sym_2443 K w ht ho :))))
include aux_sym_2417
theorem aux_sym_2926 (h : aux_sym_10496 Γ r e k Z Z' G) (hχ : aux_sym_3715 Γ χ) (h0 : aux_sym_3715 Γ a₀) (ha : aux_sym_8188 Γ a) (hf : aux_sym_8188 Γ f) : aux_sym_4950 Γ fun z => aux_sym_5701 (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) (a z) (f z) := by
  have aux_sym_9858 := aux_sym_5436 K (aux_sym_7006 K h.r) (Φ := fun z o => (a z o).IsHomogeneous (e z) ∧ AuxStruct101 (Z' z) (k z) (a z o)) fun _ _ w _ ho =>
    aux_sym_5420 K (aux_sym_9570 K aux_sym_2417 (aux_sym_4826 K w h.N) (h.aux_decl_11 K w).Z' (aux_sym_3149.aux_sym_9366 K w ha ho) (aux_sym_4826 K w h.e)).2.1 (aux_sym_9570 K aux_sym_2417 (aux_sym_4826 K w h.N) (h.aux_decl_11 K w).Z' (aux_sym_3149.aux_sym_9366 K w ha ho) (aux_sym_4826 K w h.k)).1
  have aux_sym_4813 := aux_sym_5436 K (aux_sym_7006 K h.N) (Φ := fun z i => AuxStruct101 (Z' z) (k z) (f z i)) fun _ _ w _ hi => (aux_sym_9570 K aux_sym_2417 (aux_sym_4826 K w h.r) (h.aux_decl_11 K w).Z' (aux_sym_3149.aux_sym_9366 K w hf hi) (aux_sym_4826 K w h.k)).1
  have aux_sym_2697 := aux_sym_7835 K (aux_sym_7006 K h.N) (Φ := fun z x => ∀ t, aux_sym_6738 (G z) (a₀ z) (a z) x t → aux_sym_2406 (χ z) (f z) x t) fun _ σ w x hx =>
    aux_sym_7835 K (aux_sym_7006 K (aux_sym_4826 K w h.r)) (Φ := fun b t => aux_sym_6738 (G (σ b)) (a₀ (σ b)) (a (σ b)) (x b) t → aux_sym_2406 (χ (σ b)) (f (σ b)) (x b) t) fun _ _ w' _ ht =>
      have m := aux_decl_406 K w w'
      aux_decl_375 K (aux_sym_9077 K pf (h.aux_decl_11 K m) (aux_sym_5409 K m h0 :) (aux_sym_3149.aux_sym_1208 K m ha :) (aux_sym_1632 K w' hx :) ht) (eval_ne_zero_lem K pf (h.aux_decl_11 K m) (aux_sym_5409 K m hχ :) (aux_sym_3149.aux_sym_1208 K m hf :) (aux_sym_1632 K w' hx :) ht).1
  have aux_sym_6329 := aux_sym_1878 K (aux_sym_7006 K h.N) (Φ := fun z x => ∃ t, aux_sym_6738 (G z) (a₀ z) (a z) x t ∧ ∃ i, eval t (f z i) ≠ 0) fun _ σ w x hx =>
    aux_sym_1878 K (aux_sym_7006 K (aux_sym_4826 K w h.r)) (Φ := fun b t => aux_sym_6738 (G (σ b)) (a₀ (σ b)) (a (σ b)) (x b) t ∧ ∃ i, eval t (f (σ b) i) ≠ 0) fun _ _ w' _ ht =>
      have m := aux_decl_406 K w w'
      aux_sym_5420 K (aux_sym_9077 K pf (h.aux_decl_11 K m) (aux_sym_5409 K m h0 :) (aux_sym_3149.aux_sym_1208 K m ha :) (aux_sym_1632 K w' hx :) ht) (eval_ne_zero_lem K pf (h.aux_decl_11 K m) (aux_sym_5409 K m hχ :) (aux_sym_3149.aux_sym_1208 K m hf :) (aux_sym_1632 K w' hx :) ht).2
  have c := aux_sym_9570 K aux_sym_2417 h.r h.Z hχ h.k
  have s := aux_sym_5420 K (aux_lem_440 K c.2.2) (aux_sym_5420 K c.1 (aux_sym_5420 K (aux_sym_5420 K (aux_sym_9570 K aux_sym_2417 h.N h.Z' h0 h.e).2.1 (aux_sym_9570 K aux_sym_2417 h.N h.Z' h0 h.k).1) (aux_sym_5420 K aux_sym_9858 (aux_sym_5420 K aux_sym_4813 (aux_sym_5420 K aux_sym_2697 aux_sym_6329)))))
  exact s
theorem aux_sym_6691 (h : aux_sym_10496 Γ r e k Z Z' G) (hχ : aux_sym_3715 Γ χ) (h0 : aux_sym_3715 Γ a₀) : aux_sym_4950 Γ fun z => aux_sym_7296 (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) := by
  have s := aux_sym_2417.2.2 Γ (fun z => Fin (r z)) (aux_sym_7006 K h.r) N k (fun z a => ∃ f : Fin (N z) → aux_sym_123 (r z) ℂ, (∀ i, (f i).totalDegree ≤ k z) ∧
      aux_sym_5701 (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) a f) h.N h.k fun Δ σ a w ha =>
    aux_sym_2417.2.2 Δ (fun b => Fin (N (σ b))) (aux_sym_7006 K (aux_sym_4826 K w h.N)) (fun b => r (σ b)) (fun b => k (σ b))
      (fun b f => aux_sym_5701 (Z (σ b)) (Z' (σ b)) (e (σ b)) (k (σ b)) (G (σ b)) (χ (σ b)) (a₀ (σ b)) (a b) f) (aux_sym_4826 K w h.r) (aux_sym_4826 K w h.k) fun _ _ _ w' hf =>
        aux_sym_2926 K aux_sym_2417 pf (h.aux_decl_11 K (aux_decl_406 K w w')) (aux_sym_5409 K (aux_decl_406 K w w') hχ :) (aux_sym_5409 K (aux_decl_406 K w w') h0 :) (aux_sym_3149.aux_sym_1208 K w' ha :) hf
  exact aux_decl_314 s fun z => ⟨fun ⟨a, f, u⟩ => ⟨a, fun o => (u.2.2.2.1 o).2.1, f, fun i => (u.2.2.2.2.1 i).1, u⟩, fun ⟨a, _, f, _, u⟩ => ⟨a, f, u⟩⟩
theorem aux_sym_9087 (h : aux_sym_10496 Γ r e k Z Z' G) : aux_sym_4950 Γ fun z => ∃ (χ : aux_sym_123 (r z) ℂ) (a₀ : aux_sym_123 (N z) ℂ), aux_sym_7296 (Z z) (Z' z) (e z) (k z) (G z) χ a₀ := by
  have s := aux_sym_2417.2.2 Γ (fun _ => Unit) (aux_sym_4131 K Γ) r k (fun z χ => ∃ a₀ : Unit → aux_sym_123 (N z) ℂ, (∀ i, (a₀ i).totalDegree ≤ k z) ∧
      aux_sym_7296 (Z z) (Z' z) (e z) (k z) (G z) (χ ()) (a₀ ())) h.r h.k fun Δ σ χ w hχ =>
    aux_sym_2417.2.2 Δ (fun _ => Unit) (aux_sym_4131 K Δ) (fun b => N (σ b)) (fun b => k (σ b))
      (fun b a₀ => aux_sym_7296 (Z (σ b)) (Z' (σ b)) (e (σ b)) (k (σ b)) (G (σ b)) (χ b ()) (a₀ ())) (aux_sym_4826 K w h.N) (aux_sym_4826 K w h.k) fun Θ _ _ w' h0 =>
        aux_sym_6691 K aux_sym_2417 pf (h.aux_decl_11 K (aux_decl_406 K w w')) (aux_sym_3149.aux_sym_9366 K w' hχ (aux_sym_7769 Θ ()) :) (aux_sym_3149.aux_sym_3799 K h0 (aux_sym_7769 Θ ()) :)
  exact aux_decl_314 s fun z => ⟨fun ⟨χ, a₀, a, f, u⟩ => ⟨fun _ => χ, fun _ => u.2.1.1, fun _ => a₀, fun _ => u.2.2.1.2.1, a, f, u⟩, fun ⟨_, _, _, _, u⟩ => ⟨_, _, u⟩⟩
theorem aux_decl_21 (aux_sym_4658 : complexDef_230) {T p : Γ.α → ℕ} {y : ∀ z, Fin (T z) → ℂ} {τ : ∀ z, Fin (p z) → ℂ} (aux_sym_8307 : aux_sym_6522 Γ J) (hN : aux_sym_4937 Γ N) (hr : aux_sym_4937 Γ r) (hk : aux_sym_4937 Γ k) (hT : aux_sym_4937 Γ T) (hp : aux_sym_4937 Γ p)
    (hG : aux_sym_8188 Γ G) (hy : aux_sym_3583 Γ y) (hτ : aux_sym_3583 Γ τ) : aux_sym_4950 Γ fun z => ∃ e ≤ k z, ∃ (χ : aux_sym_123 (r z) ℂ) (a₀ : aux_sym_123 (N z) ℂ),
      aux_sym_7296 {s | aux_sym_7037.Val (k z) (τ z) s} {s | aux_sym_9507 (k z) (y z) s} e (k z) (G z) χ a₀ := by
  have h : aux_sym_10496 Γ r k k (fun z => {s | aux_sym_7037.Val (k z) (τ z) s}) (fun z => {s | aux_sym_9507 (k z) (y z) s}) G := ⟨aux_sym_8307, hN, hr, hk, hk,
    aux_sym_8298.aux_sym_10749 K (Z := fun z => {s | aux_sym_7037.Val (k z) (τ z) s}) fun Δ _ w c hc => ((aux_sym_4658 Δ _ (aux_sym_9633 K w (aux_sym_7006 K hp) :) _ _ c (aux_sym_4826 K w hk :) (aux_sym_1632 K w hτ :) hc).1 :),
    aux_sym_8298.aux_sym_10749 K (Z := fun z => {s | aux_sym_9507 (k z) (y z) s}) fun Δ _ w c hc => ((aux_sym_4658 Δ _ (aux_sym_9633 K w (aux_sym_7006 K hT) :) _ _ c (aux_sym_4826 K w hk :) (aux_sym_1632 K w hy :) hc).2.2 :), hG⟩
  exact aux_sym_1504 K hk (Φ := fun z e => ∃ (χ : aux_sym_123 (r z) ℂ) (a₀ : aux_sym_123 (N z) ℂ), aux_sym_7296 {s | aux_sym_7037.Val (k z) (τ z) s} {s | aux_sym_9507 (k z) (y z) s} e (k z) (G z) χ a₀) fun _ _ w _ he =>
    have h' := h.aux_decl_11 K w
    aux_sym_9087 K aux_sym_2417 pf ⟨h'.t, h'.N, h'.r, he, h'.k, h'.Z, h'.Z', h'.G⟩

end aux_sym_7646.C.aux_sym_10335
