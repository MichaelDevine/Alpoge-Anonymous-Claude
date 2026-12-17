import Proofs.MvPolynomial.MvpolyMatrixDet50
import Proofs.MvPolynomial.MvpolyComplexOption2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4033.aux_sym_7037
open aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_10384
namespace aux_sym_3210

def aux_sym_594 {ι : Type} [Fintype ι] {p c : ℕ} (E b m : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ)
    (v : Fin c → Fin p → Fin p → ℂ) (ξ : Fin c → ℂ) (f : ℂ) : Prop :=
  aux_sym_311 E τ ∧ f ≠ 0 ∧ auxDef_11332 b y f ∧ (∀ a, τ a ≠ 0 ∧ auxDef_11332 b y (τ a)) ∧
  (∀ j, ξ j ≠ 0 ∧ aux_sym_211 (u j) (v j) ≠ 0 ∧ auxDef_11332 b y (ξ j) ∧ ∀ i, auxDef_11332 b y (u j i) ∧ AuxNs153 b τ (u j i) fun a => v j a i) ∧
  AuxNs2555 b (fun _ : Unit => (0 : ℂ)) (fun j (i : Option (Fin p)) => aux_sym_211 (u j) (v j) ^ m / f / i.elim 1 τ) (fun _ _ => 0) ∧
  AuxNs2555 b y (fun j => aux_sym_7269 ((aux_sym_211 (u j) (v j) * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹

structure aux_sym_10496 (Γ : AuxStruct232) {ι : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] (E b m c : Γ.α → ℕ) {p : Γ.α → ℕ} (y : ∀ a, ι a → ℂ)
    (τ : ∀ a, Fin (p a) → ℂ) : Prop where
  t : aux_sym_6522 Γ ι
  E : aux_sym_4937 Γ E
  b : aux_sym_4937 Γ b
  m : aux_sym_4937 Γ m
  c : aux_sym_4937 Γ c
  p : aux_sym_4937 Γ p
  y : aux_sym_3583 Γ y
  τ : aux_sym_3583 Γ τ

variable (K : AuxStruct41) (M : auxDef_11555) (V : complexDef_230) (R : complexDef_58) (C : complexDef_364) {Γ Δ : AuxStruct232} {σ : Δ.α → Γ.α} {ι : Γ.α → Type}
  [∀ a, aux_decl_845 (ι a)] {E b m c p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {f g : Γ.α → ℂ}

include M in
theorem aux_sym_3308 (hf : aux_sym_2464 Γ f) (hg : aux_sym_2464 Γ g) : aux_sym_2464 Γ fun a => f a / g a := (M.2.1 Γ f g hf hg).2
include M in
theorem aux_sym_1850 (hf : aux_sym_2464 Γ f) : aux_sym_2464 Γ fun a => (f a)⁻¹ := (M.2.1 Γ f f hf hf).1

include K
theorem aux_sym_10496.aux_decl_11 (h : aux_sym_10496 Γ E b m c y τ) (w : aux_sym_328 Γ Δ σ) : aux_sym_10496 Δ (fun e => E (σ e)) (fun e => b (σ e)) (fun e => m (σ e))
    (fun e => c (σ e)) (fun e => y (σ e)) fun e => τ (σ e) :=
  ⟨aux_sym_9633 K w h.t, aux_sym_4826 K w h.E, aux_sym_4826 K w h.b, aux_sym_4826 K w h.m, aux_sym_4826 K w h.c, aux_sym_4826 K w h.p, (aux_sym_1632 K w h.y :), (aux_sym_1632 K w h.τ :)⟩

include M
theorem aux_lem_4930 {u : ∀ a, Fin (p a) → ℂ} {v : ∀ a, Fin (p a) → Fin (p a) → ℂ} (hp : aux_sym_4937 Γ p) (hu : aux_sym_3583 Γ u)
    (aux_sym_6589 : aux_sym_3583 Γ fun a (q : Fin (p a) × Fin (p a)) => v a q.1 q.2) : aux_sym_2464 Γ fun a => aux_sym_211 (u a) (v a) :=
  M.2.2.2 Γ p (fun a q => v a q.1 q.2 / u a q.2) hp
    (aux_sym_10083 K fun _ _ w _ hq => (aux_sym_3308 M (aux_sym_2443 K w aux_sym_6589 hq :) (aux_sym_2443 K w hu (aux_sym_8050 K hq).2 :) :))

theorem aux_sym_8675 {u : ∀ a, Fin (p a) → ℂ} (hp : aux_sym_4937 Γ p) (hf : aux_sym_2464 Γ f) (hτ : aux_sym_3583 Γ τ) (hu : aux_sym_3583 Γ u) (hg : aux_sym_2464 Γ g) :
    aux_sym_3583 Γ fun a => aux_sym_7269 (f a) (τ a) (u a) (g a) := by
  have y := aux_sym_7006 K hp
  have s1 : aux_sym_3583 Γ fun a (i : Option (Fin (p a))) => f a / i.elim 1 (τ a) :=
    aux_sym_3308 M (aux_sym_5665 K (aux_lem_409 K Γ fun a => Option (Fin (p a))) hf) (option_lem_3 K y hτ)
  have s2 : aux_sym_3583 Γ fun a i => (u a i)⁻¹ := aux_sym_1850 M hu
  have s := aux_sym_2737 K (aux_sym_10865 K y) s1 (option_lem_18 K (aux_sym_6838 K y y) (aux_sym_2737 K y hu s2) (aux_sym_1850 M hg))
  exact s

theorem aux_sym_490 (hp : aux_sym_4937 Γ p) (hg : aux_sym_2464 Γ g) : aux_sym_3583 Γ fun a =>
    (Sum.elim (fun _ => 0) fun _ => (g a)⁻¹ : Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)) → ℂ) :=
  aux_sym_2737 K (aux_sym_10865 K (aux_sym_7006 K hp)) (x := fun _ _ => 0) (z := fun a (_ : Option (Fin (p a) ⊕ Fin (p a))) => (g a)⁻¹) (aux_decl_148 K _)
    (aux_sym_5665 K (aux_lem_409 K Γ fun a => Option (Fin (p a) ⊕ Fin (p a))) (aux_sym_1850 M hg))

variable [∀ a, Fintype (ι a)]
omit K M in
include V in
theorem aux_sym_10745 (h : aux_sym_10496 Γ E b m c y τ) (hf : aux_sym_2464 Γ f) : aux_sym_4950 Γ fun a => auxDef_11332 (b a) (y a) (f a) := (V Γ ι h.t b y f h.b h.y hf).2.1

omit M in
include V R in
theorem aux_sym_638 {u : ∀ a, Fin (p a) → ℂ} {v : ∀ a, Fin (p a) → Fin (p a) → ℂ} (h : aux_sym_10496 Γ E b m c y τ) (hu : aux_sym_3583 Γ u)
    (aux_sym_6589 : aux_sym_3583 Γ fun a (q : Fin (p a) × Fin (p a)) => v a q.1 q.2) :
    aux_sym_4950 Γ fun a => ∀ i, auxDef_11332 (b a) (y a) (u a i) ∧ AuxNs153 (b a) (τ a) (u a i) fun l => v a l i :=
  aux_sym_5436 K (aux_sym_7006 K h.p) (Φ := fun a i => auxDef_11332 (b a) (y a) (u a i) ∧ AuxNs153 (b a) (τ a) (u a i) fun l => v a l i) fun Δ σ w i hi => by
    have h' := h.aux_decl_11 K w
    have x := aux_sym_2443 K w hu hi
    have z : aux_sym_3583 Δ fun e l => v (σ e) l (i e) := aux_sym_10083 K fun _ _ w' _ hl => (aux_sym_2443 K (aux_decl_406 K w w') aux_sym_6589 (aux_sym_2935 K hl (aux_sym_2382 K w' hi :) :) :)
    exact aux_sym_5420 K (aux_sym_10745 V h' x) ((R Δ (fun e => Fin (p (σ e))) (aux_sym_7006 K h'.p) _ _ h'.b h'.τ).2 _ _ x z)

variable {u : ∀ a, Fin (c a) → Fin (p a) → ℂ} {v : ∀ a, Fin (c a) → Fin (p a) → Fin (p a) → ℂ} {ξ : ∀ a, Fin (c a) → ℂ}
include V R C

theorem aux_sym_5987 (h : aux_sym_10496 Γ E b m c y τ) (hu : aux_sym_3583 Γ fun a (q : Fin (c a) × Fin (p a)) => u a q.1 q.2)
    (aux_sym_6589 : aux_sym_3583 Γ fun a (q : Fin (c a) × Fin (p a) × Fin (p a)) => v a q.1 q.2.1 q.2.2) (hξ : aux_sym_3583 Γ ξ) (hf : aux_sym_2464 Γ f) :
    aux_sym_4950 Γ fun a => aux_sym_594 (E a) (b a) (m a) (y a) (τ a) (u a) (v a) (ξ a) (f a) := by
  have yp := aux_sym_7006 K h.p
  have aux_sym_5952 : aux_sym_3583 Γ fun a j => aux_sym_211 (u a j) (v a j) := aux_sym_10083 K fun _ σ w j hj =>
    aux_lem_4930 K M (u := fun e => u (σ e) (j e)) (v := fun e => v (σ e) (j e)) (aux_sym_4826 K w h.p) (aux_lem_28074 K (aux_sym_1632 K w hu :) hj :)
      (aux_lem_28074 K (aux_sym_1632 K w aux_sym_6589 :) hj :)
  have s1 := (R Γ (fun a => Fin (p a)) yp E τ h.E h.τ).1
  have s2 := aux_sym_5436 K yp (Φ := fun a i => τ a i ≠ 0 ∧ auxDef_11332 (b a) (y a) (τ a i)) fun _ _ w _ hi =>
    aux_sym_5420 K (aux_decl_457 K (aux_sym_2443 K w h.τ hi :) :) (aux_sym_10745 V (h.aux_decl_11 K w) (aux_sym_2443 K w h.τ hi :) :)
  have aux_sym_7098 := aux_sym_5436 K (aux_sym_7006 K h.c) (Φ := fun a j => ξ a j ≠ 0 ∧ aux_sym_211 (u a j) (v a j) ≠ 0 ∧ auxDef_11332 (b a) (y a) (ξ a j) ∧
      ∀ i, auxDef_11332 (b a) (y a) (u a j i) ∧ AuxNs153 (b a) (τ a) (u a j i) fun l => v a j l i) fun _ σ w j hj =>
    aux_sym_5420 K (aux_decl_457 K (aux_sym_2443 K w hξ hj :) :) (aux_sym_5420 K (aux_decl_457 K (aux_sym_2443 K w aux_sym_5952 hj :) :) (aux_sym_5420 K (aux_sym_10745 V (h.aux_decl_11 K w) (aux_sym_2443 K w hξ hj :) :)
      (aux_sym_638 K V R (u := fun e => u (σ e) (j e)) (v := fun e => v (σ e) (j e)) (h.aux_decl_11 K w) (aux_lem_28074 K (aux_sym_1632 K w hu :) hj :)
        (aux_lem_28074 K (aux_sym_1632 K w aux_sym_6589 :) hj :))))
  have aux_sym_9858 := C Γ (fun _ => Unit) (aux_sym_4131 K Γ) (fun a => Option (Fin (p a))) b c (fun _ _ => 0)
    (fun a j i => aux_sym_211 (u a j) (v a j) ^ m a / f a / i.elim 1 (τ a)) (fun _ _ _ => 0) (aux_sym_10865 K yp) h.b h.c (aux_decl_148 K _)
    (aux_sym_10083 K fun _ _ w _ hq => (aux_sym_3308 M (aux_sym_3308 M (aux_sym_9569 K (aux_sym_2443 K w aux_sym_5952 (aux_sym_8050 K hq).1 :) (aux_sym_4826 K w h.m)) (aux_sym_5665 K w hf))
      (aux_sym_2443 K w (option_lem_3 K yp h.τ) (aux_sym_8050 K hq).2 :) :)) (aux_decl_148 K _)
  have aux_sym_4813 := C Γ ι h.t (fun a => Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a))) b c y
    (fun a j => aux_sym_7269 ((aux_sym_211 (u a j) (v a j) * ξ a j) ^ m a / f a) (τ a) (u a j) (ξ a j))
    (fun a j => Sum.elim (fun _ => 0) fun _ => (ξ a j)⁻¹) (aux_sym_6838 K (aux_sym_10865 K yp) (aux_sym_10865 K (aux_sym_6838 K yp yp))) h.b h.c h.y
    (aux_sym_10083 K fun _ _ w _ hq => by
      have j := (aux_sym_8050 K hq).1
      have x := aux_sym_2443 K w hξ j
      have s := aux_sym_2072 K (aux_sym_8675 K M (aux_sym_4826 K w h.p) (aux_sym_3308 M (aux_sym_9569 K (aux_sym_255 K (aux_sym_2443 K w aux_sym_5952 j :) x) (aux_sym_4826 K w h.m)) (aux_sym_5665 K w hf)) (aux_sym_1632 K w h.τ :)
        (aux_lem_28074 K (aux_sym_1632 K w hu :) j :) x) (aux_sym_8050 K hq).2
      exact s)
    (aux_sym_10083 K fun _ _ w _ hq => (aux_sym_2072 K (aux_sym_490 K M (aux_sym_4826 K w h.p) (aux_sym_2443 K w hξ (aux_sym_8050 K hq).1 :)) (aux_sym_8050 K hq).2 :))
  have s := aux_sym_5420 K s1 (aux_sym_5420 K (aux_decl_457 K hf) (aux_sym_5420 K (aux_sym_10745 V h hf) (aux_sym_5420 K s2 (aux_sym_5420 K aux_sym_7098 (aux_sym_5420 K aux_sym_9858 aux_sym_4813)))))
  exact s

theorem aux_sym_1492 (h : aux_sym_10496 Γ E b m c y τ) (hu : aux_sym_3583 Γ fun a (q : Fin (c a) × Fin (p a)) => u a q.1 q.2)
    (aux_sym_6589 : aux_sym_3583 Γ fun a (q : Fin (c a) × Fin (p a) × Fin (p a)) => v a q.1 q.2.1 q.2.2) :
    aux_sym_4950 Γ fun a => ∃ ξ f, aux_sym_594 (E a) (b a) (m a) (y a) (τ a) (u a) (v a) ξ f :=
  aux_sym_1878 K (aux_sym_7006 K h.c) (Φ := fun a ξ => ∃ f, aux_sym_594 (E a) (b a) (m a) (y a) (τ a) (u a) (v a) ξ f) fun _ σ w ξ hξ =>
    aux_sym_10735 K (Φ := fun e f => aux_sym_594 (E (σ e)) (b (σ e)) (m (σ e)) (y (σ e)) (τ (σ e)) (u (σ e)) (v (σ e)) (ξ e) f)
      fun _ ρ w' _ hf => aux_sym_5987 K M V R C (u := fun e => u (σ (ρ e))) (v := fun e => v (σ (ρ e))) (ξ := fun e => ξ (ρ e))
        (h.aux_decl_11 K (aux_decl_406 K w w')) (aux_sym_1632 K (aux_decl_406 K w w') hu :) (aux_sym_1632 K (aux_decl_406 K w w') aux_sym_6589 :) (aux_sym_1632 K w' hξ :) hf

theorem aux_sym_9620 (h : aux_sym_10496 Γ E b m c y τ) : aux_sym_4950 Γ fun a => ∃ (u : Fin (c a) → Fin (p a) → ℂ) (v : _) (ξ : _) (f : ℂ),
    aux_sym_594 (E a) (b a) (m a) (y a) (τ a) u v ξ f := by
  have yp := aux_sym_7006 K h.p
  have aux_sym_3429 := aux_sym_7006 K h.c
  have s := aux_sym_1878 K (aux_sym_10172 K aux_sym_3429 yp) (Φ := fun a U => ∃ W : Fin (c a) × Fin (p a) × Fin (p a) → ℂ, ∃ ξ f,
      aux_sym_594 (E a) (b a) (m a) (y a) (τ a) (fun j i => U (j, i)) (fun j l i => W (j, l, i)) ξ f) fun _ σ w U hU =>
    aux_sym_1878 K (aux_sym_9633 K w (aux_sym_10172 K aux_sym_3429 (aux_sym_10172 K yp yp)) :) (Φ := fun e W => ∃ ξ f, aux_sym_594 (E (σ e)) (b (σ e)) (m (σ e)) (y (σ e)) (τ (σ e))
      (fun j i => U e (j, i)) (fun j l i => W (j, l, i)) ξ f) fun _ ρ w' W hW =>
        aux_sym_1492 K M V R C (u := fun e j i => U (ρ e) (j, i)) (v := fun e j l i => W e (j, l, i)) (h.aux_decl_11 K (aux_decl_406 K w w'))
          (aux_sym_1632 K w' hU :) hW
  exact aux_decl_314 s fun a => ⟨fun ⟨u, v, r⟩ => ⟨fun q => u q.1 q.2, fun q => v q.1 q.2.1 q.2.2, r⟩, fun ⟨_, _, r⟩ => ⟨_, _, r⟩⟩
end aux_sym_3210

theorem aux_lem_20080 : AuxStruct41 → auxDef_11555 → complexDef_230 → complexDef_58 → complexDef_364 → complexDef_478 := by
  intro K M V R C Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have s := aux_sym_1504 K hb (Φ := fun a c => ∃ m ≤ b a, ∃ (u : Fin c → Fin (p a) → ℂ) (v : _) (ξ : _) (f : ℂ),
      aux_sym_3210.aux_sym_594 (E a) (b a) m (y a) (τ a) u v ξ f) fun _ σ w c hc =>
    aux_sym_1504 K (aux_sym_4826 K w hb) (Φ := fun e m => ∃ (u : Fin (c e) → Fin (p (σ e)) → ℂ) (v : _) (ξ : _) (f : ℂ),
      aux_sym_3210.aux_sym_594 (E (σ e)) (b (σ e)) m (y (σ e)) (τ (σ e)) u v ξ f) fun _ ρ w' _ hm =>
        aux_sym_3210.aux_sym_9620 K M V R C (y := fun e => y (σ (ρ e))) (τ := fun e => τ (σ (ρ e)))
          ⟨aux_sym_9633 K (aux_decl_406 K w w') t, aux_sym_4826 K (aux_decl_406 K w w') hE, aux_sym_4826 K (aux_decl_406 K w w') hb, hm, aux_sym_4826 K w' hc, aux_sym_4826 K (aux_decl_406 K w w') hp,
            (aux_sym_1632 K (aux_decl_406 K w w') hy :), (aux_sym_1632 K (aux_decl_406 K w w') hτ :)⟩
  exact s

end aux_sym_4033.aux_sym_7037
