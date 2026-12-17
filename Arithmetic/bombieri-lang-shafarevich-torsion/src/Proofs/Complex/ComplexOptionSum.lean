import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.Complex.ComplexOptionSum2

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E
open aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_4033.aux_sym_7037.aux_sym_10384
namespace aux_sym_10504

def aux_sym_594 {ι : Type} [Fintype ι] {p k q c m : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (f : Fin p → Fin k) (ξ : Fin k → ℂ)
    (z : Fin q → ℂ) (v : Fin q → Fin k → ℂ) (t : Fin c → Fin q → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ) : Prop :=
  aux_sym_7037.aux_sym_311 E ξ ∧ f.Injective ∧ τ = ξ ∘ f ∧ π ≠ 0 ∧ (∀ I, auxDef_11332 e y (π I)) ∧ (∀ i, ξ i ≠ 0 ∧ auxDef_11332 e y (ξ i)) ∧
    (∀ l, z l ≠ 0 ∧ auxDef_11332 e y (z l) ∧ aux_sym_7037.AuxNs153 e ξ (z l) (v l) ∧ ∀ h a, auxDef_11332 e y (t h l a)) ∧
    (∀ h a i, ∑ l, t h l a * (v l i / z l) = if i = f a then 1 else 0) ∧
    AuxNs2555 e (fun _ : Unit => (0 : ℂ)) (fun h (u : Option (Fin p) × (Fin m → Fin q)) =>
      aux_decl_695 (u.1.elim 1 τ * aux_decl_828 π (t h ∘ u.2))) (fun _ _ => 0) ∧
    AuxNs2555 e y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => aux_decl_695 (u.1.elim 1 τ * aux_decl_828 π (t h ∘ u.2)))
      fun l : Fin q ⊕ Fin q => auxDef_6053 (t h (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) fun _ _ => 0

structure aux_sym_10496 (Γ : AuxStruct232) {ι : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] (E b k q c m : Γ.α → ℕ) {p : Γ.α → ℕ} (y : ∀ a, ι a → ℂ)
    (τ : ∀ a, Fin (p a) → ℂ) : Prop where
  t : aux_sym_6522 Γ ι
  E : aux_sym_4937 Γ E
  b : aux_sym_4937 Γ b
  k : aux_sym_4937 Γ k
  q : aux_sym_4937 Γ q
  c : aux_sym_4937 Γ c
  m : aux_sym_4937 Γ m
  p : aux_sym_4937 Γ p
  y : aux_sym_3583 Γ y
  τ : aux_sym_3583 Γ τ

variable (K : AuxStruct41) (M : auxDef_11555) (V : complexDef_230) (R : complexDef_58) (C : complexDef_364) {Γ Δ : AuxStruct232} {σ : Δ.α → Γ.α} {ι : Γ.α → Type}
  [∀ a, aux_decl_845 (ι a)] {E b k q c m p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {g : Γ.α → ℂ}

include K
theorem aux_sym_10496.aux_decl_11 (h : aux_sym_10496 Γ E b k q c m y τ) (w : aux_sym_328 Γ Δ σ) : aux_sym_10496 Δ (fun e => E (σ e)) (fun e => b (σ e)) (fun e => k (σ e))
    (fun e => q (σ e)) (fun e => c (σ e)) (fun e => m (σ e)) (fun e => y (σ e)) fun e => τ (σ e) :=
  ⟨aux_sym_9633 K w h.t, aux_sym_4826 K w h.E, aux_sym_4826 K w h.b, aux_sym_4826 K w h.k, aux_sym_4826 K w h.q, aux_sym_4826 K w h.c, aux_sym_4826 K w h.m, aux_sym_4826 K w h.p, (aux_sym_1632 K w h.y :), (aux_sym_1632 K w h.τ :)⟩

theorem aux_sym_9003 (hp : aux_sym_4937 Γ p) (hτ : aux_sym_3583 Γ τ) (hg : aux_sym_2464 Γ g) : aux_sym_2464 Γ fun a => auxDef_6053 (τ a) (g a) :=
  aux_lem_26654 (aux_lem_864 K (P := fun a => τ a = 0) (fun _ => Classical.propDecidable _) (aux_sym_6534 K (aux_sym_7006 K hp) hτ) (aux_decl_162 K Γ) hg) fun a => by
    unfold auxDef_6053
    split_ifs <;> rfl

include M
theorem aux_sym_7635 (hg : aux_sym_2464 Γ g) : aux_sym_2464 Γ fun a => aux_decl_695 (g a) :=
  aux_lem_864 K (P := fun a => g a = 0) (fun _ => Classical.propDecidable _) (eq K hg (aux_decl_148 K Γ)) (aux_decl_162 K Γ) (M.2.1 Γ g g hg hg).1

theorem aux_sym_3790 {z : ∀ a, Fin (q a) → ℂ} {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hp : aux_sym_4937 Γ p) (hq : aux_sym_4937 Γ q) (hz : aux_sym_3583 Γ z)
    (ht : aux_sym_3583 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) : aux_sym_3583 Γ fun a (l : Fin (q a) ⊕ Fin (q a)) =>
      auxDef_6053 (t a (l.elim id id)) (l.elim (z a) fun l => (z a l)⁻¹) := by
  have s : ∀ {x : ∀ a, Fin (q a) → ℂ}, aux_sym_3583 Γ x → aux_sym_3583 Γ fun a l => auxDef_6053 (t a l) (x a l) := fun hx => aux_sym_10083 K fun _ σ w l hl =>
    aux_sym_9003 K (τ := fun e => t (σ e) (l e)) (aux_sym_4826 K w hp) (aux_lem_28074 K (aux_sym_1632 K w ht :) hl :) (aux_sym_2443 K w hx hl :)
  have s2 : aux_sym_3583 Γ fun a l => (z a l)⁻¹ := (M.2.1 _ _ _ hz hz).1
  exact aux_lem_26654 (aux_sym_10384.aux_sym_2737 K (aux_sym_7006 K hq) (s hz) (s s2)) (by rintro ⟨a, l | l⟩ <;> rfl)

variable [∀ a, Fintype (ι a)]
omit K M in
include V in
theorem aux_sym_10745 (h : aux_sym_10496 Γ E b k q c m y τ) (hg : aux_sym_2464 Γ g) : aux_sym_4950 Γ fun a => auxDef_11332 (b a) (y a) (g a) := (V Γ ι h.t b y g h.b h.y hg).2.1

variable {f : ∀ a, Fin (p a) → Fin (k a)} {ξ : ∀ a, Fin (k a) → ℂ} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (k a) → ℂ}
  {t : ∀ a, Fin (c a) → Fin (q a) → Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ}

omit M in
include V in
theorem aux_sym_626 {l : ∀ a, Fin (q a)} (h : aux_sym_10496 Γ E b k q c m y τ)
    (ht : aux_sym_3583 Γ fun a (r : Fin (c a) × Fin (q a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hl : AuxStruct54 Γ l) :
    aux_sym_4950 Γ fun a => ∀ j i, auxDef_11332 (b a) (y a) (t a j (l a) i) :=
  aux_sym_5436 K (aux_sym_7006 K h.c) (Φ := fun a j => ∀ i, auxDef_11332 (b a) (y a) (t a j (l a) i)) fun _ σ w j hj =>
    aux_sym_5436 K (aux_sym_7006 K (aux_sym_4826 K w h.p)) (Φ := fun e i => auxDef_11332 (b (σ e)) (y (σ e)) (t (σ e) (j e) (l (σ e)) i)) fun _ _ w' _ hi =>
      (aux_sym_10745 V (h.aux_decl_11 K (aux_decl_406 K w w')) (aux_sym_2443 K (aux_decl_406 K w w') ht (aux_sym_2935 K (aux_sym_2382 K w' hj :) (aux_sym_2935 K (aux_sym_2382 K (aux_decl_406 K w w') hl :) hi)) :) :)

include V R C
theorem aux_sym_5987 (h : aux_sym_10496 Γ E b k q c m y τ) (hf : AuxStruct54 Γ f) (hξ : aux_sym_3583 Γ ξ) (hz : aux_sym_3583 Γ z)
    (aux_sym_6589 : aux_sym_3583 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2)
    (ht : aux_sym_3583 Γ fun a (r : Fin (c a) × Fin (q a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hπ : aux_sym_3583 Γ π) :
    aux_sym_4950 Γ fun a => aux_sym_594 (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) (t a) (π a) := by
  have yp := aux_sym_7006 K h.p
  have h_step_37182 := aux_sym_7006 K h.q
  have aux_sym_9856 := aux_sym_4196 K yp h.m
  have aux_sym_7049 := aux_sym_10172 K (aux_sym_10865 K yp) (aux_sym_4196 K h_step_37182 h.m)
  have s1 := (R Γ (fun a => Fin (k a)) (aux_sym_7006 K h.k) E ξ h.E hξ).1
  have aux_sym_4813 := aux_sym_5436 K aux_sym_9856 (Φ := fun a I => auxDef_11332 (b a) (y a) (π a I)) fun _ _ w _ hi => (aux_sym_10745 V (h.aux_decl_11 K w) (aux_sym_2443 K w hπ hi :) :)
  have aux_sym_2697 := aux_sym_5436 K (aux_sym_7006 K h.k) (Φ := fun a i => ξ a i ≠ 0 ∧ auxDef_11332 (b a) (y a) (ξ a i)) fun _ _ w _ hi =>
    aux_sym_5420 K (aux_decl_457 K (aux_sym_2443 K w hξ hi :) :) (aux_sym_10745 V (h.aux_decl_11 K w) (aux_sym_2443 K w hξ hi :) :)
  have aux_sym_6329 := aux_sym_5436 K h_step_37182 (Φ := fun a l => z a l ≠ 0 ∧ auxDef_11332 (b a) (y a) (z a l) ∧ aux_sym_7037.AuxNs153 (b a) (ξ a) (z a l) (v a l) ∧
      ∀ j i, auxDef_11332 (b a) (y a) (t a j l i)) fun Δ σ w l hl => by
    have x := aux_sym_2443 K w hz hl
    have aux_sym_9368 : aux_sym_3583 Δ fun e => v (σ e) (l e) := (aux_lem_28074 K (aux_sym_1632 K w aux_sym_6589 :) hl :)
    exact aux_sym_5420 K (aux_decl_457 K x) (aux_sym_5420 K (aux_sym_10745 V (h.aux_decl_11 K w) x) (aux_sym_5420 K
      ((R Δ (fun e => Fin (k (σ e))) (aux_sym_7006 K (aux_sym_4826 K w h.k)) _ _ (aux_sym_4826 K w h.b) (aux_sym_1632 K w hξ :)).2 _ _ x aux_sym_9368)
      (aux_sym_626 K V (t := fun e => t (σ e)) (h.aux_decl_11 K w) (aux_sym_1632 K w ht :) hl)))
  have h_step_12797 := aux_sym_5436 K (aux_sym_7006 K h.c) (Φ := fun a j => ∀ i l, ∑ r, t a j r i * (v a r l / z a r) = if l = f a i then 1 else 0)
    fun _ σ w j hj => sum_eq_of_complex_lem_44 K M (t := fun e => t (σ e) (j e)) (v := fun e => v (σ e)) (aux_sym_4826 K w h.p) (aux_sym_4826 K w h.k) (aux_sym_4826 K w h.q)
      (aux_sym_2382 K w hf :) (aux_sym_1632 K w hz :) (aux_sym_1632 K w aux_sym_6589 :) (aux_lem_28074 K (aux_sym_1632 K w ht :) hj :)
  have a : ∀ (Δ : AuxStruct232) (σ : Δ.α → Γ.α), aux_sym_328 Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), AuxStruct54 Δ j →
      aux_sym_3583 Δ fun e (u : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (q (σ e)))) =>
        aux_decl_695 (u.1.elim 1 (τ (σ e)) * aux_decl_828 (π (σ e)) (t (σ e) (j e) ∘ u.2)) := fun _ σ w j hj =>
    aux_sym_7635 K M (aux_sym_7649 K (t := fun e => t (σ e) (j e)) (aux_sym_4826 K w h.m) (aux_sym_4826 K w h.p) (aux_sym_1632 K w h.τ :) (aux_sym_1632 K w hπ :) (aux_lem_28074 K (aux_sym_1632 K w ht :) hj :))
  have h_step_5113 := C Γ (fun _ => Unit) (aux_sym_4131 K Γ) (fun a => Option (Fin (p a)) × (Fin (m a) → Fin (q a))) b c (fun _ _ => 0)
    (fun a j u => aux_decl_695 (u.1.elim 1 (τ a) * aux_decl_828 (π a) (t a j ∘ u.2))) (fun _ _ _ => 0) aux_sym_7049 h.b h.c (aux_decl_148 K _)
    (aux_sym_10083 K fun Δ σ w _ hr => (aux_sym_2072 K (a Δ σ w _ (aux_sym_8050 K hr).1) (aux_sym_8050 K hr).2 :)) (aux_decl_148 K _)
  have h_step_21469 := C Γ ι h.t (fun a => (Option (Fin (p a)) × (Fin (m a) → Fin (q a))) ⊕ (Fin (q a) ⊕ Fin (q a))) b c y
    (fun a j => Sum.elim (fun u => aux_decl_695 (u.1.elim 1 (τ a) * aux_decl_828 (π a) (t a j ∘ u.2)))
      fun l => auxDef_6053 (t a j (l.elim id id)) (l.elim (z a) fun l => (z a l)⁻¹)) (fun _ _ _ => 0) (aux_sym_6838 K aux_sym_7049 (aux_sym_6838 K h_step_37182 h_step_37182)) h.b h.c h.y
    (aux_sym_10083 K fun Δ σ w r hr => by
      have j := (aux_sym_8050 K hr).1
      have s := aux_sym_2072 K (aux_sym_10384.aux_sym_2737 K (aux_sym_9633 K w aux_sym_7049 :) (a Δ σ w _ j) (aux_sym_3790 K M (t := fun e => t (σ e) (r e).1) (aux_sym_4826 K w h.p) (aux_sym_4826 K w h.q)
        (aux_sym_1632 K w hz :) (aux_lem_28074 K (aux_sym_1632 K w ht :) j :))) (aux_sym_8050 K hr).2
      exact s) (aux_decl_148 K _)
  have s := aux_sym_5420 K s1 (aux_sym_5420 K (inj K h.p hf) (aux_sym_5420 K (aux_lem_8938 K yp h.τ (aux_sym_158 K hf hξ)) (aux_sym_5420 K (aux_lem_440 K (aux_sym_6534 K aux_sym_9856 hπ))
    (aux_sym_5420 K aux_sym_4813 (aux_sym_5420 K aux_sym_2697 (aux_sym_5420 K aux_sym_6329 (aux_sym_5420 K h_step_12797 (aux_sym_5420 K h_step_5113 h_step_21469))))))))
  exact s

theorem aux_sym_1492 (h : aux_sym_10496 Γ E b k q c m y τ) (hf : AuxStruct54 Γ f) (hξ : aux_sym_3583 Γ ξ) (hz : aux_sym_3583 Γ z)
    (aux_sym_6589 : aux_sym_3583 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2) :
    aux_sym_4950 Γ fun a => ∃ (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ),
      aux_sym_594 (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) t π := by
  have s := aux_sym_1878 K (aux_sym_10172 K (aux_sym_7006 K h.c) (aux_sym_10172 K (aux_sym_7006 K h.q) (aux_sym_7006 K h.p))) (Φ := fun a T => ∃ π : (Fin (m a) → Fin (p a)) → ℂ,
      aux_sym_594 (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) (fun j l i => T (j, l, i)) π) fun _ σ w T hT =>
    aux_sym_1878 K (aux_sym_9633 K w (aux_sym_4196 K (aux_sym_7006 K h.p) h.m) :) (Φ := fun e π => aux_sym_594 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f (σ e)) (ξ (σ e)) (z (σ e)) (v (σ e))
      (fun j l i => T e (j, l, i)) π) fun _ ρ w' _ hπ =>
        aux_sym_5987 K M V R C (v := fun e => v (σ (ρ e))) (t := fun e j l i => T (ρ e) (j, l, i)) (h.aux_decl_11 K (aux_decl_406 K w w'))
          (aux_sym_2382 K (aux_decl_406 K w w') hf :) (aux_sym_1632 K (aux_decl_406 K w w') hξ :) (aux_sym_1632 K (aux_decl_406 K w w') hz :) (aux_sym_1632 K (aux_decl_406 K w w') aux_sym_6589 :) (aux_sym_1632 K w' hT :) hπ
  exact aux_decl_314 s fun a => ⟨fun ⟨t, r⟩ => ⟨fun u => t u.1 u.2.1 u.2.2, r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem aux_sym_9620 (h : aux_sym_10496 Γ E b k q c m y τ) (hf : AuxStruct54 Γ f) (hξ : aux_sym_3583 Γ ξ) :
    aux_sym_4950 Γ fun a => ∃ (z : Fin (q a) → ℂ) (v : Fin (q a) → Fin (k a) → ℂ) (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), aux_sym_594 (E a) (b a) (y a) (τ a) (f a) (ξ a) z v t π := by
  have s := aux_sym_1878 K (aux_sym_7006 K h.q) (Φ := fun a z => ∃ (U : Fin (q a) × Fin (k a) → ℂ) (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), aux_sym_594 (E a) (b a) (y a) (τ a) (f a) (ξ a) z (fun l i => U (l, i)) t π) fun _ σ w z hz =>
    aux_sym_1878 K (aux_sym_9633 K w (aux_sym_10172 K (aux_sym_7006 K h.q) (aux_sym_7006 K h.k)) :) (Φ := fun e U => ∃ (t : Fin (c (σ e)) → Fin (q (σ e)) → Fin (p (σ e)) → ℂ)
      (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ), aux_sym_594 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f (σ e)) (ξ (σ e)) (z e) (fun l i => U (l, i)) t π)
      fun _ _ w' U hU => aux_sym_1492 K M V R C (v := fun e l i => U e (l, i)) (h.aux_decl_11 K (aux_decl_406 K w w')) (aux_sym_2382 K (aux_decl_406 K w w') hf :)
        (aux_sym_1632 K (aux_decl_406 K w w') hξ :) (aux_sym_1632 K w' hz :) hU
  exact aux_decl_314 s fun a => ⟨fun ⟨z, v, r⟩ => ⟨z, fun u => v u.1 u.2, r⟩, fun ⟨z, _, r⟩ => ⟨z, _, r⟩⟩

omit K M V R C in
def aux_sym_2678 {ι : Type} [Fintype ι] {p : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (k q c m : ℕ) : Prop := ∃ (f : Fin p → Fin k)
  (ξ : Fin k → ℂ) (z : Fin q → ℂ) (v : Fin q → Fin k → ℂ) (t : Fin c → Fin q → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ),
    aux_sym_594 E e y τ f ξ z v t π

theorem aux_sym_3922 (h : aux_sym_10496 Γ E b k q c m y τ) : aux_sym_4950 Γ fun a => aux_sym_2678 (E a) (b a) (y a) (τ a) (k a) (q a) (c a) (m a) :=
  aux_sym_6817 K (aux_sym_4196 K (aux_sym_7006 K h.k) h.p) (Φ := fun a f => ∃ (ξ : Fin (k a) → ℂ) (z : Fin (q a) → ℂ) (v : Fin (q a) → Fin (k a) → ℂ)
      (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ), aux_sym_594 (E a) (b a) (y a) (τ a) f ξ z v t π)
    fun _ σ w f hf => aux_sym_1878 K (aux_sym_7006 K (aux_sym_4826 K w h.k)) (Φ := fun e ξ => ∃ (z : Fin (q (σ e)) → ℂ) (v : Fin (q (σ e)) → Fin (k (σ e)) → ℂ)
      (t : Fin (c (σ e)) → Fin (q (σ e)) → Fin (p (σ e)) → ℂ) (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ),
        aux_sym_594 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f e) ξ z v t π) fun _ _ w' _ hξ => aux_sym_9620 K M V R C (h.aux_decl_11 K (aux_decl_406 K w w')) (aux_sym_2382 K w' hf :) hξ

theorem aux_sym_1366 (h : aux_sym_10496 Γ E b k q b b y τ) : aux_sym_4950 Γ fun a => ∃ c ≤ b a, ∃ m ≤ b a, aux_sym_2678 (E a) (b a) (y a) (τ a) (k a) (q a) c m :=
  aux_sym_1504 K h.b (Φ := fun a c => ∃ m ≤ b a, aux_sym_2678 (E a) (b a) (y a) (τ a) (k a) (q a) c m) fun _ σ w c hc =>
    aux_sym_1504 K (aux_sym_4826 K w h.b) (Φ := fun e m => aux_sym_2678 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (k (σ e)) (q (σ e)) (c e) m) fun _ _ w' _ hm =>
      have h' := h.aux_decl_11 K (aux_decl_406 K w w')
      aux_sym_3922 K M V R C ⟨h'.t, h'.E, h'.b, h'.k, h'.q, aux_sym_4826 K w' hc, hm, h'.p, h'.y, h'.τ⟩
end aux_sym_10504

theorem aux_lem_4632 : LogStruct8 → complexDef_69 := by
  intro o Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have K := o.toAuxStruct41
  have h : aux_sym_10504.aux_sym_10496 Γ E b b b b b y τ := ⟨t, hE, hb, hb, hb, hb, hb, hp, hy, hτ⟩
  have s := aux_sym_1504 K hb (Φ := fun a k => ∃ q ≤ b a, ∃ c ≤ b a, ∃ m ≤ b a, aux_sym_10504.aux_sym_2678 (E a) (b a) (y a) (τ a) k q c m) fun _ σ w k hk =>
    aux_sym_1504 K (aux_sym_4826 K w hb) (Φ := fun e q => ∃ c ≤ b (σ e), ∃ m ≤ b (σ e), aux_sym_10504.aux_sym_2678 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (k e) q c m) fun _ _ w' _ hq =>
      have h' := h.aux_decl_11 K (aux_decl_406 K w w')
      aux_sym_10504.aux_sym_1366 K o.more o.fld_1182 o.fld_1477 o.fld_599 ⟨h'.t, h'.E, h'.b, aux_sym_4826 K w' hk, hq, h'.b, h'.b, h'.p, h'.y, h'.τ⟩
  exact s

end aux_sym_7646.E
