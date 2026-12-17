import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.Complex.ComplexOptionSum

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.C
open aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_4033.aux_sym_7037.aux_sym_10384 aux_sym_7646.E aux_sym_7646.E.aux_sym_10504
namespace aux_sym_4354

def aux_sym_5701 {ι : Type} [Fintype ι] {p q c m : ℕ} (E k : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (z : Fin q → ℂ) (v : Fin q → Fin p → ℂ) (Ξ : Fin c → Fin p × Fin q → ℂ)
    (t : Fin c → Fin p → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ) : Prop :=
  aux_sym_7037.aux_sym_311 E τ ∧ π ≠ 0 ∧ (∀ I, auxDef_11332 k y (π I)) ∧ (∀ a, τ a ≠ 0 ∧ auxDef_11332 k y (τ a)) ∧
    (∀ l, z l ≠ 0 ∧ auxDef_11332 k y (z l) ∧ aux_sym_7037.AuxNs153 k τ (z l) (v l)) ∧ (∀ h, (∀ u, auxDef_11332 k y (Ξ h u)) ∧ ∀ a b, auxDef_11332 k y (t h a b) ∧
      ∑ j, t h j a * ∑ l, Ξ h (j, l) * (v l b / z l) = if b = a then 1 else 0) ∧ AuxNs295 k y τ π z Ξ t

variable (K : AuxStruct41) (M : auxDef_11555) (V : complexDef_230) (R : complexDef_58) (C : complexDef_364) {Γ : AuxStruct232} {ι : Γ.α → Type}
  [∀ a, aux_decl_845 (ι a)] {E b q c m p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (p a) → ℂ}

include K
theorem aux_sym_6212 {f g : Γ.α → ℂ} (hf : aux_sym_2464 Γ f) (hg : aux_sym_2464 Γ g) : aux_sym_2464 Γ fun a => auxDef_6053 ![f a] (g a) :=
  aux_lem_26654 (aux_lem_864 K (P := fun a => f a = 0) (fun _ => Classical.propDecidable _) (eq K hf (aux_decl_148 K Γ)) (aux_decl_162 K Γ) hg) fun a => by
    by_cases e : f a = 0 <;> simp [auxDef_6053, e]

include M
theorem aux_decl_215 {Ξ : ∀ a, Fin (p a) × Fin (q a) → ℂ} (hp : aux_sym_4937 Γ p) (hq : aux_sym_4937 Γ q) (hz : aux_sym_3583 Γ z) (h_step_53136 : aux_sym_3583 Γ Ξ) :
    (aux_sym_3583 Γ fun a (u : Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a)) => auxDef_6053 ![Ξ a (u.elim id id)] (u.elim (fun u => z a u.2) fun u => (z a u.2)⁻¹)) ∧
      aux_sym_3583 Γ fun a (u : Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a)) => (Ξ a (u.elim id id))⁻¹ := by
  have s : ∀ {x : ∀ a, Fin (q a) → ℂ}, aux_sym_3583 Γ x → aux_sym_3583 Γ fun a (u : Fin (p a) × Fin (q a)) => auxDef_6053 ![Ξ a u] (x a u.2) := fun hx => aux_sym_10083 K fun _ _ w _ hu =>
    aux_sym_6212 K (aux_sym_2443 K w h_step_53136 hu :) (aux_sym_2443 K w hx (aux_sym_8050 K hu).2 :)
  have s2 : aux_sym_3583 Γ fun a l => (z a l)⁻¹ := (M.2.1 _ _ _ hz hz).1
  have aux_sym_7098 : aux_sym_3583 Γ fun a u => (Ξ a u)⁻¹ := (M.2.1 _ _ _ h_step_53136 h_step_53136).1
  exact ⟨aux_lem_26654 (aux_sym_10384.aux_sym_2737 K (aux_sym_10172 K (aux_sym_7006 K hp) (aux_sym_7006 K hq)) (s hz) (s s2)) (by rintro ⟨a, l | l⟩ <;> rfl),
    aux_lem_26654 (aux_sym_10384.aux_sym_2737 K (aux_sym_10172 K (aux_sym_7006 K hp) (aux_sym_7006 K hq)) aux_sym_7098 aux_sym_7098) (by rintro ⟨a, l | l⟩ <;> rfl)⟩

variable [∀ a, Fintype (ι a)]
include V
theorem row {Ξ : ∀ a, Fin (p a) × Fin (q a) → ℂ} {t : ∀ a, Fin (p a) → Fin (p a) → ℂ} (h : aux_sym_10496 Γ E b b q c m y τ) (hz : aux_sym_3583 Γ z)
    (aux_sym_6589 : aux_sym_3583 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2) (h_step_53136 : aux_sym_3583 Γ Ξ) (ht : aux_sym_3583 Γ fun a (r : Fin (p a) × Fin (p a)) => t a r.1 r.2) :
    aux_sym_4950 Γ fun a => (∀ u, auxDef_11332 (b a) (y a) (Ξ a u)) ∧ ∀ i k, auxDef_11332 (b a) (y a) (t a i k) ∧ ∑ j, t a j i * ∑ l, Ξ a (j, l) * (v a l k / z a l) = if k = i then 1 else 0 :=
  aux_sym_5420 K (aux_sym_5436 K (aux_sym_10172 K (aux_sym_7006 K h.p) (aux_sym_7006 K h.q)) (Φ := fun a u => auxDef_11332 (b a) (y a) (Ξ a u)) fun _ _ w _ hi => (aux_sym_10745 V (h.aux_decl_11 K w) (aux_sym_2443 K w h_step_53136 hi :) :))
    (aux_sym_5436 K (aux_sym_7006 K h.p) (Φ := fun a i => ∀ k, auxDef_11332 (b a) (y a) (t a i k) ∧ ∑ j, t a j i * ∑ l, Ξ a (j, l) * (v a l k / z a l) = if k = i then 1 else 0) fun _ σ s i hi =>
      aux_sym_5436 K (aux_sym_7006 K (aux_sym_4826 K s h.p)) (Φ := fun e k => auxDef_11332 (b (σ e)) (y (σ e)) (t (σ e) (i e) k) ∧
          ∑ j, t (σ e) j (i e) * ∑ l, Ξ (σ e) (j, l) * (v (σ e) l k / z (σ e) l) = if k = i e then 1 else 0) fun _ ρ s' k hk => by
        have s₂ := aux_decl_406 K s s'
        have a := aux_sym_6922 K (aux_sym_7006 K (aux_sym_4826 K s₂ h.p)) (x := fun e j => t (σ (ρ e)) j (i (ρ e)) * ∑ l, Ξ (σ (ρ e)) (j, l) * (v (σ (ρ e)) l (k e) / z (σ (ρ e)) l))
          fun _ θ s₃ j hj => aux_sym_255 K (aux_sym_2443 K (aux_decl_406 K s₂ s₃) ht (aux_sym_2935 K hj (aux_sym_2382 K (aux_decl_406 K s' s₃) hi :)) :)
            (aux_sym_6922 K (aux_sym_7006 K (aux_sym_4826 K (aux_decl_406 K s₂ s₃) h.q)) (x := fun e l => Ξ (σ (ρ (θ e))) (j e, l) * (v (σ (ρ (θ e))) l (k (θ e)) / z (σ (ρ (θ e))) l)) fun _ _ s₄ _ hl =>
              aux_sym_255 K (aux_sym_2443 K (aux_decl_406 K (aux_decl_406 K s₂ s₃) s₄) h_step_53136 (aux_sym_2935 K (aux_sym_2382 K s₄ hj :) hl) :)
                (M.2.1 _ _ _ (aux_sym_2443 K (aux_decl_406 K (aux_decl_406 K s₂ s₃) s₄) aux_sym_6589 (aux_sym_2935 K hl (aux_sym_2382 K (aux_decl_406 K s₃ s₄) hk :)) :) (aux_sym_2443 K (aux_decl_406 K (aux_decl_406 K s₂ s₃) s₄) hz hl :)).2)
        exact aux_sym_5420 K (aux_sym_10745 V (h.aux_decl_11 K s₂) (aux_sym_2443 K s₂ ht (aux_sym_2935 K (aux_sym_2382 K s' hi :) hk) :) :) (eq K a (aux_lem_864 K _ (aux_sym_6275 K hk (aux_sym_2382 K s' hi :)) (aux_decl_162 K _) (aux_decl_148 K _))))

variable {Ξ : ∀ a, Fin (c a) → Fin (p a) × Fin (q a) → ℂ} {t : ∀ a, Fin (c a) → Fin (p a) → Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ}
include R C
theorem aux_sym_2926 (h : aux_sym_10496 Γ E b b q c m y τ) (hz : aux_sym_3583 Γ z) (aux_sym_6589 : aux_sym_3583 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2)
    (h_step_53136 : aux_sym_3583 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (q a)) => Ξ a r.1 r.2)
    (ht : aux_sym_3583 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hπ : aux_sym_3583 Γ π) :
    aux_sym_4950 Γ fun a => aux_sym_5701 (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) (t a) (π a) := by
  have yp := aux_sym_7006 K h.p
  have h_step_37182 := aux_sym_10172 K yp (aux_sym_7006 K h.q)
  have aux_sym_9856 := aux_sym_4196 K yp h.m
  have aux_sym_7049 := aux_sym_10172 K (aux_sym_10865 K yp) aux_sym_9856
  have aux_sym_3429 := aux_sym_6838 K aux_sym_7049 h_step_37182
  have s1 := (R Γ (fun a => Fin (p a)) yp E τ h.E h.τ).1
  have aux_sym_4813 := aux_sym_5436 K aux_sym_9856 (Φ := fun a I => auxDef_11332 (b a) (y a) (π a I)) fun _ _ w _ hi => (aux_sym_10745 V (h.aux_decl_11 K w) (aux_sym_2443 K w hπ hi :) :)
  have aux_sym_2697 := aux_sym_5436 K yp (Φ := fun a i => τ a i ≠ 0 ∧ auxDef_11332 (b a) (y a) (τ a i)) fun _ _ w _ hi =>
    aux_sym_5420 K (aux_decl_457 K (aux_sym_2443 K w h.τ hi :) :) (aux_sym_10745 V (h.aux_decl_11 K w) (aux_sym_2443 K w h.τ hi :) :)
  have aux_sym_6329 := aux_sym_5436 K (aux_sym_7006 K h.q) (Φ := fun a l => z a l ≠ 0 ∧ auxDef_11332 (b a) (y a) (z a l) ∧ aux_sym_7037.AuxNs153 (b a) (τ a) (z a l) (v a l)) fun Δ σ w l hl => by
    have x := aux_sym_2443 K w hz hl
    have aux_sym_9368 : aux_sym_3583 Δ fun e => v (σ e) (l e) := (aux_lem_28074 K (aux_sym_1632 K w aux_sym_6589 :) hl :)
    exact aux_sym_5420 K (aux_decl_457 K x) (aux_sym_5420 K (aux_sym_10745 V (h.aux_decl_11 K w) x) ((R Δ (fun e => Fin (p (σ e))) (aux_sym_7006 K (aux_sym_4826 K w h.p)) _ _ (aux_sym_4826 K w h.b) (aux_sym_1632 K w h.τ :)).2 _ _ x aux_sym_9368))
  have r : ∀ (Δ : AuxStruct232) (σ : Δ.α → Γ.α), aux_sym_328 Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), AuxStruct54 Δ j → aux_sym_3583 Δ fun e => Ξ (σ e) (j e) := fun _ _ w _ hj => (aux_lem_28074 K (aux_sym_1632 K w h_step_53136 :) hj :)
  have h_step_12797 := aux_sym_5436 K (aux_sym_7006 K h.c) (Φ := fun a j => (∀ u, auxDef_11332 (b a) (y a) (Ξ a j u)) ∧ ∀ i k, auxDef_11332 (b a) (y a) (t a j i k) ∧
      ∑ r, t a j r i * ∑ l, Ξ a j (r, l) * (v a l k / z a l) = if k = i then 1 else 0) fun Δ σ w j hj =>
    row K M V (t := fun e => t (σ e) (j e)) (v := fun e => v (σ e)) (h.aux_decl_11 K w) (aux_sym_1632 K w hz :) (aux_sym_1632 K w aux_sym_6589 :) (r Δ σ w j hj) (aux_lem_28074 K (aux_sym_1632 K w ht :) hj :)
  have a : ∀ (Δ : AuxStruct232) (σ : Δ.α → Γ.α), aux_sym_328 Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), AuxStruct54 Δ j →
      aux_sym_3583 Δ fun e => aux_decl_164 (τ (σ e)) (π (σ e)) (Ξ (σ e) (j e)) (t (σ e) (j e)) := fun Δ σ w j hj => by
    have a1 : aux_sym_3583 Δ fun e (u : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (p (σ e)))) => aux_decl_695 (u.1.elim 1 (τ (σ e)) * aux_decl_828 (π (σ e)) (t (σ e) (j e) ∘ u.2)) :=
      aux_sym_7635 K M (aux_sym_7649 K (t := fun e => t (σ e) (j e)) (aux_sym_4826 K w h.m) (aux_sym_4826 K w h.p) (aux_sym_1632 K w h.τ :) (aux_sym_1632 K w hπ :) (aux_lem_28074 K (aux_sym_1632 K w ht :) hj :))
    have a2 : aux_sym_3583 Δ fun e u => aux_decl_695 (Ξ (σ e) (j e) u) := aux_sym_7635 K M (r Δ σ w j hj)
    have s := aux_sym_10384.aux_sym_2737 K (aux_sym_9633 K w aux_sym_7049 :) a1 a2
    exact s
  have h_step_5113 := C Γ (fun _ => Unit) (aux_sym_4131 K Γ) (fun a => Option (Fin (p a)) × (Fin (m a) → Fin (p a)) ⊕ Fin (p a) × Fin (q a)) b c (fun _ _ => 0)
    (fun a j => aux_decl_164 (τ a) (π a) (Ξ a j) (t a j)) (fun _ _ _ => 0) aux_sym_3429 h.b h.c (aux_decl_148 K _)
    (aux_sym_10083 K fun Δ σ w _ hr => (aux_sym_2072 K (a Δ σ w _ (aux_sym_8050 K hr).1) (aux_sym_8050 K hr).2 :)) (aux_decl_148 K _)
  have h_step_21469 := C Γ ι h.t (fun a => (Option (Fin (p a)) × (Fin (m a) → Fin (p a)) ⊕ Fin (p a) × Fin (q a)) ⊕ (Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a))) b c y
    (fun a j => Sum.elim (aux_decl_164 (τ a) (π a) (Ξ a j) (t a j)) fun u => auxDef_6053 ![Ξ a j (u.elim id id)] (u.elim (fun u => z a u.2) fun u => (z a u.2)⁻¹))
    (fun a j => Sum.elim (fun _ => 0) fun u => (Ξ a j (u.elim id id))⁻¹) (aux_sym_6838 K aux_sym_3429 (aux_sym_6838 K h_step_37182 h_step_37182)) h.b h.c h.y
    (aux_sym_10083 K fun Δ σ w _ hr => by
      have j := (aux_sym_8050 K hr).1
      have s := aux_sym_2072 K (aux_sym_10384.aux_sym_2737 K (aux_sym_9633 K w aux_sym_3429 :) (a Δ σ w _ j) (aux_decl_215 K M (aux_sym_4826 K w h.p) (aux_sym_4826 K w h.q) (aux_sym_1632 K w hz :) (r Δ σ w _ j)).1) (aux_sym_8050 K hr).2
      exact s)
    (aux_sym_10083 K fun Δ σ w _ hr => by
      have z0 : aux_sym_3583 Δ fun e (_ : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (p (σ e))) ⊕ Fin (p (σ e)) × Fin (q (σ e))) => (0 : ℂ) := aux_decl_148 K _
      have s := aux_sym_2072 K (aux_sym_10384.aux_sym_2737 K (aux_sym_9633 K w aux_sym_3429 :) z0 (aux_decl_215 K M (aux_sym_4826 K w h.p) (aux_sym_4826 K w h.q) (aux_sym_1632 K w hz :) (r Δ σ w _ (aux_sym_8050 K hr).1)).2) (aux_sym_8050 K hr).2
      exact s)
  have s := aux_sym_5420 K s1 (aux_sym_5420 K (aux_lem_440 K (aux_sym_6534 K aux_sym_9856 hπ)) (aux_sym_5420 K aux_sym_4813 (aux_sym_5420 K aux_sym_2697 (aux_sym_5420 K aux_sym_6329 (aux_sym_5420 K h_step_12797 (aux_sym_5420 K h_step_5113 h_step_21469))))))
  exact s

theorem aux_sym_1492 (h : aux_sym_10496 Γ E b b q c m y τ) (hz : aux_sym_3583 Γ z) (aux_sym_6589 : aux_sym_3583 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2)
    (h_step_53136 : aux_sym_3583 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (q a)) => Ξ a r.1 r.2) :
    aux_sym_4950 Γ fun a => ∃ (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ), aux_sym_5701 (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) t π := by
  have s := aux_sym_1878 K (aux_sym_10172 K (aux_sym_7006 K h.c) (aux_sym_10172 K (aux_sym_7006 K h.p) (aux_sym_7006 K h.p))) (Φ := fun a T => ∃ π : (Fin (m a) → Fin (p a)) → ℂ,
      aux_sym_5701 (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) (fun j l i => T (j, l, i)) π) fun _ σ w T hT =>
    aux_sym_1878 K (aux_sym_9633 K w (aux_sym_4196 K (aux_sym_7006 K h.p) h.m) :) (Φ := fun e π => aux_sym_5701 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (z (σ e)) (v (σ e)) (Ξ (σ e))
      (fun j l i => T e (j, l, i)) π) fun _ ρ w' _ hπ =>
        aux_sym_2926 K M V R C (v := fun e => v (σ (ρ e))) (Ξ := fun e => Ξ (σ (ρ e))) (t := fun e j l i => T (ρ e) (j, l, i)) (h.aux_decl_11 K (aux_decl_406 K w w'))
          (aux_sym_1632 K (aux_decl_406 K w w') hz :) (aux_sym_1632 K (aux_decl_406 K w w') aux_sym_6589 :) (aux_sym_1632 K (aux_decl_406 K w w') h_step_53136 :) (aux_sym_1632 K w' hT :) hπ
  exact aux_decl_314 s fun a => ⟨fun ⟨t, r⟩ => ⟨fun u => t u.1 u.2.1 u.2.2, r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem aux_sym_9620 (h : aux_sym_10496 Γ E b b q c m y τ) (hz : aux_sym_3583 Γ z) :
    aux_sym_4950 Γ fun a => ∃ (v : Fin (q a) → Fin (p a) → ℂ) (Ξ : Fin (c a) → Fin (p a) × Fin (q a) → ℂ) (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), aux_sym_5701 (E a) (b a) (y a) (τ a) (z a) v Ξ t π := by
  have s := aux_sym_1878 K (aux_sym_10172 K (aux_sym_7006 K h.q) (aux_sym_7006 K h.p)) (Φ := fun a U => ∃ (W : Fin (c a) × Fin (p a) × Fin (q a) → ℂ) (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), aux_sym_5701 (E a) (b a) (y a) (τ a) (z a) (fun l i => U (l, i)) (fun j u => W (j, u)) t π) fun _ σ w U hU =>
    aux_sym_1878 K (aux_sym_9633 K w (aux_sym_10172 K (aux_sym_7006 K h.c) (aux_sym_10172 K (aux_sym_7006 K h.p) (aux_sym_7006 K h.q))) :) (Φ := fun e W => ∃ (t : Fin (c (σ e)) → Fin (p (σ e)) → Fin (p (σ e)) → ℂ)
      (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ), aux_sym_5701 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (z (σ e)) (fun l i => U e (l, i)) (fun j u => W (j, u)) t π)
      fun _ ρ w' W hW => aux_sym_1492 K M V R C (v := fun e l i => U (ρ e) (l, i)) (Ξ := fun e j u => W e (j, u)) (h.aux_decl_11 K (aux_decl_406 K w w')) (aux_sym_1632 K (aux_decl_406 K w w') hz :) (aux_sym_1632 K w' hU :) hW
  exact aux_decl_314 s fun a => ⟨fun ⟨v, Ξ, r⟩ => ⟨fun u => v u.1 u.2, fun u => Ξ u.1 u.2, r⟩, fun ⟨_, _, r⟩ => ⟨_, _, r⟩⟩

omit K M V R C in
def aux_sym_9597 {ι : Type} [Fintype ι] {p : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (q c m : ℕ) : Prop := ∃ (z : Fin q → ℂ) (v : Fin q → Fin p → ℂ)
  (Ξ : Fin c → Fin p × Fin q → ℂ) (t : Fin c → Fin p → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ), aux_sym_5701 E e y τ z v Ξ t π

theorem aux_sym_1366 (h : aux_sym_10496 Γ E b b q b b y τ) : aux_sym_4950 Γ fun a => ∃ c ≤ b a, ∃ m ≤ b a, aux_sym_9597 (E a) (b a) (y a) (τ a) (q a) c m :=
  aux_sym_1504 K h.b (Φ := fun a c => ∃ m ≤ b a, aux_sym_9597 (E a) (b a) (y a) (τ a) (q a) c m) fun _ σ w c hc =>
    aux_sym_1504 K (aux_sym_4826 K w h.b) (Φ := fun e m => aux_sym_9597 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (q (σ e)) (c e) m) fun _ ρ w' m hm =>
      aux_sym_1878 K (aux_sym_7006 K (aux_sym_4826 K (aux_decl_406 K w w') h.q)) (Φ := fun e z => ∃ (v : Fin (q (σ (ρ e))) → Fin (p (σ (ρ e))) → ℂ) (Ξ : Fin (c (ρ e)) → Fin (p (σ (ρ e))) × Fin (q (σ (ρ e))) → ℂ)
        (t : Fin (c (ρ e)) → Fin (p (σ (ρ e))) → Fin (p (σ (ρ e))) → ℂ) (π : (Fin (m e) → Fin (p (σ (ρ e)))) → ℂ),
          aux_sym_5701 (E (σ (ρ e))) (b (σ (ρ e))) (y (σ (ρ e))) (τ (σ (ρ e))) z v Ξ t π) fun _ _ w₃ _ hz =>
        have h' := h.aux_decl_11 K (aux_decl_406 K (aux_decl_406 K w w') w₃)
        aux_sym_9620 K M V R C ⟨h'.t, h'.E, h'.b, h'.b, h'.q, aux_sym_4826 K (aux_decl_406 K w' w₃) hc, aux_sym_4826 K w₃ hm, h'.p, h'.y, h'.τ⟩ hz
end aux_sym_4354

theorem aux_lem_8638 : AuxStruct91 → complexDef_557 := by
  intro o Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have K := o.toAuxStruct41
  have h : aux_sym_10504.aux_sym_10496 Γ E b b b b b y τ := ⟨t, hE, hb, hb, hb, hb, hb, hp, hy, hτ⟩
  have s := aux_sym_1504 K hb (Φ := fun a q => ∃ c ≤ b a, ∃ m ≤ b a, aux_sym_4354.aux_sym_9597 (E a) (b a) (y a) (τ a) q c m) fun _ _ w _ hq =>
    have h' := h.aux_decl_11 K w
    aux_sym_4354.aux_sym_1366 K o.more o.fld_1182 o.fld_1477 o.fld_599 ⟨h'.t, h'.E, h'.b, h'.b, hq, h'.b, h'.b, h'.p, h'.y, h'.τ⟩
  exact s

end aux_sym_7646.C
