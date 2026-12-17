import Proofs.MvPolynomial.MvpolyMatrixDet50
import Proofs.MvPolynomial.MvpolyComplexOption2
import Proofs.Measure.MeasureIntegralIntermediateField2

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E.aux_sym_10504
open aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_4033.aux_sym_7037.aux_sym_10384

variable (K : AuxStruct41) {Γ : AuxStruct232} {ι : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] {m p k q c : Γ.α → ℕ} {F G : Γ.α → ℂ}
include K

theorem aux_lem_864 {P : Γ.α → Prop} (d : DecidablePred P) (h : aux_sym_4950 Γ P) (hF : aux_sym_2464 Γ F) (hG : aux_sym_2464 Γ G) :
    aux_sym_2464 Γ fun a => @ite _ (P a) (d a) (F a) (G a) := (K.aux_sym_8752.1 Γ F G hF hG).2.2.2.2.2 P h

section
variable [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι)
include t
theorem aux_sym_6817 {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i : ∀ b, ι (σ b), AuxStruct54 Δ i → aux_sym_4950 Δ fun b => Φ (σ b) (i b)) :
    aux_sym_4950 Γ fun a => ∃ i, Φ a i :=
  aux_sym_8502 K t (P := fun z => Φ z.1 z.2) (h _ _ (aux_lem_409 K Γ ι) _ (aux_decl_434 K Γ ι))
theorem aux_sym_6922 {x : ∀ a, ι a → ℂ} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i : ∀ b, ι (σ b), AuxStruct54 Δ i → aux_sym_2464 Δ fun b => x (σ b) (i b)) :
    aux_sym_2464 Γ fun a => ∑ i, x a i := (K.aux_sym_8752.2.2.2 Γ ι t x (aux_sym_10083 K h)).1
theorem aux_sym_4114 {x : ∀ a, ι a → ℂ} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i : ∀ b, ι (σ b), AuxStruct54 Δ i → aux_sym_2464 Δ fun b => x (σ b) (i b)) :
    aux_sym_2464 Γ fun a => ∏ i, x a i := (K.aux_sym_8752.2.2.2 Γ ι t x (aux_sym_10083 K h)).2.1
theorem aux_sym_6534 {x : ∀ a, ι a → ℂ} (h : aux_sym_3583 Γ x) : aux_sym_4950 Γ fun a => x a = 0 := aux_lem_8938 K t (y := fun _ _ => 0) h (aux_decl_148 K _)
end

theorem of_complex_lem_551 {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ} {w : ∀ a, Fin (m a) → Fin (p a) → ℂ} (hm : aux_sym_4937 Γ m) (hp : aux_sym_4937 Γ p) (hπ : aux_sym_3583 Γ π)
    (hw : aux_sym_3583 Γ fun a (r : Fin (m a) × Fin (p a)) => w a r.1 r.2) : aux_sym_2464 Γ fun a => aux_decl_828 (π a) (w a) :=
  aux_sym_6922 K (aux_sym_4196 K (aux_sym_7006 K hp) hm) (x := fun a I => π a I * ∏ i, w a i (I i)) fun _ σ s I hI =>
    aux_sym_255 K (aux_sym_2443 K s hπ hI :) (aux_sym_4114 K (aux_sym_7006 K (aux_sym_4826 K s hm)) (x := fun e i => w (σ e) i (I e i)) fun _ _ s' _ hi =>
      (aux_sym_2443 K (aux_decl_406 K s s') hw (aux_sym_2935 K hi (aux_decl_316 K (aux_sym_2382 K s' hI :) hi)) :))

theorem inj {f : ∀ a, Fin (p a) → Fin (k a)} (hp : aux_sym_4937 Γ p) (hf : AuxStruct54 Γ f) : aux_sym_4950 Γ fun a => (f a).Injective :=
  aux_sym_5436 K (aux_sym_7006 K hp) (Φ := fun a i => ∀ j, f a i = f a j → i = j) fun _ σ s i hi =>
    aux_sym_5436 K (aux_sym_7006 K (aux_sym_4826 K s hp)) (Φ := fun e j => f (σ e) (i e) = f (σ e) j → i e = j) fun _ _ s' _ hj =>
      aux_decl_375 K (aux_sym_6275 K (aux_decl_316 K (aux_sym_2382 K (aux_decl_406 K s s') hf :) (aux_sym_2382 K s' hi :)) (aux_decl_316 K (aux_sym_2382 K (aux_decl_406 K s s') hf :) hj)) (aux_sym_6275 K (aux_sym_2382 K s' hi :) hj)

theorem aux_sym_158 {f : ∀ a, Fin (p a) → Fin (k a)} {ξ : ∀ a, Fin (k a) → ℂ} (hf : AuxStruct54 Γ f) (hξ : aux_sym_3583 Γ ξ) : aux_sym_3583 Γ fun a => ξ a ∘ f a :=
  aux_sym_10083 K fun _ _ s _ hi => (aux_sym_2443 K s hξ (aux_decl_316 K (aux_sym_2382 K s hf :) hi) :)

theorem aux_sym_7649 {τ : ∀ a, Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ} {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hm : aux_sym_4937 Γ m)
    (hp : aux_sym_4937 Γ p) (hτ : aux_sym_3583 Γ τ) (hπ : aux_sym_3583 Γ π) (ht : aux_sym_3583 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) :
    aux_sym_3583 Γ fun a (u : Option (Fin (p a)) × (Fin (m a) → Fin (q a))) => u.1.elim 1 (τ a) * aux_decl_828 (π a) (t a ∘ u.2) :=
  aux_sym_10083 K fun _ σ s u hu => aux_sym_255 K (aux_sym_2443 K s (option_lem_3 K (aux_sym_7006 K hp) hτ) (aux_sym_8050 K hu).1 :)
    (of_complex_lem_551 K (w := fun e => t (σ e) ∘ (u e).2) (aux_sym_4826 K s hm) (aux_sym_4826 K s hp) (aux_sym_1632 K s hπ :) (aux_sym_10083 K fun _ _ s' _ hr =>
      (aux_sym_2443 K (aux_decl_406 K s s') ht (aux_sym_2935 K (aux_decl_316 K (aux_sym_2382 K s' (aux_sym_8050 K hu).2 :) (aux_sym_8050 K hr).1) (aux_sym_8050 K hr).2) :)))

theorem sum_eq_of_complex_lem_44 (M : auxDef_11555) {f : ∀ a, Fin (p a) → Fin (k a)} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (k a) → ℂ}
    {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hp : aux_sym_4937 Γ p) (hk : aux_sym_4937 Γ k) (hq : aux_sym_4937 Γ q) (hf : AuxStruct54 Γ f) (hz : aux_sym_3583 Γ z)
    (aux_sym_6589 : aux_sym_3583 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2) (ht : aux_sym_3583 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) :
    aux_sym_4950 Γ fun a => ∀ j i, ∑ l, t a l j * (v a l i / z a l) = if i = f a j then 1 else 0 :=
  aux_sym_5436 K (aux_sym_7006 K hp) (Φ := fun a j => ∀ i, ∑ l, t a l j * (v a l i / z a l) = if i = f a j then 1 else 0) fun _ σ s j hj =>
    aux_sym_5436 K (aux_sym_7006 K (aux_sym_4826 K s hk)) (Φ := fun e i => ∑ l, t (σ e) l (j e) * (v (σ e) l i / z (σ e) l) = if i = f (σ e) (j e) then 1 else 0)
      fun _ ρ s' i hi => by
        have s₂ := aux_decl_406 K s s'
        have a := aux_sym_6922 K (aux_sym_7006 K (aux_sym_4826 K s₂ hq)) (x := fun e l => t (σ (ρ e)) l (j (ρ e)) * (v (σ (ρ e)) l (i e) / z (σ (ρ e)) l))
          fun _ _ s₃ _ hl => aux_sym_255 K (aux_sym_2443 K (aux_decl_406 K s₂ s₃) ht (aux_sym_2935 K hl (aux_sym_2382 K (aux_decl_406 K s' s₃) hj :)) :)
            (M.2.1 _ _ _ (aux_sym_2443 K (aux_decl_406 K s₂ s₃) aux_sym_6589 (aux_sym_2935 K hl (aux_sym_2382 K s₃ hi :)) :) (aux_sym_2443 K (aux_decl_406 K s₂ s₃) hz hl :)).2
        exact eq K a (aux_lem_864 K _ (aux_sym_6275 K hi (aux_decl_316 K (aux_sym_2382 K s₂ hf :) (aux_sym_2382 K s' hj :))) (aux_decl_162 K _) (aux_decl_148 K _))

end aux_sym_7646.E.aux_sym_10504
