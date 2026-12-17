import Proofs.MvPolynomial.MvpolyComplexOption2

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E.aux_sym_3149
open MvPolynomial aux_sym_4970 aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037.aux_sym_10384

variable (K : AuxStruct41) {Γ Δ : AuxStruct232} {σ : Δ.α → Γ.α} {J V : Γ.α → Type} [∀ a, aux_decl_845 (J a)] [∀ a, aux_decl_845 (V a)] {G : ∀ a, J a → MvPolynomial (V a) ℂ}
  {e : Γ.α → ℕ} {x y : ∀ a, V a → ℂ} {S : ∀ a, Set (V a → ℂ)}
include K
theorem aux_sym_9366 (m : aux_sym_328 Γ Δ σ) (h : aux_sym_3715 (Γ.aux_sym_9982 J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : AuxStruct54 Δ j) : aux_sym_3715 Δ fun b => G (σ b) (j b) :=
  (aux_sym_5409 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem aux_sym_3799 (h : aux_sym_3715 (Γ.aux_sym_9982 J) fun z => G z.1 z.2) {j : ∀ a, J a} (hj : AuxStruct54 Γ j) : aux_sym_3715 Γ fun a => G a (j a) := (aux_sym_9366 K (K.mor Γ J).1 h hj :)
theorem aux_sym_1208 (m : aux_sym_328 Γ Δ σ) (h : aux_sym_3715 (Γ.aux_sym_9982 J) fun z => G z.1 z.2) : aux_sym_3715 (Δ.aux_sym_9982 fun b => J (σ b)) fun z => G (σ z.1) z.2 :=
  (aux_sym_9366 K (aux_decl_406 K m (aux_lem_409 K Δ fun b => J (σ b))) h (aux_decl_434 K Δ fun b => J (σ b)) :)
theorem aux_sym_10991 (h : aux_sym_3715 (Γ.aux_sym_9982 J) fun z => G z.1 z.2) {ι : ∀ a, Fin (e a) → J a} (hι : AuxStruct54 Γ ι) : aux_sym_3715 (Γ.aux_sym_9982 fun a => Fin (e a)) fun z => (G z.1 ∘ ι z.1) z.2 :=
  (aux_sym_9366 K (aux_lem_409 K Γ fun a => Fin (e a)) h (aux_decl_316 K (aux_sym_2382 K (aux_lem_409 K Γ fun a => Fin (e a)) hι) (aux_decl_434 K Γ fun a => Fin (e a))) :)
theorem aux_sym_2682 {v : ∀ a, V a} (h : AuxStruct54 Γ v) : AuxStruct54 Γ fun a => (.inr (v a) : J a ⊕ V a) := ((K.aux_sym_7902 Γ V J fun _ => 0).2.2.2.2.2.2.1 v h).2.2.1
theorem complex_mem_lem_81 (Γ : AuxStruct232) : AuxStruct23 Γ fun _ => {u : Unit → ℂ | u () ∈ (Set.univ : Set ℂ)} := aux_decl_314 (eq K (aux_decl_148 K _) (aux_decl_148 K _)) fun _ => ⟨fun _ => rfl, fun _ => trivial⟩
theorem aux_sym_2728 (he : aux_sym_4937 Γ e) (hx : aux_sym_3583 Γ x) : aux_sym_3715 (Γ.aux_sym_9982 fun a => Fin (e a) → V a) fun z => ∏ i, (X (z.2 i) - C (x z.1 (z.2 i)) : MvPolynomial (V z.1) ℂ) := by
  have m := aux_lem_409 K Γ fun a => Fin (e a) → V a
  refine ⟨⟨_, aux_sym_4826 K m he, fun z => (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
    (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le ((totalDegree_C _).trans_le zero_le_one))).trans (by simp))⟩, ?_⟩
  have m1 := aux_sym_5312 K (Γ.aux_sym_9982 fun a => Fin (e a) → V a) fun z => V z.1
  have aux_sym_1112 := aux_lem_409 K ((Γ.aux_sym_9982 fun a => Fin (e a) → V a).aux_sym_5049 fun z => V z.1) fun z => Fin (e z.1.1)
  have d := aux_decl_316 K (aux_sym_2382 K (aux_decl_406 K m1 aux_sym_1112) (aux_decl_434 K Γ fun a => Fin (e a) → V a)) (aux_decl_434 K ((Γ.aux_sym_9982 fun a => Fin (e a) → V a).aux_sym_5049 fun z => V z.1) fun z => Fin (e z.1.1))
  have s := aux_sym_6786 K (aux_sym_2443 K aux_sym_1112 (aux_decl_40 K (Γ.aux_sym_9982 fun a => Fin (e a) → V a) fun z => V z.1) d) (aux_sym_2443 K (aux_decl_406 K (aux_decl_406 K m m1) aux_sym_1112) hx d)
  exact aux_lem_26654 (aux_sym_297 K (aux_sym_7006 K (aux_sym_4826 K (aux_decl_406 K m m1) he)) s) fun z => by simp
variable [∀ a, Fintype (V a)] (t : aux_sym_6522 Γ V)
include t
theorem aux_sym_6817 {Φ : ∀ a, V a → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i : ∀ b, V (σ b), AuxStruct54 Δ i → aux_sym_4950 Δ fun b => Φ (σ b) (i b)) : aux_sym_4950 Γ fun a => ∃ i, Φ a i :=
  (aux_sym_8502 K t (h _ _ (aux_lem_409 K Γ V) _ (aux_decl_434 K Γ V)) :)
theorem aux_decl_262 (hx : aux_sym_3583 Γ x) (hy : aux_sym_3583 Γ y) : aux_sym_2464 Γ fun a => ∑ i, x a i * y a i := (aux_sym_10448 K t (aux_sym_255 K hx hy) :)
theorem aux_sym_6180 (s : AuxStruct23 Γ S) {Φ : ∀ a, (V a → ℂ) → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ x : ∀ b, V (σ b) → ℂ, aux_sym_3583 Δ x → aux_sym_4950 Δ fun b => Φ (σ b) (x b)) :
    aux_sym_4950 Γ fun a => ∀ x ∈ S a, Φ a x :=
  aux_sym_7835 K t fun Δ σ m x hx => aux_decl_375 K (aux_sym_208 K (aux_sym_9633 K m t) (pS K m s) hx) (h Δ σ m x hx)
theorem aux_sym_4680 (s : AuxStruct23 Γ S) : aux_sym_4950 Γ fun a => ∀ l : V a → ℂ, (∀ x ∈ S a, ∑ i, l i * x i = 0) → l = 0 :=
  aux_sym_7835 K t fun Δ _ m _ hl => aux_decl_375 K (aux_sym_6180 K (aux_sym_9633 K m t) (pS K m s) fun Θ _ m' _ hx => eq K (aux_decl_262 K (aux_sym_9633 K (aux_decl_406 K m m') t) (aux_sym_1632 K m' hl) hx) (aux_decl_148 K Θ))
    (aux_lem_8938 K (aux_sym_9633 K m t) hl (y := fun _ => 0) (aux_decl_148 K _))
theorem aux_sym_7754 (s : AuxStruct23 Γ S) {f : ∀ a, MvPolynomial (V a) ℂ} (hf : aux_sym_3715 Γ f) : aux_sym_4950 Γ fun a => ∀ x ∈ S a, eval x (f a) = 0 :=
  aux_sym_6180 K t s fun Δ _ m _ hx => eq K (aux_sym_1783 K (aux_sym_9633 K m t) (aux_sym_5409 K m hf) hx) (aux_decl_148 K Δ)
theorem aux_sym_378 (s : AuxStruct23 Γ S) (he : aux_sym_4937 Γ e) {g : ∀ a, V a → MvPolynomial (V a) ℂ} (hg : aux_sym_3715 (Γ.aux_sym_9982 V) fun z => g z.1 z.2) :
    aux_sym_4950 Γ fun a => (∀ x ∈ S a, ∀ l l', x l' ^ e a * eval x (g a l) = x l ^ e a * eval x (g a l')) →
      ∃ f : V a → ℂ, ∀ x ∈ S a, ∀ l, eval x (g a l) = x l ^ e a * ∑ i, f i * x i := by
  have k : ∀ (Δ : AuxStruct232) (σ : Δ.α → Γ.α), aux_sym_328 Γ Δ σ → ∀ (x : ∀ b, V (σ b) → ℂ) (l l' : ∀ b, V (σ b)), aux_sym_3583 Δ x → AuxStruct54 Δ l → AuxStruct54 Δ l' →
      aux_sym_2464 Δ fun b => x b (l' b) ^ e (σ b) * eval (x b) (g (σ b) (l b)) := fun Δ σ m x l l' hx hl hl' =>
    aux_sym_255 K (aux_sym_9569 K (aux_sym_2072 K hx hl') (aux_sym_4826 K m he)) (aux_sym_1783 K (aux_sym_9633 K m t) (aux_sym_9366 K m hg hl) hx)
  refine aux_decl_375 K (aux_sym_6180 K t s fun Δ σ m x hx => aux_sym_5436 K (aux_sym_9633 K m t) fun Θ τ m₁ l hl => aux_sym_5436 K (aux_sym_9633 K (aux_decl_406 K m m₁) t) fun Ξ ρ m₂ l' hl' => ?_)
    (aux_sym_1878 K t fun Δ σ m f hf => aux_sym_6180 K (aux_sym_9633 K m t) (pS K m s) fun Θ τ m₁ x hx => aux_sym_5436 K (aux_sym_9633 K (aux_decl_406 K m m₁) t) fun Ξ ρ m₂ l hl => ?_)
  · have hx' := aux_sym_1632 K (aux_decl_406 K m₁ m₂) hx
    have hl₂ := aux_sym_2382 K m₂ hl
    exact (eq K (k Ξ _ (aux_decl_406 K (aux_decl_406 K m m₁) m₂) _ _ _ hx' hl₂ hl') (k Ξ _ (aux_decl_406 K (aux_decl_406 K m m₁) m₂) _ _ _ hx' hl' hl₂) :)
  · have M := aux_decl_406 K (aux_decl_406 K m m₁) m₂
    have hx' := aux_sym_1632 K m₂ hx
    have hf' := aux_sym_1632 K (aux_decl_406 K m₁ m₂) hf
    exact (eq K (aux_sym_1783 K (aux_sym_9633 K M t) (aux_sym_9366 K M hg hl) hx') (aux_sym_255 K (aux_sym_9569 K (aux_sym_2072 K hx' hl) (aux_sym_4826 K M he)) (aux_decl_262 K (aux_sym_9633 K M t) hf' hx')) :)
end aux_sym_7646.E.aux_sym_3149
