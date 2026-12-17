import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyComplexFinset3

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E
open MvPolynomial aux_sym_4970 aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037.aux_sym_10384
attribute [local irreducible] auxDef_76 aux_sym_14 aux_sym_3628 aux_sym_3715 aux_sym_2464 aux_sym_4950 AuxStruct54 aux_sym_6522 aux_sym_328

theorem aux_sym_3149.complex_lem_382 (K : AuxStruct41) (aux_sym_2417 : mvpolyComplexCoeffDef_10) {Γ : AuxStruct232} {J : Γ.α → Type} [∀ a, aux_decl_845 (J a)] [∀ a, Fintype (J a)] (t : aux_sym_6522 Γ J) {N b : Γ.α → ℕ} (hN : aux_sym_4937 Γ N) (hb : aux_sym_4937 Γ b)
    (Φ : ∀ a, (J a → aux_sym_123 (N a) ℂ) → Prop) (h : ∀ Δ σ (q : ∀ z, J (σ z) → aux_sym_123 (N (σ z)) ℂ), aux_sym_328 Γ Δ σ → aux_sym_8188 Δ q → aux_sym_4950 Δ fun z => Φ (σ z) (q z)) :
    aux_sym_4950 Γ fun a => ∀ g : J a → aux_sym_123 (N a) ℂ, (∀ l, (g l).IsHomogeneous (b a)) → Φ a g := by
  have s := aux_sym_2417.2.2 Γ J t N b (fun a q => (∀ l, (q l).IsHomogeneous (b a)) ∧ ¬ Φ a q) hN hb fun Δ σ q m hq =>
    aux_sym_5420 K (aux_sym_5436 K (aux_sym_9633 K m t) (Φ := fun z l => (q z l).IsHomogeneous (b (σ z))) fun Θ τ m' l hl =>
      ((aux_sym_2417.1 Θ (fun z => Fin (N (σ (τ z)))) (aux_sym_7006 K (aux_sym_4826 K (aux_decl_406 K m m') hN) :)).2 (fun _ => Set.univ) (fun z => q (τ z) (l z)) (fun z => b (σ (τ z))) (aux_sym_3149.complex_mem_lem_81 K Θ)
        (aux_sym_3149.aux_sym_9366 K m' (G := q) hq hl :) (aux_sym_4826 K (aux_decl_406 K m m') hb :)).2.2.1) (aux_lem_440 K (h Δ σ q m hq))
  exact aux_decl_314 (aux_lem_440 K s) fun a => ⟨fun H ⟨q, _, u, v⟩ => v (H q u), fun H g u => by_contra fun v => H ⟨g, fun l => (u l).totalDegree_le, u, v⟩⟩

section
variable (K : AuxStruct41) (aux_sym_2417 : mvpolyComplexCoeffDef_10) (pf : mvpolyMatrixDetDef_26) {Γ : AuxStruct232} {J : Γ.α → Type} [∀ a, aux_decl_845 (J a)] [∀ a, Fintype (J a)] (t : aux_sym_6522 Γ J) {N c d e : Γ.α → ℕ}
  {G : ∀ a, J a → aux_sym_123 (N a) ℂ} (hN : aux_sym_4937 Γ N) (hG : aux_sym_8188 Γ G)
include K t hN hG
include aux_sym_2417 in
theorem aux_sym_3149.of_complex_lem_3 {J' : Γ.α → Type} [∀ a, aux_decl_845 (J' a)] [∀ a, Fintype (J' a)] (t' : aux_sym_6522 Γ J') (H : ∀ a, J' a → aux_sym_123 (N a) ℂ) (hH : aux_sym_8188 Γ H) (he : aux_sym_4937 Γ e) :
    aux_sym_4950 Γ fun a => ∀ j, auxDef_76 Set.univ (e a) (H a) (G a j) := by
  have m := aux_lem_409 K Γ J
  have a1 := aux_sym_2417.2.1 (Γ.aux_sym_9982 J) (fun z => J' z.1) (aux_sym_9633 K m t') (fun z => N z.1) (fun z => H z.1) (aux_sym_4826 K m hN) (aux_sym_3149.aux_sym_1208 K m (G := H) hH :) (fun _ => Set.univ) (fun z => e z.1)
    (fun z => G z.1 z.2) (aux_sym_3149.complex_mem_lem_81 K _) (aux_sym_4826 K m he) hG
  exact (aux_lem_13111 K t a1 :)
include aux_sym_2417 pf in
theorem aux_sym_3149.aux_sym_7011 (hc : aux_sym_4937 Γ c) (hd : aux_sym_4937 Γ d) (he : aux_sym_4937 Γ e) {x : ∀ a, Fin (N a) → ℂ} {ι : ∀ a, Fin (c a) → J a} {κ : ∀ a, Fin (c a) → Fin (N a)} (hx : aux_sym_3583 Γ x) (hι : AuxStruct54 Γ ι)
    (hκ : AuxStruct54 Γ κ) : aux_sym_4950 Γ fun a => eval (x a) (aux_sym_14 (G a) (ι a) (κ a)) ≠ 0 ∧ ∀ j, auxDef_76 Set.univ (e a + d a)
      (Sum.elim (G a ∘ ι a) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x a (w i)))) (G a j) := by
  have y := aux_sym_7006 K hN
  have d1 := aux_sym_3149.aux_sym_2682 K (J := J) (aux_sym_2935 K hι hκ)
  have p1 := aux_sym_3149.aux_sym_3799 K (G := fun a => aux_sym_10420 (c a) (G a)) ((pf.2 Γ J t N G hN hG).2 c hc) d1
  have p2 := aux_decl_457 K (aux_sym_1783 K (x := x) y p1 hx)
  have s1 : aux_sym_8188 Γ fun a => G a ∘ ι a := (aux_sym_3149.aux_sym_10991 K (G := G) hG hι :)
  have s2 : aux_sym_8188 Γ fun a (w : Fin (e a) → Fin (N a)) => (∏ i, (X (w i) - C (x a (w i))) : aux_sym_123 (N a) ℂ) := (aux_sym_3149.aux_sym_2728 K (x := x) he hx :)
  have a1 := (pf.1 Γ (fun a => Fin (N a)) y).2.2.2.2 (fun a => Fin (c a)) (fun a => G a ∘ ι a) (aux_sym_7006 K hc) s1
  have a2 := a1.2.2.2 (fun a => Fin (e a) → Fin (N a)) (fun a (w : Fin (e a) → Fin (N a)) => (∏ i, (X (w i) - C (x a (w i))) : aux_sym_123 (N a) ℂ)) s2
  have y2 := aux_sym_6838 K (aux_sym_7006 K hc) (aux_sym_4196 K y he)
  have a3 := aux_sym_3149.of_complex_lem_3 K aux_sym_2417 t hN hG y2 (fun a => Sum.elim (G a ∘ ι a) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x a (w i)))) a2 (aux_lem_11114 K he hd)
  exact aux_decl_314 (aux_sym_5420 K p2 a3) fun a => and_congr (by rw [aux_sym_10420, Sum.elim_inr]) Iff.rfl
include aux_sym_2417 pf in
theorem aux_sym_3149.aux_sym_4101 (hc : aux_sym_4937 Γ c) (hd : aux_sym_4937 Γ d) (he : aux_sym_4937 Γ e) : aux_sym_4950 Γ fun z => evalProdDef_2 (c z) (d z) (e z) (G z) := by
  have y := aux_sym_7006 K hN
  refine aux_sym_3149.aux_sym_6180 K y (S := fun a => {x | aux_sym_3628 (G a) x}) (pf.2 Γ J t N G hN hG).1 (Φ := fun a x => ∃ (ι : Fin (c a) → J a) (κ : Fin (c a) → Fin (N a)), eval x (aux_sym_14 (G a) ι κ) ≠ 0 ∧ ∀ j, auxDef_76 Set.univ (e a + d a)
    (Sum.elim (G a ∘ ι) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x (w i)))) (G a j)) fun Δ σ m x hx => ?_
  refine aux_sym_3149.aux_sym_6817 K (aux_sym_9633 K m (aux_sym_4196 K t hc)) fun Θ τ m₁ ι hι => aux_sym_3149.aux_sym_6817 K (aux_sym_9633 K (aux_decl_406 K m m₁) (aux_sym_4196 K y hc)) fun Ξ ρ m₂ κ hκ => ?_
  have M := aux_decl_406 K (aux_decl_406 K m m₁) m₂
  have aux_sym_9368 := aux_sym_1632 K (x := x) (aux_decl_406 K m₁ m₂) hx
  have aux_sym_4725 := aux_sym_2382 K m₂ hι
  have g2 := aux_sym_3149.aux_sym_1208 K M (G := G) hG
  exact (aux_sym_3149.aux_sym_7011 K aux_sym_2417 pf (aux_sym_9633 K M t) (G := fun z => G (σ (τ (ρ z)))) (aux_sym_4826 K M hN) g2 (aux_sym_4826 K M hc) (aux_sym_4826 K M hd) (aux_sym_4826 K M he) (x := fun z => x (τ (ρ z))) aux_sym_9368 aux_sym_4725 hκ :)
include aux_sym_2417 pf in
theorem aux_sym_3149.aux_sym_9307 (hd : aux_sym_4937 Γ d) (he : aux_sym_4937 Γ e) : aux_sym_4950 Γ fun z => evalSumDef (d z) (e z) (G z) := by
  have y := aux_sym_7006 K hN
  have s := (pf.2 Γ J t N G hN hG).1
  have a1 := aux_sym_3149.complex_lem_382 K aux_sym_2417 y hN (aux_lem_11114 K he (aux_sym_2745 1)) (fun a g => (∀ x, aux_sym_3628 (G a) x → ∀ l l', x l' ^ e a * eval x (g l) = x l ^ e a * eval x (g l')) →
    ∃ f : Fin (N a) → ℂ, ∀ x, aux_sym_3628 (G a) x → ∀ l, eval x (g l) = x l ^ e a * ∑ i, f i * x i) fun Δ σ q m hq =>
      (aux_sym_3149.aux_sym_378 K (S := fun z => {x | aux_sym_3628 (G (σ z)) x}) (aux_sym_9633 K m y) (pS K m (S := fun a => {x | aux_sym_3628 (G a) x}) s) (aux_sym_4826 K m he) (g := q) hq :)
  have a2 := aux_sym_3149.complex_lem_382 K aux_sym_2417 (aux_sym_4131 K Γ) hN hd (fun a g => (∀ x, aux_sym_3628 (G a) x → eval x (g ()) = 0) → auxDef_76 Set.univ 0 (G a) (g ())) fun Δ σ q m hq => by
    have q0 := aux_sym_3149.aux_sym_3799 K (G := q) hq (aux_sym_7769 Δ ())
    have aux_sym_8407 := aux_sym_3149.aux_sym_7754 K (S := fun z => {x | aux_sym_3628 (G (σ z)) x}) (aux_sym_9633 K m y) (pS K m (S := fun a => {x | aux_sym_3628 (G a) x}) s) q0
    have aux_sym_6691 := aux_sym_2417.2.1 Δ (fun z => J (σ z)) (aux_sym_9633 K m t) (fun z => N (σ z)) (fun z => G (σ z)) (aux_sym_4826 K m hN) (aux_sym_3149.aux_sym_1208 K m (G := G) hG :) (fun _ => Set.univ) (fun _ => 0)
      (fun z => q z ()) (aux_sym_3149.complex_mem_lem_81 K Δ) (aux_sym_2745 0) q0
    exact (aux_decl_375 K aux_sym_8407 aux_sym_6691 :)
  have a0 := aux_sym_3149.aux_sym_4680 K y (S := fun a => {x | aux_sym_3628 (G a) x}) s
  exact aux_decl_314 (aux_sym_5420 K a0 (aux_sym_5420 K a1 a2)) fun a => and_congr Iff.rfl (and_congr Iff.rfl ⟨fun H g u => H (g ()) (u ()), fun H g u => H (fun _ => g) fun _ => u⟩)
end

theorem aux_lem_11533 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → auxDef_1380 := fun f aux_sym_2417 pf _ _ _ _ t _ _ hN hG _ _ _ hc hd he =>
  ⟨aux_sym_3149.aux_sym_4101 f.toAuxStruct41 aux_sym_2417 pf t hN hG hc hd he, aux_sym_3149.aux_sym_9307 f.toAuxStruct41 aux_sym_2417 pf t hN hG hd he⟩

end aux_sym_7646.E
