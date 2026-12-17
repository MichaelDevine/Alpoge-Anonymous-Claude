import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyMatrixComplex56
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace aux_sym_7646.E.aux_sym_8015
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4033.aux_sym_7037.AuxNs6673

theorem mvpoly_complex_eq_zero_lem_8 {V : Type} {c : ℕ} (f : MvPolynomial V ℂ) (G : Fin c → MvPolynomial V ℂ) (i : Fin (c + 1)) :
    C (if (i : ℕ) = 0 then 1 else 0) * f + ∑ j : Fin c, C (if (i : ℕ) = j + 1 then 1 else 0) * G j = (Fin.cons f G : Fin (c + 1) → MvPolynomial V ℂ) i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.val_inj, apply_ite C]
theorem aux_eq_lem_9230 {V : Type} {c : ℕ} (f : MvPolynomial V ℂ) (j : V) (κ : Fin c → V) (i : Fin (c + 1)) :
    (Fin.cons (pderiv j f) fun k => pderiv (κ k) f : Fin (c + 1) → MvPolynomial V ℂ) i = pderiv ((Fin.cons j κ : Fin (c + 1) → V) i) f :=
  Fin.cases rfl (fun _ => rfl) i

variable {Γ Δ : AuxStruct232} {σ : Δ.α → Γ.α} {J J' V : Γ.α → Type} [∀ a, aux_decl_845 (J a)] [∀ a, aux_decl_845 (J' a)] [∀ a, aux_decl_845 (V a)] {G : ∀ a, J a → MvPolynomial (V a) ℂ}
  {f g : ∀ a, MvPolynomial (V a) ℂ} {n u c : Γ.α → ℕ} {F : Γ.α → ℂ}
section
variable (K : AuxStruct41)
include K
theorem aux_lem_31175 (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i : ∀ b, J (σ b), AuxStruct54 Δ i → aux_sym_3715 Δ fun b => G (σ b) (i b)) : aux_sym_8188 Γ G := h _ _ (aux_sym_3 K) _ (aux_lem_31704 K)
theorem aux_sym_7011 (m : aux_sym_328 Γ Δ σ) (h : aux_sym_8188 Γ G) {i : ∀ b, J (σ b)} (hi : AuxStruct54 Δ i) : aux_sym_3715 Δ fun b => G (σ b) (i b) := by
  have a := aux_sym_10818 K (aux_sym_9982 K m hi) h
  exact a
theorem aux_lem_31636 (h : aux_sym_8188 Γ G) {i : ∀ a, J a} (hi : AuxStruct54 Γ i) : aux_sym_3715 Γ fun a => G a (i a) := aux_sym_7011 K (aux_sym_7666 K) h hi
theorem aux_lem_19212 (m : aux_sym_328 Γ Δ σ) (h : aux_sym_8188 Γ G) : aux_sym_8188 Δ fun b => G (σ b) :=
  aux_lem_31175 K (G := fun b => G (σ b)) fun Θ θ μ i hi => by
    have a := aux_sym_7011 K (aux_decl_406 K m μ) h hi
    exact a
theorem of_complex_lem_23 (m : aux_sym_328 Γ Δ σ) {Z : Γ.α → Set ℂ} (h : aux_sym_1601 Γ Z) : aux_sym_1601 Δ fun b => Z (σ b) := by
  have a := aux_sym_212 K m h
  exact a
theorem aux_lem_4294 (h : aux_sym_8188 Γ G) {ι : ∀ a, Fin (c a) → J a} (hι : AuxStruct54 Γ ι) : aux_sym_8188 Γ fun a => G a ∘ ι a :=
  aux_lem_31175 K (G := fun a => G a ∘ ι a) fun Δ σ μ i hi => by
    have s := aux_lem_16437 K μ hι
    have d := aux_lem_20738 K s hi
    have a := aux_sym_7011 K μ h d
    exact a
theorem aux_sym_10845 {v : ∀ a, J a} (h : AuxStruct54 Γ v) : AuxStruct54 Γ fun a => (.inr (v a) : J' a ⊕ J a) := ((K.aux_sym_7902 Γ J J' fun _ => 0).2.2.2.2.2.2.1 v h).2.2.1
theorem complex_lem_178 : aux_sym_2464 Γ fun _ => (0 : ℂ) := aux_lem_26654 (K.aux_sym_8752.2.1 Γ (fun _ => 0) (aux_sym_7769 (0 : ℤ))) fun _ => Int.cast_zero
theorem aux_eq_lem_3300 (h : aux_sym_4937 Γ n) (h' : aux_sym_4937 Γ u) : aux_sym_2464 Γ fun a => if n a = u a then 1 else 0 :=
  (K.aux_sym_8752.1 Γ _ _ (complex_lem_218 K) (complex_lem_178 K)).2.2.2.2.2 (fun a => n a = u a) (aux_eq_lem_3000 K (ι := fun _ => ℕ) h h')
theorem aux_lem_30851 (h : aux_sym_4937 Γ n) (h' : aux_sym_4937 Γ u) : aux_sym_4937 Γ fun a => n a - u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_sub
end

variable [∀ a, Fintype (V a)] [∀ a, Fintype (J a)]
section
variable (P : mvpolyMatrixDetDef_26) (t : aux_sym_6522 Γ V)
include P t
theorem aux_sym_1780 {i : ∀ a, V a} (h : AuxStruct54 Γ i) : aux_sym_3715 Γ fun a => (X (i a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).1 i h
theorem aux_sym_6792 (h : aux_sym_2464 Γ F) : aux_sym_3715 Γ fun a => (C (F a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).2.1 F h
theorem aux_lem_11292 (h : aux_sym_3715 Γ f) (h' : aux_sym_3715 Γ g) : aux_sym_3715 Γ fun a => f a + g a := ((P.1 Γ V t).2.2.1 f g h h').1
theorem aux_lem_17416 (h : aux_sym_3715 Γ f) (h' : aux_sym_3715 Γ g) : aux_sym_3715 Γ fun a => f a * g a := ((P.1 Γ V t).2.2.1 f g h h').2.1
theorem aux_lem_23274 (h : aux_sym_3715 Γ f) (h' : aux_sym_3715 Γ g) : aux_sym_3715 Γ fun a => f a - g a := ((P.1 Γ V t).2.2.1 f g h h').2.2.1
theorem aux_lem_13459 (h : aux_sym_3715 Γ f) (h' : aux_sym_4937 Γ n) : aux_sym_3715 Γ fun a => f a ^ n a := ((P.1 Γ V t).2.2.1 f f h h).2.2.2.1 n h'
theorem matrix_det_of_mvpoly_lem_5 (hn : aux_sym_4937 Γ n) {A : ∀ a, Fin (n a) × Fin (n a) → MvPolynomial (V a) ℂ} (h : aux_sym_8188 Γ A) : aux_sym_3715 Γ fun a => (Matrix.of fun i j => A a (i, j)).det :=
  (P.1 Γ V t).2.2.2.1 n A hn h
theorem aux_lem_871 (t' : aux_sym_6522 Γ J) (h : aux_sym_8188 Γ G) : aux_sym_3715 Γ fun a => ∑ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).1
theorem prod_lem_13 (t' : aux_sym_6522 Γ J) (h : aux_sym_8188 Γ G) : aux_sym_3715 Γ fun a => ∏ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).2.1
theorem aux_sym_7380 (t' : aux_sym_6522 Γ J) (h : aux_sym_8188 Γ G) {G' : ∀ a, J' a → MvPolynomial (V a) ℂ} (h' : aux_sym_8188 Γ G') : aux_sym_8188 Γ fun a => Sum.elim (G a) (G' a) :=
  ((P.1 Γ V t).2.2.2.2 J G t' h).2.2.2 J' G' h'
end

variable (K : AuxStruct41) (P : mvpolyMatrixDetDef_26)
include K P
theorem aux_lem_30474 (t : aux_sym_6522 Γ V) (hc : aux_sym_4937 Γ c) (hf : aux_sym_3715 Γ f) {H : ∀ a, Fin (c a) → MvPolynomial (V a) ℂ} (hH : aux_sym_8188 Γ H) {i : ∀ a, Fin (c a + 1)} (hi : AuxStruct54 Γ i) :
    aux_sym_3715 Γ fun a => (Fin.cons (f a) (H a) : Fin (c a + 1) → MvPolynomial (V a) ℂ) (i a) := by
  have i₁ : aux_sym_4937 Γ fun a => (i a).1 := (aux_iff_lem_1897 K (n := fun a => c a + 1)).1 hi
  have c₁ := aux_lem_29191 K hc
  have e₁ := aux_eq_lem_3300 K i₁ (aux_sym_2745 0)
  have a1 := aux_lem_17416 P t (aux_sym_6792 P t e₁) hf
  have a2 : aux_sym_8188 Γ fun a (j : Fin (c a)) => C (if (i a : ℕ) = j + 1 then 1 else 0) * H a j :=
    aux_lem_31175 K (G := fun a (j : Fin (c a)) => C (if (i a : ℕ) = j + 1 then 1 else 0) * H a j) fun Δ σ μ j hj => by
      have t₂ := aux_decl_309 K μ t
      have i₂ := aux_sym_4826 K μ i₁
      have j₁ : aux_sym_4937 Δ fun b => (j b).1 := (aux_iff_lem_1897 K (n := fun b => c (σ b))).1 hj
      have e₂ := aux_eq_lem_3300 K i₂ (aux_lem_19778 j₁)
      have h₂ := aux_sym_7011 K μ hH hj
      have a := aux_lem_17416 P t₂ (aux_sym_6792 P t₂ e₂) h₂
      exact a
  have a := aux_lem_11292 P t a1 (aux_lem_871 P t c₁ a2)
  exact of_mvpoly_complex_lem_41 a fun b => mvpoly_complex_eq_zero_lem_8 (f b) (H b) (i b)
theorem mvpoly_lem_127 (t : aux_sym_6522 Γ V) (hc : aux_sym_4937 Γ c) (hf : aux_sym_3715 Γ f) {j : ∀ a, V a} (hj : AuxStruct54 Γ j) {κ : ∀ a, Fin (c a) → V a} (hκ : AuxStruct54 Γ κ) {i : ∀ a, Fin (c a + 1)} (hi : AuxStruct54 Γ i) :
    aux_sym_3715 Γ fun a => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → V a) (i a)) (f a) := by
  have a1 := aux_lem_4350 K t hf hj
  have a2 : aux_sym_8188 Γ fun a (k : Fin (c a)) => pderiv (κ a k) (f a) :=
    aux_lem_31175 K (G := fun a (k : Fin (c a)) => pderiv (κ a k) (f a)) fun Δ σ μ k hk => by
      have t₂ := aux_decl_309 K μ t
      have f₂ := aux_sym_10818 K μ hf
      have κ₂ := aux_lem_16437 K μ hκ
      have d := aux_lem_20738 K κ₂ hk
      have a := aux_lem_4350 K t₂ f₂ d
      exact a
  have a := aux_lem_30474 K P t hc a1 a2 hi
  exact of_mvpoly_complex_lem_41 a fun b => aux_eq_lem_9230 (f b) (j b) (κ b) (i b)

variable {N : Γ.α → ℕ} (hN : aux_sym_4937 Γ N) (hc : aux_sym_4937 Γ c) {H : ∀ a, Fin (c a) → aux_sym_123 (N a) ℂ} (hH : aux_sym_8188 Γ H) {κ : ∀ a, Fin (c a) → Fin (N a)} (hκ : AuxStruct54 Γ κ)
include hN hc hH hκ
theorem aux_lem_20641 {j s : ∀ a, Fin (N a)} (hj : AuxStruct54 Γ j) (hs : AuxStruct54 Γ s) : aux_sym_3715 Γ fun a => aux_decl_801 (H a) (κ a) (j a) (X (s a)) := by
  have t := aux_lem_29191 K hN
  have x := aux_sym_1780 P t hs
  have A : aux_sym_8188 Γ fun a (q : Fin (c a + 1) × Fin (c a + 1)) => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → Fin (N a)) q.2)
      ((Fin.cons (X (s a)) (H a) : Fin (c a + 1) → aux_sym_123 (N a) ℂ) q.1) :=
    aux_lem_31175 K (G := fun a (q : Fin (c a + 1) × Fin (c a + 1)) => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → Fin (N a)) q.2)
      ((Fin.cons (X (s a)) (H a) : Fin (c a + 1) → aux_sym_123 (N a) ℂ) q.1)) fun Δ σ μ q hq => by
      have d := (aux_iff_lem_1555 K).1 hq
      have t₂ := aux_decl_309 K μ t
      have c₂ := aux_sym_4826 K μ hc
      have x₂ := aux_sym_10818 K μ x
      have H₂ := aux_lem_19212 K μ hH
      have j₂ := aux_lem_16437 K μ hj
      have κ₂ := aux_lem_16437 K μ hκ
      have b := aux_lem_30474 K P t₂ c₂ x₂ H₂ d.1
      have a := mvpoly_lem_127 K P t₂ c₂ b j₂ κ₂ d.2
      exact a
  have a := matrix_det_of_mvpoly_lem_5 P t (aux_lem_19778 hc) A
  exact a
theorem matrix_det_lem_19 (hn : aux_sym_4937 Γ n) (hu : aux_sym_4937 Γ u) {ν : ∀ a, Fin (n a) → Fin (N a)} (hν : AuxStruct54 Γ ν) {S : ∀ a, Fin (u a) → Fin (n a) → Fin (N a)} (hS : AuxStruct54 Γ S) :
    aux_sym_3715 Γ fun a => ∏ r, (Matrix.of fun i j => aux_decl_801 (H a) (κ a) (ν a i) (X (S a r j))).det := by
  have t := aux_lem_29191 K hN
  have A : aux_sym_8188 Γ fun a (r : Fin (u a)) => (Matrix.of fun i j => aux_decl_801 (H a) (κ a) (ν a i) (X (S a r j))).det :=
    aux_lem_31175 K (G := fun a (r : Fin (u a)) => (Matrix.of fun i j => aux_decl_801 (H a) (κ a) (ν a i) (X (S a r j))).det) fun Δ σ μ r hr => by
      have t₂ := aux_decl_309 K μ t
      have n₂ := aux_sym_4826 K μ hn
      have S₂ := aux_lem_16437 K μ hS
      have S₃ := aux_lem_20738 K S₂ hr
      have B : aux_sym_8188 Δ fun b (q : Fin (n (σ b)) × Fin (n (σ b))) => aux_decl_801 (H (σ b)) (κ (σ b)) (ν (σ b) q.1) (X (S (σ b) (r b) q.2)) :=
        aux_lem_31175 K (G := fun b (q : Fin (n (σ b)) × Fin (n (σ b))) => aux_decl_801 (H (σ b)) (κ (σ b)) (ν (σ b) q.1) (X (S (σ b) (r b) q.2))) fun Θ θ μ' q hq => by
          have M := aux_decl_406 K μ μ'
          have d := (aux_iff_lem_1555 K).1 hq
          have N₃ := aux_sym_4826 K M hN
          have c₃ := aux_sym_4826 K M hc
          have H₃ := aux_lem_19212 K M hH
          have κ₃ := aux_lem_16437 K M hκ
          have h_step_32975 := aux_lem_16437 K M hν
          have S₄ := aux_lem_16437 K μ' S₃
          have j := aux_lem_20738 K h_step_32975 d.1
          have s := aux_lem_20738 K S₄ d.2
          have a := aux_lem_20641 K P N₃ c₃ H₃ κ₃ j s
          exact a
      have a := matrix_det_of_mvpoly_lem_5 P t₂ n₂ B
      exact a
  have a := prod_lem_13 P t (aux_lem_29191 K hu) A
  exact a
theorem aux_sym_7677 (hn : aux_sym_4937 Γ n) (hu : aux_sym_4937 Γ u) {e : Γ.α → ℕ} (he : aux_sym_4937 Γ e) {γ : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a)) → aux_sym_123 (N a) ℂ} (hγ : aux_sym_8188 Γ γ)
    {ν : ∀ a, Fin (n a + 1) → Fin (N a)} (hν : AuxStruct54 Γ ν) {v w : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a))} (aux_sym_6589 : AuxStruct54 Γ v) (hw : AuxStruct54 Γ w) :
    aux_sym_3715 Γ fun a => rel (e a) (fun l S => γ a (l, S)) (H a) (κ a) (ν a) (v a).1 (w a).1 (v a).2 (w a).2 := by
  have t := aux_lem_29191 K hN
  have n₁ := aux_lem_19778 hn
  have d := (aux_iff_lem_1555 K).1 aux_sym_6589
  have d' := (aux_iff_lem_1555 K).1 hw
  have p := matrix_det_lem_19 K P hN hc hH hκ n₁ hu hν d.2
  have p' := matrix_det_lem_19 K P hN hc hH hκ n₁ hu hν d'.2
  have x := aux_lem_13459 P t (aux_sym_1780 P t d.1) he
  have x' := aux_lem_13459 P t (aux_sym_1780 P t d'.1) he
  have g₁ := aux_lem_31636 K hγ aux_sym_6589
  have g₂ := aux_lem_31636 K hγ hw
  have a := aux_lem_23274 P t (aux_lem_17416 P t (aux_lem_17416 P t x' p') g₁) (aux_lem_17416 P t (aux_lem_17416 P t x p) g₂)
  exact a

end aux_sym_7646.E.aux_sym_8015
