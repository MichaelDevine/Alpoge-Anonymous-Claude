import Proofs.MvPolynomial.MvpolyMatrixDetEqZero4
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace aux_sym_7646.E
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4033.aux_sym_7037.AuxNs6673
namespace aux_sym_8015

structure aux_sym_8996 (Γ : AuxStruct232) (J : Γ.α → Type) [∀ a, aux_decl_845 (J a)] (N : Γ.α → ℕ) (G : ∀ a, J a → aux_sym_123 (N a) ℂ) (Z : Γ.α → Set ℂ) (e : Γ.α → ℕ) : Prop where
  t : aux_sym_6522 Γ J
  hN : aux_sym_4937 Γ N
  hG : aux_sym_8188 Γ G
  aux_sym_5944 : aux_sym_1601 Γ Z
  he : aux_sym_4937 Γ e
def AuxStruct76 {N c : ℕ} {J : Type} [Fintype J] (Z : Set ℂ) (e : ℕ) (G : J → aux_sym_123 N ℂ) (l : Fin N) (h : (Fin c → J) × (Fin c → Fin N) → aux_sym_123 N ℂ) : Prop :=
  (∀ u, AuxStruct101 Z e (h u) ∧ ∀ j, auxDef_76 Z e (G ∘ u.1) (h u * G j)) ∧ ∃ k ≤ e, auxDef_76 Z e G (X l ^ k - ∑ u, h u * aux_sym_14 G u.1 u.2)

variable {Γ Δ : AuxStruct232} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ a, aux_decl_845 (J a)] [∀ a, Fintype (J a)] {N e c n u b e' : Γ.α → ℕ} {G : ∀ a, J a → aux_sym_123 (N a) ℂ} {Z : Γ.α → Set ℂ}
  {f : ∀ a, aux_sym_123 (N a) ℂ} {l : ∀ a, Fin (N a)} (K : AuxStruct41) (P : mvpolyMatrixDetDef_26) (M : mvpolyComplexCoeffDef_10) (D : aux_sym_8996 Γ J N G Z e)
include K D in
theorem aux_lem_3002 (μ : aux_sym_328 Γ Δ σ) : aux_sym_8996 Δ (fun z => J (σ z)) (fun z => N (σ z)) (fun z => G (σ z)) (fun z => Z (σ z)) fun z => e (σ z) :=
  ⟨(aux_decl_309 K μ D.t :), (aux_sym_4826 K μ D.hN :), (aux_lem_19212 K μ D.hG :), (of_complex_lem_23 K μ D.aux_sym_5944 :), (aux_sym_4826 K μ D.he :)⟩
include M D in
theorem aux_sym_9985 (hf : aux_sym_3715 Γ f) : aux_sym_4950 Γ fun a => auxDef_76 (Z a) (e a) (G a) (f a) := M.2.1 Γ J D.t N G D.hN D.hG Z e f D.aux_sym_5944 D.he hf
include K P M D
theorem aux_sym_4532 (hf : aux_sym_3715 Γ f) : aux_sym_4950 Γ fun a => AuxStruct101 (Z a) (e a) (f a) := ((M.1 Γ _ (aux_lem_29191 K D.hN)).2 Z f e D.aux_sym_5944 hf D.he).2.1
theorem aux_sym_1617 (hf : aux_sym_3715 Γ f) (hb : aux_sym_4937 Γ b) : aux_sym_4950 Γ fun a => (f a).IsHomogeneous (b a) := ((M.1 Γ _ (aux_lem_29191 K D.hN)).2 Z f b D.aux_sym_5944 hf hb).2.2.1
theorem aux_sym_8822 (hl : AuxStruct54 Γ l) {Φ : ∀ a, aux_sym_123 (N a) ℂ → aux_sym_123 (N a) ℂ}
    (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ q : ∀ z, aux_sym_123 (N (σ z)) ℂ, aux_sym_3715 Δ q → aux_sym_3715 Δ fun z => Φ (σ z) (q z)) :
    aux_sym_4950 Γ fun a => ∃ k ≤ e a, auxDef_76 (Z a) (e a) (G a) (Φ a (X (l a) ^ k)) :=
  aux_lem_4264 K D.he (Φ := fun a k => auxDef_76 (Z a) (e a) (G a) (Φ a (X (l a) ^ k))) fun Δ σ μ k hk => by
    have D' := aux_lem_3002 K D μ
    have t := aux_lem_29191 K D'.hN
    have l' := aux_lem_16437 K μ hl
    have x := aux_lem_13459 P t (aux_sym_1780 P t l') hk
    have y := h Δ σ μ _ x
    have a := aux_sym_9985 M D' y
    exact a
theorem of_complex_lem_689 (hc : aux_sym_4937 Γ c) (hl : AuxStruct54 Γ l) {h : ∀ a, (Fin (c a) → J a) × (Fin (c a) → Fin (N a)) → aux_sym_123 (N a) ℂ} (hh : aux_sym_8188 Γ h) :
    aux_sym_4950 Γ fun a => AuxStruct76 (Z a) (e a) (G a) (l a) (h a) := by
  have t := aux_lem_29191 K D.hN
  have y := aux_sym_8804 K (aux_lem_26799 K D.t hc) (aux_lem_26799 K t hc)
  have a1 : aux_sym_4950 Γ fun a => ∀ v, AuxStruct101 (Z a) (e a) (h a v) ∧ ∀ j, auxDef_76 (Z a) (e a) (G a ∘ v.1) (h a v * G a j) :=
    aux_lem_13968 K y (Φ := fun a v => AuxStruct101 (Z a) (e a) (h a v) ∧ ∀ j, auxDef_76 (Z a) (e a) (G a ∘ v.1) (h a v * G a j)) fun Δ σ μ v aux_sym_6589 => by
      have D' := aux_lem_3002 K D μ
      have d := (aux_iff_lem_1555 K).1 aux_sym_6589
      have h₁ := aux_sym_7011 K μ hh aux_sym_6589
      have c₁ := aux_sym_4826 K μ hc
      have g₁ := aux_lem_4294 K D'.hG d.1
      have E : aux_sym_8996 Δ (fun z => Fin (c (σ z))) (fun z => N (σ z)) (fun z => G (σ z) ∘ (v z).1) (fun z => Z (σ z)) fun z => e (σ z) :=
        ⟨(aux_lem_29191 K c₁ :), D'.hN, (g₁ :), D'.aux_sym_5944, D'.he⟩
      have aux_sym_8407 := aux_sym_4532 K P M D' h₁
      have aux_sym_6691 : aux_sym_4950 Δ fun z => ∀ j, auxDef_76 (Z (σ z)) (e (σ z)) (G (σ z) ∘ (v z).1) (h (σ z) (v z) * G (σ z) j) :=
        aux_lem_13968 K D'.t (Φ := fun z j => auxDef_76 (Z (σ z)) (e (σ z)) (G (σ z) ∘ (v z).1) (h (σ z) (v z) * G (σ z) j)) fun Θ θ μ' j hj => by
          have E' := aux_lem_3002 K E μ'
          have t₂ := aux_lem_29191 K E'.hN
          have h₂ := aux_sym_10818 K μ' h₁
          have g₂ := aux_sym_7011 K μ' D'.hG hj
          have m := aux_lem_17416 P t₂ h₂ g₂
          have a := aux_sym_9985 M E' m
          exact a
      have a := aux_sym_5420 K aux_sym_8407 aux_sym_6691
      exact a
  have sg : aux_sym_8188 Γ fun a => aux_sym_10420 (c a) (G a) := (P.2 Γ J D.t N G D.hN D.hG).2 c hc
  have A : aux_sym_8188 Γ fun a (v : (Fin (c a) → J a) × (Fin (c a) → Fin (N a))) => h a v * aux_sym_14 (G a) v.1 v.2 :=
    aux_lem_31175 K (G := fun a (v : (Fin (c a) → J a) × (Fin (c a) → Fin (N a))) => h a v * aux_sym_14 (G a) v.1 v.2) fun Δ σ μ v aux_sym_6589 => by
      have t₂ := aux_decl_309 K μ t
      have h₁ := aux_sym_7011 K μ hh aux_sym_6589
      have i := aux_sym_10845 K (J' := fun z => J (σ z)) aux_sym_6589
      have s := aux_sym_7011 K μ sg i
      have a := aux_lem_17416 P t₂ h₁ s
      exact a
  have s := aux_lem_871 P t y A
  have a2 := aux_sym_8822 K P M D hl (Φ := fun a q => q - ∑ v, h a v * aux_sym_14 (G a) v.1 v.2) fun Δ σ μ q hq => by
    have t₂ := aux_decl_309 K μ t
    have s₂ := aux_sym_10818 K μ s
    have a := aux_lem_23274 P t₂ hq s₂
    exact a
  have a := aux_sym_5420 K a1 a2
  exact a
theorem complex_exists_lem_23 (hc : aux_sym_4937 Γ c) (hl : AuxStruct54 Γ l) : aux_sym_4950 Γ fun a => ∃ h : (Fin (c a) → J a) × (Fin (c a) → Fin (N a)) → aux_sym_123 (N a) ℂ, AuxStruct76 (Z a) (e a) (G a) (l a) h := by
  have y := aux_sym_8804 K (aux_lem_26799 K D.t hc) (aux_lem_26799 K (aux_lem_29191 K D.hN) hc)
  have a := M.2.2 Γ _ y N e (fun a h => AuxStruct76 (Z a) (e a) (G a) (l a) h) D.hN D.he fun Δ σ q μ hq => by
    have D' := aux_lem_3002 K D μ
    have c' := aux_sym_4826 K μ hc
    have l' := aux_lem_16437 K μ hl
    have a := of_complex_lem_689 K P M D' c' l' hq
    exact a
  exact aux_decl_314 a fun _ => exists_congr fun _ => ⟨fun h => h.2, fun h => ⟨fun v => (h.1 v).1.1, h⟩⟩

variable (hn : aux_sym_4937 Γ n) (hu : aux_sym_4937 Γ u) (aux_sym_7719 : aux_sym_4937 Γ e') {γ : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a)) → aux_sym_123 (N a) ℂ} (hγ : aux_sym_8188 Γ γ)
include hn hu aux_sym_7719 hγ
theorem aux_le_lem_2684 (hc : aux_sym_4937 Γ c) (hl : AuxStruct54 Γ l) : aux_sym_4950 Γ fun a => ∀ (ι : Fin (c a) → J a) κ ν l₁ l₂ S S', ∃ k ≤ e a,
    auxDef_76 (Z a) (e a) (G a) (X (l a) ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ ι) κ ν l₁ l₂ S S') := by
  have t := aux_lem_29191 K D.hN
  have y₁ := aux_sym_8804 K (aux_lem_26799 K D.t hc) (aux_lem_26799 K t hc)
  have y₂ := aux_lem_26799 K t (aux_lem_19778 hn)
  have y₃ := aux_sym_8804 K t (aux_lem_26799 K y₂ hu)
  have y := aux_sym_8804 K (aux_sym_8804 K y₁ y₂) (aux_sym_8804 K y₃ y₃)
  have a := aux_lem_13968 K y (Φ := fun a q => ∃ k ≤ e a, auxDef_76 (Z a) (e a) (G a)
      (X (l a) ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ q.1.1.1) q.1.1.2 q.1.2 q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2)) fun Δ σ μ q hq => by
    have D' := aux_lem_3002 K D μ
    have d := (aux_iff_lem_1555 K).1 hq
    have d₁ := (aux_iff_lem_1555 K).1 d.1
    have d₂ := (aux_iff_lem_1555 K).1 d.2
    have d₃ := (aux_iff_lem_1555 K).1 d₁.1
    have t' := aux_decl_309 K μ t
    have c' := aux_sym_4826 K μ hc
    have n' := aux_sym_4826 K μ hn
    have u' := aux_sym_4826 K μ hu
    have e₁ := aux_sym_4826 K μ aux_sym_7719
    have l' := aux_lem_16437 K μ hl
    have γ' := aux_lem_19212 K μ hγ
    have g := aux_lem_4294 K D'.hG d₃.1
    have r := aux_sym_7677 K P D'.hN c' g d₃.2 n' u' e₁ γ' d₁.2 d₂.1 d₂.2
    have a := aux_sym_8822 K P M D' l' (Φ := fun z p => p * rel (e' (σ z)) (fun l S => γ (σ z) (l, S)) (G (σ z) ∘ (q z).1.1.1) (q z).1.1.2 (q z).1.2
      (q z).2.1.1 (q z).2.2.1 (q z).2.1.2 (q z).2.2.2) fun Θ θ μ' p hp => by
      have t₂ := aux_decl_309 K μ' t'
      have r₂ := aux_sym_10818 K μ' r
      have a := aux_lem_17416 P t₂ hp r₂
      exact a
    exact a
  exact aux_decl_314 a fun _ => ⟨fun h ι κ ν l₁ l₂ S S' => h (((ι, κ), ν), (l₁, S), (l₂, S')), fun h q => h _ _ _ _ _ _ _⟩
theorem aux_lem_30884 (hb : aux_sym_4937 Γ b) : aux_sym_4950 Γ fun a => sumDef_141 (Z a) (n a) (u a) (b a) (e a) (e' a) (G a) fun l S => γ a (l, S) := by
  have t := aux_lem_29191 K D.hN
  have y := aux_sym_8804 K t (aux_lem_26799 K (aux_lem_26799 K t (aux_lem_19778 hn)) hu)
  have hc := aux_lem_30851 K D.hN (aux_lem_19778 hn)
  have hd := aux_sym_6656 K (aux_sym_6656 K aux_sym_7719 (aux_lem_10815 K hu (aux_lem_19778 hn))) hb
  have a1 : aux_sym_4950 Γ fun a => ∀ v, (γ a v).IsHomogeneous (e' a + u a * (n a + 1) + b a) ∧ AuxStruct101 (Z a) (e a) (γ a v) :=
    aux_lem_13968 K y (Φ := fun a v => (γ a v).IsHomogeneous (e' a + u a * (n a + 1) + b a) ∧ AuxStruct101 (Z a) (e a) (γ a v)) fun Δ σ μ v aux_sym_6589 => by
      have D' := aux_lem_3002 K D μ
      have g := aux_sym_7011 K μ hγ aux_sym_6589
      have d := aux_sym_4826 K μ hd
      have a := aux_sym_5420 K (aux_sym_1617 K P M D' g d) (aux_sym_4532 K P M D' g)
      exact a
  have el := aux_sym_7380 P t D.t D.hG hγ
  have E : aux_sym_8996 Γ (fun a => J a ⊕ Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a))) N (fun a => Sum.elim (G a) (γ a)) Z e :=
    ⟨(aux_sym_10448 K D.t y :), D.hN, (el :), D.aux_sym_5944, D.he⟩
  have a2 := aux_lem_13968 K t (Φ := fun a l => (∃ h : (Fin (N a - (n a + 1)) → J a) × (Fin (N a - (n a + 1)) → Fin (N a)) → aux_sym_123 (N a) ℂ, AuxStruct76 (Z a) (e a) (G a) l h) ∧
      (∃ k ≤ e a, auxDef_76 (Z a) (e a) (Sum.elim (G a) (γ a)) (X l ^ k)) ∧ ∀ (ι : Fin (N a - (n a + 1)) → J a) κ ν l₁ l₂ S S', ∃ k ≤ e a,
        auxDef_76 (Z a) (e a) (G a) (X l ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ ι) κ ν l₁ l₂ S S')) fun Δ σ μ l hl => by
    have D' := aux_lem_3002 K D μ
    have E' := aux_lem_3002 K E μ
    have c' := aux_sym_4826 K μ hc
    have n' := aux_sym_4826 K μ hn
    have u' := aux_sym_4826 K μ hu
    have e₁ := aux_sym_4826 K μ aux_sym_7719
    have γ' := aux_lem_19212 K μ hγ
    have aux_sym_8407 := complex_exists_lem_23 K P M D' c' hl
    have aux_sym_6691 := aux_sym_8822 K P M E' hl (Φ := fun _ p => p) fun _ _ _ _ hp => hp
    have aux_sym_5404 := aux_le_lem_2684 K P M D' n' u' e₁ γ' c' hl
    have a := aux_sym_5420 K aux_sym_8407 (aux_sym_5420 K aux_sym_6691 aux_sym_5404)
    exact a
  exact aux_decl_314 (aux_sym_5420 K a1 a2) fun _ => and_congr Prod.forall Iff.rfl
end aux_sym_8015
open aux_sym_8015

theorem aux_lem_12665 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → auxDef_10350 := by
  intro f M P Γ J _ _ t N G hN hG Z n u b e e' aux_sym_5944 hn hu hb he aux_sym_7719
  have K := f.toAuxStruct41
  have D : aux_sym_8996 Γ J N G Z e := ⟨t, hN, hG, aux_sym_5944, he⟩
  have y := aux_sym_8804 K (aux_lem_29191 K hN) (aux_lem_26799 K (aux_lem_26799 K (aux_lem_29191 K hN) (aux_lem_19778 hn)) hu)
  have a := M.2.2 Γ _ y N e (fun a γ => sumDef_141 (Z a) (n a) (u a) (b a) (e a) (e' a) (G a) fun l S => γ (l, S)) hN he fun Δ σ q μ hq => by
    have D' := aux_lem_3002 K D μ
    have n' := aux_sym_4826 K μ hn
    have u' := aux_sym_4826 K μ hu
    have b' := aux_sym_4826 K μ hb
    have e₁ := aux_sym_4826 K μ aux_sym_7719
    have a := aux_lem_30884 K P M D' n' u' e₁ hq b'
    exact a
  exact aux_decl_314 a fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h.2⟩, fun ⟨γ, h⟩ => ⟨fun v => γ v.1 v.2, fun v => (h.1 v.1 v.2).2.1, h⟩⟩

end aux_sym_7646.E
