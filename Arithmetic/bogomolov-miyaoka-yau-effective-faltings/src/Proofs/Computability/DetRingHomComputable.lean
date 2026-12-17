import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix44
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open scoped Classical

namespace DetRingHomNs
variable {P : Type} [AuxNs32 P]

def auxDef_6324 {P' : Type} [AuxNs32 P'] (V : P → Type) (ρ : P' → P) (h : AuxNs5212 ρ) :
    Hom ((AuxStruct121.aux_sym_363 P').aux_sym_373 fun π => V (ρ π)) ((AuxStruct121.aux_sym_363 P).aux_sym_373 V) :=
  ⟨ρ, h, fun x => x, fun _ v => v, fun _ _ _ r => r⟩

def auxDef_5443 {Γ' : AuxStruct121} {V I : P → Type} (ρ : Hom Γ' ((AuxStruct121.aux_sym_363 P).aux_sym_373 V)) (j : ∀ π, I (ρ.par π)) :
    Hom Γ' ((AuxStruct121.aux_sym_363 (Σ π, I π)).aux_sym_373 fun p => V p.1) :=
  ⟨fun π => ⟨ρ.par π, j π⟩, ρ.aux_sym_939.aux_lem_24839 j, fun x => ρ.pt x, ρ.var, ρ.rep⟩

theorem congr' {V : P → Type} {φ ψ : ∀ π (τ : AuxNs147 (V π)), τ.k} (h : aux_sym_9507 V φ) (e : ∀ π τ, ψ π τ = φ π τ) :
    aux_sym_9507 V ψ := by
  have : ψ = φ := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem aux_lem_20904 {P' : Type} [AuxNs32 P'] {V : P → Type} {φ : ∀ π (τ : AuxNs147 (V π)), τ.k} {ρ : P' → P} (h : aux_sym_9507 V φ)
    (t : AuxNs5212 ρ) : aux_sym_9507 (fun π => V (ρ π)) fun π => φ (ρ π) :=
  ⟨fun π τ τ' σ e => h.map (ρ π) τ τ' σ e, h.aux_sym_8752.pull (auxDef_6324 V ρ t)⟩

theorem aux_lem_332 {α β : Type} (x : α ⊕ β) (h : ¬∃ a, x = .inl a) : ∃ b, x = .inr b := by
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ h
  | inr b => exact ⟨b, rfl⟩

theorem aux_lem_27317 (p : P → Prop) {c₁ : {π // p π} → ℕ} {c₂ : {π // ¬p π} → ℕ} (t₁ : AuxNs5212 c₁) (t₂ : AuxNs5212 c₂) :
    AuxNs5212 fun π => if h : p π then c₁ ⟨π, h⟩ else c₂ ⟨π, h⟩ := by
  obtain ⟨B₁, k₁, m₁, b₁⟩ := t₁
  obtain ⟨B₂, k₂, m₂, b₂⟩ := t₂
  refine ⟨fun n => B₁ n + B₂ n, Primrec.nat_add.to_comp.comp k₁ k₂, m₁.add m₂, fun π => ?_⟩
  dsimp only
  by_cases h : p π
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact (b₁ ⟨π, h⟩).trans (Nat.le_add_right _ _)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (b₂ ⟨π, h⟩).trans (Nat.le_add_left _ _)

theorem cases' {V : P → Type} {f : ∀ π (τ : AuxNs147 (V π)), τ.k} (p : P → Prop)
    (h₁ : aux_sym_9507 (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : aux_sym_9507 (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : aux_sym_9507 V f := by
  refine ⟨fun π τ τ' σ e => ?_, ?_⟩
  · by_cases hp : p π
    · exact h₁.map ⟨π, hp⟩ τ τ' σ e
    · exact h₂.map ⟨π, hp⟩ τ τ' σ e
  obtain ⟨c₁, t₁, d₁⟩ := h₁.aux_sym_8752
  obtain ⟨c₂, t₂, d₂⟩ := h₂.aux_sym_8752
  refine ⟨_, aux_lem_27317 p t₁ t₂, fun π => ?_⟩
  by_cases hp : p π
  · obtain ⟨R, d, e⟩ := d₁ ⟨π, hp⟩
    refine ⟨R, ?_, e⟩
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    exact d
  · obtain ⟨R, d, e⟩ := d₂ ⟨π, hp⟩
    refine ⟨R, ?_, e⟩
    rw [dite_eq_right_of_eq_false (eq_false hp)]
    exact d

theorem aux_lem_6786 (hd : MvpolyComplexAevalStruct) {V : P → Type} (a : ∀ π, V π) :
    AuxNs3931 ((AuxStruct121.aux_sym_363 P).aux_sym_373 V) fun π x => x.2 (a π) :=
  (hd.var (Γ := AuxStruct121.aux_sym_363 P) V).aux_lem_373 (Hom.aux_sym_169 _) a

end DetRingHomNs

open DetRingHomNs in
theorem aux_sym_4095 : auxDef_12224 := by
  intro hd ht
  refine
    { pull := fun h t => aux_lem_20904 h t
      atom := fun a => ⟨fun π τ τ' σ e => by rw [e]; rfl, aux_lem_6786 hd a⟩
      nat := fun hn => ⟨fun π τ τ' σ _ => (map_natCast σ _).symm, ht.nat hn⟩
      zero := ⟨fun π τ τ' σ _ => (map_zero σ).symm, ht.zero⟩
      one := ⟨fun π τ τ' σ _ => (map_one σ).symm, ht.one⟩
      add := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_add, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.add hf.aux_sym_8752 hg.aux_sym_8752⟩
      sub := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_sub, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.sub hf.aux_sym_8752 hg.aux_sym_8752⟩
      mul := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_mul, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.mul hf.aux_sym_8752 hg.aux_sym_8752⟩
      div := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_div₀, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.div hf.aux_sym_8752 hg.aux_sym_8752⟩
      pow := fun hf hn => ⟨fun π τ τ' σ e => by rw [map_pow, hf.map π τ τ' σ e], ht.pow hf.aux_sym_8752 hn⟩
      cases := fun p h₁ h₂ => cases' p h₁ h₂
      elim := ?_
      ite := ?_
      prod := ?_
      det := ?_ }
  · intro P _ V I J f j hI aux_sym_5952
    refine cases' (fun π => ∃ a, j π = .inl a) ?_ ?_
    · refine congr' (hI _ Subtype.val (AuxNs5212.val .id') fun π => Classical.choose π.2) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec π.2)
    · refine congr' (aux_sym_5952 _ Subtype.val (AuxNs5212.val .id') fun π => Classical.choose (aux_lem_332 _ π.2)) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec (aux_lem_332 _ π.2))
  · intro P _ V I S f g hS hf hg
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · have hs : S π τ' = σ ∘ S π τ := funext fun i => hS.2.map ⟨π, i⟩ τ τ' σ e
      by_cases h0 : S π τ = 0
      · have h1 : S π τ' = 0 := by
          rw [hs, h0]
          funext i
          simp
        rw [if_pos h1, if_pos h0]
        exact hf.map π τ τ' σ e
      · have h1 : ¬S π τ' = 0 := fun h => h0 (funext fun i => by simpa [hs] using congrFun h i)
        rw [if_neg h1, if_neg h0]
        exact hg.map π τ τ' σ e
    · refine ht.ite ?_ hf.aux_sym_8752 hg.aux_sym_8752
      exact AuxNs111.congr (e := fun π x => funext_iff)
        (hd.fld_1068 hS.1 fun Γ' ρ j => ht.eq (hS.2.aux_sym_8752.pull (auxDef_5443 ρ j)) ht.zero)
  · intro P _ V I _ S hS
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => hS.2.map ⟨π, i⟩ τ τ' σ e
    · refine ht.prod ?_ fun Γ' ρ j _ => hS.2.aux_sym_8752.pull (auxDef_5443 ρ j)
      exact hS.1.2.aux_sym_224 fun π => by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  · intro P _ V n M hn hM
    have A := hM (Σ π, Fin (n π) × Fin (n π)) Sigma.fst (AuxNs5212.aux_decl_341 .id') Sigma.snd
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · rw [RingHom.map_det]
      congr 1
      ext a b
      exact A.map ⟨π, (a, b)⟩ τ τ' σ e
    · exact ht.det hn (AuxNs3301.intro fun Γ' ρ j => A.aux_sym_8752.pull (auxDef_5443 ρ j))

end aux_sym_5167.aux_sym_7037
