import Proofs.ArtinGalois.EffectiveFormCoreArithmeticNs156
noncomputable section
namespace Arithmetic2.EffectiveForm
open scoped Classical

namespace CombinatoricsGraphNs426
variable {P : Type} [PolynomialRingsNs10 P]

def combinatoricsGraphDef_326 {P' : Type} [PolynomialRingsNs10 P'] (V : P → Type) (ρ : P' → P) (h : ArtinGaloisNs2378 ρ) :
    Hom ((ComplexAnalyticNs64.ArtinGaloisStruct12 P').abelian_heights_le_lem_14 fun π => V (ρ π)) ((ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 V) :=
  ⟨ρ, h, fun x => x, fun _ v => v, fun _ _ _ r => r⟩

def combinatoricsGraphDef_276 {Γ' : ComplexAnalyticNs64} {V I : P → Type} (ρ : Hom Γ' ((ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 V)) (j : ∀ π, I (ρ.par π)) :
    Hom Γ' ((ComplexAnalyticNs64.ArtinGaloisStruct12 (Σ π, I π)).abelian_heights_le_lem_14 fun p => V p.1) :=
  ⟨fun π => ⟨ρ.par π, j π⟩, ρ.core_arithmetic_prop_of_prime_lem_8.polynomial_rings_eq_lem_5544 j, fun x => ρ.pt x, ρ.var, ρ.rep⟩

theorem congr' {V : P → Type} {φ ψ : ∀ π (τ : ConvexMeasureNs42 (V π)), τ.k} (h : WittSubspaceNs1056 V φ) (e : ∀ π τ, ψ π τ = φ π τ) :
    WittSubspaceNs1056 V ψ := by
  have : ψ = φ := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem combinatorics_graph_eq_lem_3908 {P' : Type} [PolynomialRingsNs10 P'] {V : P → Type} {φ : ∀ π (τ : ConvexMeasureNs42 (V π)), τ.k} {ρ : P' → P} (h : WittSubspaceNs1056 V φ)
    (t : ArtinGaloisNs2378 ρ) : WittSubspaceNs1056 (fun π => V (ρ π)) fun π => φ (ρ π) :=
  ⟨fun π τ τ' σ e => h.map (ρ π) τ τ' σ e, h.core_arithmetic_eq_lem_20320.pull (combinatoricsGraphDef_326 V ρ t)⟩

theorem sum_eq_lem_36 {α β : Type} (x : α ⊕ β) (h : ¬∃ a, x = .inl a) : ∃ b, x = .inr b := by
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ h
  | inr b => exact ⟨b, rfl⟩

theorem combinatorics_graph_prop_lem_1342 (p : P → Prop) {c₁ : {π // p π} → ℕ} {c₂ : {π // ¬p π} → ℕ} (t₁ : ArtinGaloisNs2378 c₁) (t₂ : ArtinGaloisNs2378 c₂) :
    ArtinGaloisNs2378 fun π => if h : p π then c₁ ⟨π, h⟩ else c₂ ⟨π, h⟩ := by
  obtain ⟨B₁, k₁, m₁, b₁⟩ := t₁
  obtain ⟨B₂, k₂, m₂, b₂⟩ := t₂
  refine ⟨fun n => B₁ n + B₂ n, Primrec.nat_add.to_comp.comp k₁ k₂, m₁.add m₂, fun π => ?_⟩
  dsimp only
  by_cases h : p π
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact (b₁ ⟨π, h⟩).trans (Nat.le_add_right _ _)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (b₂ ⟨π, h⟩).trans (Nat.le_add_left _ _)

theorem cases' {V : P → Type} {f : ∀ π (τ : ConvexMeasureNs42 (V π)), τ.k} (p : P → Prop)
    (h₁ : WittSubspaceNs1056 (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : WittSubspaceNs1056 (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : WittSubspaceNs1056 V f := by
  refine ⟨fun π τ τ' σ e => ?_, ?_⟩
  · by_cases hp : p π
    · exact h₁.map ⟨π, hp⟩ τ τ' σ e
    · exact h₂.map ⟨π, hp⟩ τ τ' σ e
  obtain ⟨c₁, t₁, d₁⟩ := h₁.core_arithmetic_eq_lem_20320
  obtain ⟨c₂, t₂, d₂⟩ := h₂.core_arithmetic_eq_lem_20320
  refine ⟨_, combinatorics_graph_prop_lem_1342 p t₁ t₂, fun π => ?_⟩
  by_cases hp : p π
  · obtain ⟨R, d, e⟩ := d₁ ⟨π, hp⟩
    refine ⟨R, ?_, e⟩
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    exact d
  · obtain ⟨R, d, e⟩ := d₂ ⟨π, hp⟩
    refine ⟨R, ?_, e⟩
    rw [dite_eq_right_of_eq_false (eq_false hp)]
    exact d

theorem combinatorics_graph_eq_lem_1138 (hd : ArtinGaloisStruct68) {V : P → Type} (a : ∀ π, V π) :
    PolynomialRingsNs1346 ((ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 V) fun π x => x.2 (a π) :=
  (hd.var (Γ := ComplexAnalyticNs64.ArtinGaloisStruct12 P) V).core_arithmetic_exists_lem_24 (Hom.core_arithmetic_eq_lem_114 _) a

end CombinatoricsGraphNs426

open CombinatoricsGraphNs426 in
theorem combinatorics_graph_eq_lem_2184 : IsArtinGaloisEqPred1930 := by
  intro hd ht
  refine
    { pull := fun h t => combinatorics_graph_eq_lem_3908 h t
      atom := fun a => ⟨fun π τ τ' σ e => by rw [e]; rfl, combinatorics_graph_eq_lem_1138 hd a⟩
      nat := fun hn => ⟨fun π τ τ' σ _ => (map_natCast σ _).symm, ht.nat hn⟩
      zero := ⟨fun π τ τ' σ _ => (map_zero σ).symm, ht.zero⟩
      one := ⟨fun π τ τ' σ _ => (map_one σ).symm, ht.one⟩
      add := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_add, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.add hf.core_arithmetic_eq_lem_20320 hg.core_arithmetic_eq_lem_20320⟩
      sub := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_sub, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.sub hf.core_arithmetic_eq_lem_20320 hg.core_arithmetic_eq_lem_20320⟩
      mul := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_mul, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.mul hf.core_arithmetic_eq_lem_20320 hg.core_arithmetic_eq_lem_20320⟩
      div := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_div₀, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.div hf.core_arithmetic_eq_lem_20320 hg.core_arithmetic_eq_lem_20320⟩
      pow := fun hf hn => ⟨fun π τ τ' σ e => by rw [map_pow, hf.map π τ τ' σ e], ht.pow hf.core_arithmetic_eq_lem_20320 hn⟩
      cases := fun p h₁ h₂ => cases' p h₁ h₂
      elim := ?_
      ite := ?_
      prod := ?_
      det := ?_ }
  · intro P _ V I J f j hI matrix_eq_zero_lem_168
    refine cases' (fun π => ∃ a, j π = .inl a) ?_ ?_
    · refine congr' (hI _ Subtype.val (ArtinGaloisNs2378.val .id') fun π => Classical.choose π.2) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec π.2)
    · refine congr' (matrix_eq_zero_lem_168 _ Subtype.val (ArtinGaloisNs2378.val .id') fun π => Classical.choose (sum_eq_lem_36 _ π.2)) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec (sum_eq_lem_36 _ π.2))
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
    · refine ht.ite ?_ hf.core_arithmetic_eq_lem_20320 hg.core_arithmetic_eq_lem_20320
      exact PolynomialRingsNs30.congr (e := fun π x => funext_iff)
        (hd.prop_fld_812 hS.1 fun Γ' ρ j => ht.eq (hS.2.core_arithmetic_eq_lem_20320.pull (combinatoricsGraphDef_276 ρ j)) ht.zero)
  · intro P _ V I _ S hS
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => hS.2.map ⟨π, i⟩ τ τ' σ e
    · refine ht.prod ?_ fun Γ' ρ j _ => hS.2.core_arithmetic_eq_lem_20320.pull (combinatoricsGraphDef_276 ρ j)
      exact hS.1.2.core_arithmetic_le_lem_78 fun π => by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  · intro P _ V n M hn hM
    have A := hM (Σ π, Fin (n π) × Fin (n π)) Sigma.fst (ArtinGaloisNs2378.matrixDetDef .id') Sigma.snd
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · rw [RingHom.map_det]
      congr 1
      ext a b
      exact A.map ⟨π, (a, b)⟩ τ τ' σ e
    · exact ht.det hn (PolynomialRingsNs1110.intro fun Γ' ρ j => A.core_arithmetic_eq_lem_20320.pull (combinatoricsGraphDef_276 ρ j))

end Arithmetic2.EffectiveForm
