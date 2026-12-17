import Proofs.Finset.FinsetIInfISupLe
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open scoped Classical

namespace AuxNs1565
variable {P : Type} [AuxNs32 P]

theorem aux_lem_14297 {α β : Type} [AuxNs32 α] [AuxNs32 β] {f : α → β} (h : ∀ a, sz (f a) ≤ sz a) : AuxNs5212 f :=
  AuxNs5212.id'.aux_lem_20965 h

theorem aux_lem_1351 (p : P → Prop) {A : {π // p π} → Type} (h : AuxNs1384 A) : AuxNs1384 fun π => Σ' h : p π, A ⟨π, h⟩ := by
  have := h.1
  obtain ⟨B, c, m, b⟩ := h.2
  refine ⟨fun π => inferInstance, ⟨B, c, m, fun π => ?_⟩⟩
  show Nat.card _ ≤ B (sz π)
  by_cases hp : p π
  · have e : Nat.card (Σ' h : p π, A ⟨π, h⟩) = Nat.card (A ⟨π, hp⟩) :=
      Nat.card_congr ⟨fun x => x.2, fun k => ⟨hp, k⟩, fun _ => rfl, fun _ => rfl⟩
    rw [e]
    exact b ⟨π, hp⟩
  · have : IsEmpty (Σ' h : p π, A ⟨π, h⟩) := ⟨fun x => hp x.1⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

theorem aux_lem_22700 {I : P → Type} {K : (Σ π, I π) → Type} (hI : AuxNs1384 I) (hK : AuxNs1384 K) :
    AuxNs1384 fun π => ∀ i, K ⟨π, i⟩ := by
  have := hI.1
  have := hK.1
  obtain ⟨c, aux_sym_6077, hc⟩ := hK.2.aux_sym_250
  refine ⟨fun π => inferInstance, (aux_sym_6077.pow hI.2).aux_sym_224 fun π => ?_⟩
  have := Fintype.ofFinite (I π)
  rw [Nat.card_pi]
  calc ∏ i, Nat.card (K ⟨π, i⟩) ≤ ∏ _i : I π, c π := Finset.prod_le_prod' fun i _ => hc π i
    _ = c π ^ Nat.card (I π) := by rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

def aux_sym_25 (V : P → Type) (f : ∀ π, AuxNs147 (V π) → ℝ) : Prop :=
  ∃ (K : P → Type) (S : ∀ π (τ : AuxNs147 (V π)), K π → τ.k), auxDef_8412 V K S ∧ ∀ π τ, f π τ = ⨆ k, τ.v (S π τ k)

variable {V : P → Type}

theorem aux_sym_25.congr {f g : ∀ π, AuxNs147 (V π) → ℝ} (h : aux_sym_25 V f) (e : ∀ π τ, g π τ = f π τ) : aux_sym_25 V g :=
  let ⟨K, S, hS, e'⟩ := h; ⟨K, S, hS, fun π τ => (e π τ).trans (e' π τ)⟩

theorem aux_sym_25.aux_sym_189 {f : ∀ π, AuxNs147 (V π) → ℝ} (h : aux_sym_25 V f) (π) (τ) : 0 ≤ f π τ := by
  obtain ⟨K, S, hS, e⟩ := h
  rw [e]
  exact Real.iSup_nonneg fun k => τ.v.nonneg _

theorem aux_sym_25.pull (ha : aux_decl_1014) {P' : Type} [AuxNs32 P'] {ρ : P' → P} {f : ∀ π, AuxNs147 (V π) → ℝ} (h : aux_sym_25 V f)
    (t : AuxNs5212 ρ) : aux_sym_25 (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨K, S, hS, e⟩ := h
  refine ⟨fun π => K (ρ π), fun π => S (ρ π), ⟨hS.1.comp t, ?_⟩, fun π => e (ρ π)⟩
  exact ha.pull hS.2 (ρ := fun q : (Σ π, K (ρ π)) => (⟨ρ q.1, q.2⟩ : Σ π, K π))
    ((t.comp (AuxNs5212.aux_decl_341 .id')).aux_lem_20965 fun _ => le_rfl)

theorem aux_sym_25.aux_sym_299 (ha : aux_decl_1014) {f : ∀ π (τ : AuxNs147 (V π)), τ.k} (h : aux_sym_9507 V f) : aux_sym_25 V fun π τ => τ.v (f π τ) :=
  ⟨fun _ => Unit, fun π τ (_ : Unit) => f π τ, ⟨AuxNs1384.const Unit, ha.pull h (AuxNs5212.aux_decl_341 .id')⟩, fun _ _ => ciSup_const.symm⟩

theorem aux_sym_25.mul (ha : aux_decl_1014) {f g : ∀ π, AuxNs147 (V π) → ℝ} (hf : aux_sym_25 V f) (hg : aux_sym_25 V g) :
    aux_sym_25 V fun π τ => f π τ * g π τ := by
  obtain ⟨K, S, hS, e⟩ := hf
  obtain ⟨L, T, hT, e'⟩ := hg
  refine ⟨fun π => K π × L π, fun π τ q => S π τ q.1 * T π τ q.2, ⟨hS.1.aux_decl_100 hT.1, ?_⟩, fun π τ => ?_⟩
  · exact ha.mul (ha.pull hS.2 (ρ := fun q : (Σ π, K π × L π) => (⟨q.1, q.2.1⟩ : Σ π, K π)) (aux_lem_14297 fun _ => le_rfl))
      (ha.pull hT.2 (ρ := fun q : (Σ π, K π × L π) => (⟨q.1, q.2.2⟩ : Σ π, L π)) (aux_lem_14297 fun _ => le_rfl))
  · have := hS.1.1 π
    have := hT.1.1 π
    dsimp only
    rw [e, e', ← aux_lem_37 _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _]
    simp only [map_mul]

theorem aux_sym_25.max (ha : aux_decl_1014) {f g : ∀ π, AuxNs147 (V π) → ℝ} (hf : aux_sym_25 V f) (hg : aux_sym_25 V g) :
    aux_sym_25 V fun π τ => max (f π τ) (g π τ) := by
  obtain ⟨K, S, hS, e⟩ := hf
  obtain ⟨L, T, hT, e'⟩ := hg
  refine ⟨fun π => K π ⊕ L π, fun π τ => Sum.elim (S π τ) (T π τ), ⟨hS.1.aux_sym_39 hT.1, ?_⟩, fun π τ => ?_⟩
  · refine ha.elim (V := fun q : (Σ π, K π ⊕ L π) => V q.1) (I := fun q => K q.1) (J := fun q => L q.1)
      (f := fun q τ x => Sum.elim (S q.1 τ) (T q.1 τ) x) (fun q => q.2) ?_ ?_
    · intro P' _ ρ t i
      exact ha.pull hS.2 (ρ := fun π => (⟨(ρ π).1, i π⟩ : Σ π, K π)) (t.aux_lem_20965 fun _ => le_rfl)
    · intro P' _ ρ t i
      exact ha.pull hT.2 (ρ := fun π => (⟨(ρ π).1, i π⟩ : Σ π, L π)) (t.aux_lem_20965 fun _ => le_rfl)
  · have := hS.1.1 π
    have := hT.1.1 π
    have h : ∀ x, τ.v (Sum.elim (S π τ) (T π τ) x) =
        Sum.elim (fun k => τ.v (S π τ k)) (fun l => τ.v (T π τ l)) x := fun x => by cases x <;> rfl
    dsimp only
    rw [iSup_congr h, i_sup_eq_lem_74 _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _, e, e']

theorem aux_sym_25.aux_decl_213 (ha : aux_decl_1014) {I : P → Type} {F : ∀ π, AuxNs147 (V π) → I π → ℝ} (hI : AuxNs1384 I)
    (h : aux_sym_25 (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : aux_sym_25 V fun π τ => ⨆ i, F π τ i := by
  obtain ⟨K, S, hS, e⟩ := h
  refine ⟨fun π => Σ i, K ⟨π, i⟩, fun π τ q => S ⟨π, q.1⟩ τ q.2,
    ⟨hI.aux_decl_341 (I := fun a j => K ⟨a, j⟩) hS.1, ?_⟩, fun π τ => ?_⟩
  · exact ha.pull hS.2 (ρ := fun q : (Σ π, Σ i, K ⟨π, i⟩) => (⟨⟨q.1, q.2.1⟩, q.2.2⟩ : Σ p, K p))
      (aux_lem_14297 fun _ => le_rfl)
  · have := hI.1 π
    have := fun i => hS.1.1 ⟨π, i⟩
    dsimp only
    rw [i_sup_eq_lem (fun i k => τ.v (S ⟨π, i⟩ τ k)) fun _ _ => τ.v.nonneg _]
    exact iSup_congr fun i => e ⟨π, i⟩ τ

theorem aux_sym_25.aux_decl_100 (ha : aux_decl_1014) {I : P → Type} {F : ∀ π, AuxNs147 (V π) → I π → ℝ} (hI : AuxNs1384 I)
    (h : aux_sym_25 (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) (s : ∀ π, Finset (I π)) :
    aux_sym_25 V fun π τ => ∏ i ∈ s π, F π τ i := by
  obtain ⟨K, S, hS, e⟩ := h
  have hI' : AuxNs1384 fun π => {i // i ∈ s π} := hI.aux_lem_231 fun π i => i ∈ s π
  have hK' : AuxNs1384 fun p : (Σ π, {i // i ∈ s π}) => K ⟨p.1, p.2.1⟩ :=
    hS.1.comp ((AuxNs5212.aux_decl_341 .id').aux_lem_24839 fun p => p.2.1)
  refine ⟨fun π => ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩, fun π τ g => ∏ i, S ⟨π, i.1⟩ τ (g i),
    ⟨aux_lem_22700 (K := fun p => K ⟨p.1, p.2.1⟩) hI' hK', ?_⟩, fun π τ => ?_⟩
  · refine ha.prod (V := fun q : (Σ π, ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩) => V q.1)
      (I := fun q => {i // i ∈ s q.1}) (S := fun q τ i => S ⟨q.1, i.1⟩ τ (q.2 i)) ⟨hI'.comp (AuxNs5212.aux_decl_341 .id'), ?_⟩
    exact ha.pull hS.2 (ρ := fun r : (Σ q : (Σ π, ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩), {i // i ∈ s q.1}) =>
      (⟨⟨r.1.1, r.2.1⟩, r.1.2 r.2⟩ : Σ p, K p)) (aux_lem_14297 fun _ => le_rfl)
  · have := hI.1 π
    have := fun i => hS.1.1 ⟨π, i⟩
    dsimp only
    simp only [map_prod]
    rw [i_sup_prod_eq_lem (fun (i : {i // i ∈ s π}) k => τ.v (S ⟨π, i.1⟩ τ k)) fun _ _ => τ.v.nonneg _]
    exact (Finset.prod_coe_sort (s π) (fun i => F π τ i)).symm.trans
      (Finset.prod_congr rfl fun i _ => e ⟨π, i.1⟩ τ)

theorem aux_sym_25.cases (ha : aux_decl_1014) {f : ∀ π, AuxNs147 (V π) → ℝ} (p : P → Prop)
    (h₁ : aux_sym_25 (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : aux_sym_25 (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : aux_sym_25 V f := by
  obtain ⟨K₁, S₁, hS₁, e₁⟩ := h₁
  obtain ⟨K₂, S₂, hS₂, e₂⟩ := h₂
  refine ⟨fun π => (Σ' h : p π, K₁ ⟨π, h⟩) ⊕ (Σ' h : ¬p π, K₂ ⟨π, h⟩),
    fun π τ => Sum.elim (fun x => S₁ ⟨π, x.1⟩ τ x.2) (fun x => S₂ ⟨π, x.1⟩ τ x.2),
    ⟨(aux_lem_1351 p hS₁.1).aux_sym_39 (aux_lem_1351 (fun π => ¬p π) hS₂.1), ?_⟩, fun π τ => ?_⟩
  · refine ha.elim (V := fun q : (Σ π, (Σ' h : p π, K₁ ⟨π, h⟩) ⊕ (Σ' h : ¬p π, K₂ ⟨π, h⟩)) => V q.1)
      (I := fun q => Σ' h : p q.1, K₁ ⟨q.1, h⟩) (J := fun q => Σ' h : ¬p q.1, K₂ ⟨q.1, h⟩)
      (f := fun q τ x => Sum.elim (fun x => S₁ ⟨q.1, x.1⟩ τ x.2) (fun x => S₂ ⟨q.1, x.1⟩ τ x.2) x)
      (fun q => q.2) ?_ ?_
    · intro P' _ ρ t i
      exact ha.pull hS₁.2 (ρ := fun π => (⟨⟨(ρ π).1, (i π).1⟩, (i π).2⟩ : Σ q, K₁ q)) (t.aux_lem_20965 fun _ => le_rfl)
    · intro P' _ ρ t i
      exact ha.pull hS₂.2 (ρ := fun π => (⟨⟨(ρ π).1, (i π).1⟩, (i π).2⟩ : Σ q, K₂ q)) (t.aux_lem_20965 fun _ => le_rfl)
  · have := fun h => hS₁.1.1 ⟨π, h⟩
    have := fun h => hS₂.1.1 ⟨π, h⟩
    have hx : ∀ x, τ.v (Sum.elim (fun x => S₁ ⟨π, x.1⟩ τ x.2) (fun x => S₂ ⟨π, x.1⟩ τ x.2) x) =
        Sum.elim (fun x : (Σ' h : p π, K₁ ⟨π, h⟩) => τ.v (S₁ ⟨π, x.1⟩ τ x.2))
          (fun x : (Σ' h : ¬p π, K₂ ⟨π, h⟩) => τ.v (S₂ ⟨π, x.1⟩ τ x.2)) x := fun x => by cases x <;> rfl
    rw [iSup_congr hx, i_sup_eq_lem_74 _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _]
    by_cases hp : p π
    · rw [i_sup_eq_lem_38 (fun h k => τ.v (S₁ ⟨π, h⟩ τ k)) (fun _ _ => τ.v.nonneg _) hp,
        i_sup_eq_zero_lem (fun h k => τ.v (S₂ ⟨π, h⟩ τ k)) (fun h => h hp),
        max_eq_left (Real.iSup_nonneg fun _ => τ.v.nonneg _)]
      exact e₁ ⟨π, hp⟩ τ
    · rw [i_sup_eq_zero_lem (fun h k => τ.v (S₁ ⟨π, h⟩ τ k)) hp,
        i_sup_eq_lem_38 (fun h k => τ.v (S₂ ⟨π, h⟩ τ k)) (fun _ _ => τ.v.nonneg _) hp,
        max_eq_right (Real.iSup_nonneg fun _ => τ.v.nonneg _)]
      exact e₂ ⟨π, hp⟩ τ

end AuxNs1565
end aux_sym_5167.aux_sym_7037
