module
public import Proofs.Polynomial.PolyRingHomFinset2
public import Proofs.Polynomial.PolyTraceCardLe

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {S : Type} [CommRing S] {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {s : AuxNs1294} {φ : Type} [Finite φ]
include hG

private theorem AuxNs1363.AuxNs5898.aux_lem_4385 {κ : Type} {N : ℕ} {t : AuxNs1363 κ N S}
    (ht : t.AuxNs5898 (auxDef_12916 S) (G^[i] b)) {R : Type} [CommRing R] {ν : AuxStruct2 R} {ρ : R →+* S}
    (h : ν.aux_sym_54 ρ t.aux_decl_325) : ∃ t₀ : AuxNs1363 κ N R, t₀.ringHomDef_94 ρ = t ∧ t₀.AuxNs5898 ν (G^[i + 5] b) := by
  choose χ hχ hχs using fun c => (h.mono fun x hx => Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, hx⟩)).aux_lem_4759
    hG (ht.eqn c)
  choose τ hτ h_step_52148 using fun γ => (h.mono fun x hx => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, hx⟩)).aux_lem_30607
    hG (ht.trace γ)
  refine ⟨⟨χ, τ⟩, ?_, ⟨hχs, h_step_52148⟩⟩
  cases t
  simp only [AuxNs1363.ringHomDef_94, hχ, hτ]

theorem aux_sym_10522.AuxNs5898.aux_lem_4385 {t : aux_sym_10522 s φ S} (ht : t.AuxNs5898 (auxDef_12916 S) (G^[i] b))
    (hs : s.AuxNs5898 (G^[i] b)) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 30] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : AuxStruct2 R) (ρ : R →+* S), ν.aux_sym_54 ρ Z →
        ∃ t₀ : aux_sym_10522 s φ R, t₀.ringHomDef_94 ρ = t ∧ t₀.AuxNs5898 ν (G^[i + 5] b) := by
  refine ⟨(⋃ f, ⋃ η, (t.table f η).aux_decl_325) ∪ ⋃ f, Set.range (t.scale f), ?_, fun R _ ν ρ h => ?_⟩
  · have hη : Nat.card s.auxDef_1933 ≤ G^[i + 15] b := hG.up (hs.card_le_lem_383 hG) (by omega)
    have h1 : (⋃ f, ⋃ η, (t.table f η).aux_decl_325).encard ≤ (G^[i + 17] b : ℕ) :=
      hG.i_union_le_lem_6 (hG.up hφ (by omega)) fun f =>
        hG.i_union_le_lem_6 hη fun η => (ht.table f η).aux_le_lem_10674 hG hs
    have h2 : (⋃ f, Set.range (t.scale f)).encard ≤ (G^[i + 17] b : ℕ) :=
      hG.i_union_le_lem_6 (hG.up hφ (by omega)) fun f =>
        hG.aux_le_lem_8561 (hG.up (card_le_lem_273 hG hs.model.aux_sym_2928) (by omega)) _
    exact hG.aux_le_lem_5803 (hG.aux_le_lem_98 h1 h2) (by omega)
  · choose sc aux_sym_9897 h_step_35941 using fun f c =>
      h.aux_lem_426 hG (i := i) (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, c, rfl⟩))
    choose tb aux_sym_8993 h_step_10180 using fun f η => AuxNs1363.AuxNs5898.aux_lem_4385 hG (ht.table f η)
      (h.mono fun x hx => Set.mem_union_left _ (Set.mem_iUnion.2 ⟨f, Set.mem_iUnion.2 ⟨η, hx⟩⟩))
    refine ⟨⟨sc, tb⟩, ?_, ⟨h_step_35941, h_step_10180⟩⟩
    cases t
    simp only [aux_sym_10522.ringHomDef_94, aux_sym_9897, aux_sym_8993]

theorem AuxNs1784.AuxNs5898.aux_lem_4385 {t : AuxNs1784 s φ S} (ht : t.AuxNs5898 (auxDef_12916 S) (G^[i] b))
    (hs : s.AuxNs5898 (G^[i] b)) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 40] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : AuxStruct2 R) (ρ : R →+* S), ν.aux_sym_54 ρ Z →
        ∃ t₀ : AuxNs1784 s φ R, t₀.ringHomDef_94 ρ = t ∧ t₀.AuxNs5898 ν (G^[i + 5] b) := by
  obtain ⟨aux_sym_924, h_step_2853, hb⟩ := AuxNs1848.AuxNs5898.aux_lem_4385 hG ht.base hs
  obtain ⟨aux_sym_1100, hZc, hc⟩ := aux_sym_10522.AuxNs5898.aux_lem_4385 hG ht.classes hs hφ
  refine ⟨aux_sym_924 ∪ aux_sym_1100 ∪ (⋃ f, Set.range (t.θ f)) ∪ ⋃ f, Set.range (t.M f), ?_, fun R _ ν ρ h => ?_⟩
  · have hd : Nat.card (Fin (auxDef_6044 s.σ.g 4)) ≤ G^[i + 31] b := hG.card_le_lem_283 (hG.up
      (aux_le_lem_10246 hG (i := i + 2) (hG.up hs.model.aux_sym_2928 (by omega)) (hG.aux_le_lem_107 (by norm_num))) (by omega))
    have hφ' : Nat.card φ ≤ G^[i + 31] b := hG.up hφ (by omega)
    have hθ : (⋃ f, Set.range (t.θ f)).encard ≤ (G^[i + 32] b : ℕ) :=
      hG.i_union_le_lem_6 hφ' fun f => hG.aux_le_lem_8561 hd _
    have hM : (⋃ f, Set.range (t.M f)).encard ≤ (G^[i + 33] b : ℕ) :=
      hG.aux_le_lem_5803 (hG.i_union_le_lem_6 hφ' fun f => hG.aux_le_lem_8561 hd _) (by omega)
    have hbc : (aux_sym_924 ∪ aux_sym_1100 ∪ ⋃ f, Set.range (t.θ f)).encard ≤ (G^[i + 33] b : ℕ) :=
      hG.aux_le_lem_98 (hG.aux_le_lem_5803 (hG.aux_le_lem_98 h_step_2853 hZc) (by omega)) hθ
    exact hG.aux_le_lem_5803 (hG.aux_le_lem_98 hbc hM) (by omega)
  · obtain ⟨b₀, hb₀, h_step_51625⟩ := hb R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl hx)))
    obtain ⟨c₀, hc₀, h_step_41718⟩ := hc R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inr hx)))
    choose θ hθ hθs using fun f a =>
      h.aux_lem_426 hG (i := i) (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, a, rfl⟩)))
    choose M hM hMs using fun f a =>
      h.aux_lem_426 hG (i := i) (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, a, rfl⟩))
    refine ⟨⟨b₀, c₀, θ, M⟩, ?_, ⟨h_step_51625, h_step_41718, hθs, hMs⟩⟩
    cases t
    simp only [AuxNs1784.ringHomDef_94, hb₀, hc₀, hθ, hM]

end aux_sym_5167.aux_sym_3096
