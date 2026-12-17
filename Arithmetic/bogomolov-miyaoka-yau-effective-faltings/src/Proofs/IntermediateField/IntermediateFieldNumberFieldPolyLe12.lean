module
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.Computability.ComputableLe6

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {G : ℕ → ℕ} {s : AuxNs1294} {b : ℕ}

theorem aux_sym_6423.aux_lem_451 (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (Λ : Set (aux_sym_6423 s)) : Nat.card Λ ≤ aux_sym_1727 G b := by
  have hs₀ : s.AuxNs5898 (G^[0] b) := hs
  have hD : Nat.card (Fin (auxDef_6044 s.σ.g 4)) ≤ G^[6] b :=
    hG.card_le_lem_283 (aux_le_lem_10246 hG (i := 2) (hG.aux_sym_224 2 hs.model.aux_sym_2928) (hG.aux_le_lem_107 (i := 0) (by norm_num)))
  have hL : Nat.card s.auxDef_1933 ≤ G^[4] b := hs₀.card_le_lem_383 hG
  have hE : Nat.card (auxDef_12251 s.σ.g → Fin s.auxDef_3911) ≤ G^[12] b := hs₀.card_le_lem_237 hG
  have hN : Nat.card (Fin (s.aux_sym_4591 + 1)) ≤ G^[21] b := hG.card_le_lem_283 (hG.aux_le_lem_105 (hs₀.aux_le_lem_10483 hG))
  have h_step_49374 : Nat.card (Fin (auxDef_6044 s.σ.g 4) → s.auxDef_1933) ≤ G^[7] b :=
    hG.card_le_lem_67 hD (hG.up hL (by norm_num))
  have h_step_37413 : Nat.card (Fin (auxDef_6044 s.σ.g 4) → auxDef_12251 s.σ.g → Fin s.auxDef_3911) ≤ G^[13] b :=
    hG.card_le_lem_67 (hG.up hD (by norm_num)) hE
  have h_step_22504 : Nat.card (Fin (auxDef_6044 s.σ.g 4) → Fin (auxDef_6044 s.σ.g 4) → auxDef_12251 s.σ.g → Fin s.auxDef_3911) ≤
      G^[14] b :=
    hG.card_le_lem_67 (hG.up hD (by norm_num)) h_step_37413
  have h_step_32847 : Nat.card (Fin (auxDef_6044 s.σ.g 4) → Fin (s.aux_sym_4591 + 1)) ≤ G^[22] b :=
    hG.card_le_lem_67 (hG.up hD (by norm_num)) hN
  have hB : ∀ {j : ℕ}, Nat.card Bool ≤ G^[j + 1] b := hG.card_le_lem_431
  have h_step_6739 := hG.card_le_lem_177 (hB (j := 26)) <| hG.card_le_lem_177 (hB (j := 25)) <|
    hG.card_le_lem_177 (hG.up (hG.card_le_lem_70 hL) (j := 25) (by norm_num)) <|
    hG.card_le_lem_177 (hG.up h_step_49374 (j := 24) (by norm_num)) <| hG.card_le_lem_177 (hG.up h_step_37413 (j := 23) (by norm_num)) <|
    hG.card_le_lem_177 (hG.up h_step_22504 (j := 22) (by norm_num)) h_step_32847
  have hinj : Function.Injective
      (fun t : aux_sym_6423 s => (t.infinite, t.good, t.lines, t.line, t.aux_sym_10904, t.aux_sym_9169, t.index)) := fun t t' h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
    exact aux_sym_6423.ext h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact hG.aux_le_lem_498 (n := 28) (by norm_num) (hG.card_le_lem (· ∈ Λ) (hG.card_le_lem_5 hinj h_step_6739))

theorem aux_sym_6423.aux_lem_25156 (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (Λ : Set (aux_sym_6423 s)) {A : ℕ} (hA : A ≤ b)
    (pivot : Fin (auxDef_6044 s.σ.g 4)) : (aux_sym_6423.aux_sym_16 Λ A pivot).AuxNs5898 (aux_sym_1727 G b) := by
  have hs₀ : s.AuxNs5898 (G^[0] b) := hs
  exact ⟨hG.aux_le_lem_498 (n := 0) (by norm_num) hA, fun f l =>
    hG.aux_le_lem_498 (n := 20) (by norm_num) ((Fin.is_le (f.1.index l)).trans (hs₀.aux_le_lem_10483 hG))⟩

variable {R : ℕ}

theorem AuxNs1325.card_le_lem_96 (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (τ : AuxNs1325 s R) : Nat.card τ.2.1 ≤ aux_sym_1727 G b :=
  hG.aux_le_lem_498 (n := 1) (by norm_num)
    (hG.card_le_lem (· ∈ τ.2.1) (hG.card_le_lem_177 (i := 0) hs.model.aux_sym_10633 hs.model.aux_sym_10633))

theorem AuxNs1325.card_le_lem_250 (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (hR : R ≤ b) (τ : AuxNs1325 s R) :
    Nat.card τ.2.2 ≤ aux_sym_1727 G b := by
  have hs₀ : s.AuxNs5898 (G^[0] b) := hs
  have hr : Nat.card (Fin s.β.r) ≤ G^[0] b := hG.card_le_lem_283 hs.branch.values
  have hR₁ : Nat.card (Fin (R + 1)) ≤ G^[1] b := hG.card_le_lem_283 (hG.aux_le_lem_105 (i := 0) hR)
  have h_step_21275 : Nat.card (Fin s.β.r → Fin (R + 1)) ≤ G^[2] b := hG.card_le_lem_67 (hG.up hr (by norm_num)) hR₁
  have h_step_51952 : Nat.card (Fin s.β.r → Fin s.β.r → Fin (R + 1)) ≤ G^[3] b :=
    hG.card_le_lem_67 (hG.up hr (by norm_num)) h_step_21275
  have h_step_41352 : Nat.card (auxDef_12106 s.β.r R) ≤ G^[6] b :=
    hG.card_le_lem_177 (hG.card_le_lem_431 (i := 4)) <|
      hG.card_le_lem_177 (hG.card_le_lem_70 (hs₀.card_le_lem_366 hG)) (hG.card_le_lem_177 h_step_51952 h_step_51952)
  exact hG.aux_le_lem_498 (n := 6) (by norm_num) (hG.card_le_lem (· ∈ τ.2.2) h_step_41352)

theorem AuxNs1325.aux_lem_25156 (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (hR : R ≤ b) (τ : AuxNs1325 s R) {A : ℕ} (hA : A ≤ b)
    {root : Fin s.β.r} (hτ : τ.AuxNs627 root) : (τ.aux_sym_16 A root hτ).AuxNs5898 (aux_sym_1727 G b) := by
  have hs₀ : s.AuxNs5898 (G^[0] b) := hs
  have aux_sym_7634 : ∀ x : Fin (R + 1), (x : ℕ) ≤ aux_sym_1727 G b := fun x =>
    hG.aux_le_lem_498 (n := 0) (by norm_num) ((Fin.is_le x).trans hR)
  exact ⟨hG.aux_le_lem_498 (n := 0) (by norm_num) hA, hG.aux_le_lem_498 (n := 5) (by norm_num) (hs₀.aux_le_lem_8758 hG),
    fun f k l => aux_sym_7634 (f.1.2.2.1 k l), fun f k l => aux_sym_7634 (f.1.2.2.2 k l)⟩

end aux_sym_5167.aux_sym_3096
