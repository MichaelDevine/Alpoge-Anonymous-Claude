module
public import Proofs.Polynomial.PolyLe2
public import Proofs.Polynomial.PolyFinsetCardLe

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R : Type} [CommRing R] {ν : AuxStruct2 R} {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {s : AuxNs1294} {ψ φ : Type}
include hG

theorem AuxNs1363.AuxNs5898.aux_le_lem_10674 {t : AuxNs1363 (auxDef_12251 s.σ.g) s.auxDef_3911 R}
    (ht : t.AuxNs5898 ν (G^[i] b)) (hs : s.AuxNs5898 (G^[i] b)) : t.aux_decl_325.encard ≤ (G^[i + 15] b : ℕ) := by
  have hκ : Nat.card (auxDef_12251 s.σ.g) ≤ G^[i + 12] b := hG.up (card_le_lem_273 hG hs.model.aux_sym_2928) (by omega)
  have hχ : (⋃ c, polyCoeffDef_23 (t.χ c)).encard ≤ (G^[i + 13] b : ℕ) :=
    hG.i_union_le_lem_6 hκ fun c => hG.aux_le_lem_5803 (ν.le_of_poly_lem_10 hG (ht.eqn c)) (by omega)
  have hτ : (⋃ γ, coeffDef_19 (t.τ γ)).encard ≤ (G^[i + 13] b : ℕ) :=
    hG.i_union_le_lem_6 (AuxNs1294.AuxNs5898.card_le_lem_237 hG hs) fun γ =>
      hG.aux_le_lem_5803 (ν.le_of_poly_lem_136 hG (ht.trace γ)) (by omega)
  exact hG.aux_le_lem_5803 (hG.aux_le_lem_98 hχ hτ) (by omega)

theorem aux_sym_10522.AuxNs5898.aux_le_lem_8657 {t : aux_sym_10522 s φ R} (ht : t.AuxNs5898 ν (G^[i] b))
    (hs : s.AuxNs5898 (G^[i] b)) (c : AuxStruct161 s φ) (u : AuxNs1848 s R) (f : φ) :
    (t.aux_sym_69 c u f).encard ≤ (G^[i + 18] b : ℕ) := by
  have hL : Nat.card s.auxDef_1933 ≤ G^[i + 16] b := hG.up (AuxNs1294.AuxNs5898.card_le_lem_383 hG hs) (by omega)
  have hU : (⋃ η ∈ c.lines f, (t.table f η).aux_decl_325).encard ≤ (G^[i + 17] b : ℕ) :=
    hG.i_union_le_lem hL _ fun η =>
      hG.aux_le_lem_5803 (AuxNs1363.AuxNs5898.aux_le_lem_10674 hG (ht.table f η) hs) (by omega)
  exact hG.aux_le_lem_2 _ hU

theorem AuxNs484.AuxNs5898.aux_le_lem_8657 {P : AuxNs484 R} {u : AuxNs1848 s R} (hP : P.AuxNs5898 ν (G^[i] b))
    (hu : u.AuxNs5898 ν (G^[i] b)) (hs : s.AuxNs5898 (G^[i] b)) (A : s.σ.Γ) {e : ℕ} (he : e ≤ G^[i] b) :
    (P.aux_sym_69 u A e).encard ≤ (G^[i + 36] b : ℕ) := by
  have hE := AuxNs1848.AuxNs5898.aux_le_lem_1197 hG hu hs A
  have hN := ν.aux_decl_80.aux_sym_32 hG (i := i + 2) (AuxNs484.AuxNs5898.aux_le_lem_363 hG hP) (hG.up he (by omega))
  have hB : Nat.card (auxDef_13761 s.σ.g) ≤ G^[i + 23] b := hG.up (card_le_lem_363 hG hs.model.aux_sym_2928) (by omega)
  have hI : (⋃ k, polyCoeffDef_23 (u.aux_sym_1845 A (s.basis k) %ₘ u.aux_sym_4716 A)).encard ≤ (G^[i + 24] b : ℕ) :=
    hG.i_union_le_lem_6 hB fun k =>
      ν.le_of_poly_lem_10 hG (ν.aux_decl_80.aux_le_lem_7101 hG (AuxNs1848.AuxNs5898.aux_le_lem_2444 hG hu hs A (s.basis k)) hE)
  have h₁ := ν.le_of_poly_lem_10 hG hE
  have h₂ := hG.aux_le_lem_98 h₁ (hG.aux_le_lem_5803 (ν.le_of_poly_lem_10 hG hP.num) (by omega))
  have h₃ := hG.aux_le_lem_98 h₂ (hG.aux_le_lem_5803 (ν.le_of_poly_lem_10 hG hP.den) (by omega))
  have h₄ := hG.aux_le_lem_98 h₃ (hG.aux_le_lem_5803 (ν.le_of_poly_lem_10 hG hP.fld_2484) (by omega))
  have h₅ := hG.aux_le_lem_98 h₄ (hG.aux_le_lem_5803 (ν.le_of_poly_lem_10 hG hP.fld_918) (by omega))
  have h₆ := hG.aux_le_lem_98 h₅ (hG.aux_le_lem_5803 (ν.le_of_poly_lem_136 hG hP.poly) (by omega))
  have h₇ := hG.aux_le_lem_98 h₆ (hG.aux_le_lem_5803 (ν.le_of_poly_lem_136 hG hP.inverse) (by omega))
  have h₈ := hG.aux_le_lem_98 h₇ (hG.aux_le_lem_5803 (ν.le_of_poly_lem_136 hG hN) (by omega))
  have h₉ := hG.aux_le_lem_98 (hG.aux_le_lem_5803 h₈ (by omega)) hI
  exact hG.aux_le_lem_5803 (hG.aux_le_lem_2 _ h₉) (by omega)

theorem AuxNs1784.AuxNs5898.aux_le_lem_8657 {t : AuxNs1784 s φ R} (ht : t.AuxNs5898 ν (G^[i] b))
    (hs : s.AuxNs5898 (G^[i] b)) (c : AuxNs6733 s φ) (f : φ) : (t.aux_sym_69 c f).encard ≤ (G^[i + 40] b : ℕ) := by
  have hd : Nat.card (Fin (auxDef_6044 s.σ.g 4)) ≤ G^[i + 18] b :=
    hG.card_le_lem_283 (hG.up (aux_le_lem_10246 hG (i := i + 2) (hG.up hs.model.aux_sym_2928 (by omega))
      (hG.aux_le_lem_107 (by norm_num))) (by omega))
  have h₁ := hG.aux_le_lem_98 (aux_sym_10522.AuxNs5898.aux_le_lem_8657 hG ht.classes hs c.toAuxStruct161 t.base f)
    (hG.aux_le_lem_8561 hd (t.θ f))
  have h₂ := hG.aux_le_lem_98 h₁ (hG.aux_le_lem_5803 (hG.aux_le_lem_8561 hd (t.M f)) (by omega))
  exact hG.aux_le_lem_5803 h₂ (by omega)

theorem AuxNs4206.AuxNs5898.aux_le_lem_8657 {t : AuxNs4206 s ψ φ R} (ht : t.AuxNs5898 ν (G^[i] b))
    (hs : s.AuxNs5898 (G^[i] b)) {c : AuxNs4972 s ψ φ} (hc : c.AuxNs5898 (G^[i] b)) (f : ψ ⊕ φ) :
    (t.aux_sym_69 c f).encard ≤ (G^[i + 40] b : ℕ) := by
  rcases f with f | f
  · exact hG.aux_le_lem_5803 (AuxNs484.AuxNs5898.aux_le_lem_8657 hG (ht.pair f) ht.base hs (c.first f) hc.power) (by omega)
  · have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.card_le_lem_283 hs.branch.values
    have hq : Nat.card (aux_sym_5642 (Fin s.β.r)) ≤ G^[i + 18] b :=
      hG.up (AuxNs1294.AuxNs5898.card_le_lem_366 hG hs) (by omega)
    have h_step_12771 : Nat.card (Fin s.β.r × Fin s.β.r) ≤ G^[i + 19] b := hG.up (hG.card_le_lem_177 hr hr) (by omega)
    have h₁ := hG.aux_le_lem_98 (aux_sym_10522.AuxNs5898.aux_le_lem_8657 hG ht.classes hs c.toAuxStruct161 t.base f)
      (hG.le_of_card_lem hq t.base.aux_sym_177 (c.fld_391 f))
    have h₂ := hG.aux_le_lem_98 h₁ (hG.aux_le_lem_8561 h_step_12771 fun aux_sym_9412 => t.part f aux_sym_9412.1 aux_sym_9412.2)
    have h₃ := hG.aux_le_lem_98 h₂ (hG.aux_le_lem_5803 (hG.aux_le_lem_8561 h_step_12771 fun aux_sym_9412 => t.fld_1917 f aux_sym_9412.1 aux_sym_9412.2) (by omega))
    exact hG.aux_le_lem_5803 (hG.aux_le_lem_2 (t.small c f) h₃) (by omega)

end aux_sym_5167.aux_sym_3096
