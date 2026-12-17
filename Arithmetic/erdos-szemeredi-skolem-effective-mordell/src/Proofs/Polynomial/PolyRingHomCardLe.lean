module
public import Proofs.Polynomial.PolyTraceRingHomEq

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {S : Type} [CommRing S] {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {s : AuxNs1294} {ψ φ : Type} [Finite ψ] [Finite φ]
include hG

theorem AuxNs484.AuxNs5898.aux_lem_4385 {t : AuxNs484 S} (ht : t.AuxNs5898 (auxDef_12916 S) (G^[i] b)) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 20] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : AuxStruct2 R) (ρ : R →+* S), ν.aux_sym_54 ρ Z →
        ∃ t₀ : AuxNs484 R, t₀.ringHomDef_94 ρ = t ∧ t₀.AuxNs5898 ν (G^[i + 5] b) := by
  refine ⟨polyCoeffDef_23 t.num ∪ polyCoeffDef_23 t.den ∪ polyCoeffDef_23 t.fld_2484 ∪ polyCoeffDef_23 t.fld_918 ∪
    coeffDef_19 t.n ∪ coeffDef_19 t.fld_1584 ∪ coeffDef_19 t.a ∪ polyCoeffDef_23 t.χ ∪ {t.lcInv}, ?_, fun R _ ν ρ h => ?_⟩
  · have hu {j : ℕ} {Z W : Set S} (aux_sym_5944 : Z.encard ≤ (G^[j] b : ℕ)) (hW : W.encard ≤ (G^[i + 5] b : ℕ))
        (hj : i + 5 ≤ j) : (Z ∪ W).encard ≤ (G^[j + 1] b : ℕ) :=
      hG.aux_le_lem_98 aux_sym_5944 (hG.aux_le_lem_5803 hW hj)
    have h₂ {q : S[X][Y]} (hq : (auxDef_12916 S).aux_sym_3472.size q ≤ G^[i] b) :
        (polyCoeffDef_23 q).encard ≤ (G^[i + 5] b : ℕ) := (auxDef_12916 S).le_of_poly_lem_10 hG hq
    have h₁ {q : S[X]} (hq : (auxDef_12916 S).aux_decl_80.size q ≤ G^[i] b) :
        (coeffDef_19 q).encard ≤ (G^[i + 5] b : ℕ) := hG.aux_le_lem_5803 ((auxDef_12916 S).le_of_poly_lem_136 hG hq) (by omega)
    have hl : ({t.lcInv} : Set S).encard ≤ (G^[i + 5] b : ℕ) :=
      hG.aux_le_lem_5803 (hG.aux_le_lem_6894 (i := i) t.lcInv) (by omega)
    exact hG.aux_le_lem_5803 (hu (hu (hu (hu (hu (hu (hu (hu (h₂ ht.num) (h₂ ht.den) le_rfl) (h₂ ht.fld_2484)
      (by omega)) (h₂ ht.fld_918) (by omega)) (h₁ ht.poly) (by omega)) (h₁ ht.fld_1584) (by omega))
      (h₁ ht.inverse) (by omega)) (h₂ ht.eqn) (by omega)) hl (by omega)) (by omega)
  · obtain ⟨num, hnum, h_step_39464⟩ := (h.mono fun x hx => by simp [hx]).aux_lem_4759 hG ht.num
    obtain ⟨den, hden, h_step_51422⟩ := (h.mono fun x hx => by simp [hx]).aux_lem_4759 hG ht.den
    obtain ⟨pc, hpc, h_step_38133⟩ := (h.mono fun x hx => by simp [hx]).aux_lem_4759 hG ht.fld_2484
    obtain ⟨aux_sym_1733, hwc, h_step_33987⟩ := (h.mono fun x hx => by simp [hx]).aux_lem_4759 hG ht.fld_918
    obtain ⟨n, hn, hns⟩ := (h.mono fun x hx => by simp [hx]).aux_lem_30607 hG ht.poly
    obtain ⟨w, hw, hws⟩ := (h.mono fun x hx => by simp [hx]).aux_lem_30607 hG ht.fld_1584
    obtain ⟨a, ha, aux_sym_10975⟩ := (h.mono fun x hx => by simp [hx]).aux_lem_30607 hG ht.inverse
    obtain ⟨χ, hχ, hχs⟩ := (h.mono fun x hx => by simp [hx]).aux_lem_4759 hG ht.eqn
    obtain ⟨l, hl, hls⟩ := h.aux_lem_426 hG (i := i) (z := t.lcInv) (by simp)
    refine ⟨⟨num, den, pc, aux_sym_1733, n, w, t.fld_462, a, χ, l⟩, ?_,
      ⟨h_step_39464, h_step_51422, h_step_38133, h_step_33987, hns, hws, hG.up ht.fld_462 (by omega), aux_sym_10975, hχs, hls⟩⟩
    cases t
    simp only [AuxNs484.ringHomDef_94, hnum, hden, hpc, hwc, hn, hw, ha, hχ, hl]

theorem AuxNs4206.AuxNs5898.aux_lem_4385 {t : AuxNs4206 s ψ φ S} (ht : t.AuxNs5898 (auxDef_12916 S) (G^[i] b))
    (hs : s.AuxNs5898 (G^[i] b)) (hψ : Nat.card ψ ≤ G^[i] b) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 40] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : AuxStruct2 R) (ρ : R →+* S), ν.aux_sym_54 ρ Z →
        ∃ t₀ : AuxNs4206 s ψ φ R, t₀.ringHomDef_94 ρ = t ∧ t₀.AuxNs5898 ν (G^[i + 5] b) := by
  obtain ⟨aux_sym_924, h_step_2853, hb⟩ := AuxNs1848.AuxNs5898.aux_lem_4385 hG ht.base hs
  obtain ⟨aux_sym_1100, hZc, hc⟩ := aux_sym_10522.AuxNs5898.aux_lem_4385 hG ht.classes hs hφ
  choose AuxNs6434 h_step_18094 hP using fun f => AuxNs484.AuxNs5898.aux_lem_4385 hG (ht.pair f)
  refine ⟨aux_sym_924 ∪ aux_sym_1100 ∪ (⋃ f, AuxNs6434 f) ∪ Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => t.part x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => t.fld_1917 x.1 x.2.1 x.2.2), ?_, fun R _ ν ρ h => ?_⟩
  · have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.card_le_lem_283 hs.branch.values
    have hx : Nat.card (φ × Fin s.β.r × Fin s.β.r) ≤ G^[i + 32] b :=
      hG.up (hG.card_le_lem_177 (hG.up hφ (by omega)) (hG.card_le_lem_177 hr hr)) (by omega)
    have hU : (⋃ f, AuxNs6434 f).encard ≤ (G^[i + 31] b : ℕ) :=
      hG.aux_le_lem_5803 (hG.i_union_le_lem_6 (hG.up hψ (by omega)) h_step_18094) (by omega)
    have h₁ := hG.aux_le_lem_98 (hG.aux_le_lem_98 h_step_2853 hZc) hU
    have h₂ := hG.aux_le_lem_98 h₁ (hG.aux_le_lem_8561 hx fun x => t.part x.1 x.2.1 x.2.2)
    exact hG.aux_le_lem_5803 (hG.aux_le_lem_98 h₂
      (hG.aux_le_lem_8561 (hG.up hx (by omega)) fun x => t.fld_1917 x.1 x.2.1 x.2.2)) (by omega)
  · obtain ⟨b₀, hb₀, h_step_51625⟩ := hb R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx))))
    obtain ⟨c₀, hc₀, h_step_41718⟩ := hc R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx))))
    choose P₀ hP₀ h_step_27846 using fun f =>
      hP f R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨f, hx⟩))))
    choose u hu hus using fun f k l =>
      h.aux_lem_426 hG (i := i) (Set.mem_union_left _ (Set.mem_union_right _ ⟨(f, k, l), rfl⟩))
    choose v aux_sym_6589 hvs using fun f k l => h.aux_lem_426 hG (i := i) (Set.mem_union_right _ ⟨(f, k, l), rfl⟩)
    refine ⟨⟨b₀, c₀, P₀, u, v⟩, ?_, ⟨h_step_51625, h_step_41718, h_step_27846, hus, hvs⟩⟩
    cases t
    simp only [AuxNs4206.ringHomDef_94, hb₀, hc₀, hP₀, hu, aux_sym_6589]

end aux_sym_5167.aux_sym_3096
