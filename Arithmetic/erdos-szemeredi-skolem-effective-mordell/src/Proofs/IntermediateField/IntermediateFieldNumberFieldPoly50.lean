module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly49
public import Proofs.NumberField.NumberFieldPolyRingHomLe2
public import Proofs.NumberField.NumberFieldPolyFinsetEq

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} {C : AuxNs3311 la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}

private theorem aux_lem_31578 (c : s.σ.Γ) : AuxNs5820 s.σ.auxDef_1669 (C.G c) := by
  have e : (C.G c).natDegree = s.σ.auxDef_1669 := (C.aux_sym_4741 c).poly_eq_lem_2 s.σ.two_le
  refine ⟨?_, e.le⟩
  rw [← e]
  exact (C.aux_sym_4741 c).aux_lem_11925.monic.coeff_natDegree

variable (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (h : C.AuxNs193 J b)
include hG hs h

omit hs in
private theorem AuxNs193.aux_lem_7841 (η : s.auxDef_1933) :
    ∃ L : AuxNs3029 Empty X.F, L.AuxNs5898 (auxDef_6454 X.F J) (G^[2] b) ∧ L.AuxNs1637 s.σ.auxDef_1669 (s.auxDef_922 η) ∧
      AuxNs2547 (C.aux_sym_10431 (s.auxDef_10157 η)) (C.aux_sym_2797 (s.auxDef_10157 η)) L.G ∧
      (C.aux_sym_288 η).T = L.aux_sym_271 (C.aux_sym_10431 (s.auxDef_10157 η)) := by
  rcases η with c | v
  · refine ⟨⟨C.G c, Polynomial.X, 0, 1, 1, 1, Empty.elim, Empty.elim⟩, ⟨hG.aux_sym_224 2 (h.aux_sym_4716 c),
      (auxDef_6454 X.F J).aux_le_lem_6656 hG (i := 1), (auxDef_6454 X.F J).aux_le_lem_111 hG, (auxDef_6454 X.F J).aux_sym_95 hG,
      (auxDef_6454 X.F J).aux_sym_95 hG, (auxDef_6454 X.F J).aux_decl_80.aux_sym_95 hG, fun c => c.elim, fun c => c.elim⟩,
      ⟨aux_lem_31578 c, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩, (C.aux_sym_4741 c).aux_lem_11925, ?_⟩
    simp [AuxNs3029.aux_sym_271, AuxNs3029.aux_sym_4650, AuxNs3311.aux_sym_288, AuxNs3311.auxDef_5747, AuxNs1294.auxDef_10157]
  · have aux_sym_8036 : C.a v.1.2.2 - C.a v.1.2.1 ≠ 0 := sub_ne_zero.2 (C.injective.ne (Ne.symm v.2.1))
    have aux_sym_6589 : ∀ a, (auxDef_6454 X.F J).size (C.a a) ≤ G^[0] b := h.value
    have hr : (auxDef_6454 X.F J).size (C.a v.1.2.2 - C.a v.1.2.1) ≤ G^[1] b :=
      (auxDef_6454 X.F J).aux_lem_490 hG (aux_sym_6589 _) (aux_sym_6589 _)
    refine ⟨⟨C.G s.σ.aux_decl_918, C.π, C.a v.1.2.1, C.a v.1.2.2 - C.a v.1.2.1, (C.a v.1.2.2 - C.a v.1.2.1)⁻¹, 1,
      Empty.elim, Empty.elim⟩, ⟨hG.aux_sym_224 2 (h.aux_sym_4716 _), hG.aux_sym_224 2 h.poly, hG.aux_sym_224 2 (h.value _),
      hG.up hr (by norm_num), ?_, (auxDef_6454 X.F J).aux_decl_80.aux_sym_95 hG, fun c => c.elim, fun c => c.elim⟩,
      ⟨aux_lem_31578 _, C.monic, mul_inv_cancel₀ aux_sym_8036⟩, (C.aux_sym_4741 _).aux_lem_11925, ?_⟩
    · show (auxDef_6454 X.F J).size (C.a v.1.2.2 - C.a v.1.2.1)⁻¹ ≤ _
      rw [aux_eq_lem_3499]
      exact hG.up hr (by norm_num)
    · simp [AuxNs3029.aux_sym_271, AuxNs3029.aux_sym_4650, AuxNs3311.aux_sym_288, AuxNs3311.auxDef_5747, AuxNs1294.auxDef_10157,
        div_eq_inv_mul]

omit hs in
theorem AuxNs193.aux_le_lem_9150 (η : s.auxDef_1933) {u : X.K} (hu : C.auxDef_11353 J (s.auxDef_10157 η) b u)
    (hreg : (C.aux_sym_288 η).AuxNs19 u) : (auxDef_6454 X.F J).aux_decl_80.size ((C.aux_sym_288 η).polyTraceDef u) ≤ aux_sym_1727 G b := by
  obtain ⟨L, hL, h_step_45126, hxy, hT⟩ := AuxNs193.aux_lem_7841 hG h η
  have hn : 0 < s.σ.auxDef_1669 := by
    have := s.σ.two_le
    unfold AuxNs38.auxDef_1669
    omega
  have hm : 0 < s.auxDef_922 η := by cases η <;> simp [AuxNs1294.auxDef_922, s.β.d_pos]
  exact hG.aux_le_lem_498 (n := 2 + 120) (by norm_num)
    (AuxNs3029.AuxNs5898.aux_le_lem_9150 hG hL hn hm h_step_45126 hxy hT (AuxNs4991.mono hu (hG.aux_sym_224 2 le_rfl)) hreg)

omit hs in
theorem AuxNs193.prod_le_of_card_lem (η : s.auxDef_1933) {κ : Type} [Fintype κ] (hκ : Nat.card κ ≤ b) {u : κ → X.K}
    (hu : ∀ a, C.auxDef_11353 J (s.auxDef_10157 η) b (u a)) (hreg : ∀ a, (C.aux_sym_288 η).AuxNs19 (u a)) {γ : κ → ℕ}
    (hγ : ∀ a, γ a ≤ b) : (auxDef_6454 X.F J).aux_decl_80.size ((C.aux_sym_288 η).polyTraceDef (∏ a, u a ^ γ a)) ≤ aux_sym_1727^[2] G b := by
  have hH := hG.aux_sym_9103 1
  have hu1 : ∀ a, C.auxDef_11353 J (s.auxDef_10157 η) ((aux_sym_1727^[1] G)^[1] b) (u a ^ γ a) :=
    fun a => AuxNs4991.pow hH (i := 0) (hu a) (hγ a)
  have hp : C.auxDef_11353 J (s.auxDef_10157 η) ((aux_sym_1727^[1] G)^[2] b) (∏ a, u a ^ γ a) :=
    AuxNs4991.aux_decl_100 hH (i := 1) (hH.finset_card_le_lem_81 (hH.aux_sym_224 1 hκ)) fun a _ => hu1 a
  have h_step_30317 : (C.aux_sym_288 η).AuxNs19 (∏ a, u a ^ γ a) := IsIntegral.prod _ fun a _ => (hreg a).pow _
  exact hG.aux_le_lem_2422 (k := 1) (n := 3) (by norm_num) (hG.aux_le_lem_10429 (k := 1) (l := 1) (i := 2) le_rfl
    (AuxNs193.aux_le_lem_9150 hG (h.mono (hH.aux_sym_224 2 le_rfl)) η hp h_step_30317))

theorem AuxNs193.aux_le_lem_9891 (η : s.auxDef_1933) {u : X.K} (hu : C.auxDef_11353 J (s.auxDef_10157 η) b u)
    (hreg : (C.aux_sym_288 η).AuxNs19 u) : (auxDef_6454 X.F J).aux_sym_3472.size ((C.aux_sym_288 η).polyFinsetCoeffDef u) ≤ aux_sym_1727^[2] G b := by
  have hH := hG.aux_sym_9103 1
  have aux_sym_8921 : (C.aux_sym_288 η).aux_sym_327 = s.σ.auxDef_1669 * s.auxDef_922 η := C.finrank_eq_lem_73 η
  have hD : (C.aux_sym_288 η).aux_sym_327 ≤ (aux_sym_1727^[1] G)^[4] b := by
    rw [aux_sym_8921]
    exact hH.aux_sym_351 (hs.model.aux_le_lem_3215 hH (i := 0)) (hH.up (hs.aux_lem_12650 hH (i := 0) η) (by norm_num))
  have aux_sym_6778 : ∀ j < (C.aux_sym_288 η).aux_sym_327,
      (auxDef_6454 X.F J).aux_decl_80.size ((C.aux_sym_288 η).polyTraceDef (u ^ (j + 1))) ≤ (aux_sym_1727^[1] G)^[6] b := by
    intro j hj
    have hp : C.auxDef_11353 J (s.auxDef_10157 η) ((aux_sym_1727^[1] G)^[5] b) (u ^ (j + 1)) :=
      AuxNs4991.pow hH (i := 4) (AuxNs4991.mono hu (hH.aux_sym_224 4 le_rfl)) (le_trans (by omega) hD)
    exact hG.aux_le_lem_10429 (k := 1) (l := 1) (i := 5) le_rfl
      (AuxNs193.aux_le_lem_9150 hG (h.mono (hH.aux_sym_224 5 le_rfl)) η hp (hreg.pow _))
  exact hG.aux_le_lem_2422 (k := 1) (n := 7) (by norm_num) (hG.aux_le_lem_10429 (k := 1) (l := 1) (i := 6) le_rfl
    (Frame.AuxNs19.aux_le_lem_9891 hG hreg (hD.trans (hH.up le_rfl (by norm_num))) aux_sym_6778))

end AuxNs3311

end aux_sym_5167.aux_sym_3096
