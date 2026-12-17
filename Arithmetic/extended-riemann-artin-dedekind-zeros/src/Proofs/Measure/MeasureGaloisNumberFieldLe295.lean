module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.Measure.MeasureGaloisNumberField21
public import Proofs.General.LogLe48
public import Proofs.Measure.MeasureGaloisNumberField182
public import Proofs.General.LogLe70

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem dist_le_of_card_lem {aux_sym_7801 : AuxStruct286} (hω : aux_sym_7801.ω = sc.ω) (hlo : aux_sym_7801.lo = sc.lo) (hY : aux_sym_7801.Y = sc.Y) {m q : ℕ}
    [NeZero q] (hm : aux_sym_7801.n ≤ m) (he : aux_sym_7801.e ≤ sc.e / sc.T ^ 2)
    (hd : (Fintype.card w.D : ℝ) ≤ aux_sym_7801.τ * sc.lo) {a : aux_sym_4209 L}
    (J : w.AuxNs3532 aux_sym_7801 q a) (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    dist (w.aux_sym_8035 J X) (R.aux_sym_3555 a q X) ≤ sc.e * sc.T ^ 2 := by
  classical
  have h_step_11548 := MeasureGaloisNs181.aux_le_lem_141 ha
  obtain ⟨g, h_step_5876, -, -⟩ := ha.2.2
  have h_step_45000 : w.aux_sym_9065 ^ 10 ≤ sc.T := h_step_5876.2.2.2
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have hc1 : (1 : ℝ) ≤ w.aux_sym_9065 := aux_sym_1538.trans hdc
  have h_step_14040 : w.aux_sym_9065 ≤ sc.T := (le_self_pow₀ hc1 (by norm_num)).trans h_step_45000
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have hep := sc.aux_sym_1729
  have h_step_14050 := sc.aux_sym_2272
  have he0 := aux_sym_7801.aux_sym_1729
  have aux_sym_4786 := aux_sym_7801.aux_sym_5686
  have h_step_38969 := aux_sym_7801.aux_sym_10381
  have h_step_4833 := aux_sym_7801.aux_sym_2272
  have h_step_41466 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := h_step_14050.trans (by rw [div_le_one h_step_41466]; linarith)
  have h_step_43004 : aux_sym_7801.e ≤ 1 := h_step_4833.trans (by rw [div_le_one (by linarith)]; linarith)
  have aux_sym_4691 : ∀ τ : L ≃ₐ[ℚ] L, ∃ ζ : w.AuxStruct96 sc.ω τ q aux_sym_7801.n (a τ) aux_sym_7801.G aux_sym_7801.G aux_sym_7801.e aux_sym_7801.τ aux_sym_7801.e,
      ζ.Y = (J τ).Y := by
    intro τ
    rw [← hω]
    exact ⟨(J τ).toAuxStruct96, rfl⟩
  choose ζ hζ using aux_sym_4691
  have aux_sym_2202 : w.aux_sym_8035 J X = aux_sym_4518 Finset.univ fun τ => (ζ τ).Y X := by
    simp only [aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_8035, hζ]
  rw [aux_sym_2202]
  obtain ⟨M, h_step_20107⟩ : ∃ M : ℝ, M = max (aux_sym_7801.G / aux_sym_7801.e) (sc.G / sc.e) := ⟨_, rfl⟩
  have h_step_7816 : aux_sym_7801.G / aux_sym_7801.e ≤ M := h_step_20107 ▸ le_max_left _ _
  have hM₁ : sc.G / sc.e ≤ M := h_step_20107 ▸ le_max_right _ _
  have h_step_21063 : aux_sym_7801.G ≤ aux_sym_7801.G / aux_sym_7801.e := le_div_self (by linarith) he0 h_step_43004
  have h_step_23409 : sc.G ≤ sc.G / sc.e := le_div_self (by linarith) hep he1
  have h_step_1391 : 100 ≤ M := by linarith
  have hΛ : M ^ 20 ≤ sc.ω.Λ := by
    rcases le_total (aux_sym_7801.G / aux_sym_7801.e) (sc.G / sc.e) with h | h
    · rw [h_step_20107, max_eq_right h]; exact sc.fld_1990
    · rw [h_step_20107, max_eq_left h, ← hω]; exact aux_sym_7801.fld_1990
  have h_step_45015 : 1 ≤ aux_sym_7801.e * M ^ 3 := by
    have h1 : 1 ≤ M := by linarith
    have h2 : M ≤ M ^ 3 := le_self_pow₀ h1 (by norm_num)
    have h3 : aux_sym_7801.e * (aux_sym_7801.G / aux_sym_7801.e) = aux_sym_7801.G := by field_simp
    have h4 : aux_sym_7801.e * M ≤ aux_sym_7801.e * M ^ 3 := mul_le_mul_of_nonneg_left h2 he0.le
    have h5 : aux_sym_7801.e * (aux_sym_7801.G / aux_sym_7801.e) ≤ aux_sym_7801.e * M := mul_le_mul_of_nonneg_left h_step_7816 he0.le
    linarith
  have h_step_29685 : 1 ≤ sc.e * M := by
    have h5 : sc.e * (sc.G / sc.e) ≤ sc.e * M := mul_le_mul_of_nonneg_left hM₁ hep.le
    have h3 : sc.e * (sc.G / sc.e) = sc.G := by field_simp
    linarith
  have hcM : w.aux_sym_9065 ≤ M := by linarith
  have h_step_30666 : aux_sym_7801.G ≤ M := by linarith
  have h_step_6722 : sc.G ≤ M := by linarith
  obtain ⟨h_step_23900, h_step_42910⟩ := LogNs16.le_of_log_lem_20 (aux_sym_6930 := aux_sym_7801.G) (aux_sym_9057 := aux_sym_7801.G) (e₁ := aux_sym_7801.e) (e := sc.e) (G := sc.G)
    aux_sym_1538 hdc hcM (by linarith) h_step_30666 (by linarith) h_step_30666 he0 h_step_43004 h_step_45015 hep he1 h_step_29685 (by linarith) h_step_6722 h_step_1391 hΛ
    rfl rfl rfl
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans h_step_14040
  have hde : (Fintype.card w.D : ℝ) * aux_sym_7801.e ≤ sc.e / sc.T := by
    calc (Fintype.card w.D : ℝ) * aux_sym_7801.e ≤ sc.T * (sc.e / sc.T ^ 2) := mul_le_mul h_step_53920 he he0.le h_step_41466.le
      _ = sc.e / sc.T := by field_simp
  have h_step_4578 : sc.e / sc.T ≤ sc.e / 100 := div_le_div_of_nonneg_left hep.le (by norm_num) hT
  have hε : (Fintype.card w.D : ℝ) * aux_sym_7801.e ≤ 1 / 20 := by linarith
  have hτ : (Fintype.card w.D : ℝ) / sc.lo ≤ aux_sym_7801.τ := by
    rw [div_le_iff₀ (by linarith)]; exact hd
  have h_step_20283 := MeasureGaloisNs181.dist_finset_le_of_alg_hom_lem_4 R hc ha hq hm hX (fun τ => (ζ τ).Y X)
    (fun τ => ((ζ τ).aux_sym_3123 X hX).aux_sym_181) (fun τ => (ζ τ).approx X hX) (fun τ => (ζ τ).names X hX)
    (fun τ => (J τ).aux_sym_3831) (by linarith) (by linarith) he0 h_step_43004 he0.le he0.le hε hτ rfl rfl rfl h_step_23900 h_step_42910
  have aux_sym_10464 : (14 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have h_step_26251 := mul_le_mul_of_nonneg_left aux_sym_10464 hep.le
  linarith

theorem dist_finset_le_of_alg_hom_lem_3 {m q n : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q)
    (hn : n ≤ m) {aux_sym_6930 aux_sym_9057 e₁ τ₁ ε₁ : ℝ} (J : ∀ τ : L ≃ₐ[ℚ] L, w.AuxStruct96 sc.ω τ q n (a τ) aux_sym_6930 aux_sym_9057 e₁ τ₁ ε₁)
    (hst : ∀ τ, AuxNs5949 n (a τ)) (he₁ : e₁ ≤ 1)
    (hR : aux_sym_6930 ≤ sc.G) (h_step_16121 : aux_sym_9057 ≤ sc.G) (hε : ε₁ ≤ 1 / (20 * Fintype.card w.D)) {X : aux_sym_1797 → aux_sym_8728 w.D q}
    (hX : AuxNs2909 X)
    (h_step_24901 : ∀ P ∈ sc.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs4512 P n τ₁ E (w.algHomDef_175 τ X)) :
    dist (aux_sym_4518 Finset.univ fun τ => (J τ).Y X) (R.aux_sym_3555 a q X) ≤
      Fintype.card w.D * (1000 * e₁ + 1000 * aux_sym_2300 (2 * τ₁) sc.T) + sc.e * sc.T ^ 2 := by
  classical
  have h_step_11548 := MeasureGaloisNs181.aux_le_lem_141 ha
  have h_step_3369 := MeasureGaloisNs181.card_le_lem_92 hc ha
  obtain ⟨g, h_step_5876, -, h_step_23016⟩ := ha.2.2
  have h_step_45000 : w.aux_sym_9065 ^ 10 ≤ sc.T := h_step_5876.2.2.2
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := by linarith
  have h_step_55943 : (Fintype.card w.D : ℝ) ≠ 0 := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have hc1 : (1 : ℝ) ≤ w.aux_sym_9065 := aux_sym_1538.trans hdc
  have h_step_14040 : w.aux_sym_9065 ≤ sc.T := (le_self_pow₀ hc1 (by norm_num)).trans h_step_45000
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have hep := sc.aux_sym_1729
  have h_step_14050 := sc.aux_sym_2272
  have h_step_41466 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := h_step_14050.trans (by rw [div_le_one h_step_41466]; linarith)
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans h_step_14040
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.aux_sym_7409]; norm_num : ∑ P ∈ sc.ω.S, sc.ω.w P ≠ 0)
  have h_step_31128 : 0 ≤ τ₁ := by
    obtain ⟨E, hE⟩ := h_step_24901 P₀ hP₀ 1
    exact le_trans (by exact MeasureTheory.measureReal_nonneg) hE.2
  have he0 : 0 ≤ e₁ := by
    by_contra h
    push_neg at h
    obtain ⟨y, -, hy⟩ := (J 1).approx X hX
    linarith [dist_nonneg (x := y) (y := (J 1).Y X)]
  have aux_sym_9278 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_11900 : 0 < sc.e / sc.T ^ 3 := by positivity
  have h_step_8814 : sc.e / sc.T ^ 3 ≤ sc.e / sc.T := div_le_div_of_nonneg_left hep.le h_step_41466 aux_sym_9278
  have h_step_29709 : sc.e / sc.T ≤ 1 / 100 := by
    rw [div_le_iff₀ h_step_41466]; linarith only [he1, hT]
  obtain ⟨eA, h_step_17647⟩ : ∃ eA : ℝ, eA = max e₁ (sc.e / sc.T ^ 3) := ⟨_, rfl⟩
  have h_step_21245 : 0 < eA := h_step_17647 ▸ lt_max_of_lt_right h_step_11900
  have h_step_38329 : eA ≤ 1 := h_step_17647 ▸ max_le he₁ (by linarith)
  have h_step_29342 : e₁ ≤ eA := h_step_17647 ▸ le_max_left _ _
  have h_step_30370 : sc.e / sc.T ^ 3 ≤ eA := h_step_17647 ▸ le_max_right _ _
  have h_step_56199 : eA ≤ e₁ + sc.e / sc.T ^ 3 := h_step_17647 ▸ max_le (by linarith) (by linarith)
  have h_step_47987 : (Fintype.card w.D : ℝ) * max ε₁ 0 ≤ 1 / 20 := by
    rcases le_total ε₁ 0 with h | h
    · rw [max_eq_right h]; norm_num
    · rw [max_eq_left h]
      have h2 := mul_le_mul_of_nonneg_left hε aux_sym_6653
      have h3 : (Fintype.card w.D : ℝ) * (1 / (20 * Fintype.card w.D)) = 1 / 20 := by
        field_simp
      linarith
  have hu0 : 0 ≤ sc.e / sc.T := by positivity
  have h_step_14865 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hu0 h_step_29709 4
  have hu2 : (sc.e / sc.T) ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hu0 h_step_29709 2
  have h_step_26612 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (sc.e / sc.T) ^ 4 → aux_sym_2300 x sc.T ≤ 3 * (sc.e / sc.T) := by
    intro x hx0 hx
    refine aux_sym_9833.aux_le_lem_1205 hx0 hu0 (by linarith) hx
      (aux_sym_9833.aux_le_lem_844 hx0 h_step_41466.le ?_)
    have key : (sc.e / sc.T) ^ 4 * sc.T ^ 2 = (sc.e / sc.T) ^ 2 * sc.e ^ 2 := by
      field_simp
    have aux_sym_5187 : sc.e ^ 2 ≤ 1 := pow_le_one₀ hep.le he1
    have h1 := mul_le_mul_of_nonneg_right hx (sq_nonneg sc.T)
    calc x * sc.T ^ 2 ≤ 2 * (sc.e / sc.T) ^ 4 * sc.T ^ 2 := h1
      _ = 2 * ((sc.e / sc.T) ^ 2 * sc.e ^ 2) := by rw [mul_assoc, key]
      _ ≤ 2 * ((1 / 100) ^ 2 * 1) := by gcongr
      _ ≤ 1 := by norm_num
  have h_step_54627 : 0 < sc.lo := by linarith
  obtain ⟨τ', aux_sym_2971, hτ', h_step_4699, heN, hnm⟩ : ∃ τ' aux_sym_2971 : ℝ, (Fintype.card w.D : ℝ) / sc.lo ≤ τ' ∧ 0 ≤ aux_sym_2971 ∧
      aux_sym_2971 ≤ eA + 12 * (sc.e / sc.T) ∧
      ∀ τ, w.AuxNs5963 sc.ω n (a τ) τ X ((J τ).Y X) aux_sym_2971 τ' (max ε₁ 0) := by
    rcases le_or_gt ((Fintype.card w.D : ℝ) / sc.lo) τ₁ with hA | hB
    · have hnA : ∀ τ, w.AuxNs5963 sc.ω n (a τ) τ X ((J τ).Y X) eA τ₁ (max ε₁ 0) := fun τ =>
        aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs5963.mono w ((J τ).names X hX) h_step_29342 le_rfl (le_max_left _ _)
      exact ⟨τ₁, eA, hA, h_step_21245.le, by linarith, hnA⟩
    · have h_step_27451 : 0 ≤ (Fintype.card w.D : ℝ) / sc.lo := by positivity
      have h_step_13443 := sc.fld_2523
      have hx0 : 0 ≤ τ₁ + (Fintype.card w.D : ℝ) / sc.lo :=    by linarith
      have hx : τ₁ + (Fintype.card w.D : ℝ) / sc.lo ≤ 2 * (sc.e / sc.T) ^ 4 := by linarith
      have hf := h_step_26612 _ hx0 hx
      have aux_sym_706 : 0 ≤ aux_sym_2300 (τ₁ + (Fintype.card w.D : ℝ) / sc.lo) sc.T := by unfold aux_sym_2300; positivity
      have hs : τ₁ + (Fintype.card w.D : ℝ) / sc.lo ≤ 1 / 2    := by linarith
      have h_step_30236 : ∀ P ∈ sc.ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := by
        intro P hP
        have h_step_43370 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
        have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
        have hl := Real.log_le_log (by linarith) h_step_43370
        have h_step_17229 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
        have hnn : (n : ℝ) ≤ sc.n := by exact_mod_cast hn.trans ha.2.1
        have hnl := sc.log_fld_46
        linarith only [mul_le_mul_of_nonneg_right hnn h_step_17229,
          mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) sc.n), hnl]
      refine ⟨(Fintype.card w.D : ℝ) / sc.lo,
        eA + 4 * aux_sym_2300 (τ₁ + (Fintype.card w.D : ℝ) / sc.lo) sc.T, le_rfl, by positivity,
        by linarith only [hf],
        fun τ => ?_⟩
      have hW := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs5963.aux_sym_1710 w (hst τ) (h_step_23016 τ).2.2 ((J τ).names X hX) (fun P hP => h_step_24901 P hP τ) h_step_30236 hs
      exact aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs5963.mono w hW (by linarith) le_rfl (le_max_left _ _)
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨M, h_step_20107⟩ : ∃ M : ℝ, M = sc.G / sc.e := ⟨_, rfl⟩
  have h_step_23409 : sc.G ≤ M := h_step_20107 ▸ le_div_self (by linarith) hep he1
  have h_step_1391 : 100 ≤ M := by linarith
  have hΛ : M ^ 20 ≤ sc.ω.Λ := h_step_20107 ▸ sc.fld_1990
  have h_step_29685 : 1 ≤ sc.e * M := by
    have h3 : sc.e * (sc.G / sc.e) = sc.G := by field_simp
    rw [h_step_20107, h3]; exact aux_sym_4939
  have h_step_20189 : 1 ≤ eA * M ^ 3 := by
    have h_step_26114 : sc.T / sc.e ≤ M := h_step_20107 ▸ div_le_div_of_nonneg_right h_step_41943 hep.le
    have h1 : (sc.T / sc.e) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) h_step_26114 3
    have h2 : sc.e / sc.T ^ 3 * (sc.T / sc.e) ^ 3 = 1 / sc.e ^ 2 := by
      field_simp
    have h3 : 1 ≤ 1 / sc.e ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := pow_le_one₀ (n := 2) hep.le he1
      linarith only [this]
    calc (1 : ℝ) ≤ sc.e / sc.T ^ 3 * (sc.T / sc.e) ^ 3 := by rw [h2]; exact h3
      _ ≤ sc.e / sc.T ^ 3 * M ^ 3 := mul_le_mul_of_nonneg_left h1 h_step_11900.le
      _ ≤ eA * M ^ 3 := mul_le_mul_of_nonneg_right h_step_30370 (by positivity)
  have hcM : w.aux_sym_9065 ≤ M := by linarith
  obtain ⟨h_step_23900, h_step_42910⟩ := LogNs16.le_of_log_lem_20 (aux_sym_6930 := sc.G) (aux_sym_9057 := sc.G) (e₁ := eA) (e := sc.e) (G := sc.G)
    aux_sym_1538 hdc hcM aux_sym_4939 h_step_23409 (by linarith) h_step_23409 h_step_21245 h_step_38329 h_step_20189 hep he1 h_step_29685 (by linarith) h_step_23409 h_step_1391 hΛ
    rfl rfl rfl
  have h_step_20283 := MeasureGaloisNs181.dist_finset_le_of_alg_hom_lem_4 R hc ha hq hn hX (fun τ => (J τ).Y X)
    (fun τ => ((J τ).aux_sym_3123 X hX).aux_sym_181) (fun τ => aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_49.mono w ((J τ).approx X hX) hR h_step_16121 h_step_29342) hnm
    hst aux_sym_4939 (by linarith) h_step_21245 h_step_38329 h_step_4699 (le_max_right _ _) h_step_47987 hτ' rfl rfl rfl h_step_23900 h_step_42910
  have h1 : (Fintype.card w.D : ℝ) * eA ≤ (Fintype.card w.D : ℝ) * e₁ +
      (Fintype.card w.D : ℝ) * (sc.e / sc.T ^ 3) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_step_56199 aux_sym_6653
  have h2 : (Fintype.card w.D : ℝ) * aux_sym_2971 ≤ (Fintype.card w.D : ℝ) * eA +
      12 * ((Fintype.card w.D : ℝ) * (sc.e / sc.T)) := by
    have := mul_le_mul_of_nonneg_left heN aux_sym_6653
    linarith
  have h_step_11983 : (Fintype.card w.D : ℝ) * (sc.e / sc.T) ≤ sc.e := by
    calc (Fintype.card w.D : ℝ) * (sc.e / sc.T) ≤ sc.T * (sc.e / sc.T) :=
          mul_le_mul_of_nonneg_right h_step_53920 hu0
      _ = sc.e := by field_simp
  have h_step_26858 : (Fintype.card w.D : ℝ) * (sc.e / sc.T ^ 3) ≤ sc.e :=
    (mul_le_mul_of_nonneg_left h_step_8814 aux_sym_6653).trans h_step_11983
  have aux_sym_875 : 0 ≤ (Fintype.card w.D : ℝ) * (1000 * aux_sym_2300 (2 * τ₁) sc.T) := by
    unfold aux_sym_2300; positivity
  have h_step_50280 : 0 ≤ (Fintype.card w.D : ℝ) * e₁ := mul_nonneg aux_sym_6653 he0
  have aux_sym_10464 : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith only [hT]
  have h_step_26251 := mul_le_mul_of_nonneg_left aux_sym_10464 hep.le
  have aux_sym_4200 : (Fintype.card w.D : ℝ) * (1000 * e₁ + 1000 * aux_sym_2300 (2 * τ₁) sc.T) =
      1000 * ((Fintype.card w.D : ℝ) * e₁) + (Fintype.card w.D : ℝ) * (1000 * aux_sym_2300 (2 * τ₁) sc.T) := by
    ring
  rw [aux_sym_4200]
  linarith

end aux_sym_10207.AuxNs205
