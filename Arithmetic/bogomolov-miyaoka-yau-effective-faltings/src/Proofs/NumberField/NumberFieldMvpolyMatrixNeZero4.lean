import Proofs.NumberField.NumberFieldPlaceDerivation2
import Proofs.Derivation.DerivationMvpolyMatrixLe3

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial NumberField Module Matrix Height aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270)
open Fintype (card)

namespace AuxNs3033

theorem det_ne_zero_lem_39 {K : Type} [Field K] {m s : ℕ} (B : Matrix (Fin m) (Fin s) K)
    (hB : B.rank = s) : ∃ I : Fin s → Fin m, (B.submatrix I id).det ≠ 0 := by
  obtain ⟨κ, a, -, h_step_26873, hli⟩ := exists_linearIndependent' K B.row
  have : Finite κ := hli.finite_of_isNoetherian
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    rw [← finrank_span_eq_card hli, h_step_26873, ← rank_eq_finrank_span_row, hB]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent K (B.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

theorem aeval_ne_zero_lem_27 {K ι : Type} [Field K] [CharZero K] {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial ι ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  intro h0
  apply hH
  have h1 : aeval y (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h0
  have h2 := hy.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h2, map_zero])

theorem aux_le_lem_975 (a β : ℕ) : a + 2 ^ β ≤ aux_sym_3113 a β := by
  unfold aux_sym_3113
  have h1 : a + 2 ^ β ≤ 2 ^ (a + β + 1) := by
    have ha : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ a ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ β ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega
  refine h1.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have h4 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  nlinarith

theorem aux_le_lem_6557 (hM : logDef_148) (a β : ℕ) : aux_sym_3113 a β ≤ auxDef_6511 a β :=
  (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)

theorem aux_le_lem_788 (hM : logDef_148) {a β L : ℕ} (hL : 0 < L) :
    L + 2 * aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 2 + aux_sym_4185 (auxDef_6511 a β) 4 + 3 ≤
      depth a β * L := by
  have hm : 0 < aux_sym_199 (a ^ 2 + 1) (auxDef_6511 a β) :=
    (hM.1 _ _ (auxDef_6511 a β) (auxDef_6511 a β) le_rfl le_rfl).2.2.2.2.1
  have h_step_256 : aux_sym_4185 (auxDef_6511 a β) 9 ≤ depth a β := by
    unfold depth; exact Nat.le_mul_of_pos_right _ hm
  generalize auxDef_6511 a β = A at h_step_256 ⊢
  have h1 : 1000 ≤ aux_sym_4185 A 1 := by simp [aux_sym_4185]
  have h12 : aux_sym_4185 A 1 ≤ aux_sym_4185 A 4 := aux_le_lem_2441 A (by norm_num)
  have h_step_43846 : aux_sym_4185 A 2 ≤ aux_sym_4185 A 4 := aux_le_lem_2441 A (by norm_num)
  have h_step_8262 : aux_sym_4185 A 1 ≤ aux_sym_4185 A 5 := aux_le_lem_2441 A (by norm_num)
  have h_step_34948 : aux_sym_4185 A 9 = aux_sym_4185 A 4 * aux_sym_4185 A 5 := by rw [← aux_eq_lem_10379]
  have hc : 2 * aux_sym_4185 A 1 + aux_sym_4185 A 2 + aux_sym_4185 A 4 + 4 ≤ aux_sym_4185 A 9 := by
    rw [h_step_34948]; nlinarith [Nat.mul_le_mul_left (aux_sym_4185 A 4) (h1.trans h_step_8262)]
  calc L + 2 * aux_sym_4185 A 1 + aux_sym_4185 A 2 + aux_sym_4185 A 4 + 3
      ≤ (2 * aux_sym_4185 A 1 + aux_sym_4185 A 2 + aux_sym_4185 A 4 + 4) * L := by
        nlinarith [Nat.mul_le_mul_left (2 * aux_sym_4185 A 1 + aux_sym_4185 A 2 + aux_sym_4185 A 4) hL]
    _ ≤ aux_sym_4185 A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ depth a β * L := Nat.mul_le_mul_right _ h_step_256

theorem aux_le_lem_1333 {a β L₃ D : ℕ} (ha : a ≤ L₃) (hβ : β ≤ L₃) (hD : L₃ + 2 ≤ D) :
    a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4 ≤ 2 ^ size D := by
  have hS2 : 2 ≤ size L₃ := aux_le_lem_3984 L₃
  have haS : a ≤ size L₃ := ha.trans (aux_le_lem_131 L₃)
  have h_step_13205 : β ≤ size L₃ := hβ.trans (aux_le_lem_131 L₃)
  have hlt : size L₃ < 2 ^ size L₃ := Nat.lt_two_pow_self
  have aux_sym_2784 : size (L₃ + 2) = size L₃ ^ 4 := by unfold size; rw [pow_add, pow_mul]; norm_num
  have h4 : 4 * size L₃ + 4 ≤ size D := by
    have h_step_21241 : 2 ^ 3 ≤ size L₃ ^ 3 := Nat.pow_le_pow_left hS2 3
    have hp : size L₃ ^ 4 = size L₃ ^ 3 * size L₃ := pow_succ _ _
    have : 4 * size L₃ + 4 ≤ size L₃ ^ 4 := by rw [hp]; nlinarith
    exact this.trans (aux_sym_2784 ▸ aux_sym_7553 hD)
  have aux_sym_2090 : a ≤ 2 ^ size L₃ := haS.trans hlt.le
  calc a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4
      ≤ (2 ^ size L₃) ^ 2 * 2 ^ size L₃ * (4 * 2 ^ size L₃) * 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left aux_sym_2090 2)
          (Nat.pow_le_pow_right (by norm_num) h_step_13205)) (by omega)) le_rfl
    _ = 2 ^ (4 * size L₃ + 4) := by ring
    _ ≤ 2 ^ size D := Nat.pow_le_pow_right (by norm_num) h4

theorem aux_le_lem_8524 {a n d β : ℕ} {J aux_sym_9989 Λ' Λ : ℝ} (hnd : n + d ≤ a) (aux_sym_5952 : 0 ≤ J) (h_step_2706 : 0 ≤ aux_sym_9989)
    (h_step_8977 : aux_sym_9989 ≤ J / (2 ^ (β + 3) * a ^ 2)) (h_step_46660 : Λ' = J / (2 ^ (β + 1) * a ^ 2)) (hΛ : 0 ≤ Λ)
    (h_step_2030 : (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 ≤ J) :
    (d : ℝ) * n * (aux_sym_9989 + Λ' + 2 * Λ + n) ≤ J / 2 ^ β := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hn : n = 0 := by omega
    have hd : d = 0 := by omega
    subst hn hd
    simp only [Nat.cast_zero, zero_mul]
    exact div_nonneg aux_sym_5952 (by positivity)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hP : (0 : ℝ) < 2 ^ β * a ^ 2 := by positivity
  set W := J / (2 ^ β * a ^ 2) with hW
  have h_step_30850 : 0 ≤ W := div_nonneg aux_sym_5952 hP.le
  have aux_sym_8291 : J / (2 ^ (β + 3) * a ^ 2) = W / 8 := by rw [hW, pow_add]; field_simp; ring
  have e2 : J / (2 ^ (β + 1) * a ^ 2) = W / 2 := by rw [hW, pow_add]; field_simp
  have hna : (n : ℝ) ≤ a := by exact_mod_cast (by omega : n ≤ a)
  have hda : (d : ℝ) ≤ a := by exact_mod_cast (by omega : d ≤ a)
  have h4 : 2 * Λ + a ≤ W / 4 := by
    rw [hW, div_div, le_div_iff₀ (by positivity)]
    calc (2 * Λ + a) * (2 ^ β * a ^ 2 * 4) = (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 := by ring
      _ ≤ J := h_step_2030
  have hsum : aux_sym_9989 + Λ' + 2 * Λ + n ≤ 7 / 8 * W := by rw [h_step_46660, e2]; rw [aux_sym_8291] at h_step_8977; linarith
  have h_step_1239 : 0 ≤ aux_sym_9989 + Λ' + 2 * Λ + n := by
    rw [h_step_46660, e2]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hdn : (d : ℝ) * n ≤ a ^ 2 := by
    rw [sq]; exact mul_le_mul hda hna (Nat.cast_nonneg _) ha'.le
  calc (d : ℝ) * n * (aux_sym_9989 + Λ' + 2 * Λ + n) ≤ a ^ 2 * (7 / 8 * W) :=
        mul_le_mul hdn hsum h_step_1239 (by positivity)
    _ = 7 / 8 * (J / 2 ^ β) := by rw [hW]; field_simp
    _ ≤ J / 2 ^ β := by have : 0 ≤ J / 2 ^ β := div_nonneg aux_sym_5952 (by positivity); linarith

theorem aux_le_lem_7692 {a β : ℕ} {T Q aux_sym_7812 J : ℝ} (hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4 ≤ Q)
    (hQ : Q * aux_sym_7812 ≤ J) (hl : 1 / 2 ≤ aux_sym_7812) : (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * aux_sym_7812) + a) * 4 ≤ J := by
  have h1 : 2 * (T * aux_sym_7812) + a ≤ (2 * T + 2 * a) * aux_sym_7812 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (by linarith : (0 : ℝ) ≤ 2 * aux_sym_7812 - 1)]
  have hc : 0 ≤ (a : ℝ) ^ 2 * 2 ^ β * 4 := by positivity
  calc (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * aux_sym_7812) + a) * 4 = (a ^ 2 * 2 ^ β * 4) * (2 * (T * aux_sym_7812) + a) := by
        ring
    _ ≤ (a ^ 2 * 2 ^ β * 4) * ((2 * T + 2 * a) * aux_sym_7812) := mul_le_mul_of_nonneg_left h1 hc
    _ = (a ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4) * aux_sym_7812 := by ring
    _ ≤ Q * aux_sym_7812 := mul_le_mul_of_nonneg_right hcast (by linarith)
    _ ≤ J := hQ

end AuxNs3033

open AuxNs3033 in
theorem aux_sym_5545 : AuxNs3033 := by
  intro hB hR hM hRA hRoot h_step_55255 h_step_23094 hC hSB F σ _ _ _ _ a β X L r J R x V 𝒢 c hT hD h_step_13241 hc
  have h_step_14704 : 0 < L := hD.2.2.1
  have h_step_11615 := aux_le_lem_6557 hM a β
  have h_step_36335 := aux_le_lem_975 a β
  have h_step_49909 : β < 2 ^ β := Nat.lt_two_pow_self
  have hDL := aux_le_lem_788 (a := a) (β := β) hM h_step_14704
  set A := auxDef_6511 a β with h_step_53407
  set D := depth a β * L with h_step_7547
  have hsA : 𝒢.s ≤ A := hD.1
  have h_step_42221 : A ≤ L := hD.2.1
  have hX2 : 2 ≤ X := hD.2.2.2.1
  have hX1 : 1 ≤ X := by omega
  have h_step_27709 : card σ ≤ A := by have := hT.1; omega
  obtain ⟨h_step_12722, h_step_47722⟩ := (hR ℚ 𝒢 A X L).2.2.2.2.2.2 D J hD
  obtain ⟨𝒢', ε, ξ, hsurj, hU, aux_sym_1515, aux_sym_6647, halg⟩ :=
    hRoot F σ a β A X L r R x V 𝒢 c hT h_step_11615 hsA h_step_42221 hX2 fun k => ⟨(hc k).1, (hc k).2.1⟩
  obtain ⟨E, h_step_16785, hE⟩ := h_step_55255 F σ a β X L r J 𝒢 𝒢' ε c ξ hT.1 hD h_step_13241
    (fun k => ⟨(hc k).1, by rw [(hc k).2.1]; exact (hc k).2.2⟩) hsurj hU halg
  subst aux_sym_1515
  have hR1 : 𝒢'.AuxNs1374 A X (L + aux_sym_4185 A 1) 3 := by
    refine hRA F 𝒢 𝒢' ε A X _ 3 hsurj ((h_step_47722 A _ 0 hsA (by omega) (by omega)).2.1 3 ?_)
    have := aux_le_lem_2441 A (show 3 ≤ 4 by norm_num); omega
  obtain ⟨s, e, P, aux_sym_998, AuxStruct196, hind, hrows, hrank, h_step_1720, hA1, hP⟩ :=
    h_step_23094 F σ (Fin r) 𝒢' A X (L + aux_sym_4185 A 1) (aux_sym_100 R) ξ V hR1 h_step_27709 (fun l => (hU.2 l).1) aux_sym_6647
      hT.2.2.2.2
  have hbound : ∀ i, aux_sym_388 (size (L + aux_sym_4185 A 1 + aux_sym_4185 A 2)) (aux_sym_100 R i) := fun i =>
    (hB (σ ⊕ Fin r) σ (2 ^ β) _ (aux_sym_100 R i) 0).1
      (by have := aux_le_lem_131 (L + aux_sym_4185 A 1 + aux_sym_4185 A 2); omega)
      ((hB (Option σ) (σ ⊕ Fin r) (2 ^ β) 0 (R i) 0).2.2.2.2.2.2.2.2.2.1 (hT.2.2.1 i) _)
  have hcard : card σ + r + finrank ℚ F ≤ A := by have := hT.1; have := hT.2.1; omega
  rcases hC F σ A X (L + aux_sym_4185 A 1 + aux_sym_4185 A 2) r s e (aux_sym_100 R) P (𝒢'.z.val ∘ ξ) V aux_sym_998 hcard
      (by omega) hX2 hT.2.2.2.1 hbound hT.2.2.2.2 h_step_1720 hA1 hP with
    h_step_36500 | ⟨H, h_step_8519, hHs, h_step_21811⟩ | hcomp
  · left
    obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := h_step_36500
    exact ⟨H, h_step_8519, (hB σ σ _ _ H 0).1
      (Nat.pow_le_pow_right (by norm_num) (aux_sym_7553 (by omega))) h_step_53716, h_step_21811⟩
  ·
    exfalso
    set L₃ := L + aux_sym_4185 A 1 + aux_sym_4185 A 2 + aux_sym_4185 A 4 with h_step_4187
    set aux_sym_9382 := X ^ 2 ^ size (L₃ + aux_sym_4185 A 1) with hXB
    have h_step_49186 : X ^ 2 ^ size L₃ ≤ aux_sym_9382 :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) (aux_sym_7553 (by omega)))
    have h_step_23280 : 1 ≤ X ^ 2 ^ size L₃ := Nat.one_le_pow _ _ (by omega)
    have h_step_51158 : X ≤ aux_sym_9382 := (Nat.le_self_pow (by positivity) X).trans h_step_49186
    have hy : ∀ i, 𝒢'.aux_sym_8954 aux_sym_9382 L₃ ((ξ ∘ Sum.inl ∘ e) i) := fun i =>
      𝒢'.aux_sym_8761 hX1 h_step_51158 (by omega) (hU.2 _).1
    have h_step_31842 : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
    have hf := (hR F 𝒢' A aux_sym_9382 L₃).2.2.2.1 (Fin s) (ξ ∘ Sum.inl ∘ e) H hR1.1 (by omega) (by omega)
      (by rw [Fintype.card_fin]; exact aux_le_lem_566 (by omega)) hy (aux_lem_30828 h_step_23280 h_step_49186 le_rfl hHs)
    have h_step_29834 : 𝒢'.AuxNs1374 A aux_sym_9382 (L₃ + aux_sym_4185 A 1) 0 :=
      hRA F 𝒢 𝒢' ε A aux_sym_9382 _ 0 hsurj
        ((h_step_47722 A (L₃ + aux_sym_4185 A 1) 0 hsA (by omega) (by omega)).2.2 0 (by rw [aux_eq_lem_4160]; omega))
    have aux_sym_10642 : 𝒢'.z.val (aeval (ξ ∘ Sum.inl ∘ e) H) = 0 := by
      rw [(aux_sym_10227 𝒢'.z _ (fun i => (hy i).1) H).2]; exact h_step_21811
    exact ((hR F 𝒢' A aux_sym_9382 (L₃ + aux_sym_4185 A 1)).2.2.2.2.1 _ h_step_29834 hf).1 (aeval_ne_zero_lem_27 hind h_step_8519) aux_sym_10642
  ·
    right
    have h_step_29946 : (E * AuxStruct196).rank = s := by
      rw [rank_mul_eq_right_of_isUnit_det E AuxStruct196 (isUnit_iff_ne_zero.mpr h_step_16785), hrank]
    obtain ⟨I, hI⟩ := det_ne_zero_lem_39 (E * AuxStruct196) h_step_29946
    obtain ⟨N, aux_sym_6804, h_step_25275, h_step_52772⟩ := hE s I
    have hCA : E.submatrix I id * 𝒢'.aux_sym_6674 𝒢'.D ξ = (E * AuxStruct196).submatrix I id * aux_sym_998 := by
      rw [hrows, ← Matrix.mul_assoc]
      congr 1
    rw [hCA] at h_step_52772
    have h_step_46413 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
    have h_step_19400 : 1 / 2 ≤ Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
      have := Real.log_two_gt_d9
      linarith
    have h_step_35628 : 0 ≤ J := le_trans (by positivity) h_step_12722
    have aux_sym_1276 := aux_le_lem_1333 (a := a) (β := β) (L₃ := L + aux_sym_4185 A 1 + aux_sym_4185 A 2 + aux_sym_4185 A 4) (D := D)
      (by omega) (by omega) (by omega)
    have hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * 2 ^ size (L + aux_sym_4185 A 1 + aux_sym_4185 A 2 + aux_sym_4185 A 4) + 2 * a) * 4
        ≤ ((2 ^ size D : ℕ) : ℝ) := by exact_mod_cast aux_sym_1276
    have h_step_2030 := aux_le_lem_7692 (a := a) (β := β) hcast h_step_12722 h_step_19400
    unfold auxDef_4412
    intro a' b' ha' hb'
    refine (hSB F σ (Fin r) s N (2 ^ size (L + aux_sym_4185 A 1 + aux_sym_4185 A 2 + aux_sym_4185 A 4) * Real.log X)
      (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) V aux_sym_998 ((E * AuxStruct196).submatrix I id) aux_sym_6804
      (mul_nonneg (pow_nonneg zero_le_two _) h_step_46413)
      (div_nonneg h_step_35628 (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _))) h_step_1720 hI hcomp h_step_52772
      a' b' ha' hb').trans ?_
    gcongr
    exact aux_le_lem_8524 (by have := hT.1; omega) h_step_35628 (Real.log_natCast_nonneg N) h_step_25275 rfl
      (mul_nonneg (pow_nonneg zero_le_two _) h_step_46413) h_step_2030

end aux_sym_5167.V.AuxNs1303
