module

public import Proofs.Measure.MeasureGaloisNumberField154
public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Measure.MeasureGaloisNumberFieldLe226
public import Proofs.Measure.MeasureGaloisNumberFieldMem2
public import Proofs.Measure.MeasureGaloisNumberFieldEq60
public import Proofs.Measure.MeasurableMeasureGaloisEq2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4432
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]



open Classical in
def algHomDef_159 (E : AuxNs3964 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : AuxNs4072 L :=
  fun τ j k => if (τ, j) = V then 0 else E.algHomDef_114 σ r τ j k

open Classical in
def aux_sym_6842 (E : AuxNs3964 L) (F : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : AuxNs2220 L :=
  fun τ j => if j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) ∧ (τ, j) ≠ V then F else 0

theorem le_of_alg_hom_lem_58 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → AuxNs2220 L} {n m F : ℕ} {Λ : ℝ}
    {q : ℕ} [NeZero q] {a : ι} {τ : L ≃ₐ[ℚ] L} {i : ℕ} (hI : E.AlgHomStruct2 f n m F Λ) (aux_sym_8343 : f a τ i ≠ 0)
    (hq : aux_sym_7570 E.w E.sc m q) :
    E.aux_sym_8338 (E.algHomDef_114 (E.algHomDef_215 (sumDef_185 f)) F) =
        E.aux_sym_8338 (E.algHomDef_224 (E.algHomDef_215 (sumDef_185 f) (E.auxDef_12773 (τ, i))) F (E.auxDef_12773 (τ, i))) +
          E.aux_sym_8338 (algHomDef_159 E (E.algHomDef_215 (sumDef_185 f)) F (E.auxDef_12773 (τ, i))) ∧
      E.AuxNs2627 m (E.aux_sym_8338 (E.algHomDef_224 (E.algHomDef_215 (sumDef_185 f) (E.auxDef_12773 (τ, i))) F (E.auxDef_12773 (τ, i)))) q ∧
      E.AuxNs2627 m (E.aux_sym_8338 (algHomDef_159 E (E.algHomDef_215 (sumDef_185 f)) F (E.auxDef_12773 (τ, i)))) q ∧
      E.AuxNs2627 m (E.aux_sym_8338 (E.algHomDef_114 (E.algHomDef_215 (sumDef_185 f)) F)) q ∧
      E.AuxNs2627 m (E.aux_sym_205 (aux_sym_7240 τ i (f a τ i))) q ∧
      (∀ τ' j μ, E.aux_sym_8338 (E.algHomDef_224 (E.algHomDef_215 (sumDef_185 f) (E.auxDef_12773 (τ, i))) F (E.auxDef_12773 (τ, i))) τ' j μ ≤
        E.aux_sym_205 (aux_sym_7240 (E.auxDef_12773 (τ, i)).1 (E.auxDef_12773 (τ, i)).2 F) τ' j μ) ∧
      (∀ τ' j μ, E.aux_sym_8338 (algHomDef_159 E (E.algHomDef_215 (sumDef_185 f)) F (E.auxDef_12773 (τ, i))) τ' j μ ≤
        E.aux_sym_205 (aux_sym_6842 E F (E.auxDef_12773 (τ, i))) τ' j μ) ∧
      (∀ τ' j, aux_sym_7240 (E.auxDef_12773 (τ, i)).1 (E.auxDef_12773 (τ, i)).2 F τ' j ≤ m) ∧
      (∀ τ' j, aux_sym_6842 E F (E.auxDef_12773 (τ, i)) τ' j ≤ m) ∧
      E.algHomDef_125 (aux_sym_7240 (E.auxDef_12773 (τ, i)).1 (E.auxDef_12773 (τ, i)).2 F) (aux_sym_6842 E F (E.auxDef_12773 (τ, i))) ∧
      ((E.aux_sym_134 (aux_sym_7240 (E.auxDef_12773 (τ, i)).1 (E.auxDef_12773 (τ, i)).2 F) +
          E.aux_sym_134 (aux_sym_6842 E F (E.auxDef_12773 (τ, i))) : ℕ) : ℝ) ≤ E.Z ^ 3 ∧
      (∀ W, E.algHomFinsetSumDef_4 (aux_sym_7240 (E.auxDef_12773 (τ, i)).1 (E.auxDef_12773 (τ, i)).2 F) W ≤ F) ∧
      (∀ W, E.algHomFinsetSumDef_4 (aux_sym_6842 E F (E.auxDef_12773 (τ, i))) W ≤ F) := by
  classical
  set V := E.auxDef_12773 (τ, i) with h_step_49860
  set σ := E.algHomDef_215 (sumDef_185 f) with h_step_55035
  have h_step_47289 : i < E.aux_sym_7328 := by have := hI.fld_2655 a τ i aux_sym_8343; omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328 : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 h_step_47289⟩
  have h_step_51829 : ∀ {τ' : L ≃ₐ[ℚ] L} {j : ℕ}, j < E.aux_sym_7328 → E.auxDef_12773 (τ', j) = (τ', j) → (τ', j) ∈ E.auxDef_252 := by
    intro τ' j hj ht
    unfold AuxNs3964.auxDef_252
    exact Finset.mem_image.2 ⟨(τ', j), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, ht⟩
  have h_step_29830 : E.auxDef_12773 V = V := AuxNs1002.eq_of_alg_hom_lem_286 E (τ, i)
  have hV2 : V.2 < E.aux_sym_7328 := AuxNs1002.lt_of_alg_hom_lem_7 E (x := (τ, i)) h_step_47289
  have h_step_27709 : ∀ W ∈ E.auxDef_252, ∀ k, σ W k ≤ E.A := fun W hW k => (E.le_of_alg_hom_lem_15 hI hW k).trans hI.fld_872
  have hanti : ∀ W ∈ E.auxDef_252, Antitone (σ W) := fun W hW => (E.le_of_alg_hom_lem_59 (sumDef_185 f) hW).1
  have h_step_6425 : F ≤ m := hI.fld_2323
  have hm1 : 1 ≤ m := hI.aux_sym_1418.trans hI.n_le_m
  have aux_sym_6767 : ∀ τ' j k, E.algHomDef_114 σ F τ' j k ≤ 1 := by
    intro τ' j k
    simp only [AuxNs3964.algHomDef_114]
    split_ifs with hc
    · have h1 : σ (τ', j) k / (E.A : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (h_step_27709 _ (h_step_51829 hc.1 hc.2.1) k) E.A.coe_nonneg
      exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
    · exact zero_le_one
  have h_step_9495 : ∀ τ' j k, E.algHomDef_114 σ F τ' j (k + 1) ≤ E.algHomDef_114 σ F τ' j k := by
    intro τ' j k
    simp only [AuxNs3964.algHomDef_114]
    by_cases hc : j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ', j) = (τ', j) ∧ k + 1 < F
    · have hc' : j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ', j) = (τ', j) ∧ k < F := ⟨hc.1, hc.2.1, by omega⟩
      rw [if_pos hc, if_pos hc']
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (hanti _ (h_step_51829 hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  have h_step_50790 : ∀ τ' j k, F ≤ k → E.algHomDef_114 σ F τ' j k = 0 := by
    intro τ' j k hk
    simp only [AuxNs3964.algHomDef_114]
    rw [if_neg]
    rintro ⟨-, -, h⟩
    omega
  have h_step_13170 : ∀ τ' j k, m ≤ k → E.algHomDef_114 σ F τ' j k = 0 := fun τ' j k hk => h_step_50790 τ' j k (h_step_6425.trans hk)
  have hT : ∀ τ' j k, E.algHomDef_224 (σ V) F V τ' j k = if (τ', j) = V then E.algHomDef_114 σ F τ' j k else 0 := by
    intro τ' j k
    by_cases h : (τ', j) = V
    · have hj : j = V.2 := by rw [← h]
      have h_step_39851 : j < E.aux_sym_7328 := hj ▸ hV2
      rw [if_pos h]
      simp [AuxNs3964.algHomDef_224,   AuxNs3964.algHomDef_114, h, h_step_29830, h_step_39851]
    · rw [if_neg h]
      simp [AuxNs3964.algHomDef_224, h]
  have hR : ∀ τ' j k, algHomDef_159 E σ F V τ' j k = if (τ', j) = V then 0 else E.algHomDef_114 σ F τ' j k :=
    fun _ _ _ => rfl
  have hsplit : E.aux_sym_8338 (E.algHomDef_114 σ F) = E.aux_sym_8338 (E.algHomDef_224 (σ V) F V) + E.aux_sym_8338 (algHomDef_159 E σ F V) := by
    funext τ' k μ
    simp only [AuxNs3964.aux_sym_8338, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT, hR, ← add_mul]
    congr 1
    split_ifs <;> simp
  have h_step_30191 : ∀ τ' j k, E.algHomDef_224 (σ V) F V τ' j k ≤ 1 := by
    intro τ' j k; rw [hT]; split_ifs
    · exact aux_sym_6767 _ _ _
    · exact zero_le_one
  have h_step_23728 : ∀ τ' j k, E.algHomDef_224 (σ V) F V τ' j (k + 1) ≤ E.algHomDef_224 (σ V) F V τ' j k := by
    intro τ' j k; rw [hT, hT]; split_ifs
    · exact h_step_9495 _ _ _
    · exact le_rfl
  have h_step_10030 : ∀ τ' j k, m ≤ k → E.algHomDef_224 (σ V) F V τ' j k = 0 := by
    intro τ' j k hk; rw [hT]; split_ifs
    · exact h_step_13170 _ _ _ hk
    · rfl
  have h_step_12854 : ∀ τ' j k, algHomDef_159 E σ F V τ' j k ≤ 1 := by
    intro τ' j k; rw [hR]; split_ifs
    · exact zero_le_one
    · exact aux_sym_6767 _ _ _
  have h_step_5958 : ∀ τ' j k, algHomDef_159 E σ F V τ' j (k + 1) ≤ algHomDef_159 E σ F V τ' j k := by
    intro τ' j k; rw [hR, hR]; split_ifs
    · exact le_rfl
    · exact h_step_9495 _ _ _
  have h_step_28811 : ∀ τ' j k, m ≤ k → algHomDef_159 E σ F V τ' j k = 0 := by
    intro τ' j k hk; rw [hR]; split_ifs
    · rfl
    · exact h_step_13170 _ _ _ hk
  have h_step_41594 : E.AuxNs2627 m (E.aux_sym_8338 (E.algHomDef_224 (σ V) F V)) q :=
    ⟨hm1, hI.aux_sym_2600, hI.fld_90, AuxNs1002.aux_lem_32151 E h_step_30191 h_step_23728 h_step_10030, hq⟩
  have h_step_41516 : E.AuxNs2627 m (E.aux_sym_8338 (algHomDef_159 E σ F V)) q :=
    ⟨hm1, hI.aux_sym_2600, hI.fld_90, AuxNs1002.aux_lem_32151 E h_step_12854 h_step_5958 h_step_28811, hq⟩
  have h_step_44322 : E.AuxNs2627 m (E.aux_sym_8338 (E.algHomDef_114 σ F)) q :=
    ⟨hm1, hI.aux_sym_2600, hI.fld_90, AuxNs1002.aux_lem_32151 E aux_sym_6767 h_step_9495 h_step_13170, hq⟩
  have h_step_9403 : E.AuxNs2627 m (E.aux_sym_205 (aux_sym_7240 τ i (f a τ i))) q := by
    refine E.aux_lem_27419 _ (fun τ' j => ?_) hm1 hI.aux_sym_2600 hI.fld_90 hq
    unfold aux_sym_7240
    split_ifs
    · exact (hI.depth_le a τ i).trans hI.n_le_m
    · exact Nat.zero_le _
  have h_step_21772 : ∀ τ' j μ, E.aux_sym_8338 (E.algHomDef_224 (σ V) F V) τ' j μ ≤ E.aux_sym_205 (aux_sym_7240 V.1 V.2 F) τ' j μ := by
    refine AuxNs1002.le_of_alg_hom_lem_90 E h_step_30191 (fun τ' j k hk => ?_)
    rw [hT]
    split_ifs with h
    · have h1 : τ' = V.1 := by rw [← h]
      have h2 : j = V.2 := by rw [← h]
      simp only [aux_sym_7240, h1, h2, and_self, if_true] at hk
      exact h_step_50790 _ _ _ (not_lt.1 hk)
    · rfl
  have h_step_117 : ∀ τ' j μ, E.aux_sym_8338 (algHomDef_159 E σ F V) τ' j μ ≤ E.aux_sym_205 (aux_sym_6842 E F V) τ' j μ := by
    refine AuxNs1002.le_of_alg_hom_lem_90 E h_step_12854 (fun τ' j k hk => ?_)
    rw [hR]
    split_ifs with h
    · rfl
    · by_cases hc : j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ', j) = (τ', j)
      · have hg : aux_sym_6842 E F V τ' j = F := by
          simp only [aux_sym_6842]
          rw [if_pos ⟨hc.1, hc.2, h⟩]
        rw [hg] at hk
        exact h_step_50790 _ _ _ (not_lt.1 hk)
      · simp only [AuxNs3964.algHomDef_114]
        rw [if_neg]
        rintro ⟨h1, h2, -⟩
        exact hc ⟨h1, h2⟩
  have h_step_31238 : ∀ τ' j, aux_sym_7240 V.1 V.2 F τ' j ≤ m := by
    intro τ' j; unfold aux_sym_7240; split_ifs
    · exact h_step_6425
    · exact Nat.zero_le _
  have hdR : ∀ τ' j, aux_sym_6842 E F V τ' j ≤ m := by
    intro τ' j; unfold aux_sym_6842; split_ifs
    · exact h_step_6425
    · exact Nat.zero_le _
  have hap : E.algHomDef_125 (aux_sym_7240 V.1 V.2 F) (aux_sym_6842 E F V) := by
    intro x y _ _ hfx hgy
    have hxV : x = V := by
      unfold aux_sym_7240 at hfx
      split_ifs at hfx with hc
      · exact Prod.ext hc.1 hc.2
      · exact absurd rfl hfx
    unfold aux_sym_6842 at hgy
    split_ifs at hgy with hc
    · have hy' : E.auxDef_12773 y = y := by simpa using hc.2.1
      have hyV : y ≠ V := by simpa using hc.2.2
      rw [hxV, h_step_29830, hy']
      exact fun h => hyV h.symm
    · exact absurd rfl hgy
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    rw [E.w.finrank_card_eq_lem, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have h_step_15464 : ∀ g : AuxNs2220 L, (∀ τ' j, g τ' j ≤ F) → E.aux_sym_134 g ≤ Fintype.card E.w.D * E.aux_sym_7328 * F := by
    intro g hg
    unfold AuxNs3964.aux_sym_134
    calc ∑ τ', ∑ j ∈ Finset.range E.aux_sym_7328, g τ' j ≤ ∑ h_step_14530 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.aux_sym_7328, F :=
          Finset.sum_le_sum fun τ' _ => Finset.sum_le_sum fun j _ => hg τ' j
      _ = Fintype.card E.w.D * E.aux_sym_7328 * F := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ, hcard, smul_eq_mul,
            smul_eq_mul, mul_assoc]
  have hgV : ∀ τ' j, aux_sym_7240 V.1 V.2 F τ' j ≤ F := by
    intro τ' j; unfold aux_sym_7240; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have h_step_52882 : ∀ τ' j, aux_sym_6842 E F V τ' j ≤ F := by
    intro τ' j; unfold aux_sym_6842; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have h_step_25190 : ((E.aux_sym_134 (aux_sym_7240 V.1 V.2 F) + E.aux_sym_134 (aux_sym_6842 E F V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h1 := h_step_15464 _ hgV
    have h2 := h_step_15464 _ h_step_52882
    have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
    have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card E.w.D := by exact_mod_cast E.w.card_le_lem_2
    have hdc : (Fintype.card E.w.D : ℝ) ≤ E.w.aux_sym_9065 := E.w.card_le_lem_138
    have aux_sym_446 : E.w.aux_sym_9065 ^ 10 ≤ E.Z := E.aux_sym_5715
    have aux_sym_5488 : (Fintype.card E.w.D : ℝ) ^ 2 ≤ E.Z := by
      have a1 : (Fintype.card E.w.D : ℝ) ^ 2 ≤ (Fintype.card E.w.D : ℝ) ^ 10 := pow_le_pow_right₀ aux_sym_1538 (by norm_num)
      have a2 : (Fintype.card E.w.D : ℝ) ^ 10 ≤ E.w.aux_sym_9065 ^ 10 := pow_le_pow_left₀ (by linarith) hdc 10
      linarith
    have h_step_29461 : 2 * (Fintype.card E.w.D : ℝ) ≤ E.Z := by nlinarith
    have h_step_19372 : (E.aux_sym_7328 : ℝ) ≤ E.Z := by
      have hK : E.aux_sym_7328 ≤ E.g.K := by
        rw [E.aux_sym_8422]
        have := E.fld_1473
        nlinarith
      exact (Nat.cast_le.2 hK).trans E.aux_sym_8480
    have h_step_39879 : (F : ℝ) ≤ E.Z := (Nat.cast_le.2 h_step_6425).trans hI.fld_90
    have hsum : ((E.aux_sym_134 (aux_sym_7240 V.1 V.2 F) + E.aux_sym_134 (aux_sym_6842 E F V) : ℕ) : ℝ) ≤
        2 * ((Fintype.card E.w.D : ℝ) * E.aux_sym_7328 * F) := by
      have := Nat.add_le_add h1 h2
      have h' : ((E.aux_sym_134 (aux_sym_7240 V.1 V.2 F) + E.aux_sym_134 (aux_sym_6842 E F V) : ℕ) : ℝ) ≤
          ((Fintype.card E.w.D * E.aux_sym_7328 * F + Fintype.card E.w.D * E.aux_sym_7328 * F : ℕ) : ℝ) := Nat.cast_le.2 this
      push_cast at h' ⊢
      linarith
    have h_step_52662 : (0 : ℝ) ≤ E.aux_sym_7328 := Nat.cast_nonneg _
    have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
    calc ((E.aux_sym_134 (aux_sym_7240 V.1 V.2 F) + E.aux_sym_134 (aux_sym_6842 E F V) : ℕ) : ℝ)
        ≤ 2 * ((Fintype.card E.w.D : ℝ) * E.aux_sym_7328 * F) := hsum
      _ = (2 * (Fintype.card E.w.D : ℝ)) * E.aux_sym_7328 * F := by ring
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul (mul_le_mul h_step_29461 h_step_19372 h_step_52662 (by linarith)) h_step_39879 hF0 (by positivity)
      _ = E.Z ^ 3 := by ring
  have h_step_3264 : ∀ W, E.algHomFinsetSumDef_4 (aux_sym_7240 V.1 V.2 F) W ≤ F := by
    intro W
    unfold AuxNs3964.algHomFinsetSumDef_4
    calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter (fun x => E.auxDef_12773 x = W), aux_sym_7240 V.1 V.2 F x.1 x.2
        ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter (fun x => E.auxDef_12773 x = W), if x = V then F else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          unfold aux_sym_7240
          by_cases h : x = V
          · rw [if_pos h]
            split_ifs
            · exact le_rfl
            · exact Nat.zero_le _
          · rw [if_neg h, if_neg]
            exact fun hc => h (Prod.ext hc.1 hc.2)
      _ ≤ F := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  have h_step_43313 : ∀ W, E.algHomFinsetSumDef_4 (aux_sym_6842 E F V) W ≤ F := by
    intro W
    unfold AuxNs3964.algHomFinsetSumDef_4
    calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter (fun x => E.auxDef_12773 x = W), aux_sym_6842 E F V x.1 x.2
        ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter (fun x => E.auxDef_12773 x = W), if x = W then F else 0 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxW : E.auxDef_12773 x = W := (Finset.mem_filter.1 hx).2
          unfold aux_sym_6842
          split_ifs with hc h
          · exact le_rfl
          · exfalso
            have hx' : E.auxDef_12773 x = x := by simpa using hc.2.1
            exact h (hx'.symm.trans hxW)
          · exact Nat.zero_le _
          · exact Nat.zero_le _
      _ ≤ F := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  exact ⟨hsplit, h_step_41594, h_step_41516, h_step_44322, h_step_9403, h_step_21772, h_step_117, h_step_31238, hdR, hap, h_step_25190, h_step_3264, h_step_43313⟩

end aux_sym_10207.AuxNs3964.AuxNs4432

end
