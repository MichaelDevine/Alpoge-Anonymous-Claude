module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs16
public import Proofs.Measure.MeasureGaloisNumberField285
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero57
public import Proofs.Measure.MeasureIntegrableIntegralEqZero14
public import Proofs.Measure.MeasureGaloisNumberFieldEq118
public import Proofs.Measure.MeasureGaloisNumberField333

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace aux_sym_10159

theorem eq_of_alg_hom_nnreal_lem_14 (sc : AuxStruct286) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (aux_sym_744 : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : AuxNs1686.algHomNnrealSumDef sc (AuxNs1686.algHomNnrealDef_2 pos σ aux_sym_744) γ = integralNnrealFinsetDef_3 sc.n (Function.extend pos aux_sym_744 0 γ) := by
  unfold AuxNs1686.algHomNnrealSumDef
  rw [Finset.sum_eq_single σ]
  · simp [AuxNs1686.algHomNnrealDef_2]
  · intro τ' _ h
    simp [AuxNs1686.algHomNnrealDef_2, h, integralNnrealFinsetDef_3]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem nnreal_eq_zero_lem_15 (n : ℕ) : integralNnrealFinsetDef_3 n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  simp [integralNnrealFinsetDef_3]

theorem sum_eq_of_alg_hom_nnreal_lem (sc : AuxStruct286) {κ ν : Type} [Fintype κ] [Fintype ν] [DecidableEq ν] {pos : κ → ν}
    (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L) (aux_sym_744 : κ → ℕ → ℝ → ℝ≥0) :
    ∑ γ, AuxNs1686.algHomNnrealSumDef sc (AuxNs1686.algHomNnrealDef_2 pos σ aux_sym_744) γ = ∑ α, integralNnrealFinsetDef_3 sc.n (aux_sym_744 α) := by
  simp only [eq_of_alg_hom_nnreal_lem_14]
  have hz : ∀ γ ∈ (Finset.univ : Finset ν), γ ∉ Finset.univ.image pos →
      integralNnrealFinsetDef_3 sc.n (Function.extend pos aux_sym_744 0 γ) = 0 := by
    intro γ _ hγ
    have h : ¬ ∃ α, pos α = γ := by simpa using hγ
    rw [Function.extend_apply' _ _ _ h]
    exact nnreal_eq_zero_lem_15 sc.n
  rw [← Finset.sum_subset (Finset.subset_univ _) hz, Finset.sum_image fun a _ b _ h => hpos h]
  simp [hpos.extend_apply]

theorem eq_zero_of_alg_hom_lem_45 {κ ν : Type} {pos : κ → ν} (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L)
    (g : aux_sym_6503) (iA : κ → ℕ) (Q : ℝ) (i : ν × (L ≃ₐ[ℚ] L)) (m : ℕ) (μ : ℝ) :
    AuxNs1686.algHomNnrealDef_2 pos σ (fun α => nnrealDef_131 g (iA α) Q) i m μ = 0 ∨
      AuxNs1686.algHomNnrealDef_2 pos σ (fun α => nnrealDef_131 g (iA α) Q) i m μ = 1 := by
  unfold AuxNs1686.algHomNnrealDef_2
  split_ifs
  · by_cases h : ∃ α, pos α = i.1
    · obtain ⟨α, hα⟩ := h
      rw [← hα, hpos.extend_apply]
      exact aux_sym_5182 g (iA α) Q m μ
    · rw [Function.extend_apply' _ _ _ h]
      left
      rfl
  · left
    rfl

theorem aux_injective_lem_10 {κ ν : Type} [DecidableEq κ] {pos : κ → ν} (hpos : Function.Injective pos) (α₀ : κ)
    {y : ν} (hy : y ∉ Set.range pos) : Function.Injective (Function.update pos α₀ y) := by
  intro a b h
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨b, h.symm⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨a, h⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact hpos h

theorem aux_sym_6813 {aux_sym_5427 T N : ℝ} (hT : T = aux_sym_5427 ^ 30) (h_step_7433 : 100 ≤ aux_sym_5427) (hN : N ≤ aux_sym_5427 ^ 4) :
    N * (T ^ 5)⁻¹ ≤ aux_sym_5427 ^ (-146 : ℤ) := by
  have h0 : 0 < aux_sym_5427 := by linarith
  subst hT
  have e : aux_sym_5427 ^ (-146 : ℤ) = aux_sym_5427 ^ 4 * ((aux_sym_5427 ^ 30) ^ 5)⁻¹ := by
    rw [zpow_neg, show (146 : ℤ) = ((146 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hN (by positivity)

theorem small {aux_sym_5427 : ℝ} (h_step_7433 : 100 ≤ aux_sym_5427) :
    0 ≤ aux_sym_5427 ^ (-146 : ℤ) ∧ 2 * aux_sym_5427 ^ (-146 : ℤ) ≤ aux_sym_5427 ^ (-145 : ℤ) ∧ aux_sym_5427 ^ (-146 : ℤ) ≤ 1 := by
  have h0 : 0 < aux_sym_5427 := by linarith
  have hp : 0 < aux_sym_5427 ^ (-146 : ℤ) := zpow_pos h0 _
  have e : aux_sym_5427 ^ (-145 : ℤ) = aux_sym_5427 * aux_sym_5427 ^ (-146 : ℤ) := by
    rw [← zpow_one_add₀ h0.ne']
    norm_num
  refine ⟨hp.le, by rw [e]; nlinarith, ?_⟩
  exact zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)

theorem aux_le_lem_5568 {aux_sym_5427 : ℝ} (h_step_7433 : 100 ≤ aux_sym_5427) : aux_sym_5427 ^ 2 + 1 ≤ aux_sym_5427 ^ 6 := by
  have a2 : 1 ≤ aux_sym_5427 ^ 2 := by nlinarith
  have a3 : aux_sym_5427 ^ 6 = aux_sym_5427 ^ 2 * aux_sym_5427 ^ 4 := by ring
  have aux_sym_6438 : 2 ≤ aux_sym_5427 ^ 4 := by nlinarith
  nlinarith

variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ} {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172}
  {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi'} {h_step_44466 : L ≃ₐ[ℚ] L} (aux_sym_5701 : AuxNs634 I h_step_44466)

theorem sum_le_lem_141 : ∑ α, integralNnrealFinsetDef_3 sc.n (algHomNnrealDef_3 K α) ≤ aux_sym_5427 ^ 2 := by
  calc ∑ α, integralNnrealFinsetDef_3 sc.n (algHomNnrealDef_3 K α) ≤ ∑ _α : κ, aux_sym_5427 := Finset.sum_le_sum fun α _ => le_of_alg_hom_lem_82 K α
    _ = Fintype.card κ * aux_sym_5427 := by simp
    _ ≤ aux_sym_5427 * aux_sym_5427 := mul_le_mul_of_nonneg_right K.card (by linarith [K.fld_1559])
    _ = aux_sym_5427 ^ 2 := by ring

theorem sum_le_of_card_lem_3 {pos' : κ → ν} (Λ' : w.AuxStruct302 sc ν aux_sym_4014 (AuxNs1686.algHomNnrealDef_2 pos' σ (algHomNnrealDef_3 K)) (sc.T ^ 5)⁻¹)
    (h_step_47541 : Function.Injective pos') (hX : AuxNs2909 fun t γ => X γ t) (hc : (Fintype.card ν : ℝ) ≤ aux_sym_5427 ^ 4) :
    |aux_sym_2804 (Λ'.aux_sym_283 X) ^ 2 - ∑ α, integralNnrealFinsetDef_3 sc.n (algHomNnrealDef_3 K α)| ≤ aux_sym_5427 ^ (-146 : ℤ) := by
  have h := Λ'.card_sum_le_of_alg_hom_lem σ (fun γ τ' h => by simp [AuxNs1686.algHomNnrealDef_2, h])
    (fun γ m μ => eq_zero_of_alg_hom_lem_45 h_step_47541 σ g K.iA (aux_sym_11017 p) (γ, σ) m μ) hX
  rw [sum_eq_of_alg_hom_nnreal_lem sc h_step_47541] at h
  exact h.trans (aux_sym_6813 K.T_eq K.fld_1559 hc)

theorem sum_eq_zero_lem_11 : aux_sym_5701.E.aux_sym_1718 + aux_sym_5701.E.aux_sym_1612 = ∑ α, integralNnrealFinsetDef_3 sc.n (algHomNnrealDef_3 K α) ∧ aux_sym_5701.E.aux_sym_1612 = 0 ∧
    aux_sym_5701.E.sumDef_92 = integralNnrealFinsetDef_3 sc.n (algHomNnrealDef_3 K α₀) := by
  have hx := AuxNs2624.sum_eq_lem_720 aux_sym_5701.hE
  have hy := AuxNs2624.sum_eq_lem_869 aux_sym_5701.hE
  have hr := AuxNs2624.finset_sum_mem_lem_33 aux_sym_5701.hE
  have hy0 : AuxNs1686.algHomNnrealSumDef sc (AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K)) y = 0 := by
    rw [eq_of_alg_hom_nnreal_lem_14, Function.extend_apply' _ _ _ fun h => I.fld_915 h]
    exact nnreal_eq_zero_lem_15 sc.n
  have hx0 : AuxNs1686.algHomNnrealSumDef sc (AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K)) x = integralNnrealFinsetDef_3 sc.n (algHomNnrealDef_3 K α₀) := by
    rw [eq_of_alg_hom_nnreal_lem_14, ← I.fld_1122, I.aux_sym_6711.extend_apply]
  have hsum := sum_eq_of_alg_hom_nnreal_lem sc I.aux_sym_6711 σ (algHomNnrealDef_3 K)
  have h1 := Finset.add_sum_erase Finset.univ (AuxNs1686.algHomNnrealSumDef sc (AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K)))
    (Finset.mem_univ x)
  have h2 := Finset.add_sum_erase (Finset.univ.erase x) (AuxNs1686.algHomNnrealSumDef sc (AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K)))
    (Finset.mem_erase.mpr ⟨I.hxy.symm, Finset.mem_univ y⟩)
  have h_step_50965 : aux_sym_5701.E.aux_sym_1612 = 0 := by
    simp only [aux_sym_2505.aux_sym_1612]
    rw [hy, hy0]
  have h_step_38210 : aux_sym_5701.E.sumDef_92 = integralNnrealFinsetDef_3 sc.n (algHomNnrealDef_3 K α₀) := by
    simp only [aux_sym_2505.sumDef_92]
    rw [hx, hx0]
  refine ⟨?_, h_step_50965, h_step_38210⟩
  simp only [aux_sym_2505.aux_sym_1718, aux_sym_2505.sumDef_92, aux_sym_2505.aux_sym_1612]
  rw [hx, hr, hy, ← hsum]
  linarith

end aux_sym_10159

namespace AuxNs634

variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ} {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172}
  {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi'} {h_step_44466 : L ≃ₐ[ℚ] L} (aux_sym_5701 : AuxNs634 I h_step_44466)

theorem aux_sym_663 : aux_sym_2804 (w.auxDef_6224 p (aux_sym_5701.aux_decl_342 aux_sym_5701.D.c₀)) ^ 2 ≤ aux_sym_5427 ^ 6 := by
  rw [(AuxStruct6.aux_eq_lem_3563 w.toAuxStruct6 p _).2, aux_sym_5701.aux_eq_lem_455]
  exact I.aux_sym_3047

theorem aux_sym_6410 : aux_sym_2804 (w.auxDef_6224 p (aux_sym_5701.aux_decl_79 aux_sym_5701.D.c₀)) ^ 2 ≤ aux_sym_5427 ^ 6 := by
  rw [(AuxStruct6.aux_eq_lem_3563 w.toAuxStruct6 p _).2, aux_sym_10159.aux_eq_lem_3027 aux_sym_5701]
  have h := (abs_le.mp (aux_sym_10159.sum_le_of_card_lem_3 aux_sym_5701.aux_sym_10096 I.aux_sym_6711 I.aux_sym_4795 I.card)).2
  have hS := aux_sym_10159.sum_le_lem_141 (K := K)
  have hs := aux_sym_10159.small K.fld_1559
  linarith [aux_sym_10159.aux_le_lem_5568 K.fld_1559]

theorem aux_sym_7832 : aux_sym_2804 (w.auxDef_6224 p aux_sym_5701.u') ^ 2 ≤ aux_sym_5427 ^ 6 := by
  rw [(AuxStruct6.aux_eq_lem_3563 w.toAuxStruct6 p _).2]
  have h := (abs_le.mp (aux_sym_10159.sum_le_of_card_lem_3 aux_sym_5701.aux_sym_5352
    (aux_sym_10159.aux_injective_lem_10 I.aux_sym_6711 α₀ I.fld_915) I.aux_sym_4795 I.card)).2
  have hS := aux_sym_10159.sum_le_lem_141 (K := K)
  have hs := aux_sym_10159.small K.fld_1559
  have e : aux_sym_5701.u' = aux_sym_5701.aux_sym_5352.aux_sym_283 X := rfl
  rw [e]
  linarith [aux_sym_10159.aux_le_lem_5568 K.fld_1559]

theorem aux_sym_10773 :
    |aux_sym_2804 (w.auxDef_6224 p aux_sym_5701.u') ^ 2 - aux_sym_2804 (w.auxDef_6224 p (aux_sym_5701.aux_decl_79 aux_sym_5701.D.c₀)) ^ 2| ≤ aux_sym_5427 ^ (-145 : ℤ) := by
  rw [(AuxStruct6.aux_eq_lem_3563 w.toAuxStruct6 p _).2, (AuxStruct6.aux_eq_lem_3563 w.toAuxStruct6 p _).2, aux_sym_10159.aux_eq_lem_3027 aux_sym_5701]
  have h1 := abs_le.mp (aux_sym_10159.sum_le_of_card_lem_3 aux_sym_5701.aux_sym_5352
    (aux_sym_10159.aux_injective_lem_10 I.aux_sym_6711 α₀ I.fld_915) I.aux_sym_4795 I.card)
  have h2 := abs_le.mp (aux_sym_10159.sum_le_of_card_lem_3 aux_sym_5701.aux_sym_10096 I.aux_sym_6711 I.aux_sym_4795 I.card)
  have hs := aux_sym_10159.small K.fld_1559
  have e : aux_sym_5701.u' = aux_sym_5701.aux_sym_5352.aux_sym_283 X := rfl
  rw [e, abs_le]
  constructor <;> linarith

theorem aux_sym_1658 : aux_sym_2804 (w.auxDef_6224 p (aux_sym_5701.aux_decl_79 aux_sym_5701.D.c₀)) ^ 2 ≤ aux_sym_5701.E.aux_sym_1718 + aux_sym_5427 ^ (-145 : ℤ) := by
  rw [(AuxStruct6.aux_eq_lem_3563 w.toAuxStruct6 p _).2, aux_sym_10159.aux_eq_lem_3027 aux_sym_5701]
  have h := (abs_le.mp (aux_sym_10159.sum_le_of_card_lem_3 aux_sym_5701.aux_sym_10096 I.aux_sym_6711 I.aux_sym_4795 I.card)).2
  have hm := aux_sym_10159.sum_eq_zero_lem_11 aux_sym_5701
  have hs := aux_sym_10159.small K.fld_1559
  linarith [hm.1, hm.2.1]

theorem aux_sym_4994 : aux_sym_5701.E.aux_sym_1718 + aux_sym_5701.E.aux_sym_1612 ≤ aux_sym_2804 (w.auxDef_6224 p (aux_sym_5701.aux_decl_79 aux_sym_5701.D.c₀)) ^ 2 + aux_sym_5427 ^ (-145 : ℤ) := by
  rw [(AuxStruct6.aux_eq_lem_3563 w.toAuxStruct6 p _).2, aux_sym_10159.aux_eq_lem_3027 aux_sym_5701]
  have h := (abs_le.mp (aux_sym_10159.sum_le_of_card_lem_3 aux_sym_5701.aux_sym_10096 I.aux_sym_6711 I.aux_sym_4795 I.card)).1
  have hm := aux_sym_10159.sum_eq_zero_lem_11 aux_sym_5701
  have hs := aux_sym_10159.small K.fld_1559
  linarith [hm.1]

theorem aux_sym_10747 : aux_sym_6129 (w.auxDef_6224 p (aux_sym_5701.aux_decl_342 aux_sym_5701.D.c₀)) (aux_sym_5701.D.aux_sym_7528 aux_sym_5701.D.aux_sym_7877.X) ≤ aux_sym_5701.D.sumDef_92 + aux_sym_5427 ^ (-145 : ℤ) :=
  aux_sym_10159.aux_le_lem_7492 aux_sym_5701

theorem aux_sym_10615 : aux_sym_6129 (w.auxDef_6224 p aux_sym_5701.u') (aux_sym_5701.D.aux_sym_7528 aux_sym_5701.D.Y) ≤ aux_sym_5701.E.sumDef_92 + aux_sym_5427 ^ (-145 : ℤ) :=
  aux_sym_10159.aux_le_lem_7550 aux_sym_5701

theorem aux_sym_7323 : aux_sym_5701.E.sumDef_92 ≤ aux_sym_5427 := by
  rw [(aux_sym_10159.sum_eq_zero_lem_11 aux_sym_5701).2.2]
  exact aux_sym_10159.le_of_alg_hom_lem_82 K α₀

theorem aux_sym_2004 : aux_sym_2804 (aux_sym_5701.D.aux_sym_7528 aux_sym_5701.D.aux_sym_7877.X) ^ 2 ≤ aux_sym_5427 := by
  have hX : AuxNs2909 (X x) := (aux_iff_lem_1763.mp I.aux_sym_4795).1 x
  show aux_sym_2804 (aux_sym_9505 (w.A.res p.1.P) aux_sym_5701.D.aux_sym_7877.X) ^ 2 ≤ aux_sym_5427
  rw [aux_sym_5701.hD.2.2.1, aux_eq_lem_12804 hX.1, hX.H]
  simp only [aux_sym_8728, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.fld_646.2.2.2

theorem aux_sym_7424 : aux_sym_2804 (aux_sym_5701.D.aux_sym_7528 aux_sym_5701.D.Y) ^ 2 ≤ aux_sym_5427 := by
  have hY : AuxNs2909 (X y) := (aux_iff_lem_1763.mp I.aux_sym_4795).1 y
  show aux_sym_2804 (aux_sym_9505 (w.A.res p.1.P) (aux_sym_5701.D.aux_sym_7877.U (.inr ()))) ^ 2 ≤ aux_sym_5427
  rw [aux_sym_5701.hD.2.2.2.2.2.1]
  show aux_sym_2804 (aux_sym_9505 (w.A.res p.1.P) (X y)) ^ 2 ≤ aux_sym_5427
  rw [aux_eq_lem_12804 hY.1, hY.H]
  simp only [aux_sym_8728, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.fld_1929.2.2.2

end AuxNs634

end aux_sym_9833.Field.AuxNs305.AuxNs6869
