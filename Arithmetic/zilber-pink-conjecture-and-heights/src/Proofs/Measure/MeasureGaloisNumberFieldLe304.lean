module
public import Proofs.Measure.MeasureGaloisNumberField304
public import Proofs.Measure.MeasureGaloisNumberField354
public import Proofs.Measure.MeasureGaloisNumberField289
public import Proofs.Measure.MeasureGaloisNumberFieldLe418
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureSubgroupTendstoDefs2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs503
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

namespace MeasureGaloisNs174

theorem sum_le_of_list_lem_15 (z : w.W.M.F) {σ : Type} (u : σ → w.W.M.F) (l : List σ) :
    (l.map fun i => aux_sym_6129 z (u i)).sum ≤ aux_sym_6129 z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    linarith [aux_lem_27896 z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]

theorem sum_le_of_finset_lem_82 (z : w.W.M.F) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    ∑ i ∈ s, aux_sym_6129 z (u i) ≤ aux_sym_6129 z (aux_sym_4518 s u) := by
  have h := sum_le_of_list_lem_15 w z u s.toList
  rw [Finset.sum_map_toList] at h
  exact h

theorem sum_eq_of_list_lem_16 {n n' : w.W.M.F} (h_step_19063 : aux_sym_6440.aux_sym_9799 n n') {σ : Type} (u : σ → w.W.M.F) (l : List σ)
    (hu : ∀ i ∈ l, aux_sym_6440.AuxNs5301 n n' (u i)) :
    aux_sym_6129 n ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => aux_sym_6129 n (u i)).sum ∧
      aux_sym_6440.AuxNs5301 n n' ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact ⟨by simp, (h_step_19063.aux_sym_6701 0).2 (by simp)⟩
  | cons a l ih =>
    have ih' := ih fun i hi => hu i (List.mem_cons_of_mem a hi)
    have ha := hu a List.mem_cons_self
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨by rw [h_step_19063.aux_eq_lem_12972 ha ih'.2, ih'.1], h_step_19063.aux_lem_29127 ha ih'.2⟩

theorem sum_eq_lem_800 {n n' : w.W.M.F} (h_step_19063 : aux_sym_6440.aux_sym_9799 n n') {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, aux_sym_6440.AuxNs5301 n n' (u i)) : aux_sym_6129 n (aux_sym_4518 s u) = ∑ i ∈ s, aux_sym_6129 n (u i) := by
  have h := (sum_eq_of_list_lem_16 w h_step_19063 u s.toList fun i hi => hu i (Finset.mem_toList.1 hi)).1
  rw [Finset.sum_map_toList] at h
  exact h

theorem nnreal_eq_zero_lem_15 (n : ℕ) : integralNnrealFinsetDef_3 n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  simp [integralNnrealFinsetDef_3]

theorem aux_le_lem_85 (sc : AuxStruct286) (g : ℝ) (hg : 1 ≤ g) :
    g * (100 * sc.e * sc.T) ≤ 1000 * g ^ 2 * sc.e * sc.T ^ 2 ∧
      g * (100 * sc.e * sc.T ^ 2) ≤ 1000 * g ^ 2 * sc.e * sc.T ^ 2 := by
  have he := sc.aux_sym_1729
  have hT := sc.aux_sym_5686
  have h0 : 0 ≤ g * sc.e * sc.T := by positivity
  have h1 : (1 : ℝ) ≤ 10 * g * sc.T := by nlinarith
  have h2 : 0 ≤ g * sc.e * sc.T ^ 2 := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · nlinarith [mul_le_mul_of_nonneg_left hg h2]

end MeasureGaloisNs174

open Classical in
theorem le_of_alg_hom_nnreal_lem_8 {sc : AuxStruct286} {ν : Type} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (aux_sym_4525 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ aux_sym_4525, a i = 0)
    (J : ∀ i : aux_sym_4525, w.AuxNs3805 sc i.1.2 (aux_sym_4014 i.1.1) (a i.1)) (hc : w.aux_sym_9065 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} (hX : AuxNs2909 X) :
    |aux_sym_6129 (w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ X) (aux_sym_9505 w.W X) - AuxNs1686.algHomNnrealSumDef sc a γ| ≤ o := by
  obtain ⟨B, hB, -⟩ := AuxNs2909.aux_lem_17258 hX (AuxNs325.aux_lem_29309 hX.1)
  have hB' : Setoid.ker X = B.aux_sym_353 := hB
  have h_step_39879 : aux_sym_9505 w.W X = B.top w.W := by
    unfold aux_sym_9505 aux_sym_788.top; rw [hB']
  have h_step_19063 := AuxNs6869.aux_lem_32829 w.toAuxStruct6 B
  obtain ⟨y, hy⟩ : ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F,
      y = fun τ' => if h : (γ, τ') ∈ aux_sym_4525 then (J ⟨(γ, τ'), h⟩).Y X else 0 := ⟨_, rfl⟩
  have aux_sym_2101 : w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ X = aux_sym_4518 Finset.univ y := by rw [hy]; rfl
  have hg : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hk : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (y τ') := by
    intro τ' _
    by_cases h : (γ, τ') ∈ aux_sym_4525
    · rw [hy]; simp only [dif_pos h]
      exact AuxNs6869.aux_lem_13546 w.toAuxStruct6 B (aux_sym_34.on ((J ⟨(γ, τ'), h⟩).fix X hX) (show B.auxDef_12924 X from hB'.ge))
    · rw [hy]; simp only [dif_neg h]
      exact (h_step_19063.aux_sym_6701 0).2 (by simp)
  have h_step_12338 : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      |aux_sym_6129 (B.top w.W) (y τ') - integralNnrealFinsetDef_3 sc.n (a (γ, τ'))| ≤ 100 * sc.e * sc.T := by
    intro τ' _
    by_cases h : (γ, τ') ∈ aux_sym_4525
    · rw [hy]; simp only [dif_pos h]
      rw [aux_sym_876, ← h_step_39879]
      exact AuxNs1686.AuxNs3805.le_of_nnreal_lem_101 w (J ⟨(γ, τ'), h⟩) hc hX
    · rw [hy]; simp only [dif_neg h, aux_eq_zero_lem_235, ha0 _ h, MeasureGaloisNs174.nnreal_eq_zero_lem_15, sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) sc.aux_sym_1729.le) (by linarith [sc.aux_sym_5686])
  rw [aux_sym_2101, h_step_39879, aux_sym_876, MeasureGaloisNs174.sum_eq_lem_800 w h_step_19063 _ _ hk, AuxNs1686.algHomNnrealSumDef, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h_step_12338).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (MeasureGaloisNs174.aux_le_lem_85 sc _ hg).1.trans ho

open Classical in
theorem le_of_alg_hom_nnreal_lem_4 {sc : AuxStruct286} {ν : Type} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (aux_sym_4525 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ aux_sym_4525, a i = 0)
    (J : ∀ i : aux_sym_4525, w.AuxNs3805 sc i.1.2 (aux_sym_4014 i.1.1) (a i.1)) (hc : w.aux_sym_9065 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} (hX : AuxNs2909 X) (B : aux_sym_788) (hB : aux_sym_2804 (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -AuxNs1686.algHomNnrealSumDef sc a γ - o ≤ aux_sym_6129 (w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ X) (B.aux_sym_191 w.W) := by
  obtain ⟨y, hy⟩ : ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F,
      y = fun τ' => if h : (γ, τ') ∈ aux_sym_4525 then (J ⟨(γ, τ'), h⟩).Y X else 0 := ⟨_, rfl⟩
  have aux_sym_2101 : w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ X = aux_sym_4518 Finset.univ y := by rw [hy]; rfl
  have hg : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have h_step_12338 : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      -integralNnrealFinsetDef_3 sc.n (a (γ, τ')) - 100 * sc.e * sc.T ^ 2 ≤ aux_sym_6129 (B.aux_sym_191 w.W) (y τ') := by
    intro τ' _
    by_cases h : (γ, τ') ∈ aux_sym_4525
    · rw [hy]; simp only [dif_pos h]
      rw [aux_sym_876]
      exact AuxNs1686.AuxNs3805.aux_le_lem_4232 w (J ⟨(γ, τ'), h⟩) hc hX B hB
    · rw [hy]; simp only [dif_neg h, aux_eq_zero_lem_235, ha0 _ h, MeasureGaloisNs174.nnreal_eq_zero_lem_15]
      have := sc.aux_sym_1729
      nlinarith [sq_nonneg sc.T]
  have hs := (Finset.sum_le_sum h_step_12338).trans (MeasureGaloisNs174.sum_le_of_finset_lem_82 w (B.aux_sym_191 w.W) Finset.univ y)
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hb := (MeasureGaloisNs174.aux_le_lem_85 sc _ hg).2
  rw [aux_sym_2101, aux_sym_876]
  unfold AuxNs1686.algHomNnrealSumDef
  linarith

end aux_sym_9833.Field.AuxNs305.AuxNs503
