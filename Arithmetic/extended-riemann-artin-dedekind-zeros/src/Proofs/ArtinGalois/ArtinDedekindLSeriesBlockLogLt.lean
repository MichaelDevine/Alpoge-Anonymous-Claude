module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesLogPrimeSumPart2
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs30
public import Proofs.ConvexMeasure.ConvexMeasureNs1634LogLePrime
public import Proofs.ArtinGalois.ConvexMeasureNs1634CoreArithmeticLe

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace ArtinDedekindLSeries

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsLogLtPred (a₀ : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ≥0 := fun d μ =>
  if 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0

def artinGaloisDef_600 (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : ConvexMeasureNs884 L := fun τ => IsLogLtPred a₀ (f τ)

namespace SchemesCurvesNs564

variable (E : SchemesCurvesNs564 L)

def flat (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : ArtinGaloisNs950 L := fun τ j =>
  ⌊sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.artinGaloisDef_566 j)⌋₊


section Block

variable {E} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}

structure CardLogExpStruct (E : SchemesCurvesNs564 L) (a₀ : ℝ) (S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ) (n J : ℕ) : Prop where
  val_fld_4422 : 0 < a₀
  nonneg : ∀ k τ u, 0 ≤ S k τ u
  nat : ∀ k τ u, ∃ m : ℕ, S k τ u = m
  sum_le : ∀ τ u, ∑ k, S k τ u ≤ n
  lin_indep_submodule_disjoint_exists_lem : ∀ k k' τ u, k ≠ k' → S k τ u = 0 ∨ S k' τ u = 0
  coreArithmeticDef_804 : ∀ k, ∃ u₀ : ℝ, ∀ τ u, S k τ u ≠ 0 → u₀ ≤ u ∧ u ≤ u₀ + Real.log 2
  supp : ∀ k τ u, S k τ u ≠ 0 → E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁)
  matrix_linear_exists_lem_284 : ∀ τ, ∃ s : Finset ℝ, s.card ≤ J ∧
    ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u'

theorem log_le_lem_986 {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hf : ∀ τ u, 0 ≤ f τ u) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    {μ : ℝ} (hμ : μ ∈ E.artinGaloisDef_566 j) : (E.flat a₀ f τ j : ℝ) ≤ f τ (Real.log (a₀ / μ)) :=
  ConvexMeasureNs1634.log_le_lem_1530 hf τ hμ

theorem log_eq_lem_84 {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (log_height_abs_le_lem : ∀ τ u, ∃ m : ℕ, f τ u = m) {τ : L ≃ₐ[ℚ] L}
    {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.artinGaloisDef_566 j)
    (hc : ∀ μ' ∈ E.artinGaloisDef_566 j, f τ (Real.log (a₀ / μ')) = f τ (Real.log (a₀ / μ))) :
    (E.flat a₀ f τ j : ℝ) = f τ (Real.log (a₀ / μ)) :=
  ConvexMeasureNs1634.log_eq_lem_216 log_height_abs_le_lem hμ hc

theorem convex_measure_eq_lem_1926 (h : CardLogExpStruct E a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.flat a₀ (S k) τ j ≤ n := by
  have h1 := log_le_lem_986 (a₀ := a₀) (h.nonneg k) τ (ConvexMeasureNs1634.exp_mem_lem_4 E j)
  have h2 : S k τ (Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610))) ≤ n :=
    le_trans (Finset.single_le_sum (f := fun k => S k τ (Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610))))
      (fun k _ => h.nonneg k τ _) (Finset.mem_univ k)) (h.sum_le τ _)
  exact_mod_cast h1.trans h2

theorem log_ne_zero_lem_4 (h : CardLogExpStruct E a₀ S n J) {k : κ} {σ : L ≃ₐ[ℚ] L} {i : ℕ}
    (coeff_ne_zero_of_val_lem : E.flat a₀ (S k) σ i ≠ 0) :
    S k σ (Real.log a₀ - Real.log E.g.β - i * E.N₁ * E.g.η - E.artinGaloisDef_610) ≠ 0 := by
  have h1 := log_le_lem_986 (a₀ := a₀) (h.nonneg k) σ (ConvexMeasureNs1634.exp_mem_lem_4 E i)
  rw [ConvexMeasureNs1634.log_exp_eq_lem_6 E h.val_fld_4422] at h1
  have h2 : (1 : ℝ) ≤ E.flat a₀ (S k) σ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 coeff_ne_zero_of_val_lem
  intro h0
  rw [h0] at h1
  linarith

theorem artin_galois_not_lem_8 (h : CardLogExpStruct E a₀ S n J) (k : κ) {σ σ' : L ≃ₐ[ℚ] L} {i i' : ℕ}
    (hx : E.flat a₀ (S k) σ i ≠ 0) (hx' : E.flat a₀ (S k) σ' i' ≠ 0) (hii : i' + E.m₁ ≤ i) : False := by
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := h.coreArithmeticDef_804 k
  have A := h_ne_zero_hyp_810 σ _ (log_ne_zero_lem_4 h hx)
  have B := h_ne_zero_hyp_810 σ' _ (log_ne_zero_lem_4 h hx')
  have h_step_hyp_29356 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have hP : Real.log 2 < Real.log E.P := Real.log_lt_log (by norm_num) (by linarith)
  have h_log_eq_hyp_4 : ((E.N₁ : ℝ) * E.m₁ * E.g.η) = Real.log E.P := E.IsConvexMeasureLePred64
  have hii' : ((i' : ℝ) + E.m₁) ≤ i := by exact_mod_cast hii
  have hN : (0 : ℝ) ≤ E.N₁ * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.val_fld_6058.le
  have : ((i' : ℝ) + E.m₁) * (E.N₁ * E.g.η) ≤ i * (E.N₁ * E.g.η) := mul_le_mul_of_nonneg_right hii' hN
  nlinarith

theorem artin_galois_eq_lem_3044 (h : CardLogExpStruct E a₀ S n J) (k : κ) {x x' : (L ≃ₐ[ℚ] L) × ℕ} (hx : E.flat a₀ (S k) x.1 x.2 ≠ 0)
    (hx' : E.flat a₀ (S k) x'.1 x'.2 ≠ 0) (ht : E.IsLogExpLePred8 x = E.IsLogExpLePred8 x') : x = x' := by
  obtain ⟨τ, j⟩ := x
  obtain ⟨τ', j'⟩ := x'
  simp only [IsLogExpLePred8, Prod.mk.injEq] at ht
  obtain ⟨h1, h2⟩ := ht
  generalize hq : (E.CoreArithmeticNs2718 - 1 - j) / E.m₁ = q at h1 h2
  generalize hq' : (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ = q' at h1 h2
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · exfalso
    have := Nat.mul_le_mul_right E.m₁ (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    exact artin_galois_not_lem_8 h k hx hx' (by omega)
  · subst heq
    have hj : j = j' := by omega
    subst hj
    rw [mul_left_cancel h1]
  · exfalso
    have := Nat.mul_le_mul_right E.m₁ (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at this
    exact artin_galois_not_lem_8 h k hx' hx (by omega)

open Classical in
theorem sum_le_of_log_lem_2 (h : CardLogExpStruct E a₀ S n J) {M : ℝ}
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.CoreArithmeticNs2718 + 1), ∑ k, S k (E.MatrixLinearNs718 ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (t : (L ≃ₐ[ℚ] L) × ℕ) :
    ∑ k, ∑ x ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter (fun x => E.IsLogExpLePred8 x = t),
      (E.flat a₀ (S k) x.1 x.2 : ℝ) ≤ M := by
  set F := (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter (fun x => E.IsLogExpLePred8 x = t) with hF
  set u := Real.log a₀ - Real.log E.g.β - t.2 * E.N₁ * E.g.η - E.artinGaloisDef_610 with hu
  let q : (L ≃ₐ[ℚ] L) × ℕ → ℕ := fun x => (E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁
  have key : ∀ x ∈ F, x.1 = E.MatrixLinearNs718 ^ q x * t.1 ∧ x.2 + q x * E.m₁ = t.2 := by
    intro x hx
    have ht := (Finset.mem_filter.1 hx).2
    simp only [IsLogExpLePred8, Prod.ext_iff] at ht
    refine ⟨?_, ht.2⟩
    rw [← ht.1, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  have h_log_eq_hyp_4 : Real.log E.P = (E.N₁ : ℝ) * E.m₁ * E.g.η := E.IsConvexMeasureLePred64.symm
  have hb : ∀ k, ∀ x ∈ F, (E.flat a₀ (S k) x.1 x.2 : ℝ) ≤
      S k (E.MatrixLinearNs718 ^ q x * t.1) (u + q x * Real.log E.P) := by
    intro k x hx
    obtain ⟨h1, h2⟩ := key x hx
    have hm := log_le_lem_986 (a₀ := a₀) (h.nonneg k) x.1 (ConvexMeasureNs1634.exp_mem_lem_4 E x.2)
    rw [ConvexMeasureNs1634.log_exp_eq_lem_6 E h.val_fld_4422] at hm
    convert hm using 2
    · exact h1.symm
    · rw [hu, h_log_eq_hyp_4, ← h2]; push_cast; ring
  have inj : ∀ x ∈ F, ∀ y ∈ F, q x = q y → x = y := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := key x hx
    obtain ⟨hy1, hy2⟩ := key y hy
    refine Prod.ext ?_ ?_
    · rw [hx1, hy1, hxy]
    · rw [hxy] at hx2; omega
  have sub : F.image q ⊆ Finset.range (E.CoreArithmeticNs2718 + 1) := by
    intro i hi
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _) |>.trans
      (Nat.sub_le _ _)))
  calc ∑ k, ∑ x ∈ F, (E.flat a₀ (S k) x.1 x.2 : ℝ)
      ≤ ∑ k, ∑ x ∈ F, S k (E.MatrixLinearNs718 ^ q x * t.1) (u + q x * Real.log E.P) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x hx => hb k x hx
    _ = ∑ x ∈ F, ∑ k, S k (E.MatrixLinearNs718 ^ q x * t.1) (u + q x * Real.log E.P) := Finset.sum_comm
    _ = ∑ i ∈ F.image q, ∑ k, S k (E.MatrixLinearNs718 ^ i * t.1) (u + i * Real.log E.P) :=
        (Finset.sum_image (f := fun i : ℕ => ∑ k, S k (E.MatrixLinearNs718 ^ i * t.1) (u + i * Real.log E.P)) inj).symm
    _ ≤ ∑ i ∈ Finset.range (E.CoreArithmeticNs2718 + 1), ∑ k, S k (E.MatrixLinearNs718 ^ i * t.1) (u + i * Real.log E.P) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => Finset.sum_nonneg fun k _ => h.nonneg _ _ _
    _ ≤ M := hM t.1 u

theorem card_sum_le_lem_152 (h : CardLogExpStruct E a₀ S n J) (m : ℕ) :
    ∑ k, artinGaloisDef_168 m (artinGaloisDef_600 a₀ (S k)) (E.IsSubmoduleIffPred (E.flat a₀ (S k))) ≤
      Fintype.card (L ≃ₐ[ℚ] L) * n * (E.CoreArithmeticNs2718 * E.g.η + J * (E.artinGaloisDef_610 + 2 * E.g.η)) :=
  ConvexMeasureNs1634.log_le_of_prime_abs_lem E h.val_fld_4422 h.nonneg h.nat h.sum_le h.supp h.matrix_linear_exists_lem_284 m

theorem card_sum_le_lem_128 (h : CardLogExpStruct E a₀ S n J) (Z U : ℝ) :
    a₀ * IsLogExpSumLePred2 E.P E.MatrixLinearNs718 Z U (∑ k, S k) -
        8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁) / E.P *
          ((J + 1) * E.artinGaloisDef_610 + 1 / ((E.N₁ : ℝ) - 1)) ≤
      E.CoreArithmeticNs30 (fun τ j => ∑ k, E.flat a₀ (S k) τ j) := by
  classical
  choose s hs finrank_le_lem_260 using h.matrix_linear_exists_lem_284
  have h_eq_hyp_9734 : (∑ k, S k) = fun τ u => ∑ k, S k τ u := by
    funext τ u
    simp only [Finset.sum_apply]
  rw [h_eq_hyp_9734]
  refine ConvexMeasureNs1634.core_arithmetic_le_lem_1162 E h.val_fld_4422 (s := s) (fun σ u => Finset.sum_nonneg fun k _ => h.nonneg k σ u)
    (fun σ u => h.sum_le σ u) ?_ hs ?_ ?_ Z U
  · intro σ u coeff_ne_zero_of_val_lem
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero coeff_ne_zero_of_val_lem
    exact h.supp k σ u hk
  · intro σ u u' core_arithmetic_eq_lem_15176
    exact Finset.sum_congr rfl fun k _ => finrank_le_lem_260 σ k u u' core_arithmetic_eq_lem_15176
  · intro σ j _ core_arithmetic_eq_lem_15176 μ hμ
    have hconst : ∀ k, ∀ μ' ∈ E.artinGaloisDef_566 j, S k σ (Real.log (a₀ / μ')) = S k σ (Real.log (a₀ / μ)) :=
      fun k => ConvexMeasureNs1634.log_mem_of_exp_lem E h.val_fld_4422 (finrank_le_lem_260 σ k) core_arithmetic_eq_lem_15176 hμ
    show ∑ k, S k σ (Real.log (a₀ / μ)) = ((∑ k, E.flat a₀ (S k) σ j : ℕ) : ℝ)
    push_cast
    exact Finset.sum_congr rfl fun k _ => (log_eq_lem_84 (h.nat k) hμ (hconst k)).symm

end Block

end SchemesCurvesNs564

end ArtinDedekindLSeries
