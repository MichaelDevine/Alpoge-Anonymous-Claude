module
public import Proofs.Measure.MeasureGaloisNumberFieldLe409
public import Proofs.Measure.MeasureSubgroupZmodEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem le_of_sum_lem_38 (ω : AuxNs26) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {M t : ℝ} (ht : 0 < t)
    (hM : ∑ P ∈ ω.S, ω.w P * f P ≤ M) : ω.AuxNs6603 (M / t) fun P => f P ≤ t := by
  unfold AuxNs26.AuxNs6603
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine le_trans (le_trans (Finset.sum_le_sum fun P hP => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun P _ _ => mul_nonneg (ω.nonneg P) (hf P))) hM
  exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 (Finset.mem_filter.1 hP).2)) (ω.nonneg P)

private theorem aux_eq_lem_10003 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (y : w.W.M.F) :
    w.aux_sym_27 P y = w.auxDef_6224 (w.auxDef_7721 P hP) y := by
  unfold AuxNs1686.aux_sym_27
  rw [dif_pos hP]
  rfl

private theorem eq_of_subgroup_lem_29 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {S : Subgroup auxDef_4947} {N : ℕ}
    (θ : Fin N → S) (v : w.W.M.F) (i : ℕ) :
    w.aux_sym_27 P (Lift.aux_sym_4036 θ v i) = Lift.aux_sym_4036 θ (w.aux_sym_27 P v) i := by
  rw [aux_eq_lem_10003 w hP, aux_eq_lem_10003 w hP]
  unfold Lift.aux_sym_4036
  by_cases hi : i < N
  · simp only [hi, ↓reduceDIte, AuxStruct53.aux_eq_lem_22, AuxStruct6.aux_lem_31005]
    rfl
  · simp only [hi, ↓reduceDIte]
    rfl

theorem dist_log_le_lem_48 (w : AuxNs1686 L) (ω : AuxNs26) (hω : w.AuxStruct101 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.aux_sym_9065 ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {v : w.W.M.F} (aux_sym_6589 : w.IsRat v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (h_step_13932 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, w.IsRat u (R + δ) (B + 400 * w.aux_sym_9065 * N * (R + 1) * Real.log S) ∧
      dist u (aux_decl_921 Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.AuxNs6603 (σ + δ) fun P => dist (w.aux_sym_27 P u) (aux_decl_921 Z (w.aux_sym_27 P v)) ≤ δ + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_step_48919 : aux_sym_2804 v ≤ R := (aux_sym_6589.range.aux_sym_9458 w.W.mass).1
  have h_step_12408 : 0 ≤ R := aux_sym_6589.range.aux_le_lem_111 w.W.mass
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hε : 0 < δ / 4 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.eventually_filter_le_lem_116 aux_sym_5944 v hε).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.eventually_filter_le_lem_116 aux_sym_5944 (w.aux_sym_27 P v) hε)).exists
  haveI : Finite (Lift.subgroupFinsetDef_8 Z I) := Lift.of_finset_lem_45 Z I
  letI : Fintype (Lift.subgroupFinsetDef_8 Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.subgroupFinsetDef_8 Z I) → ℝ := fun θ =>
    dist (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ v) N) (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.subgroupFinsetDef_8 Z I) → ℝ := fun P θ =>
    dist (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ (w.aux_sym_27 P v)) N) (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) (w.aux_sym_27 P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.dist_le_of_subgroup_lem_2 _ h_step_48919 hN₀
  have aux_sym_2418 : ∀ P ∈ ω.S, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P hP =>
    Lift.dist_le_of_subgroup_lem_2 _ (by
      rw [aux_eq_lem_10003 w (hω hP)]; exact (AuxStruct6.aux_eq_lem_3563 w.toAuxStruct6 _ v).2.trans_le h_step_48919) hN₀
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P hP => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (aux_sym_2418 P hP) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.aux_sym_7409, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have hS2 : 100 ≤ S ^ 2 := by nlinarith
  have aux_sym_514 : w.aux_sym_9065 ≤ S ^ 2 := by nlinarith
  have h_step_21803 : 1 ≤ δ * S := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hδ2 : 1 / S ^ 2 ≤ δ / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hu : ∀ i < N, w.IsRat (Lift.aux_sym_4036 θ v i) R B := fun i hi => by
    unfold Lift.aux_sym_4036
    rw [dif_pos hi, AuxStruct53.aux_eq_lem_22]
    exact aux_sym_6589.aux_sym_192 _
  obtain ⟨y, hy, h_step_33282, h_step_9341⟩ := dist_log_le_lem_3 w ω hω hS2 aux_sym_514 hδ2 (by linarith) hN₀ (by nlinarith) hu
    (by nlinarith) (by nlinarith) (by rw [← pow_mul]; exact hΛ)
  have aux_sym_5417 : Real.log (S ^ 2) = 2 * Real.log S := by rw [Real.log_pow]; norm_num
  have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt h_step_7190.le]; ring
  have h_step_14946 : 0 ≤ R ^ 2 / N := by positivity
  have h₁ : dist (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ v) N) (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) v) ≤ 2 * R / Real.sqrt N :=
    key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
  refine ⟨y, hy.mono (by linarith) (le_of_eq (by rw [aux_sym_5417]; ring)), ?_, ?_⟩
  · linarith [dist_triangle4 y (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ v) N) (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) v) (aux_decl_921 Z v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + δ ^ 2 / 16 with h_step_26333
    have h_step_4829 : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos h_step_4829 (by positivity)
    have hMk := le_of_sum_lem_38 ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have h_step_44830 : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, h_step_26333, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ δ ^ 2 / 16 * σ := by positivity
      linarith
    refine AuxNs26.AuxNs6603.mono ω (AuxNs26.AuxNs6603.aux_decl_400 ω h_step_9341 hMk) (by linarith) fun P hP hQ => ?_
    obtain ⟨h₂, h₃⟩ := hQ
    have e : (fun i => w.aux_sym_27 P (Lift.aux_sym_4036 θ v i)) = Lift.aux_sym_4036 θ (w.aux_sym_27 P v) :=
      funext fun i => eq_of_subgroup_lem_29 w (hω hP) θ v i
    rw [e] at h₂
    have h_step_36861 : 0 ≤ (N : ℝ) * σ := mul_nonneg h_step_7190.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt h_step_36861]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ (w.aux_sym_27 P v)) N) (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) (w.aux_sym_27 P v)) ≤
        2 * R / Real.sqrt (N * σ) + δ / 4 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := h₃
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε.le]
    linarith [hIP P hP, dist_triangle4 (w.aux_sym_27 P y) (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ (w.aux_sym_27 P v)) N)
      (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) (w.aux_sym_27 P v)) (aux_decl_921 Z (w.aux_sym_27 P v))]

theorem AuxNs1686.dist_log_le_lem_14 (w : AuxNs1686 L) (ω : AuxNs26) (hω : w.AuxStruct101 ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.aux_sym_9065 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {v : w.W.M.F} (aux_sym_6589 : w.IsRat v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (h_step_13932 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, w.IsRat u (R + δ) (B + 400 * w.aux_sym_9065 * N * (R + 1) * Real.log S) ∧
      dist u (aux_decl_921 Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.AuxNs6603 (σ + δ) fun P => ∀ x : (w.core P).W'.M.F,
        dist (w.aux_sym_27 P u) ((w.core P).aux_decl_62 (aux_decl_921 Z x)) ≤
          dist (w.aux_sym_27 P v) ((w.core P).aux_decl_62 x) + (δ + 2 * R / Real.sqrt (N * σ)) := by
  obtain ⟨u, hu, hud, h_step_25400⟩ := dist_log_le_lem_48 w ω hω hS hc hδ hδ₁ hR hB aux_sym_5944 aux_sym_6589 hN₀ hN hσ h_step_13932 hΛ
  refine ⟨u, hu, hud, AuxNs26.AuxNs6603.mono ω h_step_25400 le_rfl fun P _ hP x => ?_⟩
  rw [aux_eq_lem_14360 (w.core P) aux_sym_5944 x]
  have hl : dist (aux_decl_921 Z (w.aux_sym_27 P v)) (aux_decl_921 Z ((w.core P).aux_decl_62 x)) ≤ dist (w.aux_sym_27 P v) ((w.core P).aux_decl_62 x) := by
    have := (AuxNs355.aux_lem_19695 ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2)).dist_le_mul (w.aux_sym_27 P v) ((w.core P).aux_decl_62 x)
    simpa [aux_decl_921] using this
  linarith [dist_triangle (w.aux_sym_27 P u) (aux_decl_921 Z (w.aux_sym_27 P v)) (aux_decl_921 Z ((w.core P).aux_decl_62 x))]

end aux_sym_9833.Field.AuxNs305
