module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTendstoLogLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2668
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  (F : LogPlacedTensorCost P)

theorem core_arithmetic_le_lem_1170 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (coreArithmeticDef_2422 F y).IsAbsExistsPred88 S ws + (coreArithmeticDef_2422 F y).IsAbsExistsPred88 T wt ≤
      (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (tensorKronecker S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine tendsto_log_le_lem_4
    (C := F.g y * ∑ v, (Fintype.card (X v) : ℝ) + F.g y * ∑ v, (Fintype.card (Y v) : ℝ)) fun n => ?_
  obtain ⟨σ, hσ, h1⟩ := (coreArithmeticDef_2422 F y).matrix_linear_exists_lem_8 (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, h2⟩ := (coreArithmeticDef_2422 F y).matrix_linear_exists_lem_8 (fun _ a => a) wt hT n
  have h3 := (coreArithmeticDef_2422 F y).core_arithmetic_le_of_sum_lem_24 (core_arithmetic_ne_zero_lem_108 hS hT) (fun v a => ws v a.1 + wt v a.2) (core_arithmetic_ne_zero_lem_108 hσ hτ)
    (fun v a => CoreArithmeticNs840 a.1 (σ v) ∧ CoreArithmeticNs840 a.2 (τ v)) (fun _ a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp only [tensorKronecker, core_arithmetic_eq_lem_1154, tensorPower]
      rw [ite_eq_left fun v => (hz v).1, ite_eq_left fun v => (hz v).2, prod_mul_distrib])
    (fun z hz v => ⟨(core_arithmetic_ne_zero_lem_434 (left_ne_zero_of_mul hz)).1 v, (core_arithmetic_ne_zero_lem_434 (right_ne_zero_of_mul hz)).1 v⟩)
    (w := IsSumEqPred24 ws σ + IsSumEqPred24 wt τ) fun z hz => by
      rw [← sum_eq_lem_1142 (left_ne_zero_of_mul hz), ← sum_eq_lem_1142 (right_ne_zero_of_mul hz)]
      simp only [sum_add_distrib, le_refl]
  rw [core_arithmetic_eq_lem_6898, F.mul _ _ y hσ hτ] at h3
  simp only [core_arithmetic_eq_lem_6898, core_arithmetic_eq_lem_17070] at h1 h2
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem core_arithmetic_eq_lem_926 (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (c • T) n τ = c ^ n • poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ := by
  funext z
  simp only [core_arithmetic_eq_lem_1154, tensorPower, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_fin, mul_ite, mul_zero]

theorem core_arithmetic_le_lem_6260 {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) :
    (coreArithmeticDef_2422 F y).IsAbsExistsPred88 T wt ≤ (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (c • T) wt := by
  refine (coreArithmeticDef_2422 F y).core_arithmetic_le_lem_5426 hT wt fun n τ h => ?_
  have h1 := (coreArithmeticDef_2422 F y).core_arithmetic_le_lem_1916 (fun _ a => a) wt (c • T) n τ
    (by rw [core_arithmetic_eq_lem_926]; exact smul_ne_zero (pow_ne_zero n hc) h)
  rwa [core_arithmetic_eq_lem_926, core_arithmetic_eq_lem_6898, F.smul (pow_ne_zero n hc)] at h1

theorem poly_exists_lem_14 {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) : ∃ (q : ℚ) (B : ι → Polynomial ℤ),
    q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hb' using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i), ?_, fun i => ?_⟩
  · exact prod_ne_zero_iff.2 fun i _ => Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero (hb i))
  · have h : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i)).map (Int.castRingHom ℚ) =
        Polynomial.C (b i : ℚ) * A i := by
      rw [Polynomial.C_mul', Int.cast_smul_eq_zsmul]
      exact hb' i
    rw [Polynomial.map_mul, h, Polynomial.map_C, ← mul_assoc, ← Polynomial.C_mul, ← prod_erase_mul _ _ (mem_univ i)]
    simp

theorem core_arithmetic_le_of_poly_sum_lem_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : CoreArithmeticNs682 A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (coreArithmeticDef_2422 F y).IsAbsExistsPred88 S ws ≤ (coreArithmeticDef_2422 F y).IsAbsExistsPred88 T wt := by
  obtain ⟨q, B, hq, hB⟩ := poly_exists_lem_14 fun p : Σ v, X v × Y v => A p.1 p.2.1 p.2.2
  have hc : q ^ Fintype.card V ≠ 0 := pow_ne_zero _ hq
  refine (core_arithmetic_le_lem_6260 F hc h0 y ws).trans ((coreArithmeticDef_2422 F y).core_arithmetic_le_of_poly_sum_lem (A := fun v a b => B ⟨v, a, b⟩) (e := e)
    (fun x i hi => ?_) (smul_ne_zero hc h0) fun x z hz hB' => hw x z hz fun v core_arithmetic_eq_lem_15176 => hB' v ?_)
  · simp only [hB, prod_mul_distrib, prod_const, card_univ, mul_assoc, ← mul_sum, ← Polynomial.C_pow,
      Polynomial.coeff_C_mul, h x i hi, mul_ite, mul_zero, Pi.smul_apply, smul_eq_mul]
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hB, Polynomial.map_zero]
    simp [core_arithmetic_eq_lem_15176]

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] in
theorem sum_eq_lem_1334 {n : ℕ} (f : V → Fin n → ℝ) : ∑ v', ∑ i, ∑ v with h v = v', f v i = ∑ v, ∑ i, f v i := by
  rw [sum_comm, sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun i _ => sum_fiberwise univ h fun v => f v i

theorem sum_le_lem_914 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) : (coreArithmeticDef_2422 F (y ∘ h)).IsAbsExistsPred88 T wt ≤
    (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (coreArithmeticDef_2422 F (y ∘ h)).core_arithmetic_le_lem_5426 h0 wt fun n τ hτ => ?_
  rw [core_arithmetic_eq_lem_6898, ← F.push' h, ← core_arithmetic_eq_lem_6898]
  refine (coreArithmeticDef_2422 F y).core_arithmetic_le_of_sum_lem_24 (core_arithmetic_ne_zero_lem_100 h0 h) _ (core_arithmetic_ne_zero_lem_100 hτ h)
    (fun v' a => ∀ v, h v = v' → CoreArithmeticNs840 (a v) (τ v)) (fun _ a i v => a v i) (fun z hz => ?_) (fun z hz => ?_)
    fun z hz => ?_
  · simp only [push, core_arithmetic_eq_lem_1154, tensorPower]
    rw [ite_eq_left fun v => hz (h v) v rfl]
  · rintro _ v rfl
    exact (core_arithmetic_ne_zero_lem_434 hz).1 v
  · rw [← sum_eq_lem_1142 hz wt, ← sum_eq_lem_1334 h]
    refine (sum_congr rfl fun v' _ => sum_congr rfl fun i _ => sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_).le
    rw [(mem_filter.1 core_arithmetic_eq_lem_15176).2]

theorem sum_le_lem_1032 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤ (coreArithmeticDef_2422 F (y ∘ h)).IsAbsExistsPred88 T wt := by
  refine (coreArithmeticDef_2422 F y).core_arithmetic_le_lem_5426 (core_arithmetic_ne_zero_lem_100 h0 h) _ fun n τ hτ => ?_
  set c : V → ℝ := fun v => ∑ a : ∀ v, X v, wt v (a v) * τ (h v) a with hc
  have hres : TensorRestricts (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (push h T) n τ) (push h (core_arithmetic_prop_lem_2 T wt n c)) := by
    refine core_arithmetic_prop_lem_1096 (fun v' a => CoreArithmeticNs840 a (τ v')) (fun _ a v i => a i v) (fun z hz => ?_)
      fun z hz => (core_arithmetic_ne_zero_lem_434 hz).1
    simp only [push, core_arithmetic_eq_lem_1154, core_arithmetic_prop_lem_2, tensorPower]
    rw [ite_eq_left hz, ite_eq_left fun v => (hz (h v)).sum_mem_lem_2 fun a => wt v (a v)]
  have h_eq_hyp_4572 : core_arithmetic_prop_lem_2 T wt n c ≠ 0 := fun h1 => hres.matrix_linear_ne_zero_lem_18 hτ (by rw [h1]; rfl)
  have h1 := (coreArithmeticDef_2422 F (y ∘ h)).sum_le_lem_1448 h0 wt h_eq_hyp_4572
  have h2 := F.tensor_liouville_le_lem_2 hres y
  have h3 : IsSumEqPred24 (fun v' (a : ∀ v, X v) => ∑ v with h v = v', wt v (a v)) τ = ∑ v, c v := by
    rw [IsSumEqPred24, ← sum_fiberwise univ h c]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by simp only [hc, (mem_filter.1 core_arithmetic_eq_lem_15176).2]
  rw [F.push'] at h2
  simp only [core_arithmetic_eq_lem_6898] at h1 ⊢
  linarith

end push
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2668
