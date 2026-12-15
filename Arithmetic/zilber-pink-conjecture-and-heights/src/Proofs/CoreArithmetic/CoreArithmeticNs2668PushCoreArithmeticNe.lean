module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTendstoLogLePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2668
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] (F : LogPlacedTensorCost P)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] in
private theorem core_arithmetic_ne_zero_lem_320 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    tensorKronecker S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, z v), mul_ne_zero hx hz⟩

theorem core_arithmetic_le_lem_1170 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0)
    (hT : T ≠ 0) (ws : ∀ v, X v → ℝ) (wt : ∀ v, Y v → ℝ) :
    (coreArithmeticDef_2422 F y).IsAbsExistsPred88 S ws + (coreArithmeticDef_2422 F y).IsAbsExistsPred88 T wt ≤
      (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (tensorKronecker S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine tendsto_log_le_lem_4 (C := (coreArithmeticDef_2422 F y).G * ((∑ v, (Fintype.card (X v) : ℝ)) +
    ∑ v, (Fintype.card (Y v) : ℝ))) fun n => ?_
  obtain ⟨σ, hσ, hs⟩ := (coreArithmeticDef_2422 F y).matrix_linear_exists_lem_8 (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, ht⟩ := (coreArithmeticDef_2422 F y).matrix_linear_exists_lem_8 (fun _ a => a) wt hT n
  have key := (coreArithmeticDef_2422 F y).core_arithmetic_le_of_sum_lem_24 (core_arithmetic_ne_zero_lem_320 hS hT) (fun v a => ws v a.1 + wt v a.2)
    (core_arithmetic_ne_zero_lem_320 hσ hτ) (fun v a => CoreArithmeticNs840 a.1 (σ v) ∧ CoreArithmeticNs840 a.2 (τ v)) (fun v a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp [tensorKronecker, core_arithmetic_eq_lem_1154, hz, tensorPower, prod_mul_distrib])
    (fun z hz v => ⟨(core_arithmetic_ne_zero_lem_434 (mul_ne_zero_iff.1 hz).1).1 v,
      (core_arithmetic_ne_zero_lem_434 (mul_ne_zero_iff.1 hz).2).1 v⟩) (w := IsSumEqPred24 ws σ + IsSumEqPred24 wt τ) fun z hz => by
      rw [← sum_eq_lem_1142 (mul_ne_zero_iff.1 hz).1 ws, ← sum_eq_lem_1142 (mul_ne_zero_iff.1 hz).2 wt,
        ← sum_add_distrib]
      simp only [← sum_add_distrib, le_refl]
  simp only [core_arithmetic_eq_lem_6898, F.mul _ _ y hσ hτ] at key hs ht
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem core_arithmetic_eq_lem_926 (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (c • T) n τ = c ^ n • poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ := by
  ext
  simp [poly_tot_deg_mem_of_mvpoly_lem, tensorPower, prod_mul_distrib]

theorem core_arithmetic_le_lem_6260 {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) : (coreArithmeticDef_2422 F y).IsAbsExistsPred88 T wt ≤ (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (c • T) wt := by
  refine (coreArithmeticDef_2422 F y).core_arithmetic_le_lem_5426 hT wt fun n τ hp => ?_
  have h := (coreArithmeticDef_2422 F y).core_arithmetic_le_lem_1916 (fun _ a => a) wt (c • T) n τ
    (by rw [core_arithmetic_eq_lem_926]; exact smul_ne_zero (pow_ne_zero _ hc) hp)
  simp only [core_arithmetic_eq_lem_6898, core_arithmetic_eq_lem_926, F.smul (pow_ne_zero _ hc)] at h ⊢
  exact h

theorem poly_exists_lem_14 {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) :
    ∃ (q : ℚ) (B : ι → Polynomial ℤ),
      q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hB using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i),
    prod_ne_zero_iff.2 fun i _ => by exact_mod_cast nonZeroDivisors.ne_zero (hb i), fun i => ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, ← prod_erase_mul _ _ (mem_univ i)]
  erw [hB i]
  simp [Algebra.smul_def, mul_assoc]

theorem core_arithmetic_le_of_poly_sum_lem_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P)
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (h : CoreArithmeticNs682 A e S T) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (coreArithmeticDef_2422 F y).IsAbsExistsPred88 S ws ≤ (coreArithmeticDef_2422 F y).IsAbsExistsPred88 T wt := by
  obtain ⟨q, B, hq, hB⟩ := poly_exists_lem_14 fun k : Σ v, X v × Y v => A k.1 k.2.1 k.2.2
  have hq' := pow_ne_zero (Fintype.card V) hq
  refine (core_arithmetic_le_lem_6260 F hq' h0 y ws).trans <| (coreArithmeticDef_2422 F y).core_arithmetic_le_of_poly_sum_lem (A := fun v a b => B ⟨v, a, b⟩)
    (e := e) ?_ (smul_ne_zero hq' h0) fun x z hz hA => hw x z hz fun v core_arithmetic_eq_lem_15176 => hA v ?_
  · simp only [CoreArithmeticNs3546, CoreArithmeticNs682] at h ⊢
    intro x i hi
    simp only [hB, prod_mul_distrib, prod_const, card_univ, ← Polynomial.C_pow, mul_assoc,
      ← mul_sum, Polynomial.coeff_C_mul, h x i hi, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  · exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simp [hB, core_arithmetic_eq_lem_15176])

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq V'] [Fintype V] [Fintype V'] in
private theorem core_arithmetic_ne_zero_lem_124 (h0 : T ≠ 0) : push h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun _ v => x v, hx⟩

theorem sum_le_lem_914 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (coreArithmeticDef_2422 F (y ∘ h)).IsAbsExistsPred88 T wt ≤
      (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (coreArithmeticDef_2422 F (y ∘ h)).core_arithmetic_le_lem_5426 h0 wt fun n τ hp => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
  have key := (coreArithmeticDef_2422 F y).core_arithmetic_le_of_sum_lem_24 (core_arithmetic_ne_zero_lem_124 h h0)
    (fun v' a => ∑ v with h v = v', wt v (a v)) (R := push h (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ))
    (Function.ne_iff.2 ⟨fun _ v => x v, hx⟩)
    (fun v' a => ∀ v, h v = v' → CoreArithmeticNs840 (a v) (τ v)) (fun _ a i v => a v i)
    (fun z hz => by simp [push, core_arithmetic_eq_lem_1154, fun v => hz (h v) v rfl]; rfl)
    (fun z hz v' v core_arithmetic_eq_lem_15176 => by subst core_arithmetic_eq_lem_15176; exact (core_arithmetic_ne_zero_lem_434 (z := fun v => z (h v) v) hz).1 v)
    (w := IsSumEqPred24 wt τ) fun z hz => by
      rw [← sum_eq_lem_1142 (z := fun v => z (h v) v) hz wt,
        ← sum_fiberwise univ h fun v => ∑ i, wt v (z (h v) v i)]
      refine (sum_congr rfl fun v' _ => ?_).le
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2]
  simp only [core_arithmetic_eq_lem_6898, F.push'] at key ⊢
  exact key

theorem sum_le_lem_1032 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤
      (coreArithmeticDef_2422 F (y ∘ h)).IsAbsExistsPred88 T wt := by
  refine (coreArithmeticDef_2422 F y).core_arithmetic_le_lem_5426 (core_arithmetic_ne_zero_lem_124 h h0) _ fun n τ hp => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
  have h1 : ∀ x, (∀ v', CoreArithmeticNs840 (x v') (τ v')) → poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (push h T) n τ x =
      push h (core_arithmetic_prop_lem_2 T wt n fun v => ∑ a, wt v (a v) * τ (h v) a) fun v' v i => x v' i v := by
    intro x hx
    simp [core_arithmetic_eq_lem_1154, hx, push, core_arithmetic_prop_lem_2, fun v => (hx (h v)).sum_mem_lem_2 fun a => wt v (a v)]
    rfl
  have hc := (coreArithmeticDef_2422 F (y ∘ h)).sum_le_lem_1448 h0 wt
    (Function.ne_iff.2 ⟨_, (h1 x fun v' => (core_arithmetic_ne_zero_lem_434 hx).1 v') ▸ hx⟩)
  have hres := F.tensor_liouville_le_lem_2 (core_arithmetic_prop_lem_1096 (fun v' a => CoreArithmeticNs840 a (τ v')) (fun _ a v i => a i v) h1
    fun x hx => (core_arithmetic_ne_zero_lem_434 hx).1) y
  have e : IsSumEqPred24 (fun v' a => ∑ v with h v = v', wt v (a v)) τ =
      ∑ v, ∑ a, wt v (a v) * τ (h v) a := by
    rw [IsSumEqPred24, ← sum_fiberwise univ h]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [(mem_filter.1 core_arithmetic_eq_lem_15176).2]
  simp only [core_arithmetic_eq_lem_6898, F.push'] at hc hres ⊢
  linarith

end push
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2668
