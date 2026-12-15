module

public import Proofs.CoreArithmetic.CoreArithmeticNs2460CoreArithmeticEq

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.CoreArithmeticNs2460

open AnalyticZeroFree PlacedTensorLiouville

namespace CombinatoricsGraphNs496

theorem matrix_linear_eq_lem_14036 {n : ℕ} (a : ZMod (2 ^ n)) (t : ℤ) (h0 : 0 ≤ (a.val : ℤ) + t)
    (h1 : (a.val : ℤ) + t < 2 ^ n) : ((a + (t : ZMod (2 ^ n))).val : ℤ) = a.val + t := by
  have ha : a + (t : ZMod (2 ^ n)) = (((a.val : ℤ) + t : ℤ) : ZMod (2 ^ n)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [ha, ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 (by exact_mod_cast h1)

theorem zmod_eq_lem_172 {n j : ℕ} (a : ZMod (2 ^ n)) (h : ZMod (2 ^ (j - n))) (t : ℤ)
    (h0 : 0 ≤ (a.val : ℤ) + t) (h1 : (a.val : ℤ) + t < 2 ^ n) :
    core_arithmetic_eq_lem_224 n j (a + (t : ZMod (2 ^ n)), h) = core_arithmetic_eq_lem_224 n j (a, h) + ((1 * t : ℤ) : ZMod (2 ^ j)) := by
  have core_arithmetic_eq_lem_15176 := matrix_linear_eq_lem_14036 a t h0 h1
  have e : ((((a + (t : ZMod (2 ^ n))).val + 2 ^ n * h.val : ℕ) : ℤ)) =
      (a.val : ℤ) + t + 2 ^ n * h.val := by
    rw [Nat.cast_add, Nat.cast_mul, core_arithmetic_eq_lem_15176]
    push_cast
    ring
  unfold core_arithmetic_eq_lem_224
  calc (((a + (t : ZMod (2 ^ n))).val + 2 ^ n * h.val : ℕ) : ZMod (2 ^ j))
      = ((((a + (t : ZMod (2 ^ n))).val + 2 ^ n * h.val : ℕ) : ℤ) : ZMod (2 ^ j)) :=
        (Int.cast_natCast _).symm
    _ = (((a.val : ℤ) + t + 2 ^ n * h.val : ℤ) : ZMod (2 ^ j)) := by rw [e]
    _ = ((a.val + 2 ^ n * h.val : ℕ) : ZMod (2 ^ j)) + ((1 * t : ℤ) : ZMod (2 ^ j)) := by
        push_cast
        ring

theorem combinatorics_graph_eq_lem_5966 {κ m N n : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, n ≤ k i)
    {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} (p : AbelianHeightsNs112 κ m n × Top κ m k n) (x : MatrixLinearNs2330 𝓔 N)
    (h : ∀ α, 0 ≤ ((p.1 α).val : ℤ) + convexMeasureDef_790 𝓔 N x α ∧ ((p.1 α).val : ℤ) + convexMeasureDef_790 𝓔 N x α < 2 ^ n) :
    coreArithmeticDef_2626 𝓔 N p x = (coreArithmeticDef_2298 hk).symm (convexMeasureDef_326 1 (coreArithmeticDef_2298 hk p) x) := by
  rw [Equiv.eq_symm_apply]
  funext α
  show coreArithmeticDef_2298 hk (coreArithmeticDef_2626 𝓔 N p x) α = coreArithmeticDef_2298 hk p α + ((1 * convexMeasureDef_790 𝓔 N x α : ℤ) : ZMod (2 ^ k α.2))
  rw [core_arithmetic_eq_lem_12622, core_arithmetic_eq_lem_12622]
  exact zmod_eq_lem_172 (p.1 α) (p.2 α) _ (h α).1 (h α).2

theorem inj_card_zmod_ne_zero_lem {n : ℕ} (t : ℤ) :
    ((Finset.univ.filter fun a : ZMod (2 ^ n) =>
        ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < 2 ^ n)).card : ℤ) ≤ |t| := by
  rcases le_or_gt 0 t with ht | ht
  · have hsub : (Finset.univ.filter fun a : ZMod (2 ^ n) =>
        ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < 2 ^ n)).card ≤
        (Finset.Ico ((2 : ℤ) ^ n - t) (2 ^ n)).card := by
      apply Finset.card_le_card_of_injOn (fun a : ZMod (2 ^ n) => (a.val : ℤ))
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico] at ha ⊢
        have h1 : (a.val : ℤ) < 2 ^ n := by exact_mod_cast ZMod.val_lt a
        generalize (2 : ℤ) ^ n = P at *
        omega
      · intro a _ b _ hab
        exact ZMod.val_injective _ (by simp only at hab; exact_mod_cast hab)
    calc _ ≤ ((Finset.Ico ((2 : ℤ) ^ n - t) (2 ^ n)).card : ℤ) := by exact_mod_cast hsub
      _ = |t| := by rw [Int.card_Ico, sub_sub_cancel, Int.toNat_of_nonneg ht, abs_of_nonneg ht]
  · have hsub : (Finset.univ.filter fun a : ZMod (2 ^ n) =>
        ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < 2 ^ n)).card ≤
        (Finset.Ico (0 : ℤ) (-t)).card := by
      apply Finset.card_le_card_of_injOn (fun a : ZMod (2 ^ n) => (a.val : ℤ))
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico] at ha ⊢
        have h1 : (a.val : ℤ) < 2 ^ n := by exact_mod_cast ZMod.val_lt a
        generalize (2 : ℤ) ^ n = P at *
        omega
      · intro a _ b _ hab
        exact ZMod.val_injective _ (by simp only at hab; exact_mod_cast hab)
    calc _ ≤ ((Finset.Ico (0 : ℤ) (-t)).card : ℤ) := by exact_mod_cast hsub
      _ = |t| := by rw [Int.card_Ico, sub_zero, Int.toNat_of_nonneg (by omega), abs_of_neg ht]

theorem card_zmod_eq_lem_44 {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] {M : ℕ} [NeZero M]
    (i : ι) (Q : ZMod M → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun p : (ι → ZMod M) × T => Q (p.1 i)).card * M =
      (Finset.univ.filter Q).card * Fintype.card ((ι → ZMod M) × T) := by
  let e : (ι → ZMod M) × T ≃ ZMod M × (({ j // j ≠ i } → ZMod M) × T) :=
    (Equiv.prodCongr (Equiv.piSplitAt i _) (Equiv.refl T)).trans (Equiv.prodAssoc _ _ _)
  have h1 := Fintype.card_congr ((e.subtypeEquiv (p := fun p => Q (p.1 i)) (q := fun s => Q s.1)
    (fun _ => Iff.rfl)).trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := Q)))
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype] at h1
  have h2 : Fintype.card ((ι → ZMod M) × T) = M * Fintype.card (({ j // j ≠ i } → ZMod M) × T) := by
    rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card]
  rw [h1, h2]
  ring

end CombinatoricsGraphNs496

open Classical in
theorem card_ne_of_abs_lem {κ m N n : ℕ} [NeZero N] {k : Fin (m + 1) → ℕ} (hk : ∀ i, n ≤ k i)
    {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {IsMatrixLinearNePred4 : ℝ} (hR : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) :
    ((Finset.univ.filter fun p : (AbelianHeightsNs112 κ m n × Top κ m k n) × MatrixLinearNs2330 𝓔 N =>
        coreArithmeticDef_2626 𝓔 N p.1 p.2 ≠ (coreArithmeticDef_2298 hk).symm (convexMeasureDef_326 1 (coreArithmeticDef_2298 hk p.1) p.2)).card : ℝ) ≤
      Fintype.card (MatrixLinearNs1586 κ m) * max IsMatrixLinearNePred4 0 / 2 ^ n *
        (Fintype.card (AbelianHeightsNs112 κ m n × Top κ m k n) * Fintype.card (MatrixLinearNs2330 𝓔 N)) := by
  let S : MatrixLinearNs2330 𝓔 N × MatrixLinearNs1586 κ m → Finset ((AbelianHeightsNs112 κ m n × Top κ m k n) × MatrixLinearNs2330 𝓔 N) := fun xa =>
    (Finset.univ.filter fun p : AbelianHeightsNs112 κ m n × Top κ m k n =>
      ¬ (0 ≤ ((p.1 xa.2).val : ℤ) + convexMeasureDef_790 𝓔 N xa.1 xa.2 ∧
        ((p.1 xa.2).val : ℤ) + convexMeasureDef_790 𝓔 N xa.1 xa.2 < 2 ^ n)) ×ˢ {xa.1}
  have hsub : (Finset.univ.filter fun p : (AbelianHeightsNs112 κ m n × Top κ m k n) × MatrixLinearNs2330 𝓔 N =>
      coreArithmeticDef_2626 𝓔 N p.1 p.2 ≠ (coreArithmeticDef_2298 hk).symm (convexMeasureDef_326 1 (coreArithmeticDef_2298 hk p.1) p.2)) ⊆
      Finset.univ.biUnion S := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hex : ∃ α, ¬ (0 ≤ ((q.1.1 α).val : ℤ) + convexMeasureDef_790 𝓔 N q.2 α ∧
        ((q.1.1 α).val : ℤ) + convexMeasureDef_790 𝓔 N q.2 α < 2 ^ n) := by
      by_contra hno
      exact hq.2 (CombinatoricsGraphNs496.combinatorics_graph_eq_lem_5966 hk q.1 q.2 fun α => by
        by_contra hα
        exact hno ⟨α, hα⟩)
    obtain ⟨α, hα⟩ := hex
    rw [Finset.mem_biUnion]
    exact ⟨(q.2, α), Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩, Finset.mem_singleton_self _⟩⟩
  have h_abs_hyp_36 : ∀ xa : MatrixLinearNs2330 𝓔 N × MatrixLinearNs1586 κ m, ((S xa).card : ℝ) ≤
      max IsMatrixLinearNePred4 0 / 2 ^ n * (Fintype.card (AbelianHeightsNs112 κ m n × Top κ m k n) : ℝ) := by
    intro xa
    have hc : (S xa).card = (Finset.univ.filter fun p : AbelianHeightsNs112 κ m n × Top κ m k n =>
        ¬ (0 ≤ ((p.1 xa.2).val : ℤ) + convexMeasureDef_790 𝓔 N xa.1 xa.2 ∧
          ((p.1 xa.2).val : ℤ) + convexMeasureDef_790 𝓔 N xa.1 xa.2 < 2 ^ n)).card := by
      simp only [S, Finset.card_product, Finset.card_singleton, mul_one]
    have hf := CombinatoricsGraphNs496.card_zmod_eq_lem_44 (T := Top κ m k n) (M := 2 ^ n) xa.2
      (fun a : ZMod (2 ^ n) => ¬ (0 ≤ (a.val : ℤ) + convexMeasureDef_790 𝓔 N xa.1 xa.2 ∧
        (a.val : ℤ) + convexMeasureDef_790 𝓔 N xa.1 xa.2 < 2 ^ n))
    beta_reduce at hf
    have hb := CombinatoricsGraphNs496.inj_card_zmod_ne_zero_lem (n := n) (convexMeasureDef_790 𝓔 N xa.1 xa.2)
    have hA : ((Finset.univ.filter fun a : ZMod (2 ^ n) => ¬ (0 ≤ (a.val : ℤ) + convexMeasureDef_790 𝓔 N xa.1 xa.2 ∧
        (a.val : ℤ) + convexMeasureDef_790 𝓔 N xa.1 xa.2 < 2 ^ n)).card : ℝ) ≤ max IsMatrixLinearNePred4 0 := by
      have h1 : ((Finset.univ.filter fun a : ZMod (2 ^ n) => ¬ (0 ≤ (a.val : ℤ) + convexMeasureDef_790 𝓔 N xa.1 xa.2 ∧
          (a.val : ℤ) + convexMeasureDef_790 𝓔 N xa.1 xa.2 < 2 ^ n)).card : ℝ) ≤
          ((|convexMeasureDef_790 𝓔 N xa.1 xa.2| : ℤ) : ℝ) := by exact_mod_cast hb
      rw [Int.cast_abs] at h1
      exact h1.trans ((hR xa.1 xa.2).trans (le_max_left _ _))
    have hf' := congrArg (Nat.cast : ℕ → ℝ) hf
    push_cast at hf'
    rw [hc, div_mul_eq_mul_div, le_div_iff₀ (by positivity), hf']
    exact mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
  calc _ ≤ ((Finset.univ.biUnion S).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ xa, ((S xa).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ h_step_hyp_14832 : MatrixLinearNs2330 𝓔 N × MatrixLinearNs1586 κ m, max IsMatrixLinearNePred4 0 / 2 ^ n * (Fintype.card (AbelianHeightsNs112 κ m n × Top κ m k n) : ℝ) :=
        Finset.sum_le_sum fun xa _ => h_abs_hyp_36 xa
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod (MatrixLinearNs2330 𝓔 N) (MatrixLinearNs1586 κ m), nsmul_eq_mul]
        push_cast
        ring

end ArtinDedekindLSeries.Filter.CoreArithmeticNs2460
