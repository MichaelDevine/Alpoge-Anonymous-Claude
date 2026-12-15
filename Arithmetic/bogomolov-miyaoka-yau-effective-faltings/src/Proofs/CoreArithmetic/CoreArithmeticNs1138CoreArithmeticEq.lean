import Proofs.CoreArithmetic.CoreArithmeticNs1138Iff18

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1138
open IsLocalRing Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} (V : Comp2 L W)

theorem core_arithmetic_eq_lem_9278 {x : L} (hx : x ∈ V.V) (p : W[X]) :
    aeval x (p.map W.subtype) ∈ V.V ∧
      V.zmodZmodDef (aeval x (p.map W.subtype)) = aeval (V.zmodZmodDef x) (p.map (residue W)) := by
  have e : aeval x (p.map W.subtype) = ((p.eval₂ V.IsTensorLiouvilleEqPred10 ⟨x, hx⟩ : V.V) : L) := by
    rw [aeval_def, eval₂_map]; exact (hom_eval₂ p V.IsTensorLiouvilleEqPred10 V.V.subtype ⟨x, hx⟩).symm
  rw [e]
  refine ⟨SetLike.coe_mem _, ?_⟩
  rw [V.core_arithmetic_eq_zero_lem_1006, hom_eval₂, aeval_def, eval₂_map, V.core_arithmetic_eq_zero_lem_240 hx]
  congr 1

theorem sqrtNormDef {ι : Type} (s : Finset ι) (q : ι → K[X]) (h : ∃ i ∈ s, q i ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ p : ι → W[X], (∀ i ∈ s, (p i).map W.subtype = C c⁻¹ * q i) ∧
      ∃ i ∈ s, ∃ n, (p i).coeff n = 1 := by
  classical
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390, polynomial_rings_eq_lem_1442⟩ := h
  obtain ⟨n0, core_arithmetic_le_lem_1142⟩ : ∃ n, (q i0).coeff n ≠ 0 := by
    by_contra! H; exact polynomial_rings_eq_lem_1442 (Polynomial.ext fun n => by simp [H n])
  let T := s ×ˢ (s.biUnion fun i => (q i).support)
  have hT : (i0, n0) ∈ T :=
    Finset.mem_product.2 ⟨matrix_linear_eq_zero_lem_1390, Finset.mem_biUnion.2 ⟨i0, matrix_linear_eq_zero_lem_1390, mem_support_iff.2 core_arithmetic_le_lem_1142⟩⟩
  obtain ⟨⟨core_arithmetic_le_lem_4728, n1⟩, h1, hmax⟩ := T.exists_max_image (fun a => W.valuation ((q a.1).coeff a.2)) ⟨_, hT⟩
  have hb : ∀ i ∈ s, ∀ n, W.valuation ((q i).coeff n) ≤ W.valuation ((q core_arithmetic_le_lem_4728).coeff n1) := by
    intro i hi n
    by_cases hn : (q i).coeff n = 0
    · rw [hn, map_zero]; exact zero_le
    · exact hmax (i, n) (Finset.mem_product.2 ⟨hi, Finset.mem_biUnion.2 ⟨i, hi, mem_support_iff.2 hn⟩⟩)
  have c0 : (q core_arithmetic_le_lem_4728).coeff n1 ≠ 0 := fun e =>
    core_arithmetic_le_lem_1142 ((Valuation.zero_iff _).1 (le_antisymm ((hmax _ hT).trans (by rw [e, map_zero])) zero_le))
  have v0 : W.valuation ((q core_arithmetic_le_lem_4728).coeff n1) ≠ 0 := (Valuation.ne_zero_iff _).2 c0
  have hl : ∀ i ∈ s, C ((q core_arithmetic_le_lem_4728).coeff n1)⁻¹ * q i ∈ lifts W.subtype := fun i hi =>
    (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨((q core_arithmetic_le_lem_4728).coeff n1)⁻¹ * (q i).coeff n, (W.valuation_le_one_iff _).1 (by
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 v0), mul_one]; exact hb i hi n)⟩,
      by rw [coeff_C_mul]; rfl⟩
  refine ⟨(q core_arithmetic_le_lem_4728).coeff n1, c0, fun i => if hi : i ∈ s then ((mem_lifts _).1 (hl i hi)).choose else 0,
    fun i hi => ?_, core_arithmetic_le_lem_4728, (Finset.mem_product.1 h1).1, n1, ?_⟩
  · simp only [dif_pos hi]; exact ((mem_lifts _).1 (hl i hi)).choose_spec
  · have hi1 := (Finset.mem_product.1 h1).1
    have := congrArg (fun r => r.coeff n1) ((mem_lifts _).1 (hl core_arithmetic_le_lem_4728 hi1)).choose_spec
    simp only [coeff_map, coeff_C_mul] at this
    simp only [dif_pos hi1]
    exact Subtype.ext (this.trans (inv_mul_cancel₀ c0))

theorem coeff_exists_lem (q : K[X]) (hq : q ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ p : W[X], p.map W.subtype = C c⁻¹ * q ∧ ∃ n, p.coeff n = 1 := by
  obtain ⟨c, c0, p, hp, ⟨⟩, -, n, hn⟩ :=
    sqrtNormDef (W := W) {()} (fun _ => q) ⟨(), Finset.mem_singleton_self _, hq⟩
  exact ⟨c, c0, p (), hp () (Finset.mem_singleton_self _), n, hn⟩

theorem coeff_val_mem_lem {x : L} (hx : Transcendental (ResidueField W) (V.zmodZmodDef x)) : x ∈ V.V := by
  by_contra h; rw [V.core_arithmetic_eq_zero_lem_330 h] at hx; exact hx isAlgebraic_zero

theorem tensor_liouville_eq_zero_lem_2 {x : L} (hx : Transcendental (ResidueField W) (V.zmodZmodDef x)) (p : W[X]) {n : ℕ}
    (hn : p.coeff n = 1) : V.V.valuation (aeval x (p.map W.subtype)) = 1 := by
  rw [← V.val_iff_lem_198, (core_arithmetic_eq_lem_9278 V (coeff_val_mem_lem V hx) p).2]
  refine fun e => hx ⟨p.map (residue W), fun h0 => ?_, e⟩
  have := congrArg (fun r => r.coeff n) h0
  simp [coeff_map, hn] at this

theorem prime_iff_lem_42 [IsAlgClosed (ResidueField W)] (x : L) :
    ConvexMeasureNs1152 K V.V x ↔ Transcendental (ResidueField W) (V.zmodZmodDef x) := by
  constructor
  · rintro ⟨hx, h⟩
    refine ArtinGaloisNs1868.V.deg_le_lem_8 fun c e => ?_
    obtain ⟨a, rfl⟩ := residue_surjective c
    have hm : x - algebraMap K L a ∈ V.V := sub_mem hx ((V.above a).2 a.2)
    have : V.zmodZmodDef (x - algebraMap K L a) = 0 := by
      rw [V.core_arithmetic_eq_lem_7778 hx ((V.above a).2 a.2), V.val_iff_lem_208, e, sub_self]
    rw [V.coeff_iff_lem_18 hm] at this
    exact absurd (h a) (not_le.2 this)
  · intro h
    have hxV := coeff_val_mem_lem V h
    refine ⟨hxV, fun a => ?_⟩
    by_cases ha : a ∈ W
    · lift a to W using ha
      have coeff_ne_zero_of_val_lem : V.zmodZmodDef (x - algebraMap K L a) ≠ 0 := by
        rw [V.core_arithmetic_eq_lem_7778 hxV ((V.above a).2 a.2), V.val_iff_lem_208, sub_ne_zero]
        exact fun e => h (e ▸ isAlgebraic_algebraMap _)
      exact (V.val_iff_lem_198.1 coeff_ne_zero_of_val_lem).ge
    · have core_arithmetic_eq_lem_15176 : 1 < V.V.valuation (algebraMap K L a) := by
        rw [← not_le, V.V.valuation_le_one_iff]; exact fun c => ha ((V.above a).1 c)
      have hxv : V.V.valuation x ≤ 1 := (V.V.valuation_le_one_iff _).2 hxV
      rw [Valuation.map_sub_swap, sub_eq_add_neg,
        Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact hxv.trans_lt core_arithmetic_eq_lem_15176)]
      exact core_arithmetic_eq_lem_15176.le

theorem poly_eventually_lem_4 [IsAlgClosed (ResidueField W)] {x : L} (hx : ConvexMeasureNs1152 K V.V x) (q : K[X]) (hq : q ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ V.V.valuation (aeval x q) = V.V.valuation (algebraMap K L c) ∧
      ∀ n, W.valuation (q.coeff n) ≤ W.valuation c := by
  obtain ⟨c, c0, p, hp, n, hn⟩ := coeff_exists_lem (W := W) q hq
  have hq' : q = C c * p.map W.subtype := by
    rw [hp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ c0, C_1, one_mul]
  refine ⟨c, c0, ?_, fun m => ?_⟩
  · rw [hq', map_mul, aeval_C, map_mul, tensor_liouville_eq_zero_lem_2 V ((prime_iff_lem_42 V x).1 hx) p hn, mul_one]
  · have e : ((p.coeff m : W) : K) = c⁻¹ * q.coeff m := by
      have := congrArg (fun r => r.coeff m) hp
      simpa [coeff_map, coeff_C_mul] using this
    have h1 : W.valuation (c⁻¹ * q.coeff m) ≤ 1 :=
      (W.valuation_le_one_iff _).2 (by rw [← e]; exact (p.coeff m).2)
    rwa [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 c0)), mul_one] at h1

theorem core_arithmetic_eq_lem_22716 [IsAlgClosed (ResidueField W)] {x : L} (hx : ConvexMeasureNs1152 K V.V x) : Transcendental K x := by
  rintro ⟨q, hq, e⟩
  obtain ⟨c, c0, h, -⟩ := poly_eventually_lem_4 V hx q hq
  rw [e, map_zero, eq_comm, Valuation.zero_iff, map_eq_zero] at h
  exact c0 h

theorem matrix_linear_dvd_of_ideal_prime_lem [IsAlgClosed (ResidueField W)] {x : L} (hx : ConvexMeasureNs1152 K V.V x) (q : K[X]) :
    aeval x q ∈ V.V ↔ ∀ n, q.coeff n ∈ W := by
  constructor
  · intro h n
    by_contra hn
    have hq : q ≠ 0 := by rintro rfl; exact hn (by simp)
    obtain ⟨c, -, core_arithmetic_eq_lem_15176, hb⟩ := poly_eventually_lem_4 V hx q hq
    have hc : c ∉ W := fun hc =>
      hn ((W.valuation_le_one_iff _).1 ((hb n).trans ((W.valuation_le_one_iff _).2 hc)))
    exact hc ((V.above c).1 ((V.V.valuation_le_one_iff _).1 (by rw [← core_arithmetic_eq_lem_15176]; exact (V.V.valuation_le_one_iff _).2 h)))
  · intro h
    obtain ⟨p, rfl⟩ := (mem_lifts (f := W.subtype) q).1
      ((lifts_iff_coeff_lifts (f := W.subtype) q).2 fun n => Set.mem_range.2 ⟨⟨_, h n⟩, rfl⟩)
    exact (core_arithmetic_eq_lem_9278 V hx.1 p).1

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1138
