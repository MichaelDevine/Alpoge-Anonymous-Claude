module

public import Proofs.Polynomial.PolyMatrixDetNeZero4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5434

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem finset_prod_eq_lem_4 {A : aux_sym_279} {k : ℕ} (F : aux_sym_4778.AuxNs5834 A k) (v : Fin k) :
    F.aux_sym_8326 v = ∏ w ∈ Finset.univ.erase v, (F.node v - F.node w) := by
  simp [aux_sym_4778.AuxNs5834.aux_sym_8326, aux_sym_4778.AuxNs5834.polyFinsetProdDef_3, Polynomial.eval_prod]

theorem aux_ne_zero_lem_217 {A : aux_sym_279} {k : ℕ} (F : aux_sym_4778.AuxNs5834 A k) (v : Fin k) : F.aux_sym_8326 v ≠ 0 := by
  rw [finset_prod_eq_lem_4]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_
  exact (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem aux_sym_1683 {A : aux_sym_279} {k : ℕ} (F : aux_sym_4778.AuxNs5834 A k) (v : Fin k) : 0 ≤ F.aux_sym_2064 v := by
  unfold aux_sym_4778.AuxNs5834.aux_sym_2064
  apply Real.log_nonneg
  have h := aux_ne_zero_lem_217 F v
  have : (1 : ℤ) ≤ |F.aux_sym_8326 v| := Int.one_le_abs h
  exact_mod_cast this

theorem aux_sym_1290 {A : aux_sym_279} {k : ℕ} (F : aux_sym_4778.AuxNs5834 A k) (H : ℕ) (hH : 1 ≤ H)
    (aux_sym_10268 : ∀ v, |F.node v| ≤ H) (v : Fin k) : F.aux_sym_2064 v ≤ k * Real.log (2 * H) := by
  have hL : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith)
  unfold aux_sym_4778.AuxNs5834.aux_sym_2064
  rw [finset_prod_eq_lem_4]
  push_cast
  rw [Finset.abs_prod, Real.log_prod]
  · calc ∑ w ∈ Finset.univ.erase v, Real.log |(F.node v : ℝ) - F.node w|
        ≤ ∑ w ∈ Finset.univ.erase v, Real.log (2 * H) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have aux_sym_8036 : (F.node v : ℝ) - F.node w ≠ 0 := by
            have : F.node v - F.node w ≠ 0 := sub_ne_zero.mpr fun h =>
              (Finset.ne_of_mem_erase hw) (F.inj h).symm
            exact_mod_cast this
          apply Real.log_le_log (abs_pos.mpr aux_sym_8036)
          have h1 : |(F.node v : ℝ)| ≤ H := by exact_mod_cast aux_sym_10268 v
          have h2 : |(F.node w : ℝ)| ≤ H := by exact_mod_cast aux_sym_10268 w
          calc |(F.node v : ℝ) - F.node w| ≤ |(F.node v : ℝ)| + |(F.node w : ℝ)| := abs_sub _ _
            _ ≤ 2 * H := by linarith
      _ = ((Finset.univ.erase v).card : ℝ) * Real.log (2 * H) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * Real.log (2 * H) := by
          apply mul_le_mul_of_nonneg_right _ hL
          have : (Finset.univ.erase v).card ≤ k := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
            omega
          exact_mod_cast this
  · intro w hw
    have : F.node v - F.node w ≠ 0 := sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm
    exact abs_ne_zero.mpr (by exact_mod_cast this)

theorem log_sum_le_lem_25 {A : aux_sym_279} {k : ℕ} (F : aux_sym_4778.AuxNs5834 A k) (H : ℕ) (hH : 1 ≤ H)
    (aux_sym_10268 : ∀ v, |F.node v| ≤ H) : ∑ v, F.aux_sym_2064 v ≤ k ^ 2 * Real.log (2 * H) := by
  calc ∑ v, F.aux_sym_2064 v ≤ ∑ _v : Fin k, (k : ℝ) * Real.log (2 * H) :=
        Finset.sum_le_sum fun v _ => aux_sym_1290 F H hH aux_sym_10268 v
    _ = k ^ 2 * Real.log (2 * H) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem aux_le_lem_9306 {A : aux_sym_279} {k : ℕ} (F : aux_sym_4778.AuxNs5834 A k) (v : Fin k) (ℓ : Nat.Primes) :
    0 ≤ F.logDef_60 v ℓ := by
  unfold aux_sym_4778.AuxNs5834.logDef_60
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem sum_eq_lem_67 {A : aux_sym_279} {k : ℕ} (F : aux_sym_4778.AuxNs5834 A k) (v : Fin k) :
    ∑ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs, F.logDef_60 v ℓ = F.aux_sym_2064 v := by
  set n := (F.aux_sym_8326 v).natAbs with hn
  have habs : |(F.aux_sym_8326 v : ℝ)| = (n : ℝ) := by rw [hn, Nat.cast_natAbs, Int.cast_abs]
  unfold aux_sym_4778.AuxNs5834.aux_sym_2064
  rw [habs, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  symm
  calc ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p
      = ∑ p ∈ n.primeFactors.filter Nat.Prime, (n.factorization p : ℝ) * Real.log p := by
        rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp]
    _ = ∑ p ∈ (n.primeFactors.subtype Nat.Prime).map (Function.Embedding.subtype _),
          (n.factorization p : ℝ) * Real.log p := by rw [Finset.subtype_map]
    _ = ∑ ℓ ∈ n.primeFactors.subtype Nat.Prime, (n.factorization ℓ : ℝ) * Real.log ℓ :=
        Finset.sum_map _ _ _
    _ = _ := Finset.sum_congr rfl fun ℓ _ => by
        unfold aux_sym_4778.AuxNs5834.logDef_60
        rw [Nat.factorization_def _ ℓ.2]
        rfl

theorem le_of_zmod_lem_47 {k' : ℕ} {A : aux_sym_279} (D' : aux_sym_10033.AuxStruct29 A.M k') (ℓ : Nat.Primes) (x : ZMod ℓ) (q : ℕ) :
    0 ≤ aux_sym_9833.aux_sym_83 ℓ D'.aux_sym_228 x q := by
  unfold aux_sym_9833.aux_sym_83
  exact MeasureTheory.integral_nonneg fun a => aux_sym_9833.aux_lem_29087 ℓ (D'.aux_sym_228.deg a) x q

theorem zmod_dist_ne_zero_lem_7 : ∃ C : ℝ, ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (F : aux_sym_4778.AuxNs5834 A k) (a H k' : ℕ)
    (D' : aux_sym_10033.AuxStruct29 A.M k') (b : ℕ) (err aux_sym_9322 : ℝ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 2 ≤ k' → 1 ≤ b → b ∣ 2 * F.aux_sym_7579 →
    (∀ v, D'.aux_sym_10349 (aux_sym_1536 (F.E.g v))) → 0 ≤ aux_sym_9322 → 0 ≤ err →
    (∀ v, dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.aux_sym_228.aux_sym_347 (aux_sym_1536 (F.E.g v))) ≤ aux_sym_9322) →
    (∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, aux_sym_9833.aux_sym_83 ℓ D'.aux_sym_228 v q ≤ err) →
    ∃ w : Fin k, d.D (F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))) ≤
      ∑ v, d.D (F.E.z v) + Real.log a * F.aux_sym_10325 +
        12 * F.aux_sym_7579 * k ^ 2 * Real.log (2 * H) * (2 * aux_sym_9322 + b) +
        4 * F.aux_sym_7579 * k ^ 2 * Real.log (2 * H) * err / ((k' : ℝ) * b) +
        C * k * (2 * F.aux_sym_7579 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
        C * k ^ 2 * (2 * F.aux_sym_7579 : ℕ) * Real.log (2 * a * H * k * (2 * F.aux_sym_7579 : ℕ)) := by
  obtain ⟨C, hC⟩ := aux_sym_4778.AuxNs5834.zmod_dist_ne_zero_lem_2
  refine ⟨C, ?_⟩
  intro A d k F a H k' D' b err aux_sym_9322 ha hH aux_sym_10268 hu hk' hb h_step_25814 hoff h_step_24935 h_step_1806 hdist h_step_26621
  have h_step_47938 := hC A d k F a H k' D' b ha hH aux_sym_10268 hu hk' hb h_step_25814 hoff
  have aux_sym_6142 : (0 : ℝ) < k := by
    have := F.two_le
    exact_mod_cast (by omega : 0 < k)
  obtain ⟨w, -, hw⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun w => d.D (F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))))
    (g := fun _ => (1 / k : ℝ) * ∑ w, d.D (F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))))
    ⟨⟨0, by have := F.two_le; omega⟩, Finset.mem_univ _⟩
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel aux_sym_6142.ne', one_mul])
  have hw' : d.D (F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))) ≤ (1 / k : ℝ) * ∑ w, d.D (F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))) := hw
  refine ⟨w, ?_⟩
  have hS := log_sum_le_lem_25 F H hH aux_sym_10268
  have aux_sym_989 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hA : 6 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) * ∑ v, F.aux_sym_2064 v *
      (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.aux_sym_228.aux_sym_347 (aux_sym_1536 (F.E.g v))) + b) ≤
      12 * F.aux_sym_7579 * k ^ 2 * Real.log (2 * H) * (2 * aux_sym_9322 + b) := by
    have h1 : ∑ v, F.aux_sym_2064 v *
        (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.aux_sym_228.aux_sym_347 (aux_sym_1536 (F.E.g v))) + b) ≤
        (∑ v, F.aux_sym_2064 v) * (2 * aux_sym_9322 + b) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (by linarith [hdist v]) (aux_sym_1683 F v)
    have h2 : (∑ v, F.aux_sym_2064 v) * (2 * aux_sym_9322 + b) ≤ (k ^ 2 * Real.log (2 * H)) * (2 * aux_sym_9322 + b) :=
      mul_le_mul_of_nonneg_right hS (by linarith)
    have hR : (0 : ℝ) ≤ 6 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) := by positivity
    calc _ ≤ 6 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) * ((k ^ 2 * Real.log (2 * H)) * (2 * aux_sym_9322 + b)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hR
      _ = _ := by push_cast; ring
  have hB : 2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) / ((k' : ℝ) * b) * ∑ v, ∑ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs,
      F.logDef_60 v ℓ * aux_sym_9833.aux_sym_83 ℓ D'.aux_sym_228 (F.node v : ZMod ℓ) b ≤
      4 * F.aux_sym_7579 * k ^ 2 * Real.log (2 * H) * err / ((k' : ℝ) * b) := by
    have h1 : ∀ v, ∑ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs,
        F.logDef_60 v ℓ * aux_sym_9833.aux_sym_83 ℓ D'.aux_sym_228 (F.node v : ZMod ℓ) b ≤ F.aux_sym_2064 v * err := by
      intro v
      rw [← sum_eq_lem_67 F v, Finset.sum_mul]
      refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (aux_le_lem_9306 F v ℓ)
      exact le_trans (Finset.single_le_sum (f := fun x => aux_sym_9833.aux_sym_83 ℓ D'.aux_sym_228 x b)
        (fun x _ => le_of_zmod_lem_47 D' ℓ x b) (Finset.mem_univ (F.node v : ZMod ℓ))) (h_step_26621 ℓ b)
    have h2 : ∑ v, ∑ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs,
        F.logDef_60 v ℓ * aux_sym_9833.aux_sym_83 ℓ D'.aux_sym_228 (F.node v : ZMod ℓ) b ≤ (k ^ 2 * Real.log (2 * H)) * err :=
      calc _ ≤ ∑ v, F.aux_sym_2064 v * err := Finset.sum_le_sum fun v _ => h1 v
        _ = (∑ v, F.aux_sym_2064 v) * err := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hS h_step_1806
    have hc : (0 : ℝ) ≤ 2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) / ((k' : ℝ) * b) := by positivity
    calc _ ≤ 2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) / ((k' : ℝ) * b) * ((k ^ 2 * Real.log (2 * H)) * err) :=
          mul_le_mul_of_nonneg_left h2 hc
      _ = _ := by push_cast; ring
  linarith [h_step_47938, hw', hA, hB]

end aux_sym_10207.aux_sym_5838.AuxNs5434
