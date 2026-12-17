import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170.AuxNs2292

open Filter Module Polynomial AuxNs5946

theorem subfield_eventually_mem_of_intermediate_field_lem {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] {φ : I → K → aux_sym_7787}
    (h : AuxNs5148 U (B := fun _ => aux_sym_7787) φ) {κ : Type} (a : κ → K) {x : K}
    (hx : x ∈ IntermediateField.adjoin ℚ (Set.range a)) :
    ∀ᶠ i in U, φ i x ∈ Subfield.closure (Set.range fun t => φ i (a t)) := by
  have hle : (IntermediateField.adjoin ℚ (Set.range a)).toSubfield ≤
      h.subfieldEventuallyDef fun i => Subfield.closure (Set.range fun t => φ i (a t)) := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨q, rfl⟩ | ⟨t, rfl⟩)
    · rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
    · exact (h.eventually_iff_of_subfield_lem _ _).2 (.of_forall fun i => Subfield.subset_closure ⟨t, rfl⟩)
  exact (h.eventually_iff_of_subfield_lem _ x).1 (hle hx)

theorem of_subfield_lem_6 {F : Type} [Field F] [Algebra F aux_sym_7787] {κ : Type} {b : κ → aux_sym_7787} (hb : ∀ t, AuxStruct101 F (b t))
    {y : aux_sym_7787} (hy : y ∈ Subfield.closure (Set.range b)) : AuxStruct101 F y := by
  have hle : Subfield.closure (Set.range b) ≤ (algebraMap F aux_sym_7787).fieldRange := by
    rw [Subfield.closure_le]
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, hc⟩ := hb t
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hle hy
  exact ⟨c, hc⟩

theorem finrank_eventually_ne_zero_of_intermediate_field_lem {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] {φ : I → K → aux_sym_7787}
    (h : AuxNs5148 U (B := fun _ => aux_sym_7787) φ) {κ : Type} (a : κ → K) (c : K)
    (hc : IsIntegral (IntermediateField.adjoin ℚ (Set.range a)) c) (hD : polyFinrankLogDef)
    (hpos : ∀ y : aux_sym_7787, 0 ≤ ht ![y]) :
    ∃ n : ℕ, ∀ᶠ i in U, AuxNs9.numberFieldDef_25 fun F _ _ _ => (∀ t, AuxStruct101 F (φ i (a t))) → ∃ M : ℕ, M ≠ 0 ∧
      Real.log M ≤ n * finrank ℚ F * ht ![φ i c] ∧
        ∀ v : AbsoluteValue aux_sym_7787 ℝ, IsNonarchimedean v → v M * v (φ i c) ≤ 1 := by
  set p := minpoly (IntermediateField.adjoin ℚ (Set.range a)) c with hp
  have h_step_16576 : p.Monic := minpoly.monic hc
  refine ⟨p.natDegree, ?_⟩
  have aux_sym_1515 : ∑ k ∈ Finset.range (p.natDegree + 1), ((p.coeff k : K) * c ^ k) = 0 := by
    have h0 := minpoly.aeval (IntermediateField.adjoin ℚ (Set.range a)) c
    rw [← hp, aeval_eq_sum_range] at h0
    simpa [Algebra.smul_def] using h0
  have aux_sym_3246 : ∀ᶠ i in U, ∀ k ∈ Finset.range (p.natDegree + 1),
      φ i (p.coeff k : K) ∈ Subfield.closure (Set.range fun t => φ i (a t)) :=
    (eventually_all_finset _).2 fun k _ => subfield_eventually_mem_of_intermediate_field_lem h a (p.coeff k).2
  have aux_sym_5406 : ∀ᶠ i in U, ∀ k ∈ Finset.range (p.natDegree + 1), φ i (c ^ k) = φ i c ^ k :=
    (eventually_all_finset _).2 fun k _ => h.pow c k
  filter_upwards [aux_sym_3246, aux_sym_5406, h.sum_lem_6 (Finset.range (p.natDegree + 1)) (fun k => (p.coeff k : K))
    (fun k => c ^ k), h.aux_sym_256, h.one] with i h1 h2 h3 h4 h5
  intro F _ _ _ hF
  have aux_sym_7472 : ∀ k ∈ Finset.range (p.natDegree + 1), AuxStruct101 F (φ i (p.coeff k : K)) :=
    fun k hk => of_subfield_lem_6 hF (h1 k hk)
  choose! g hg using aux_sym_7472
  set q : F[X] := ∑ k ∈ Finset.range (p.natDegree + 1), C (g k) * X ^ k with hq
  have hqc : q.coeff p.natDegree = g p.natDegree := by
    rw [hq, finsetSum_coeff]
    simp
  have hgn : g p.natDegree ≠ 0 := by
    intro h0
    have aux_sym_10106 := hg p.natDegree (by simp)
    rw [h0, h_step_16576.coeff_natDegree] at aux_sym_10106
    simp only [up, map_zero, OneMemClass.coe_one, h5] at aux_sym_10106
    exact zero_ne_one aux_sym_10106
  have aux_sym_2439 : q ≠ 0 := fun h0 => hgn (by rw [← hqc, h0, coeff_zero])
  have aux_sym_5102 : aeval (φ i c) q = 0 := by
    have e : ∀ k ∈ Finset.range (p.natDegree + 1),
        algebraMap F aux_sym_7787 (g k) * φ i c ^ k = φ i (p.coeff k : K) * φ i (c ^ k) := fun k hk => by
      rw [h2 k hk]
      exact congrArg (· * φ i c ^ k) (hg k hk)
    rw [hq, map_sum]
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    rw [Finset.sum_congr rfl e, ← h3, aux_sym_1515, h4]
  have aux_sym_8921 : q.natDegree ≤ p.natDegree := by
    rw [hq]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [Finset.mem_range] at hk
    omega
  obtain ⟨M, aux_sym_7333, aux_sym_5417, aux_sym_6589⟩ := hD F (φ i c) q aux_sym_2439 aux_sym_5102
  refine ⟨M, aux_sym_7333, aux_sym_5417.trans ?_, aux_sym_6589⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_8921) (Nat.cast_nonneg _)) (hpos _)

end aux_sym_5167.AuxNs6225.aux_sym_170.AuxNs2292

namespace aux_sym_5167.AuxNs6225.aux_sym_170

open Filter Module Polynomial AuxNs5946 AuxNs2292

theorem aux_sym_8727 : AuxNs2592 := by
  classical
  intro hP hS hA hD I U K _ _ _ φ κ _ a h halg A f hf
  obtain ⟨S, T, -, -, ⟨t₀, h_step_2942, ht₀⟩, hfeq⟩ := hf
  have hpos : ∀ y : aux_sym_7787, 0 ≤ ht ![y] := fun y => (hP.part.1 (Fin 1) (Fin 1) ![y] ![y] fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  let c : S → K := fun s => (s : K) / t₀
  have hden : ∀ s : S, ∃ n : ℕ, ∀ᶠ i in U, AuxNs9.numberFieldDef_25 fun F _ _ _ => (∀ t, AuxStruct101 F (φ i (a t))) →
      ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ n * finrank ℚ F * ht ![φ i (c s)] ∧
        ∀ v : AbsoluteValue aux_sym_7787 ℝ, IsNonarchimedean v → v M * v (φ i (c s)) ≤ 1 :=
    fun s => finrank_eventually_ne_zero_of_intermediate_field_lem h a (c s) (halg.isAlgebraic (c s)).isIntegral hD hpos
  choose n hn using hden
  obtain ⟨C, hC⟩ := hA I U K φ κ a h halg S c
  refine ⟨(∑ s, (n s : ℝ)) * C, ?_⟩
  filter_upwards [eventually_of_filter_lem_4 h hfeq, eventually_all.2 hn, hC, h.aux_sym_356 ht₀,
    eventually_all.2 fun s : S => h.mul (c s) t₀] with i hf' hn' hC' h_step_47576 hmul
  intro F _ _ _ hF
  choose M aux_sym_7333 aux_sym_5417 aux_sym_6589 using fun s => hn' s F hF
  have hle : ∀ s, ht ![φ i (c s)] ≤ C * (ht (fun t => φ i (a t)) + 1) := fun s =>
    ((hP.part.1 S (Fin 1) (fun j => φ i (c j)) ![φ i (c s)] fun j => Or.inr (Or.inr ⟨s, by simp⟩)).2).trans hC'
  refine ⟨∏ s, M s, Finset.prod_ne_zero_iff.2 fun s _ => aux_sym_7333 s, ?_, ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun s _ => Nat.cast_ne_zero.2 (aux_sym_7333 s)]
    calc ∑ s, Real.log (M s : ℝ)
        ≤ ∑ s, (n s : ℝ) * finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) :=
          Finset.sum_le_sum fun s _ => (aux_sym_5417 s).trans
            (mul_le_mul_of_nonneg_left (hle s) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ = finrank ℚ F * ((∑ s, (n s : ℝ)) * C * (ht (fun t => φ i (a t)) + 1)) := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
  · intro v hna
    have aux_sym_1276 : ∀ m : ℕ, v (m : aux_sym_7787) ≤ 1 := fun m =>
      hna.apply_natCast_le_one (by simp) (by simp)
    rw [hf' v]
    set τ : AuxNs147 K := ⟨aux_sym_7787, φ i, v⟩
    have hT := (hS K T T).1 τ
    have h_step_12914 : 0 < v ((∏ s, M s : ℕ) : aux_sym_7787) :=
      v.pos (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun s _ => aux_sym_7333 s))
    have hMs : ∀ s, v ((∏ s, M s : ℕ) : aux_sym_7787) ≤ v (M s : aux_sym_7787) := fun s => by
      rw [Nat.cast_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
      exact mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun _ _ => aux_sym_1276 _)
    rcases eq_or_lt_of_le hT.1 with h0 | h_step_18917
    · rw [← h0, div_zero, mul_zero]
      exact zero_le_one
    rw [← mul_div_assoc, div_le_one h_step_18917]
    have h_step_49971 : τ.aux_decl_213 S ≤ τ.aux_decl_213 T / v ((∏ s, M s : ℕ) : aux_sym_7787) := by
      refine Real.iSup_le (fun s => ?_) (div_nonneg h_step_18917.le h_step_12914.le)
      rw [le_div_iff₀ h_step_12914]
      have hs : φ i s = φ i (c s) * φ i t₀ := by
        rw [← hmul s]
        congr 1
        exact (div_mul_cancel₀ _ ht₀).symm
      show v (φ i s) * _ ≤ _
      rw [hs, map_mul]
      calc v (φ i (c s)) * v (φ i t₀) * v ((∏ s, M s : ℕ) : aux_sym_7787)
          = v ((∏ s, M s : ℕ) : aux_sym_7787) * v (φ i (c s)) * v (φ i t₀) := by ring
        _ ≤ v (M s : aux_sym_7787) * v (φ i (c s)) * v (φ i t₀) := by gcongr; exact hMs s
        _ ≤ 1 * v (φ i t₀) := by gcongr; exact aux_sym_6589 s v hna
        _ = τ.v (τ.φ t₀) := one_mul _
        _ ≤ τ.aux_decl_213 T := hT.2.2.1 t₀ h_step_2942
    calc v ((∏ s, M s : ℕ) : aux_sym_7787) * τ.aux_decl_213 S ≤ v ((∏ s, M s : ℕ) : aux_sym_7787) * (τ.aux_decl_213 T / v ((∏ s, M s : ℕ) : aux_sym_7787)) :=
          mul_le_mul_of_nonneg_left h_step_49971 h_step_12914.le
      _ = τ.aux_decl_213 T := mul_div_cancel₀ _ h_step_12914.ne'

end aux_sym_5167.AuxNs6225.aux_sym_170
