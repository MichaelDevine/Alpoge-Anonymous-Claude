import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem deriv_eq_lem_508 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {K : IntermediateField Ω F}
    (a : Derivation ℤ F F) (e : F) (q : Polynomial K) :
    a (aeval e q) = aeval e (derivative q) * a e + q.sum (fun k c => e ^ k * a (c : F)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, derivative_add, map_add, hp, hq, Polynomial.sum_add_index]
    · ring
    · intro i; simp
    · intro i c c'; simp [mul_add]
  | monomial n c =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Derivation.leibniz, Derivation.leibniz_pow]
    have hn : ((n : K) : F) = (n : F) := map_natCast (algebraMap K F) n
    simp only [IntermediateField.algebraMap_apply, smul_eq_mul, nsmul_eq_mul, IntermediateField.coe_mul, hn]
    ring

theorem artin_galois_eq_lem_6148 : IsMatrixLinearEqPred1216 := by
  intro h_eq_hyp_2758 h_step_hyp_40434 h_eq_hyp_6110 h_eq_hyp_9156 h_eq_hyp_7290 hSE h_le_hyp_866 L Ω F _ _ _ _ _ b hb w z a hw hfin hc hz
  have : FiniteDimensional Ω⟮z⟯ F := hfin
  have log_height_finrank_le_lem_62 : ∀ r : Ω⟮z⟯, w (a r) ≤ w r := h_le_hyp_866 L Ω F b hb w z a hw hc hz
  have matrix_linear_mem_lem_1702 : Transcendental Ω z := ((h_eq_hyp_2758 L Ω F b hb) w z hw).2.1
  obtain ⟨n, v, h_eq_hyp_7176, h_step_hyp_914⟩ := h_eq_hyp_9156 L Ω F b hb z matrix_linear_mem_lem_1702 hfin
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := (h_step_hyp_914 w).1 hw
  obtain ⟨r, e, h_mem_hyp_2074, h_step_hyp_2712⟩ := h_eq_hyp_7290 L Ω F b hb z (Fin (n + 1)) v i0 hfin h_step_hyp_914
  have h_step_hyp_17228 : ∀ c : Fin r → Ω⟮z⟯, coreArithmeticDef_744 v (∑ i, c i • e i) = Finset.univ.sup fun i => w (c i : F) := by
    intro c
    rw [h_step_hyp_2712 c]
    simp only [Valuation.comap_apply, IntermediateField.algebraMap_apply, matrix_linear_eq_zero_lem_1390]
  have he1 : ∀ k, coreArithmeticDef_744 v (e k) = 1 := by
    intro k
    have h := h_step_hyp_17228 (Pi.single k 1)
    have hs : ∑ i, (Pi.single k (1 : Ω⟮z⟯) : Fin r → Ω⟮z⟯) i • e i = e k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · simp
    rw [hs] at h
    rw [h]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    · have := Finset.le_sup (f := fun i => w ((Pi.single k (1 : Ω⟮z⟯) : Fin r → Ω⟮z⟯) i : F))
        (Finset.mem_univ k)
      simpa using this
  have h_val_hyp_170 : ∀ f, w f ≤ coreArithmeticDef_744 v f := fun f => matrix_linear_eq_zero_lem_1390 ▸ core_arithmetic_iff_lem_194 v f i0
  have hbound : ∀ C : ℝ≥0, 1 ≤ C → (∀ j, w (a (e j)) ≤ C) → ∀ f, w (a f) ≤ C * coreArithmeticDef_744 v f := by
    intro C val_fld_5610 h_mem_hyp_1386 f
    have hf : f ∈ Submodule.span Ω⟮z⟯ (Set.range e) := by rw [h_mem_hyp_2074]; exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω⟮z⟯).1 hf
    rw [h_step_hyp_17228, map_sum]
    apply Valuation.map_sum_le
    intro k _
    have h_eq_hyp_9468 : w (c k : F) ≤ Finset.univ.sup fun i => w (c i : F) :=
      Finset.le_sup (f := fun i => w (c i : F)) (Finset.mem_univ k)
    have h_le_hyp_12408 : w (e k) ≤ 1 := (h_val_hyp_170 (e k)).trans (he1 k).le
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply Valuation.map_add_le
    · rw [map_mul, mul_comm C]
      exact mul_le_mul' h_eq_hyp_9468 (h_mem_hyp_1386 k)
    · rw [map_mul]
      calc w (e k) * w (a (c k : F)) ≤ 1 * w (c k : F) := mul_le_mul' h_le_hyp_12408 (log_height_finrank_le_lem_62 (c k))
        _ ≤ C * Finset.univ.sup fun i => w (c i : F) := by
          rw [one_mul]; exact h_eq_hyp_9468.trans (le_mul_of_one_le_left (by positivity) val_fld_5610)
  have core_arithmetic_eq_lem_7230 : ∀ j, w (a (e j)) ≤ 1 := by
    by_contra hcon
    simp only [not_forall, not_le] at hcon
    obtain ⟨mvpolyPolyDef_950, hj1⟩ := hcon
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => w (a (e j))) ⟨mvpolyPolyDef_950, Finset.mem_univ _⟩
    have h_step_hyp_21996 : 1 < w (a (e j)) := lt_of_lt_of_le hj1 (hj mvpolyPolyDef_950 (Finset.mem_univ _))
    have h_mem_hyp_2310 := hbound (w (a (e j))) h_step_hyp_21996.le (fun k => hj k (Finset.mem_univ _))
    have h_step_hyp_62094 : ∀ i, v i (e j) ≤ 1 := fun i => (core_arithmetic_iff_lem_194 v (e j) i).trans (he1 j).le
    obtain ⟨q, hq⟩ := hSE L Ω F b hb z (Fin (n + 1)) v hfin h_step_hyp_914 (e j) h_step_hyp_62094
    obtain ⟨hqc, -, h_step_hyp_9328⟩ := hq i0
    rw [matrix_linear_eq_zero_lem_1390] at hqc h_step_hyp_9328
    have hsum : w (q.sum fun k c => e j ^ k * a (c : F)) ≤ 1 := by
      rw [Polynomial.sum_def]
      apply Valuation.map_sum_le
      intro k _
      rw [map_mul, map_pow]
      have h_step_hyp_37220 : w (e j) ≤ 1 := matrix_linear_eq_zero_lem_1390 ▸ h_step_hyp_62094 i0
      calc w (e j) ^ k * w (a (q.coeff k : F)) ≤ 1 * 1 :=
            mul_le_mul' (pow_le_one₀ (by positivity) h_step_hyp_37220) ((log_height_finrank_le_lem_62 _).trans (hqc k))
        _ = 1 := one_mul 1
    have h_eq_hyp_1326 : w (aeval (e j) (derivative q) * a (e j)) = w (a (e j)) := by
      rw [map_mul, h_step_hyp_9328, one_mul]
    have heq : w (a (aeval (e j) q)) = w (a (e j)) := by
      rw [deriv_eq_lem_508, w.map_add_eq_of_lt_left (by rw [h_eq_hyp_1326]; exact lt_of_le_of_lt hsum h_step_hyp_21996), h_eq_hyp_1326]
    have h_step_hyp_50306 : coreArithmeticDef_744 v (aeval (e j) q) < 1 := (core_arithmetic_iff_lem_974 one_pos).2 fun i => (hq i).2.1
    have h := h_mem_hyp_2310 (aeval (e j) q)
    rw [heq] at h
    exact absurd h (not_le.2 (mul_lt_of_lt_one_right (lt_trans one_pos h_step_hyp_21996) h_step_hyp_50306))
  have hsup : ∀ f, w (a f) ≤ coreArithmeticDef_744 v f := fun f => by
    simpa using hbound 1 le_rfl core_arithmetic_eq_lem_7230 f
  intro f
  by_cases hf : f = 0
  · simp [hf]
  have hwf : 0 < w f := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hf)
  have prop_fld_1538 : 0 < coreArithmeticDef_744 v f := lt_of_lt_of_le hwf (h_val_hyp_170 f)
  have hs0 : 0 < w f / coreArithmeticDef_744 v f := div_pos hwf prop_fld_1538
  have hs1 : w f / coreArithmeticDef_744 v f ≤ 1 := div_le_one_of_le₀ (h_val_hyp_170 f) (by positivity)
  have schemes_curves_eq_lem_3492 : ∀ i, SchemesCurvesNs66 b (v i) := fun i =>
    (h_step_hyp_40434 L Ω F b hb (v i) z ((h_step_hyp_914 (v i)).2 ⟨i, rfl⟩)).2.2 inferInstance
  obtain ⟨u, hu⟩ := h_eq_hyp_6110 L Ω F b hb (Fin (n + 1)) v h_eq_hyp_7176 schemes_curves_eq_lem_3492 (fun i => if i = i0 then 1 else 0)
    (w f / coreArithmeticDef_744 v f) hs0
  have hu0 : w (u - 1) < 1 := by
    have := hu i0
    simp only [matrix_linear_eq_zero_lem_1390, ↓reduceIte] at this
    exact lt_of_lt_of_le this hs1
  have hwu : w u = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := 1) (y := u) (by rw [map_one]; exact hu0)
    rwa [map_one] at this
  have h_step_hyp_4914 : ∀ i, i ≠ i0 → v i u < w f / coreArithmeticDef_744 v f := by
    intro i hi
    have := hu i
    simpa [hi] using this
  have artin_galois_eq_lem_9628 : coreArithmeticDef_744 v u ≤ 1 := core_arithmetic_iff_lem_324.2 fun i => by
    by_cases hi : i = i0
    · rw [hi, matrix_linear_eq_zero_lem_1390, hwu]
    · exact (h_step_hyp_4914 i hi).le.trans hs1
  have h_ne_zero_hyp_970 : coreArithmeticDef_744 v (u * f) ≤ w f := core_arithmetic_iff_lem_324.2 fun i => by
    by_cases hi : i = i0
    · rw [hi, matrix_linear_eq_zero_lem_1390, map_mul, hwu, one_mul]
    · rw [map_mul]
      calc v i u * v i f ≤ (w f / coreArithmeticDef_744 v f) * coreArithmeticDef_744 v f := mul_le_mul' (h_step_hyp_4914 i hi).le (core_arithmetic_iff_lem_194 v f i)
        _ = w f := div_mul_cancel₀ _ (ne_of_gt prop_fld_1538)
  have h_eq_hyp_322 : u * a f = a (u * f) - f * a u := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have h1 : w (a (u * f)) ≤ w f := (hsup _).trans h_ne_zero_hyp_970
  have h2 : w (f * a u) ≤ w f := by
    rw [map_mul]; exact mul_le_of_le_one_right (by positivity) ((hsup u).trans artin_galois_eq_lem_9628)
  calc w (a f) = w (u * a f) := by rw [map_mul, hwu, one_mul]
    _ = w (a (u * f) - f * a u) := by rw [h_eq_hyp_322]
    _ ≤ max (w (a (u * f))) (w (f * a u)) := Valuation.map_sub _ _ _
    _ ≤ w f := max_le h1 h2

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
