import Proofs.Valuation.ValuationAlgHomSubringEq2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aeval_lem_44 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {K : IntermediateField Ω F}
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

theorem aux_lem_19729 : auxDef_8784 := by
  intro h_step_15831 h_step_35702 h_step_35244 h_step_52494 h_step_41784 hSE h_step_3064 L Ω F _ _ _ _ _ b hb w z a hw hfin hc hz
  have : FiniteDimensional Ω⟮z⟯ F := hfin
  have aux_sym_8683 : ∀ r : Ω⟮z⟯, w (a r) ≤ w r := h_step_3064 L Ω F b hb w z a hw hc hz
  have aux_sym_6778 : Transcendental Ω z := ((h_step_15831 L Ω F b hb) w z hw).2.1
  obtain ⟨n, v, h_step_41242, h_step_756⟩ := h_step_52494 L Ω F b hb z aux_sym_6778 hfin
  obtain ⟨i0, aux_sym_8999⟩ := (h_step_756 w).1 hw
  obtain ⟨r, e, h_step_26873, h_step_2341⟩ := h_step_41784 L Ω F b hb z (Fin (n + 1)) v i0 hfin h_step_756
  have h_step_15207 : ∀ c : Fin r → Ω⟮z⟯, valuationNnrealFinsetDef_2 v (∑ i, c i • e i) = Finset.univ.sup fun i => w (c i : F) := by
    intro c
    rw [h_step_2341 c]
    simp only [Valuation.comap_apply, IntermediateField.algebraMap_apply, aux_sym_8999]
  have he1 : ∀ k, valuationNnrealFinsetDef_2 v (e k) = 1 := by
    intro k
    have h := h_step_15207 (Pi.single k 1)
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
  have h_step_28213 : ∀ f, w f ≤ valuationNnrealFinsetDef_2 v f := fun f => aux_sym_8999 ▸ le_of_valuation_nnreal_lem_3 v f i0
  have hbound : ∀ C : ℝ≥0, 1 ≤ C → (∀ j, w (a (e j)) ≤ C) → ∀ f, w (a f) ≤ C * valuationNnrealFinsetDef_2 v f := by
    intro C aux_sym_9197 h_step_16956 f
    have hf : f ∈ Submodule.span Ω⟮z⟯ (Set.range e) := by rw [h_step_26873]; exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω⟮z⟯).1 hf
    rw [h_step_15207, map_sum]
    apply Valuation.map_sum_le
    intro k _
    have h_step_54076 : w (c k : F) ≤ Finset.univ.sup fun i => w (c i : F) :=
      Finset.le_sup (f := fun i => w (c i : F)) (Finset.mem_univ k)
    have h_step_44514 : w (e k) ≤ 1 := (h_step_28213 (e k)).trans (he1 k).le
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply Valuation.map_add_le
    · rw [map_mul, mul_comm C]
      exact mul_le_mul' h_step_54076 (h_step_16956 k)
    · rw [map_mul]
      calc w (e k) * w (a (c k : F)) ≤ 1 * w (c k : F) := mul_le_mul' h_step_44514 (aux_sym_8683 (c k))
        _ ≤ C * Finset.univ.sup fun i => w (c i : F) := by
          rw [one_mul]; exact h_step_54076.trans (le_mul_of_one_le_left (by positivity) aux_sym_9197)
  have aux_sym_3246 : ∀ j, w (a (e j)) ≤ 1 := by
    by_contra hcon
    simp only [not_forall, not_le] at hcon
    obtain ⟨aux_sym_7167, hj1⟩ := hcon
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => w (a (e j))) ⟨aux_sym_7167, Finset.mem_univ _⟩
    have h_step_19445 : 1 < w (a (e j)) := lt_of_lt_of_le hj1 (hj aux_sym_7167 (Finset.mem_univ _))
    have h_step_30018 := hbound (w (a (e j))) h_step_19445.le (fun k => hj k (Finset.mem_univ _))
    have h_step_54970 : ∀ i, v i (e j) ≤ 1 := fun i => (le_of_valuation_nnreal_lem_3 v (e j) i).trans (he1 j).le
    obtain ⟨q, hq⟩ := hSE L Ω F b hb z (Fin (n + 1)) v hfin h_step_756 (e j) h_step_54970
    obtain ⟨hqc, -, h_step_8192⟩ := hq i0
    rw [aux_sym_8999] at hqc h_step_8192
    have hsum : w (q.sum fun k c => e j ^ k * a (c : F)) ≤ 1 := by
      rw [Polynomial.sum_def]
      apply Valuation.map_sum_le
      intro k _
      rw [map_mul, map_pow]
      have h_step_32866 : w (e j) ≤ 1 := aux_sym_8999 ▸ h_step_54970 i0
      calc w (e j) ^ k * w (a (q.coeff k : F)) ≤ 1 * 1 :=
            mul_le_mul' (pow_le_one₀ (by positivity) h_step_32866) ((aux_sym_8683 _).trans (hqc k))
        _ = 1 := one_mul 1
    have h_step_7688 : w (aeval (e j) (derivative q) * a (e j)) = w (a (e j)) := by
      rw [map_mul, h_step_8192, one_mul]
    have heq : w (a (aeval (e j) q)) = w (a (e j)) := by
      rw [aeval_lem_44, w.map_add_eq_of_lt_left (by rw [h_step_7688]; exact lt_of_le_of_lt hsum h_step_19445), h_step_7688]
    have h_step_44533 : valuationNnrealFinsetDef_2 v (aeval (e j) q) < 1 := (iff_of_valuation_nnreal_lem_8 one_pos).2 fun i => (hq i).2.1
    have h := h_step_30018 (aeval (e j) q)
    rw [heq] at h
    exact absurd h (not_le.2 (mul_lt_of_lt_one_right (lt_trans one_pos h_step_19445) h_step_44533))
  have hsup : ∀ f, w (a f) ≤ valuationNnrealFinsetDef_2 v f := fun f => by
    simpa using hbound 1 le_rfl aux_sym_3246 f
  intro f
  by_cases hf : f = 0
  · simp [hf]
  have hwf : 0 < w f := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hf)
  have aux_sym_7333 : 0 < valuationNnrealFinsetDef_2 v f := lt_of_lt_of_le hwf (h_step_28213 f)
  have hs0 : 0 < w f / valuationNnrealFinsetDef_2 v f := div_pos hwf aux_sym_7333
  have hs1 : w f / valuationNnrealFinsetDef_2 v f ≤ 1 := div_le_one_of_le₀ (h_step_28213 f) (by positivity)
  have aux_sym_9549 : ∀ i, AuxNs652 b (v i) := fun i =>
    (h_step_35702 L Ω F b hb (v i) z ((h_step_756 (v i)).2 ⟨i, rfl⟩)).2.2 inferInstance
  obtain ⟨u, hu⟩ := h_step_35244 L Ω F b hb (Fin (n + 1)) v h_step_41242 aux_sym_9549 (fun i => if i = i0 then 1 else 0)
    (w f / valuationNnrealFinsetDef_2 v f) hs0
  have hu0 : w (u - 1) < 1 := by
    have := hu i0
    simp only [aux_sym_8999, ↓reduceIte] at this
    exact lt_of_lt_of_le this hs1
  have hwu : w u = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := 1) (y := u) (by rw [map_one]; exact hu0)
    rwa [map_one] at this
  have h_step_4318 : ∀ i, i ≠ i0 → v i u < w f / valuationNnrealFinsetDef_2 v f := by
    intro i hi
    have := hu i
    simpa [hi] using this
  have aux_sym_10045 : valuationNnrealFinsetDef_2 v u ≤ 1 := iff_of_valuation_nnreal_lem_6.2 fun i => by
    by_cases hi : i = i0
    · rw [hi, aux_sym_8999, hwu]
    · exact (h_step_4318 i hi).le.trans hs1
  have h_step_26989 : valuationNnrealFinsetDef_2 v (u * f) ≤ w f := iff_of_valuation_nnreal_lem_6.2 fun i => by
    by_cases hi : i = i0
    · rw [hi, aux_sym_8999, map_mul, hwu, one_mul]
    · rw [map_mul]
      calc v i u * v i f ≤ (w f / valuationNnrealFinsetDef_2 v f) * valuationNnrealFinsetDef_2 v f := mul_le_mul' (h_step_4318 i hi).le (le_of_valuation_nnreal_lem_3 v f i)
        _ = w f := div_mul_cancel₀ _ (ne_of_gt aux_sym_7333)
  have h_step_2030 : u * a f = a (u * f) - f * a u := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have h1 : w (a (u * f)) ≤ w f := (hsup _).trans h_step_26989
  have h2 : w (f * a u) ≤ w f := by
    rw [map_mul]; exact mul_le_of_le_one_right (by positivity) ((hsup u).trans aux_sym_10045)
  calc w (a f) = w (u * a f) := by rw [map_mul, hwu, one_mul]
    _ = w (a (u * f) - f * a u) := by rw [h_step_2030]
    _ ≤ max (w (a (u * f))) (w (f * a u)) := Valuation.map_sub _ _ _
    _ ≤ w f := max_le h1 h2

end aux_sym_5167.AuxNs6291.AuxNs6813
