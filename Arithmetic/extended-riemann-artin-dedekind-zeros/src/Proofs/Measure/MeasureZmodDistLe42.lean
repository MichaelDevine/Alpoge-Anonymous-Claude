module
public import Proofs.Measure.MeasureZmodDist58
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureZmodPrimeEq51

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3428

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs4137

section Laws

variable {w : aux_sym_9833.AuxNs1686}

theorem dist_le_lem_145 {κ : Type} [Fintype κ] {Γ : κ → Type} {h_step_54834 : ∀ k, aux_sym_1797 → Γ k} (hX : AuxNs2970 h_step_54834)
    {x x' : κ → w.A.M.F} (hx : ∀ k, aux_sym_34 (h_step_54834 k) (x k) ∧ (x k).aux_sym_181 = 0)
    (hx' : ∀ k, aux_sym_34 (h_step_54834 k) (x' k) ∧ (x' k).aux_sym_181 = 0) :
    dist (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') ≤ ∑ k, dist (x k) (x' k) := by
  obtain ⟨-, hd, -, -⟩ := dist_finset_eq_lem_9 (W := w.A.toAuxStruct53) (Z' := fun _ : aux_sym_1797 => ()) hX
    (AuxNs325.aux_lem_29309 (Loc.aux_decl_151 hX.1)) (fun k => aux_lem_16178 w.A (h_step_54834 k))
    (fun k y hy => ⟨aux_lem_17726 hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (AuxNs423.aux_sym_10174 (X := w.A.M.F) _)
    (AuxNs423.aux_sym_10174 (X := w.A.M.F) _)
  have h2 : dist (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
    simpa using hd
  have hS : 0 ≤ ∑ k, dist (x k) (x' k) := Finset.sum_nonneg fun k _ => dist_nonneg
  have hsq : ∑ k, dist (x k) (x' k) ^ 2 ≤ (∑ k, dist (x k) (x' k)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => dist (x j) (x' j)) (fun j _ => dist_nonneg) (Finset.mem_univ k))
      dist_nonneg
  have h0 := dist_nonneg (x := aux_sym_4518 Finset.univ x) (y := aux_sym_4518 Finset.univ x')
  nlinarith [sq_nonneg (dist (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') - ∑ k, dist (x k) (x' k))]

variable {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ]
  [DecidableEq (Pl ⊕ h_step_43816)] (e : aux_sym_6449 Pl h_step_43816 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)]

theorem finset_sum_lem (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N) (h_step_10233 : AuxNs2909 (aux_sym_352 B' Z)) (d : Pl ⊕ h_step_43816 → w.A.M.F)
    (hd : ∀ x, aux_sym_34 (fun o => split e Q (zmodDef_292 (B' o) (Z o)) x) (d x) ∧ (d x).aux_sym_181 = 0) :
    aux_sym_6129 (aux_sym_4518 Finset.univ d) (aux_sym_9505 w.A.toAuxStruct53 B') =
      ∑ x, aux_sym_6129 (d x) (aux_sym_9505 w.A.toAuxStruct53 fun o => split e Q (B' o) x) := by
  set aux_sym_9454 : ∀ x : Pl ⊕ h_step_43816, aux_sym_1797 → AuxNs445 e Q x × AuxNs445 e N x :=
    fun x o => (split e Q (B' o) x, split e N (Z o) x) with h_step_7449
  have hΦ : Function.Bijective fun V : Box Q × Box N =>
      (Equiv.arrowProdEquivProdArrow _ _ _).symm (Prod.map (split e Q) (split e N) V) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.bijective.comp ((aux_bijective_lem_5 e Q).prodMap (aux_bijective_lem_5 e N))
  have h_step_29740 : AuxNs2909 fun o x => aux_sym_9454 x o :=
    AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 (Equiv.ofBijective _ hΦ)) _ h_step_10233
  obtain ⟨-, h_step_39144⟩ := aux_iff_lem_1763.mp h_step_29740
  obtain ⟨h_step_11954, -, -⟩ := aux_sym_3104.mp h_step_10233
  have hsB : AuxNs2909 fun o => split e Q (B' o) := aux_lem_9246 e Q h_step_11954
  obtain ⟨h_step_25542, h_step_14125⟩ := aux_iff_lem_1763 (E := fun x o => split e Q (B' o) x) |>.mp hsB
  have h_step_37361 : aux_sym_9505 w.A.toAuxStruct53 B' = aux_sym_9505 w.A.toAuxStruct53 (fun o => split e Q (B' o)) := by
    have h_step_55675 : auxDef_10189 (fun o => split e Q (B' o)) B' := fun ω ω' h => by simp only [h]
    have h := dist_eq_lem_110 (W := w.A.toAuxStruct53) h_step_11954.1 h_step_55675
    rw [AuxNs2909.H h_step_11954, AuxNs2909.H hsB, Fintype.card_of_bijective (aux_bijective_lem_5 e Q), sub_self] at h
    exact dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  have h_step_41512 : aux_sym_9505 w.A.toAuxStruct53 (fun o => split e Q (B' o)) =
      aux_sym_4518 Finset.univ fun x => aux_sym_9505 w.A.toAuxStruct53 fun o => split e Q (B' o) x :=
    (aux_sym_9833.finset_eq_lem_162 w.A h_step_14125 (fun x => (h_step_25542 x).1)).symm
  rw [h_step_37361, h_step_41512]
  apply aux_sym_10207.aux_sym_7357.aux_sym_7504.finset_sum_eq_lem_75 h_step_39144
  · intro x
    refine ⟨aux_sym_10207.aux_sym_7357.aux_sym_7504.aux_lem_28815 ?_ (hd x).1, (hd x).2⟩
    intro ω ω' h
    simp only [h_step_7449, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases x with
    | inl π =>
      simp only [split] at h1 h2 ⊢
      funext i
      have a := congrFun h1 i
      have b := congrFun h2 i
      simp only [zmodDef_292]
      rw [a, b]
    | inr i =>
      simp only [split] at h1 h2 ⊢
      simp only [zmodDef_292]
      rw [h1, h2]
  · intro x
    refine ⟨aux_sym_10207.aux_sym_7357.aux_sym_7504.aux_lem_28815 ?_ (aux_sym_9660 (h_step_25542 x).1), AuxNs207.aux_eq_zero_lem_1193 _ (h_step_25542 x).1⟩
    intro ω ω' h
    exact congrArg Prod.fst h

theorem log_sum_eq_lem_25 (B : aux_sym_1797 → Box Q) (hB : AuxNs2909 B) :
    aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B) = √(∑ α, Real.log (Q α)) := by
  have h1 := aux_eq_lem_12804 (W := w.A.toAuxStruct53) hB.1
  rw [AuxNs2909.H hB, Fintype.card_pi] at h1
  simp only [ZMod.card] at h1
  rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α))] at h1
  rw [← h1, Real.sqrt_sq (aux_sym_6881 _)]

end Laws

section AuxNs4519

theorem aux_le_lem_1719 {T G t : ℝ} {R n : ℕ} (hT : 100 ≤ T) (h_step_41943 : T ≤ G) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (h_step_29166 : (n : ℝ) ≤ T) (hR : t * G ^ 5 + 2 ≤ R) : 2 * (t * G + 2) ≤ ((R / n : ℕ) : ℝ) := by
  have aux_sym_1930 : 0 < n := hn
  have hlt : R < R / n * n + n := Nat.lt_div_mul_add aux_sym_1930
  have h_step_16755 : (R : ℝ) < ((R / n : ℕ) : ℝ) * n + n := by exact_mod_cast hlt
  have hG : 100 ≤ G := le_trans hT h_step_41943
  have h_step_22317 : (n : ℝ) ≤ G := le_trans h_step_29166 h_step_41943
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_step_41509 : 0 ≤ G := by linarith
  have aux_sym_9449 : 0 ≤ t := by linarith
  have aux_sym_7803 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_7246 : 100 * G ≤ G ^ 2 := by nlinarith
  have key : (n : ℝ) * (2 * (t * G + 2) + 1) ≤ R := by
    have h1 : (n : ℝ) * (2 * (t * G + 2) + 1) ≤ G * (2 * (t * G + 2) + 1) :=
      mul_le_mul_of_nonneg_right h_step_22317 (by positivity)
    have h2 : G * (2 * (t * G + 2) + 1) ≤ t * G ^ 5 := by
      have h3 : G * (2 * (t * G + 2) + 1) = 2 * t * G ^ 2 + 5 * G := by ring
      rw [h3]
      have h4 : 5 * G ≤ 5 * t * G := by nlinarith
      have h5 : t * G ^ 2 * 7 ≤ t * G ^ 5 := by
        have : 7 * G ^ 2 ≤ G ^ 5 := by
          have aux_sym_10106 : G ^ 5 = G ^ 2 * G ^ 3 := by ring
          have h7 : 7 ≤ G ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hG 3]
          rw [aux_sym_10106]; nlinarith [sq_nonneg G]
        nlinarith
      have h_step_21241 : 5 * t * G ≤ 5 * t * G ^ 2 := by
        have : G ≤ G ^ 2 := by nlinarith
        nlinarith
      nlinarith
    linarith
  by_contra h_step_24159
  have hcon := not_le.mp h_step_24159
  have : (R : ℝ) < (2 * (t * G + 2) + 1) * n := by nlinarith
  nlinarith

theorem aux_sym_6813 {T t o h_step_46425 : ℝ} {p i M c c₁ : ℕ} (hT : 100 ≤ T) (ht : 1 ≤ t) (ho : 0 ≤ o)
    (h_step_52891 : o ≤ 2 * (T ^ c)⁻¹) (hc : c₁ + 10 ≤ c) (hM : M = 2 * p + i) (h_step_26114 : (M : ℝ) ≤ T ^ ((1 : ℝ) / 100))
    (h_step_27243 : 0 ≤ h_step_46425) (h_step_35626 : h_step_46425 ^ 2 ≤ M * T) :
    i * (T ^ (c₁ + 2))⁻¹ + h_step_46425 * ((2 * o + 22 / t) * (p + i) + (p * (4 * o + 4 / t) + i * (2 * o + 22 / t))) ≤
      (T ^ c₁)⁻¹ + 60 * M * h_step_46425 / t := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9449 : 0 < t := by linarith
  have h_step_51225 : (M : ℝ) ≤ T := by
    have h := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have h_step_41104 : (p : ℝ) ≤ M := by rw [hM]; push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i), (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have h_step_46975 : (i : ℝ) ≤ M := by rw [hM]; push_cast; linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have h_step_43725 : (M : ℝ) = 2 * p + i := by rw [hM]; push_cast; ring
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have aux_sym_8999 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have aux_sym_7333 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h_step_23940 : h_step_46425 ≤ T := by
    have h1 : h_step_46425 ^ 2 ≤ T ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ h_step_27243 aux_sym_4786.le (by norm_num)).mp h1
  have hsplit : h_step_46425 * ((2 * o + 22 / t) * (p + i) + (p * (4 * o + 4 / t) + i * (2 * o + 22 / t))) =
      h_step_46425 * o * (6 * p + 4 * i) + h_step_46425 / t * (26 * p + 44 * i) := by
    field_simp
    ring
  rw [hsplit]
  have hA : h_step_46425 / t * (26 * p + 44 * i) ≤ 60 * M * h_step_46425 / t := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right aux_sym_9449, h_step_43725]
    nlinarith
  set u : ℝ := (T ^ c₁)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hpow2 : (T ^ (c₁ + 2))⁻¹ = u / T ^ 2 := by
    rw [hu, pow_add, mul_inv, div_eq_mul_inv]
  have h_step_13241 : (T ^ c)⁻¹ ≤ u / T ^ 10 := by
    have h1 : T ^ (c₁ + 10) ≤ T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
    have h2 : (T ^ c)⁻¹ ≤ (T ^ (c₁ + 10))⁻¹ := inv_anti₀ (by positivity) h1
    rw [pow_add, mul_inv] at h2
    rw [hu, div_eq_mul_inv]
    exact h2
  have hB : (i : ℝ) * (T ^ (c₁ + 2))⁻¹ ≤ u / 100 := by
    rw [hpow2]
    have h1 : (i : ℝ) * (u / T ^ 2) ≤ T * (u / T ^ 2) := mul_le_mul_of_nonneg_right (le_trans h_step_46975 h_step_51225) (by positivity)
    have h2 : T * (u / T ^ 2) = u / T := by field_simp
    have h3 : u / T ≤ u / 100 := div_le_div_of_nonneg_left hu0.le (by norm_num) hT
    linarith
  have hC : h_step_46425 * o * (6 * p + 4 * i) ≤ u / 100 := by
    have aux_sym_10106 : 6 * (p : ℝ) + 4 * i ≤ 4 * M := by rw [h_step_43725]; linarith
    have h1 : h_step_46425 * o * (6 * p + 4 * i) ≤ T * (2 * (u / T ^ 10)) * (4 * T) := by
      have h_step_38745 : o ≤ 2 * (u / T ^ 10) := le_trans h_step_52891 (by linarith)
      have hpos : 0 ≤ 6 * (p : ℝ) + 4 * i := by positivity
      calc h_step_46425 * o * (6 * p + 4 * i) ≤ T * (2 * (u / T ^ 10)) * (6 * p + 4 * i) := by
            apply mul_le_mul_of_nonneg_right _ hpos
            exact mul_le_mul h_step_23940 h_step_38745 ho aux_sym_4786.le
        _ ≤ T * (2 * (u / T ^ 10)) * (4 * T) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : T * (2 * (u / T ^ 10)) * (4 * T) = 8 * u / T ^ 8 := by field_simp; ring
    have h3 : 8 * u / T ^ 8 ≤ u / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h4 : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
      nlinarith
    linarith
  linarith

end AuxNs4519

end aux_sym_10207.AuxNs3428
