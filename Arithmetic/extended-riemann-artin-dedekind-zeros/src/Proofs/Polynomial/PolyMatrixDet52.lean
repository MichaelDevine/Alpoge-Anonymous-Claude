module

public import Proofs.Polynomial.PolyMatrixFinset11
public import Proofs.Polynomial.PolyMatrixLog2
public import Proofs.Polynomial.PolyMatrixLogLe3
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasurePolyMatrixEq16

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs6776

def matrixDef_48 (x : OnePoint ℤ) : Matrix (Fin 2) (Fin 2) ℤ := x.elim !![0, 1; -1, 0] aux_sym_3825

private def aux_sym_111 (s : ℤ) (x : OnePoint ℤ) : ℤ := x.elim 1 (fun c => c - s)

private def prodDef_73 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) : ℤ := ∏ v, aux_sym_111 s (node v)

private def aux_sym_864 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (v : Fin k) : ℤ :=
  (node v).elim 0 (fun c => prodDef_73 node s / (c - s))

private def aux_sym_9676 (s M : ℤ) : Matrix (Fin 2) (Fin 2) ℚ := !![(s : ℚ), (M : ℚ); 1, 0]

private lemma aux_eq_lem_12152 (x : OnePoint ℤ) (s : ℤ) :
    (aux_sym_9362 ℚ (matrixDef_48 x)) 0 0 * (s : ℚ) + (aux_sym_9362 ℚ (matrixDef_48 x)) 0 1 * 1 = x.elim 1 (fun c => ((s - c : ℤ) : ℚ)) := by
  induction x using OnePoint.rec with
  | infty => simp [matrixDef_48, aux_sym_9362]
  | coe c => simp [matrixDef_48, aux_sym_9362, aux_sym_3825]; ring

private lemma aux_ne_zero_lem_95 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) {A : aux_sym_279} (E : AuxNs3693 A k)
    (h_step_5611 : ∀ v, E.aux_sym_9587 v = matrixDef_48 (node v)) (hoff : E.aux_sym_10349 ((s : ℚ), 1)) (v : Fin k) : aux_sym_111 s (node v) ≠ 0 := by
  have h := hoff.2 v
  rw [aux_sym_10033.AuxStruct29.aux_sym_378, E.cast v, h_step_5611 v] at h
  simp only at h
  rw [aux_eq_lem_12152] at h
  induction hx : node v using OnePoint.rec with
  | infty => simp [aux_sym_111]
  | coe c =>
    rw [hx] at h
    simp only [aux_sym_111, OnePoint.elim_some] at h ⊢
    intro h0
    apply h
    have : s - c = 0 := by omega
    simp [this]

private lemma aux_ne_zero_lem_954 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) {A : aux_sym_279} (E : AuxNs3693 A k)
    (h_step_5611 : ∀ v, E.aux_sym_9587 v = matrixDef_48 (node v)) (hoff : E.aux_sym_10349 ((s : ℚ), 1)) : prodDef_73 node s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => aux_ne_zero_lem_95 node s E h_step_5611 hoff v

private lemma aux_lem_12634 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (v : Fin k) (c : ℤ) (hc : node v = c) :
    c - s ∣ prodDef_73 node s := by
  have : aux_sym_111 s (node v) = c - s := by rw [hc]; rfl
  rw [← this]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ v)


private lemma aux_injective_lem_284 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (hM : prodDef_73 node s ≠ 0)
    (hinj : Function.Injective node) : Function.Injective (aux_sym_864 node s) := by
  intro v w h
  apply hinj
  unfold aux_sym_864 at h
  induction aux_sym_6589 : node v using OnePoint.rec with
  | infty =>
    induction hw : node w using OnePoint.rec with
    | infty => rfl
    | coe c =>
      rw [aux_sym_6589, hw] at h
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := aux_lem_12634 node s w c hw
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      rw [hq, Int.mul_ediv_cancel_left _ hc] at h
      rw [← h, mul_zero] at hq; exact absurd hq hM
  | coe c =>
    induction hw : node w using OnePoint.rec with
    | infty =>
      rw [aux_sym_6589, hw] at h
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := aux_lem_12634 node s v c aux_sym_6589
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      rw [hq, Int.mul_ediv_cancel_left _ hc] at h
      rw [h, mul_zero] at hq; exact absurd hq hM
    | coe c' =>
      rw [aux_sym_6589, hw] at h
      simp only [OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := aux_lem_12634 node s v c aux_sym_6589
      obtain ⟨q', hq'⟩ := aux_lem_12634 node s w c' hw
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      have hc' : c' - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq'; exact hM hq'
      have e1 : prodDef_73 node s / (c - s) = q := by rw [hq, Int.mul_ediv_cancel_left _ hc]
      have e2 : prodDef_73 node s / (c' - s) = q' := by rw [hq', Int.mul_ediv_cancel_left _ hc']
      rw [e1, e2] at h
      subst h
      have aux_sym_2439 : q ≠ 0 := by rintro h0; rw [h0, mul_zero] at hq; exact hM hq
      have : (c - s) * q = (c' - s) * q := by rw [← hq, ← hq']
      have := mul_right_cancel₀ aux_sym_2439 this
      have : c = c' := by omega
      rw [this]

private lemma aux_le_lem_7939 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (hM : prodDef_73 node s ≠ 0) (v : Fin k) :
    |aux_sym_864 node s v| ≤ ((prodDef_73 node s).natAbs : ℤ) := by
  unfold aux_sym_864
  induction aux_sym_6589 : node v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some]
    obtain ⟨q, hq⟩ := aux_lem_12634 node s v c aux_sym_6589
    have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
    rw [hq, Int.mul_ediv_cancel_left _ hc, Int.natCast_natAbs, abs_mul]
    have : 1 ≤ |c - s| := Int.one_le_abs hc
    nlinarith [abs_nonneg q]

private lemma aux_le_lem_6844 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (H : ℕ) (hH : 1 ≤ H)
    (hn : ∀ v (c : ℤ), node v = c → |c| ≤ H) : (((prodDef_73 node s).natAbs : ℤ) : ℝ) ≤ ((H : ℝ) + |(s : ℝ)|) ^ k := by
  have hz : ((prodDef_73 node s).natAbs : ℤ) ≤ ((H : ℤ) + |s|) ^ k := by
    rw [Int.natCast_natAbs, prodDef_73, Finset.abs_prod]
    calc ∏ v, |aux_sym_111 s (node v)| ≤ ∏ _v : Fin k, ((H : ℤ) + |s|) := by
          gcongr with v _
          induction aux_sym_6589 : node v using OnePoint.rec with
          | infty => simp [aux_sym_111]; have : (1 : ℤ) ≤ H := by exact_mod_cast hH
                     linarith [abs_nonneg s]
          | coe c =>
            simp only [aux_sym_111, OnePoint.elim_some]
            have := hn v c aux_sym_6589
            calc |c - s| ≤ |c| + |s| := abs_sub _ _
              _ ≤ _ := by linarith
      _ = _ := by simp
  have := (Int.cast_le (R := ℝ)).mpr hz
  simpa using this

private def matrixDetDef_18 {A : aux_sym_279} {k : ℕ} (E : AuxNs3693 A k) (s M : ℤ) (hM : M ≠ 0) : aux_sym_10033.AuxStruct29 A.M k where
  g v := E.g v * aux_sym_9676 s M
  det v := by
    rw [Matrix.det_mul]
    refine mul_ne_zero (E.det v) ?_
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    simpa [aux_sym_9676, Matrix.det_fin_two_of] using hM'
  aux_sym_6434 := by
    intro v w hvw h
    apply E.aux_sym_6434 hvw
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    simp only [Matrix.mul_apply, Fin.sum_univ_two, aux_sym_9676, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val'] at h
    apply mul_left_cancel₀ hM'
    linear_combination -h
  z := E.z
  R := E.R
  int := E.int

private def matrixDetFinsetDef {A : aux_sym_279} {k : ℕ} (E : AuxNs3693 A k) (n : Fin k → ℤ) (hn : Function.Injective n) :
    AuxNs3693 A k where
  g v := aux_sym_9362 ℚ (aux_sym_3825 (n v))
  det v := by simp [aux_sym_9362, aux_sym_3825, Matrix.det_fin_two]
  aux_sym_6434 := by
    intro v w hvw h
    apply hn.ne hvw
    simp [aux_sym_9362, aux_sym_3825] at h
    exact_mod_cast h.symm
  z := E.z
  R := E.R
  int := E.int
  aux_sym_9587 v := aux_sym_3825 (n v)
  cast _ := rfl
  one v := by simp [aux_sym_3825, Matrix.det_fin_two]
  fin := E.fin
  H := ∑ v, aux_sym_109 (aux_sym_3825 (n v))
  bound v := Finset.single_le_sum (f := fun v => aux_sym_109 (aux_sym_3825 (n v))) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)

private lemma aux_eq_lem_9234 {A : aux_sym_279} {k : ℕ} (E : AuxNs3693 A k) (node : Fin k → OnePoint ℤ) (s : ℤ)
    (hinj : Function.Injective node) (h_step_5611 : ∀ v, E.aux_sym_9587 v = matrixDef_48 (node v)) (hoff : E.aux_sym_10349 ((s : ℚ), 1)) :
    E.aux_sym_347 ((s : ℚ), 1) = (matrixDetFinsetDef E (aux_sym_864 node s)
      (aux_injective_lem_284 node s (aux_ne_zero_lem_954 node s E h_step_5611 hoff) hinj)).aux_sym_347 (1, 0) := by
  have hM := aux_ne_zero_lem_954 node s E h_step_5611 hoff
  set E2 := matrixDetFinsetDef E (aux_sym_864 node s) (aux_injective_lem_284 node s hM hinj) with aux_sym_2947
  have h_step_22888 : E2.aux_sym_10349 ((1 : ℚ), 0) := ⟨by simp, fun v => by simp [aux_sym_10033.AuxStruct29.aux_sym_378, E2, matrixDetFinsetDef, aux_sym_9362, aux_sym_3825]⟩
  rw [← E.toAuxStruct29.aux_eq_lem_13012 hoff, ← E2.toAuxStruct29.aux_eq_lem_13012 h_step_22888]
  have aux_sym_6395 : (aux_sym_9676 s (prodDef_73 node s)).det ≠ 0 := by
    have hM' : (prodDef_73 node s : ℚ) ≠ 0 := by exact_mod_cast hM
    simpa [aux_sym_9676, Matrix.det_fin_two_of] using hM'
  have h2 := aux_sym_10033.eq_of_matrix_det_lem_36 E.toAuxStruct29 (matrixDetDef_18 E s (prodDef_73 node s) hM) (aux_sym_9676 s (prodDef_73 node s)) aux_sym_6395
    (fun v => rfl) rfl ((1 : ℚ), 0)
  have hg : ∀ v, ∃ c : ℚ, E2.g ((Function.Embedding.refl (Fin k)) v) 0 =
      c • (matrixDetDef_18 E s (prodDef_73 node s) hM).g v 0 := by
    intro v
    simp only [Function.Embedding.refl_apply]
    induction aux_sym_6589 : node v using OnePoint.rec with
    | infty =>
      refine ⟨1, ?_⟩
      ext j
      fin_cases j <;> simp [E2, matrixDetFinsetDef, matrixDetDef_18, E.cast v, h_step_5611 v, aux_sym_6589, matrixDef_48, aux_sym_864, aux_sym_9676, aux_sym_9362, aux_sym_3825,
        Matrix.mul_apply, Fin.sum_univ_two]
    | coe c =>
      obtain ⟨q, hq⟩ := aux_lem_12634 node s v c aux_sym_6589
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      have h_step_27897 : aux_sym_864 node s v = q := by simp [aux_sym_864, aux_sym_6589, hq, Int.mul_ediv_cancel_left _ hc]
      have aux_sym_9897 : ((s : ℚ) - c) ≠ 0 := by
        intro h0; apply hc; have : (c : ℚ) - s = 0 := by linarith
        exact_mod_cast this
      refine ⟨1 / ((s : ℚ) - c), ?_⟩
      ext j
      fin_cases j
      · simp [E2, matrixDetFinsetDef, matrixDetDef_18, E.cast v, h_step_5611 v, aux_sym_6589, matrixDef_48, aux_sym_9676, aux_sym_9362, aux_sym_3825,
          Matrix.mul_apply, Fin.sum_univ_two]
        field_simp
        ring
      · simp [E2, matrixDetFinsetDef, matrixDetDef_18, E.cast v, h_step_5611 v, aux_sym_6589, matrixDef_48, aux_sym_9676, aux_sym_9362, aux_sym_3825,
          Matrix.mul_apply, Fin.sum_univ_two, h_step_27897, hq]
        field_simp
        ring
  have h3 := aux_sym_10033.sum_eq_lem_482 (matrixDetDef_18 E s (prodDef_73 node s) hM) E2.toAuxStruct29 (Function.Embedding.refl _)
    (fun _ => 0) hg (fun v => by simp [E2, matrixDetFinsetDef, matrixDetDef_18]) (fun w hw => absurd ⟨w, rfl⟩ hw)
    ((1 : ℚ), 0) 1 one_ne_zero
  simp only [one_smul, Finset.sum_const_zero, Int.cast_zero, aux_sym_6440.aux_eq_lem_6083] at h3
  rw [h3, h2]
  simp [aux_sym_9676]

private lemma log_le_lem_197 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (H : ℕ) (hk : 1 ≤ k) (hH : 1 ≤ H)
    (hn : ∀ v (c : ℤ), node v = c → |c| ≤ H) (hM : prodDef_73 node s ≠ 0) :
    Real.log (2 * ((prodDef_73 node s).natAbs : ℝ)) ≤ 2 * k * Real.log (2 * H + |(s : ℝ)|) := by
  have hb := aux_le_lem_6844 node s H hH hn
  push_cast at hb
  have h_step_47210 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set X : ℝ := 2 * H + |(s : ℝ)| with hX
  have hX2 : 2 ≤ X := by have := abs_nonneg (s : ℝ); linarith
  have hpos : (0 : ℝ) < 2 * ((prodDef_73 node s).natAbs : ℝ) := by
    have : (0 : ℝ) < ((prodDef_73 node s).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hM
    linarith
  have h1 : ((prodDef_73 node s).natAbs : ℝ) ≤ X ^ k := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (show (H : ℝ) + |(s : ℝ)| ≤ X by linarith) k)
    simpa using hb
  have h2 : 2 * ((prodDef_73 node s).natAbs : ℝ) ≤ X ^ (2 * k) := by
    calc 2 * ((prodDef_73 node s).natAbs : ℝ) ≤ X * X ^ k := by nlinarith [pow_pos (by linarith : (0 : ℝ) < X) k]
      _ = X ^ (k + 1) := by ring
      _ ≤ X ^ (2 * k) := pow_le_pow_right₀ (by linarith) (by  omega)
  calc Real.log (2 * ((prodDef_73 node s).natAbs : ℝ)) ≤ Real.log (X ^ (2 * k)) := Real.log_le_log hpos h2
    _ = 2 * k * Real.log X := by rw [Real.log_pow]; push_cast; ring

theorem log_sum_le_lem_14 : ∃ C : ℝ, ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (E : AuxNs3693 A k) (node : Fin k → OnePoint ℤ)
    (H R : ℕ) (s : ℤ), 1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v (c : ℤ), node v = c → |c| ≤ H) →
    (∀ v, E.aux_sym_9587 v = matrixDef_48 (node v)) → (∀ v, E.R v = R) → 1 ≤ R → E.aux_sym_10349 ((s : ℚ), 1) →
      d.D (E.aux_sym_347 ((s : ℚ), 1)) ≤ ∑ v, d.D (E.z v) +
        C * k ^ 2 * Real.log (2 * H + |(s : ℝ)|) * ∑ v, aux_sym_2804 (E.z v) ^ 2 + C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C0, aux_sym_9176⟩ := log_sum_le_lem_41
  refine ⟨2 * |C0|, ?_⟩
  intro A d k E node H R s hk hinj hH hn h_step_5611 hR hR1 hoff
  have hM := aux_ne_zero_lem_954 node s E h_step_5611 hoff
  have h_step_21209 := aux_injective_lem_284 node s hM hinj
  have hM1 : 1 ≤ (prodDef_73 node s).natAbs := Int.natAbs_pos.mpr hM
  have hb := aux_sym_9176 A d k (matrixDetFinsetDef E (aux_sym_864 node s) h_step_21209) (aux_sym_864 node s) (prodDef_73 node s).natAbs R hk h_step_21209 hM1
    (fun v => aux_le_lem_7939 node s hM v) (fun _ => rfl) hR hR1
  rw [aux_eq_lem_9234 E node s hinj h_step_5611 hoff]
  have hL := log_le_lem_197 node s H hk hH hn hM
  have hN : 0 ≤ ∑ v, aux_sym_2804 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_step_14704 : 0 ≤ Real.log (2 * ((prodDef_73 node s).natAbs : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ ((prodDef_73 node s).natAbs : ℝ) := by exact_mod_cast hM1
    linarith
  have aux_sym_6142 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_12408 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hLr : 0 ≤ Real.log (2 * k * R) := by
    apply Real.log_nonneg
    nlinarith
  have t1 : C0 * k * Real.log (2 * ((prodDef_73 node s).natAbs : ℝ)) * ∑ v, aux_sym_2804 (E.z v) ^ 2 ≤
      2 * |C0| * k ^ 2 * Real.log (2 * H + |(s : ℝ)|) * ∑ v, aux_sym_2804 (E.z v) ^ 2 := by
    have a1 : C0 * k * Real.log (2 * ((prodDef_73 node s).natAbs : ℝ)) * ∑ v, aux_sym_2804 (E.z v) ^ 2 ≤
        |C0| * (k * Real.log (2 * ((prodDef_73 node s).natAbs : ℝ)) * ∑ v, aux_sym_2804 (E.z v) ^ 2) := by
      have hp : 0 ≤ (k : ℝ) * Real.log (2 * ((prodDef_73 node s).natAbs : ℝ)) * ∑ v, aux_sym_2804 (E.z v) ^ 2 := by
        positivity
      calc _ = C0 * ((k : ℝ) * Real.log (2 * ((prodDef_73 node s).natAbs : ℝ)) * ∑ v, aux_sym_2804 (E.z v) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C0) hp
    have a2 : (k : ℝ) * Real.log (2 * ((prodDef_73 node s).natAbs : ℝ)) * ∑ v, aux_sym_2804 (E.z v) ^ 2 ≤
        k * (2 * k * Real.log (2 * H + |(s : ℝ)|)) * ∑ v, aux_sym_2804 (E.z v) ^ 2 := by gcongr
    calc _ ≤ |C0| * (k * Real.log (2 * ((prodDef_73 node s).natAbs : ℝ)) * ∑ v, aux_sym_2804 (E.z v) ^ 2) := a1
      _ ≤ |C0| * (k * (2 * k * Real.log (2 * H + |(s : ℝ)|)) * ∑ v, aux_sym_2804 (E.z v) ^ 2) := by gcongr
      _ = _ := by ring
  have t2 : C0 * k * R * Real.log (2 * k * R) ≤ 2 * |C0| * k * R * Real.log (2 * k * R) := by
    have : C0 ≤ 2 * |C0| := by linarith [le_abs_self C0, abs_nonneg C0]
    have hp : 0 ≤ (k : ℝ) * R * Real.log (2 * k * R) := by positivity
    nlinarith
  have e1 : ∑ v, d.D ((matrixDetFinsetDef E (aux_sym_864 node s) h_step_21209).z v) = ∑ v, d.D (E.z v) := rfl
  have e2 : ∑ v, aux_sym_2804 ((matrixDetFinsetDef E (aux_sym_864 node s) h_step_21209).z v) ^ 2 = ∑ v, aux_sym_2804 (E.z v) ^ 2 := rfl
  rw [e1, e2] at hb
  linarith

end AuxNs6776

end aux_sym_10207.aux_sym_4778
