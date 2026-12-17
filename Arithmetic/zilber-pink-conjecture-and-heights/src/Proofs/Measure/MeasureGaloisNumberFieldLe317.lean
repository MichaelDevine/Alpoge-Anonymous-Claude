module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs17
public import Proofs.Matrix.MatrixDetIdealLe3
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Matrix.MatrixDetRingHomEq23
public import Proofs.Matrix.MatrixIdealAlgHom
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_7491 {A : aux_sym_1797 → Prop} (h : ∀ o, ¬ A o) {r : ℝ} (hr : 0 ≤ r) : aux_sym_297 A ≤ r := by
  have hA : {o | A o} = ∅ := by ext o; simp [h o]
  simp [aux_sym_297, hA, hr]

theorem exp_card_le_of_log_lem_5 {D' : Type} [Fintype D'] [DecidableEq D'] {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 ≤ T)
    (h : (Fintype.card D' : ℝ) * Real.log q ≤ T) : (Fintype.card (aux_sym_8728 D' q) : ℝ) ≤ Real.exp (2 * T) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.2 (by linarith)

theorem aux_le_lem_6743 {K A e β T G D1 dg aux_sym_10648 ci X M : ℝ} (hβ : 0 < β) (hT : 1 ≤ T) (hK : T ^ 60 ≤ K) (hA : β ≤ A)
    (he : e ≤ β ^ 2 * T ^ 30) (h_step_9445 : K * G - 2 * e ≤ ci) (aux_sym_4448 : dg ≤ K * D1 + e) (hnr : 3 * aux_sym_10648 ≤ e)
    (hG : A * M + D1 ≤ G) (hc : (ci - dg - 6 * aux_sym_10648) / (K * A) ≤ X) : M - 20 * β * T ^ (-20 : ℤ) ≤ X := by
  have h_step_37854 : 0 < A := lt_of_lt_of_le hβ hA
  have h_step_54726 : 0 < T ^ 60 := by positivity
  have hK0 : 0 < K := lt_of_lt_of_le h_step_54726 hK
  have hKA : 0 < K * A := mul_pos hK0 h_step_37854
  have hnum : K * A * M - 5 * e ≤ ci - dg - 6 * aux_sym_10648 := by
    nlinarith [mul_le_mul_of_nonneg_left hG hK0.le]
  have h1 : T ^ (-20 : ℤ) * T ^ 60 = T ^ 40 := by
    rw [← zpow_natCast T 60, ← zpow_add₀ (ne_of_gt (by linarith)), show (-20 : ℤ) + ((60 : ℕ) : ℤ) = ((40 : ℕ) : ℤ) by norm_num,
      zpow_natCast]
  have h2 : T ^ 30 ≤ T ^ 40 := pow_le_pow_right₀ hT (by norm_num)
  have hTm : 0 ≤ T ^ (-20 : ℤ) := zpow_nonneg (by linarith) _
  have h_step_34892 : 5 * e ≤ 20 * β * T ^ (-20 : ℤ) * (K * A) := by
    calc 5 * e ≤ 5 * (β ^ 2 * T ^ 30) := by linarith
      _ ≤ 20 * (β ^ 2 * T ^ 40) := by
        have aux_sym_10106 := mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
        have h7 : 0 ≤ β ^ 2 * T ^ 30 := by positivity
        linarith
      _ = 20 * β * T ^ (-20 : ℤ) * (T ^ 60 * β) := by
        rw [show 20 * β * T ^ (-20 : ℤ) * (T ^ 60 * β) = 20 * β ^ 2 * (T ^ (-20 : ℤ) * T ^ 60) by ring, h1]; ring
      _ ≤ 20 * β * T ^ (-20 : ℤ) * (K * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hK hA hβ.le hK0.le) (by positivity)
  have h3 : 5 * e / (K * A) ≤ 20 * β * T ^ (-20 : ℤ) := (div_le_iff₀ hKA).2 h_step_34892
  have h4 : (K * A * M - 5 * e) / (K * A) = M - 5 * e / (K * A) := by
    rw [sub_div, mul_div_cancel_left₀ M hKA.ne']
  have h5 : (K * A * M - 5 * e) / (K * A) ≤ (ci - dg - 6 * aux_sym_10648) / (K * A) :=
    div_le_div_of_nonneg_right hnum hKA.le
  linarith

section AuxNs972

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

theorem aux_eq_lem_9960 (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) (hA : 0 ≤ aux_sym_7877.aux_sym_998) (i) :
    integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b i) = aux_sym_7877.aux_sym_998 * integralNnrealFinsetDef_3 sc.n (aux_sym_7877.a i) := by
  simp only [integralNnrealFinsetDef_3, AuxNs4655.b, NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc,
    integral_const_mul, Finset.mul_sum]

theorem le_of_nnreal_lem_57 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ integralNnrealFinsetDef_3 n a :=
  Finset.sum_nonneg fun _ _ =>
    setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)

theorem sum_eq_lem_600 (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) {lo hi t : ℝ} (h_step_3053 : aux_sym_7877.AuxNs6111 lo hi)
    (ht : hi ≤ t) :
    aux_sym_7877.aux_decl_973 t ∅ = t * ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), τ')) + aux_sym_7877.D₁ := by
  unfold AuxNs4655.aux_decl_973 AuxNs4655.D₁ integralNnrealFinsetDef_2
  rw [Finset.sum_empty, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun m _ => setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
  have hμ0 : 0 < μ := hμ
  have hb : ((aux_sym_7877.b (none, aux_sym_7877.τ) m μ : ℝ) - aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ) =
      (aux_sym_7877.aux_sym_998.toNNReal : ℝ) * ((aux_sym_7877.a (none, aux_sym_7877.τ) m μ : ℝ) - aux_sym_7877.a (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ) := by
    simp only [AuxNs4655.b, NNReal.coe_mul]; ring
  by_cases hd : (aux_sym_7877.a (none, aux_sym_7877.τ) m μ : ℝ) - aux_sym_7877.a (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ = 0
  · simp only [hb, hd, mul_zero, zero_mul, zero_div]
  · have aux_sym_2099 : min t μ = μ := min_eq_right ((h_step_3053 m μ hd).2.trans ht)
    simp only [aux_sym_2099]
    exact mul_div_cancel_right₀ _ hμ0.ne'

end AuxNs972

namespace AuxStruct29

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}
  (D : AuxStruct29 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p)

theorem dist_le_of_nnreal_lem_28 {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • aux_sym_9505 w.W Z) ≤ 3) :
    dist (t • aux_sym_9505 (w.A.res p.1.P) Z) ((w.res p).auxDef_6224 y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  rw [← aux_sym_9833.Field.AuxNs305.AuxNs6869.aux_eq_lem_6944 w.toAuxStruct6 p aux_sym_5944]
  change dist (t • (w.res p).auxDef_6224 (aux_sym_9505 w.W Z)) _ ≤ 3
  rw [← (w.res p).eq_of_nnreal_lem_449 t, dist_comm]
  exact (aux_sym_9833.Field.AuxStruct6.aux_lem_20003 w.toAuxStruct6 p y _).trans hy

theorem aux_eq_lem_10588 : D.auxDef_261 = (w.res p).aux_decl_713 D.cur.D.aux_sym_228 D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal := rfl

theorem aux_le_lem_1128 : 3 * aux_sym_2804 ((w.res p).auxDef_9229 D.cur.D.aux_sym_228) ≤ D.cur.err := by
  rw [(w.res p).aux_eq_lem_10174 D.cur.D.aux_sym_228 (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.aux_sym_7458

theorem aux_le_lem_6013 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem sum_eq_lem_183 :
    ∑ τ', integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), τ')) = D.aux_sym_7877.aux_sym_998 * D.aux_sym_1612 := by
  have hA : 0 ≤ D.aux_sym_7877.aux_sym_998 := g.fld_2271.le.trans D.aux_sym_7877.fld_529
  simp only [aux_eq_lem_9960 D.aux_sym_7877 hA, AuxStruct29.aux_sym_1612, Finset.mul_sum]

theorem le_of_nnreal_lem_193 (t : ℝ≥0) (aux_sym_799 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.aux_sym_1612 - D.o ≤ AuxNs4528.aux_sym_281 OnePoint.infty (t • D.aux_sym_7528 D.Y) D.auxDef_261 - D.auxDef_261.aux_sym_92 := by
  have hβ : 0 < g.β := g.fld_2271
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_37854 : 0 < D.aux_sym_7877.aux_sym_998 := lt_of_lt_of_le hβ D.aux_sym_7877.fld_529
  have h_step_46994 : (1 : ℝ) ≤ t := by exact_mod_cast aux_sym_799
  have hY : AuxNs2909 D.Y := D.aux_sym_7877.fld_499 (.inr ())
  obtain ⟨y, hyI, h_step_33282, hyg⟩ := D.cur.fld_2706 (t : ℝ) h_step_46994 ht' (aux_sym_8728 w.D (aux_sym_4014 (.inr ())))
    (exp_card_le_of_log_lem_5 aux_sym_4786.le (D.aux_sym_7877.log_card_fld_3 (.inr ())).2) D.Y hY (fun x => aux_sym_1850 (w.aux_decl_33 1) x)
    (aux_le_lem_7491 (fun o h => h rfl) (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have aux_sym_6395 : (toAuxStruct4 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [toAuxStruct4, Matrix.det_fin_two]
  have hF : toF (toAuxStruct4 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) = aux_sym_439 (OnePoint.infty : OnePoint L) := by
    rw [matrix_eq_lem_42]; ext i j; fin_cases i <;> fin_cases j <;> simp [toAuxStruct4, toF]
  have hgx : (toAuxStruct4 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      aux_sym_439 (OnePoint.infty : OnePoint (aux_sym_7243 p.1.P)) := by
    rw [matrix_eq_lem_42]; ext i j; fin_cases i <;> fin_cases j <;> simp [toAuxStruct4]
  have hc := (w.res p).le_of_matrix_det_lem_19 D.cur.D.aux_sym_228 D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal aux_sym_6395 hgx hyI
    (dist_le_of_nnreal_lem_28 hY.1 t y h_step_33282)
  rw [hF, Real.coe_toNNReal _ h_step_37854.le] at hc
  rw [aux_eq_lem_10588]
  have hG : D.aux_sym_7877.aux_sym_998 * (t * D.aux_sym_1612) + D.aux_sym_7877.D₁ ≤ D.aux_sym_7877.aux_decl_973 t ∅ := by
    rw [sum_eq_lem_600 D.aux_sym_7877 D.aux_sym_3054 ht, D.sum_eq_lem_183]; exact le_of_eq (by ring)
  unfold AuxStruct29.o
  exact aux_le_lem_6743 hβ (by linarith) D.aux_le_lem_6013 D.aux_sym_7877.fld_529 D.cur.aux_sym_6813 hyg D.cur.aux_sym_4155 D.aux_le_lem_1128 hG hc

theorem le_of_nnreal_lem_99 (t : ℝ≥0) (aux_sym_799 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (t • D.aux_sym_7528 D.aux_sym_7877.X) D.auxDef_261 - D.auxDef_261.aux_sym_92 := by
  have hβ : 0 < g.β := g.fld_2271
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_37854 : 0 < D.aux_sym_7877.aux_sym_998 := lt_of_lt_of_le hβ D.aux_sym_7877.fld_529
  have h_step_46994 : (1 : ℝ) ≤ t := by exact_mod_cast aux_sym_799
  have hX : AuxNs2909 D.aux_sym_7877.X := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 (E := D.aux_sym_7877.X) (E' := fun o => (D.aux_sym_7877.T₀ o, D.aux_sym_7877.T₁ o)) D.aux_sym_7877.aux_sym_4795
  have hu : ∀ v, D.aux_sym_7877.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.fld_2414 v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, h_step_33282, hyg⟩ := D.cur.number_field_log_fld_2 0 hu hh (t : ℝ) h_step_46994 ht' (aux_sym_8728 w.D N)
    (exp_card_le_of_log_lem_5 aux_sym_4786.le D.aux_sym_7877.log_card_fld_4.2) D.aux_sym_7877.X hX (fun x => aux_sym_1850 (w.aux_decl_33 1) x)
    (aux_le_lem_7491 (fun o h => h (by simp [AuxNs4655.V])) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have aux_sym_6395 : (auxDef_653 (D.aux_sym_7877.τ • (0 : 𝓞 L))).det = 1 := by simp [auxDef_653, Matrix.det_fin_two_of]
  have hgx : (auxDef_653 (D.aux_sym_7877.τ • (0 : 𝓞 L))).map p.1.ι =
      aux_sym_439 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [auxDef_653, aux_sym_439]
  have hc := (w.res p).le_of_matrix_det_lem_19 D.cur.D.aux_sym_228 D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal aux_sym_6395 hgx hyI
    (dist_le_of_nnreal_lem_28 hX.1 t y h_step_33282)
  rw [Real.coe_toNNReal _ h_step_37854.le] at hc
  rw [aux_eq_lem_10588]
  have hG : D.aux_sym_7877.aux_sym_998 * 0 + D.aux_sym_7877.D₁ ≤ D.aux_sym_7877.aux_decl_973 t ∅ := by
    rw [sum_eq_lem_600 D.aux_sym_7877 D.aux_sym_3054 ht, mul_zero, zero_add]
    exact le_add_of_nonneg_left (mul_nonneg t.2 (Finset.sum_nonneg fun _ _ => le_of_nnreal_lem_57 _ _))
  have h := aux_le_lem_6743 hβ (by linarith) D.aux_le_lem_6013 D.aux_sym_7877.fld_529 D.cur.aux_sym_6813 hyg D.cur.aux_sym_4155 D.aux_le_lem_1128 hG hc
  unfold AuxStruct29.o
  linarith

end AuxStruct29

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601
