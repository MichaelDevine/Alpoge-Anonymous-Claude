module

public import Proofs.Matrix.MatrixSubmoduleNnrealExists
public import Proofs.Matrix.MatrixSubmoduleLogEq
public import Proofs.Measure.MeasureMatrixDetLe7
public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Polynomial.PolyMatrixDetEq23
public import Proofs.Matrix.MatrixSubmoduleRingHom6
public import Proofs.Matrix.MatrixEnnrealCardLe2
public import Proofs.Matrix.MatrixEnnrealEqZero2
public import Proofs.Matrix.MatrixDetRingHomNeZero4
public import Proofs.Matrix.MatrixSubmoduleEnnrealLe4
public import Proofs.Matrix.MatrixFinsetEvalIff

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.AuxNs3464
open aux_sym_4249 aux_sym_10020 aux_sym_1256

variable {A : aux_sym_279} {k : ℕ}

theorem aux_lem_18999 (E : aux_sym_279.AuxNs3693 A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.AuxNs457 (iInfDef_7 E s n e) :=
  aux_sym_279.i_inf_lem_4 fun v => aux_sym_279.of_matrix_lem_316 _ (aux_sym_279.aux_lem_25029 fun _ => (E.fin v).2 _)

theorem eq_of_matrix_det_lem_42 (g : Matrix (Fin 2) (Fin 2) ℚ) (hg : g.det ≠ 0) (e : ℕ) :
    aux_sym_10033.matrixDef_277 g e * aux_sym_10033.matrixDef_277 g⁻¹ e = 1 := by
  rw [← aux_sym_10033.eq_of_matrix_lem_552, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), aux_sym_10033.matrix_eq_lem_212]

theorem aux_le_lem_7962 (E : aux_sym_279.AuxNs3693 A k) (v : Fin k) (a : ℤ) (e : ℕ) {U : A.M.Sub Unit}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℕ))) : AuxStruct26.Sub.pow (Fin e) U ≤ auxDef_3330 E v a e := by
  rw [← AuxStruct26.Sub.aux_eq_lem_240 (eq_of_matrix_det_lem_42 (E.g v) (E.det v) e) U]
  refine AuxStruct26.Sub.aux_lem_91 _ ?_
  rw [← aux_sym_10033.AuxNs1519.aux_lem_13448]
  exact aux_sym_10033.aux_le_lem_1151 hU

theorem matrix_lem_40 {ι : Type} [Fintype ι] [DecidableEq ι] (q : ℤ) :
    aux_sym_9362 ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext i j
  simp only [aux_sym_9362, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem aux_sym_6723 (hk : 1 ≤ k) (E : aux_sym_279.AuxNs3693 A k) : 1 ≤ E.H := by
  by_contra h
  have hH : E.H = 0 := by omega
  have hb := E.bound ⟨0, hk⟩
  rw [hH] at hb
  have hz : E.aux_sym_9587 ⟨0, hk⟩ = 0 := by
    ext i j
    have hij : (E.aux_sym_9587 ⟨0, hk⟩ i j).natAbs ≤ aux_sym_109 (E.aux_sym_9587 ⟨0, hk⟩) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.aux_sym_9587 ⟨0, hk⟩ p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    exact Int.natAbs_eq_zero.mp (by omega)
  have h1 := E.one ⟨0, hk⟩
  rw [hz, Matrix.det_zero] at h1
  exact zero_ne_one h1

theorem sum_le_lem_338 (hk : 1 ≤ k) (E : aux_sym_279.AuxNs3693 A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : AuxNs5809 E s W) : 1 ≤ ∑ v, s v :=
  (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ _))


theorem sum_le_lem_116 (hk : 1 ≤ k) (E : aux_sym_279.AuxNs3693 A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : AuxNs5809 E s W) (n : ℤ) :
    aux_sym_3844.aux_sym_6360 (aux_sym_279.aux_decl_764 (iInfDef_7 E s n (2 * ∑ v, s v + 1))
        (aux_sym_10033.aux_sym_3244 fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 (W (n - 3)) := by
  have aux_sym_5024 : ∀ p : (Σ v, Fin (s v)), (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [aux_sym_279.aux_decl_764, aux_sym_3844.aux_eq_lem_431, aux_sym_10033.sum_eq_lem_866]
  have h1 := sum_le_lem_435 E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), aux_sym_3844.aux_sym_6360 ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) ≤
      ∑ _p : (Σ v, Fin (s v)), aux_sym_3844.aux_sym_6360 (W (n - 3)) :=
    Finset.sum_le_sum fun p _ => aux_sym_3844.aux_le_lem_1915 (aux_sym_5024 p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), aux_sym_3844.aux_sym_6360 (W (n - 3)) = (∑ v, s v : ℕ) * aux_sym_3844.aux_sym_6360 (W (n - 3)) := by
    simp [Finset.sum_const, Fintype.card_sigma]
  push_cast at h1 h2 h3 ⊢
  linarith

theorem log_sum_le_lem_59 (d : AuxNs273 A) (hk : 1 ≤ k) (E : aux_sym_279.AuxNs3693 A k) (h₀ : E.aux_sym_10349 (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : AuxNs5809 E s W) (n : ℤ) :
    d.deg (iInfDef_7 E s n (2 * ∑ v, s v + 1)) +
        ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) -
        12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (aux_sym_3844.aux_sym_6360 (W (n - 3)) - aux_sym_3844.aux_sym_6360 (W (n + 2))) -
        36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
      d.deg (iInfDef_7 E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) := by
  have h_step_51692 := sum_le_lem_338 hk E hW
  have h_step_6656 := aux_sym_6723 hk E
  obtain ⟨aux_sym_1905, hinj, hN, h_step_40784⟩ := matrix_sum_exists_lem hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  set Z := aux_sym_10033.aux_sym_3244 fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) with aux_sym_5944
  have h_step_10824 : ∀ p : (Σ v, Fin (s v)), A.AuxNs457 ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) :=
    fun p => (E.fin p.1).2 _
  have h_step_24194 : A.AuxNs457 (aux_sym_279.aux_decl_764 (iInfDef_7 E s n (2 * ∑ v, s v + 1)) Z) :=
    aux_sym_279.aux_lem_33532 (aux_lem_18999 E s n _) (aux_sym_279.aux_lem_25029 h_step_10824)
  have h_step_16790 : A.AuxNs457 (AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    rw [← aux_sym_10033.AuxNs1519.aux_lem_13448]
    exact aux_sym_279.aux_lem_25029 fun _ => hW.word _
  have hle : AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      aux_sym_279.aux_decl_764 (iInfDef_7 E s n (2 * ∑ v, s v + 1)) Z := by
    rw [AuxStruct26.Sub.aux_eq_lem_568]
    refine AuxStruct26.Sub.aux_le_lem_2000 (le_iInf fun v => aux_le_lem_7962 E v _ _ fun i => ?_) ?_
    · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
      have h2 := hW.le v n
      have h3 : (E.z v).step ((n : ℝ) * s v) ≤ (E.z v).step (((n * s v : ℤ) : ℝ) - (i : ℕ)) :=
        (E.z v).anti (by push_cast; linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
      exact h1.trans (h2.trans h3)
    · rw [← aux_sym_10033.AuxNs1519.aux_lem_13448]
      refine aux_sym_10033.aux_le_lem_1151 fun p => ?_
      have h2 := hW.le p.1 (n + 1)
      rw [show n + 1 + 1 = n + 2 by ring] at h2
      refine h2.trans ((E.z p.1).anti ?_)
      linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]
  have hN' : matrixDef_16 (aux_sym_9362 ℚ aux_sym_1905) (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := by
    rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
    push_cast
    exact hN
  have hN1 : 1 ≤ (2 * E.H) ^ (3 * ∑ v, s v) := Nat.one_le_pow _ _ (by omega)
  have hrel := log_card_le_of_matrix_lem_6 d h_step_24194 h_step_16790 hle aux_sym_1905 hinj hN1 hN'
  rw [h_step_40784] at hrel
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  have h_step_32890 : aux_sym_3844.aux_sym_6360 (aux_sym_279.aux_sym_4418 aux_sym_1905 (AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) =
      aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    obtain ⟨s', q, hq, hs'⟩ := matrix_lem_147 hinj
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    refine AuxNs1060.eq_of_matrix_lem_321 (s := ((q : ℚ)⁻¹) • aux_sym_9362 ℚ s') ?_ _
    rw [Matrix.smul_mul, ← AuxNs5586.aux_sym_1172, hs', matrix_lem_40, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have h_step_5657 : aux_sym_279.aux_sym_4418 aux_sym_1905 (AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1 + ∑ v, s v)) (W (n + 2)) := by
    refine aux_sym_3844.aux_eq_lem_8229 (AuxStruct26.Sub.le_of_matrix_lem_94 _ _) ?_
    rw [h_step_32890, aux_sym_3844.aux_lem_27474, aux_sym_3844.aux_lem_27474, hcard, Fintype.card_fin]
  have h_step_13311 : d.deg (aux_sym_279.aux_sym_4418 aux_sym_1905 (AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) =
      d.deg (AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    rw [h_step_5657, ← aux_sym_10033.AuxNs1519.aux_lem_13448, ← aux_sym_10033.AuxNs1519.aux_lem_13448,
      d.sum_eq_lem_266 fun _ => hW.word _, d.sum_eq_lem_266 fun _ => hW.word _]
    simp [Finset.sum_const, hcard]
  have h_step_26605 : d.deg (aux_sym_279.aux_decl_764 (iInfDef_7 E s n (2 * ∑ v, s v + 1)) Z) =
      d.deg (iInfDef_7 E s n (2 * ∑ v, s v + 1)) +
        ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) := by
    rw [d.aux_sym_6126 _ _ (aux_lem_18999 E s n _) (aux_sym_279.aux_lem_25029 h_step_10824), d.sum_eq_lem_266 h_step_10824]
  have h_step_37247 : aux_sym_3844.aux_sym_6360 (aux_sym_279.aux_decl_764 (iInfDef_7 E s n (2 * ∑ v, s v + 1)) Z) ≤
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 (W (n - 3)) := sum_le_lem_116 hk E hW n
  have h_step_36824 : aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 (W (n + 2)) := by
    rw [aux_sym_3844.aux_lem_27474, hcard]
  have h_step_33088 : Real.log (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (3 * ∑ v, s v : ℕ) * Real.log (2 * E.H) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have h_step_46413 : 0 ≤ Real.log (2 * (E.H : ℝ)) :=
    Real.log_nonneg (by have h : (1 : ℝ) ≤ E.H := (by exact_mod_cast h_step_6656); linarith)
  have hΔ : 0 ≤ aux_sym_3844.aux_sym_6360 (W (n - 3)) - aux_sym_3844.aux_sym_6360 (W (n + 2)) :=
    sub_nonneg.2 (aux_sym_3844.aux_le_lem_1915 (hW.anti (by omega)))
  have aux_sym_6613 : 3 * aux_sym_9945 (Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) +
      2 * Fintype.card (Fin (2 * ∑ v, s v + 1 + ∑ v, s v))) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    rw [hcard, Fintype.card_fin]
    have h1 : aux_sym_9945 (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ aux_sym_9945 (12 * ∑ v, s v) :=
      aux_lem_27594 (by omega)
    have h2 : aux_sym_9945 (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold aux_sym_9945
      push_cast
      ring_nf
    linarith
  have aux_sym_8200 : (aux_sym_3844.aux_sym_6360 (aux_sym_279.aux_decl_764 (iInfDef_7 E s n (2 * ∑ v, s v + 1)) Z) -
      aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) *
        Real.log (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) ≤
      12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (aux_sym_3844.aux_sym_6360 (W (n - 3)) - aux_sym_3844.aux_sym_6360 (W (n + 2))) := by
    rw [h_step_33088, h_step_36824]
    have hsg : (1 : ℝ) ≤ (∑ v, s v : ℕ) := by exact_mod_cast h_step_51692
    have hl : aux_sym_3844.aux_sym_6360 (aux_sym_279.aux_decl_764 (iInfDef_7 E s n (2 * ∑ v, s v + 1)) Z) -
        ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 (W (n + 2)) ≤
        ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * (aux_sym_3844.aux_sym_6360 (W (n - 3)) - aux_sym_3844.aux_sym_6360 (W (n + 2))) := by
      linarith
    have hc : (0 : ℝ) ≤ ((3 * ∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by positivity
    calc _ ≤ ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * (aux_sym_3844.aux_sym_6360 (W (n - 3)) - aux_sym_3844.aux_sym_6360 (W (n + 2))) *
          (((3 * ∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H)) := mul_le_mul_of_nonneg_right hl hc
      _ ≤ _ := by
        have hS : (1 : ℝ) ≤ ∑ v, (s v : ℝ) := by exact_mod_cast h_step_51692
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ∑ v, (s v : ℝ)) (mul_nonneg h_step_46413 hΔ))
          (by linarith : (0 : ℝ) ≤ ∑ v, (s v : ℝ) - 1), mul_nonneg h_step_46413 hΔ]
  rw [h_step_13311, h_step_26605] at hrel
  have hP := aux_sym_8200
  have hM := aux_sym_6613
  linarith

end aux_sym_9833.AuxNs3464
