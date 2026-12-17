module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs9
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Measure.MeasureGaloisNumberFieldLe52
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Ideal.IdealRingHomNnrealEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace aux_sym_2505

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : FinsetStruct w.toExt} {p : aux_sym_360 L}
  {S : AuxNs2966 w.toAuxStruct6 cp p} (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S)

theorem dist_le_of_nnreal_lem_37 {Γ : Type} (Z : aux_sym_1797 → Γ) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • aux_sym_9505 w.W Z) ≤ 3) :
    dist (t • D.aux_sym_7528 Z) (S.res.auxDef_6224 y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  change dist (t • S.res.auxDef_6224 (aux_sym_9505 w.W Z)) _ ≤ 3
  rw [← S.res.eq_of_nnreal_lem_449 t, dist_comm]
  exact (S.res.dist_le_lem_162 _ _).trans hy

theorem aux_eq_lem_1226 : D.auxDef_261 = S.res.aux_decl_713 D.cur.D.aux_sym_228 D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal := rfl

theorem aux_le_lem_3026 : 3 * aux_sym_2804 (S.res.auxDef_9229 D.cur.D.aux_sym_228) ≤ D.cur.err := by
  rw [S.res.aux_eq_lem_10174 D.cur.D.aux_sym_228 (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.aux_sym_7458

theorem aux_le_lem_573 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem sum_eq_lem_414 :
    ∑ τ', integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), τ')) = D.aux_sym_7877.aux_sym_998 * D.aux_sym_1612 := by
  have hA : 0 ≤ D.aux_sym_7877.aux_sym_998 := g.fld_2271.le.trans D.aux_sym_7877.fld_529
  simp only [aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601.aux_eq_lem_9960 D.aux_sym_7877 hA, aux_sym_2505.aux_sym_1612, Finset.mul_sum]

theorem le_of_nnreal_lem_175 (t : ℝ≥0) (ht : D.hi ≤ t) :
    D.aux_sym_7877.aux_sym_998 * (t * D.aux_sym_1612) + D.aux_sym_7877.D₁ ≤ D.aux_sym_7877.aux_decl_973 t ∅ := by
  rw [aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601.sum_eq_lem_600 D.aux_sym_7877 D.aux_sym_3054 ht, D.sum_eq_lem_414]
  exact le_of_eq (by ring)

variable {D}

theorem le_of_nnreal_lem_193 (t : ℝ≥0) (aux_sym_799 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.aux_sym_1612 - D.o ≤ AuxNs4528.aux_sym_281 OnePoint.infty (t • D.aux_sym_7528 D.Y) D.auxDef_261 - D.auxDef_261.aux_sym_92 := by
  have hβ : 0 < g.β := g.fld_2271
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_37854 : 0 < D.aux_sym_7877.aux_sym_998 := lt_of_lt_of_le hβ D.aux_sym_7877.fld_529
  have h_step_46994 : (1 : ℝ) ≤ t := by exact_mod_cast aux_sym_799
  have hY : AuxNs2909 D.Y := D.aux_sym_7877.fld_499 (.inr ())
  obtain ⟨y, hyI, h_step_33282, hyg⟩ := D.cur.fld_2706 (t : ℝ) h_step_46994 ht' (aux_sym_8728 w.D (aux_sym_4014 (.inr ())))
    (aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601.exp_card_le_of_log_lem_5 aux_sym_4786.le (D.aux_sym_7877.log_card_fld_3 (.inr ())).2) D.Y hY
    (fun x => aux_sym_1850 (w.aux_decl_33 1) x)
    (aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601.aux_le_lem_7491 (fun o h => h rfl) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have aux_sym_6395 : (toAuxStruct4 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [toAuxStruct4, Matrix.det_fin_two]
  have hF : toF (toAuxStruct4 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) =
      aux_sym_439 (OnePoint.infty : OnePoint L) := by
    rw [matrix_eq_lem_42]; ext i j; fin_cases i <;> fin_cases j <;> simp [toAuxStruct4, toF]
  have hgx : (toAuxStruct4 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      aux_sym_439 (OnePoint.infty : OnePoint (aux_sym_7243 p.1.P)) := by
    rw [matrix_eq_lem_42]; ext i j; fin_cases i <;> fin_cases j <;> simp [toAuxStruct4]
  have hc := S.res.le_of_matrix_det_lem_19 D.cur.D.aux_sym_228 D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal aux_sym_6395 hgx hyI
    (D.dist_le_of_nnreal_lem_37 D.Y t y h_step_33282)
  rw [hF, Real.coe_toNNReal _ h_step_37854.le] at hc
  rw [aux_eq_lem_1226]
  unfold aux_sym_2505.o
  exact aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601.aux_le_lem_6743 hβ (by linarith) D.aux_le_lem_573 D.aux_sym_7877.fld_529 D.cur.aux_sym_6813 hyg
    D.cur.aux_sym_4155 D.aux_le_lem_3026 (D.le_of_nnreal_lem_175 t ht) hc

theorem le_of_nnreal_lem_99 (t : ℝ≥0) (aux_sym_799 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.aux_sym_1612 - D.o ≤ AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (t • D.aux_sym_7528 D.aux_sym_7877.X) D.auxDef_261 - D.auxDef_261.aux_sym_92 := by
  have hβ : 0 < g.β := g.fld_2271
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_37854 : 0 < D.aux_sym_7877.aux_sym_998 := lt_of_lt_of_le hβ D.aux_sym_7877.fld_529
  have h_step_46994 : (1 : ℝ) ≤ t := by exact_mod_cast aux_sym_799
  have hX : AuxNs2909 D.aux_sym_7877.X := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 (E := D.aux_sym_7877.X)
    (E' := fun o => (D.aux_sym_7877.T₀ o, D.aux_sym_7877.T₁ o)) D.aux_sym_7877.aux_sym_4795
  have hu : ∀ v, D.aux_sym_7877.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.fld_2414 v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, h_step_33282, hyg⟩ := D.cur.number_field_log_fld_2 0 hu hh (t : ℝ) h_step_46994 ht' (aux_sym_8728 w.D N)
    (aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601.exp_card_le_of_log_lem_5 aux_sym_4786.le D.aux_sym_7877.log_card_fld_4.2) D.aux_sym_7877.X hX (fun x => aux_sym_1850 (w.aux_decl_33 1) x)
    (aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601.aux_le_lem_7491 (fun o h => h (by simp [AuxNs4655.V]))
      (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have aux_sym_6395 : (auxDef_653 (D.aux_sym_7877.τ • (0 : 𝓞 L))).det = 1 := by simp [auxDef_653, Matrix.det_fin_two_of]
  have hgx : (auxDef_653 (D.aux_sym_7877.τ • (0 : 𝓞 L))).map p.1.ι =
      aux_sym_439 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [auxDef_653, aux_sym_439]
  have hc := S.res.le_of_matrix_det_lem_19 D.cur.D.aux_sym_228 D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal aux_sym_6395 hgx hyI
    (D.dist_le_of_nnreal_lem_37 D.aux_sym_7877.X t y h_step_33282)
  rw [Real.coe_toNNReal _ h_step_37854.le] at hc
  rw [aux_eq_lem_1226]
  unfold aux_sym_2505.o
  exact aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601.aux_le_lem_6743 hβ (by linarith) D.aux_le_lem_573 D.aux_sym_7877.fld_529 D.cur.aux_sym_6813 hyg
    D.cur.aux_sym_4155 D.aux_le_lem_3026 (D.le_of_nnreal_lem_175 t ht) hc

end aux_sym_2505

end aux_sym_10207.AuxNs316
