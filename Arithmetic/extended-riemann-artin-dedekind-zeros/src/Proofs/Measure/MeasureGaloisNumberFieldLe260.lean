module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs9
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Measure.MeasurableMeasureIntegrable83
public import Proofs.Galois.GaloisNumberFieldZmodEq2
public import Proofs.Measure.MeasureGaloisNumberFieldLe163
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero28
public import Proofs.Measure.MeasurableMeasureFinsetLe2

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

variable {D}

theorem le_of_nnreal_lem_50 (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.aux_sym_1718 - D.o ≤ AuxNs4528.aux_sym_281 (D.aux_sym_283 v) (t • D.aux_sym_7528 fun o => (D.aux_sym_3073 v o, D.aux_sym_7877.T₀ o)) D.auxDef_261 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.fld_1772
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_10953 : 1 ≤ g.β := by
    obtain ⟨-, -, h_step_49283, -⟩ := D.aux_sym_7415.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_step_49283
  have h_step_11548 : 1 ≤ D.lo := h_step_10953.trans D.aux_sym_4805
  have h_step_21650 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.aux_sym_6003
  have h_step_7917 : auxDef_10189 (w.algHomDef_175 1 (D.aux_sym_7877.U (.inr D.aux_sym_7877.j))) D.aux_sym_7877.T₁ := fun o o' h => by
    simp only [AuxNs1686.algHomDef_175]; rw [D.aux_sym_7877.fld_1194 D.aux_sym_7877.j o o' h]
  obtain ⟨h_step_43069, _, _, aux_sym_9408⟩ := AuxNs795.eq_zero_of_exp_log_lem w p D.aux_sym_7877.X D.aux_sym_7877.T₀ D.aux_sym_7877.T₁ D.aux_sym_7877.aux_sym_4795 D.aux_sym_7877.log_card_fld_4.2
    D.aux_sym_7877.exp_card_fld D.aux_sym_7877.aux_sym_6761 (w.algHomDef_175 1 (D.aux_sym_7877.U (.inr D.aux_sym_7877.j))) h_step_7917
  have h_step_18853 : AuxNs2909 (fun o => (D.aux_sym_3073 v o, D.aux_sym_7877.T₀ o)) := (aux_sym_9408 (D.ul v)).1
  have hcard : (Fintype.card (aux_sym_8728 w.D N × h_step_41925) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_step_3918 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos aux_sym_6804 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.aux_sym_7877.log_card_fld_4.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul h_step_3918 D.aux_sym_7877.exp_card_fld (by positivity) (Real.exp_pos _).le
  have aux_sym_5417 := MeasureGaloisNs13.log_le_lem_376 hT (NumberField.house_nonneg _) (D.aux_sym_7599 v)
  have hκ : aux_sym_297 (fun o => (fun z : aux_sym_8728 w.D N × h_step_41925 => aux_sym_1850 (w.aux_decl_33 1) z.1) (D.aux_sym_3073 v o, D.aux_sym_7877.T₀ o) ≠
      D.aux_sym_7877.V none o + D.ul v * D.aux_sym_7877.V (some (.inr D.aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹ := GaloisNumberFieldNs96.aux_decl_32 D v
  have hfA : ∀ γ ∈ Finset.univ.map (Function.Embedding.inl : σ₀ ↪ σ₀ ⊕ Unit),
      auxDef_10189 (D.aux_sym_7877.U γ) fun o => (D.aux_sym_3073 v o, D.aux_sym_7877.T₀ o) := by
    intro γ hγ
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hγ
    obtain ⟨a', -, rfl⟩ := hγ
    intro o o' h
    exact D.aux_sym_7877.fld_1426 a' o o' (congrArg Prod.snd h)
  obtain ⟨y, hyI, h_step_33282, hyc⟩ := D.cur.number_field_log_fld_2 (D.ul v) (D.off v) aux_sym_5417 D.lo h_step_11548 h_step_21650 (aux_sym_8728 w.D N × h_step_41925) hcard
    _ h_step_18853 (fun z => aux_sym_1850 (w.aux_decl_33 1) z.1) hκ (Finset.univ.map Function.Embedding.inl) (by simp) hfA
  rw [MeasurableMeasureNs11.finset_eq_lem_164 D] at hyc
  have hg₀ : (auxDef_653 (D.aux_sym_7877.τ • D.ul v)).det = 1 := by simp [auxDef_653, Matrix.det_fin_two_of]
  have hgx : (auxDef_653 (D.aux_sym_7877.τ • D.ul v)).map p.1.ι = aux_sym_439 (D.aux_sym_283 v) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [auxDef_653, aux_sym_439, aux_sym_2505.aux_sym_283]
  exact MeasureGaloisNs13.le_of_matrix_det_lem D (D.aux_sym_283 v) _ hg₀ hgx _ h_step_18853.1 D.aux_sym_1718 y hyI h_step_33282 hyc (D.ord v _) t ht

theorem aux_lem_6402 (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.sumDef_92 - D.o ≤ AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (t • D.aux_sym_7528 D.aux_sym_7877.X) D.auxDef_261 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.fld_1772
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_10953 : 1 ≤ g.β := by
    obtain ⟨-, -, h_step_49283, -⟩ := D.aux_sym_7415.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_step_49283
  have h_step_11548 : 1 ≤ D.lo := h_step_10953.trans D.aux_sym_4805
  have h_step_21650 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.aux_sym_6003
  obtain ⟨hX, -, -⟩ := aux_sym_3104.1 D.aux_sym_7877.aux_sym_4795
  have hcard : (Fintype.card (aux_sym_8728 w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_step_3918 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos aux_sym_6804 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.aux_sym_7877.log_card_fld_4.2
    exact h_step_3918.trans (Real.exp_le_exp.2 (by linarith))
  have aux_sym_5417 := MeasureGaloisNs13.log_le_lem_376 hT (NumberField.house_nonneg _) (D.aux_sym_7599 D.c₀)
  have hκ : aux_sym_297 (fun o => (fun z : aux_sym_8728 w.D N => aux_sym_1850 (w.aux_decl_33 1) z) (D.aux_sym_7877.X o) ≠
      D.aux_sym_7877.V none o + D.ul D.c₀ * D.aux_sym_7877.V (some (.inr D.aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [AuxNs325.aux_eq_zero_lem_490 (fun o h => h (by simp [D.fld_1501, AuxNs4655.V, AuxNs1686.algHomDef_175]))]
    positivity
  obtain ⟨y, hyI, h_step_33282, hyc⟩ := D.cur.number_field_log_fld_2 (D.ul D.c₀) (D.off D.c₀) aux_sym_5417 D.lo h_step_11548 h_step_21650 (aux_sym_8728 w.D N) hcard
    D.aux_sym_7877.X hX (fun z => aux_sym_1850 (w.aux_decl_33 1) z) hκ ∅ (by simp) (by simp)
  rw [MeasurableMeasureNs11.aux_eq_lem_12014 D] at hyc
  have aux_sym_2202 : D.aux_sym_283 D.c₀ = ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) := by simp [aux_sym_2505.aux_sym_283, D.fld_1501]
  have hg₀ : (auxDef_653 (D.aux_sym_7877.τ • D.ul D.c₀)).det = 1 := by simp [auxDef_653, Matrix.det_fin_two_of]
  have hgx : (auxDef_653 (D.aux_sym_7877.τ • D.ul D.c₀)).map p.1.ι = aux_sym_439 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) := by
    rw [← aux_sym_2202]; ext i j; fin_cases i <;> fin_cases j <;> simp [auxDef_653, aux_sym_439, aux_sym_2505.aux_sym_283]
  have hOr : S.res.aux_sym_83 D.cur.D.aux_sym_228 (D.aux_sym_283 D.c₀) (2 * auxDef_5197 sc g) ≤ g.β ^ 2 * sc.T ^ 40 := D.ord D.c₀ _
  rw [aux_sym_2202] at hOr
  exact MeasureGaloisNs13.le_of_matrix_det_lem D _ _ hg₀ hgx D.aux_sym_7877.X hX.1 D.sumDef_92 y hyI h_step_33282 hyc hOr t ht

end aux_sym_2505

end aux_sym_10207.AuxNs316
