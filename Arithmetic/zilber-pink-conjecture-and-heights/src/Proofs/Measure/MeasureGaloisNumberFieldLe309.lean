module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs17
public import Proofs.Galois.GaloisNumberFieldZmodEq8
public import Proofs.Measure.MeasurableMeasureIntegrable167
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero59
public import Proofs.Measure.MeasurableMeasureIntegrable129
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Matrix.MatrixDetIdealLe3
public import Proofs.Topology.FilterContinuousDistEqZero2
public import Proofs.Measure.MeasurableMeasureFinsetLe2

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

namespace AuxStruct29

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}
  (D : AuxStruct29 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p)

theorem log_le_lem_376 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ aux_sym_9572
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos aux_sym_4786
  push_cast at h3
  nlinarith

theorem le_of_matrix_det_lem (x : OnePoint (aux_sym_7243 p.1.P)) (g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg₀ : g₀.det = 1)
    (hgx : g₀.map p.1.ι = aux_sym_439 x) {Γ : Type} (Z : aux_sym_1797 → Γ) (aux_sym_5944 : Loc Z) (m : ℝ) (y : w.W.M.F)
    (hy : AuxNs2652 y (auxDef_5197 sc g)) (hdy : dist y (D.lo.toNNReal • aux_sym_9505 w.W Z) ≤ 3)
    (h_step_9445 : D.cur.k * (D.lo * D.aux_sym_7877.aux_sym_998 * m) - 2 * D.cur.err ≤
      D.cur.D.aux_sym_228.matrixDef_241 (toF g₀) y (auxDef_5197 sc g))
    (hOr : (w.res p).aux_sym_83 D.cur.D.aux_sym_228 x (2 * auxDef_5197 sc g) ≤ g.β ^ 2 * sc.T ^ 40)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * m - D.o ≤ AuxNs4528.aux_sym_281 x (t • D.aux_sym_7528 Z) D.auxDef_261 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.fld_1772
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_10953 : 1 ≤ g.β := by
    obtain ⟨-, -, h_step_49283, -⟩ := D.aux_sym_7415.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_step_49283
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_5902 : g.β ≤ D.aux_sym_7877.aux_sym_998 := D.aux_sym_7877.fld_529
  have h_step_47831 : 0 < D.aux_sym_7877.aux_sym_998 := by linarith
  have h_step_11548 : 1 ≤ D.lo := h_step_10953.trans D.aux_sym_4805
  have h_step_54627 : 0 < D.lo := by linarith
  have hw : dist (D.lo.toNNReal • D.aux_sym_7528 Z) ((w.res p).auxDef_6224 y) ≤ 3 := by
    have hF : D.aux_sym_7528 Z = (w.res p).auxDef_6224 (aux_sym_9505 w.W Z) := (aux_eq_lem_6944 w.toAuxStruct6 p aux_sym_5944).symm
    rw [hF, ← aux_sym_5890.eq_of_nnreal_lem_449]
    exact ((w.res p).dist_le_lem_162 _ _).trans (by rw [dist_comm]; exact hdy)
  have aux_sym_10268 := aux_sym_5890.le_of_matrix_det_lem_44 (Z := w.res p) D.cur.D.aux_sym_228 D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal hg₀ hgx hy hw
    (le_refl (2 * auxDef_5197 sc g)) hOr
  have h_step_13461 : 6 * aux_sym_2804 ((w.res p).auxDef_9229 D.cur.D.aux_sym_228) ≤ 2 * D.cur.err := by
    rw [(w.res p).aux_eq_lem_10174 D.cur.D.aux_sym_228 (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.aux_sym_7458]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) h_step_47831
  have h_step_1806 : 4 * D.cur.err + g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) := by
    have h_step_31637 : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have h_step_45916 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← h_step_31637]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) := by gcongr
        _ = D.o * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) := by
            rw [show D.o = 20 * g.β * (sc.T ^ 20)⁻¹ by simp [AuxStruct29.o, zpow_neg]]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have h3 := D.cur.aux_sym_6813
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have aux_sym_10106 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith
  have h_step_32047 : ((D.aux_sym_7877.aux_sym_998.toNNReal : ℝ≥0) : ℝ) = D.aux_sym_7877.aux_sym_998 := Real.coe_toNNReal _ h_step_47831.le
  have h_step_50089 : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ h_step_54627.le
  have h_step_7688 : D.lo * m - D.o ≤ AuxNs4528.aux_sym_281 x (D.lo.toNNReal • D.aux_sym_7528 Z) D.auxDef_261 := by
    refine le_trans ?_ aux_sym_10268
    rw [h_step_32047, le_div_iff₀ hK, sub_mul]
    have e : D.lo * m * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) = D.cur.k * (D.lo * D.aux_sym_7877.aux_sym_998 * m) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with h_step_4881
  have h_step_49871 : 0 < lo' := by rw [← NNReal.coe_pos, h_step_50089]; exact h_step_54627
  set s : ℝ≥0 := t / lo' with h_step_2211
  have hs1 : s ≤ 1 := by
    rw [h_step_2211, div_le_one h_step_49871, ← NNReal.coe_le_coe, h_step_50089]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ h_step_49871.ne'
  have hcc := aux_sym_10033.AuxNs4528.aux_lem_17396 D.auxDef_261 x 0 (lo' • D.aux_sym_7528 Z) (s : ℝ) ⟨s.2, by exact_mod_cast hs1⟩
  rw [aux_sym_10020.AuxNs3948.eq_of_nnreal_lem_538 _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [aux_sym_10033.AuxNs4528.aux_eq_zero_lem_1836] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← h_step_50089, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have h_step_28023 : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o := by simp only [AuxStruct29.o]; have := g.fld_2271; positivity
  have hm := mul_le_mul_of_nonneg_left h_step_7688 hs0
  have e2 : (s : ℝ) * (D.lo * m - D.o) = t * m - s * D.o := by rw [← hsr]; ring
  rw [e2] at hm
  have aux_sym_7858 : s * D.o ≤ D.o := mul_le_of_le_one_left hE h_step_28023
  have aux_sym_755 : (1 - (s : ℝ)) * 0 + s * AuxNs4528.aux_sym_281 x (lo' • D.aux_sym_7528 Z) D.auxDef_261 = s * AuxNs4528.aux_sym_281 x (lo' • D.aux_sym_7528 Z) D.auxDef_261 := by ring
  rw [aux_sym_755] at hcc
  linarith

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
  have aux_sym_5417 := log_le_lem_376 hT (NumberField.house_nonneg _) (D.aux_sym_7599 v)
  have hκ : aux_sym_297 (fun o => (fun z : aux_sym_8728 w.D N × h_step_41925 => aux_sym_1850 (w.aux_decl_33 1) z.1) (D.aux_sym_3073 v o, D.aux_sym_7877.T₀ o) ≠
      D.aux_sym_7877.V none o + D.ul v * D.aux_sym_7877.V (some (.inr D.aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹ := GaloisNumberFieldNs117.aux_decl_32 D v
  have hfA : ∀ γ ∈ Finset.univ.map (Function.Embedding.inl : σ₀ ↪ σ₀ ⊕ Unit),
      auxDef_10189 (D.aux_sym_7877.U γ) fun o => (D.aux_sym_3073 v o, D.aux_sym_7877.T₀ o) := by
    intro γ hγ
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hγ
    obtain ⟨a', -, rfl⟩ := hγ
    intro o o' h
    exact D.aux_sym_7877.fld_1426 a' o o' (congrArg Prod.snd h)
  obtain ⟨y, hyI, h_step_33282, hyc⟩ := D.cur.number_field_log_fld_2 (D.ul v) (D.off v) aux_sym_5417 D.lo h_step_11548 h_step_21650 (aux_sym_8728 w.D N × h_step_41925) hcard
    _ h_step_18853 (fun z => aux_sym_1850 (w.aux_decl_33 1) z.1) hκ (Finset.univ.map Function.Embedding.inl) (by simp) hfA
  rw [MeasurableMeasureNs111.finset_eq_lem_164 D] at hyc
  have hg₀ : (auxDef_653 (D.aux_sym_7877.τ • D.ul v)).det = 1 := by simp [auxDef_653, Matrix.det_fin_two_of]
  have hgx : (auxDef_653 (D.aux_sym_7877.τ • D.ul v)).map p.1.ι = aux_sym_439 (D.aux_sym_283 v) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [auxDef_653, aux_sym_439, AuxStruct29.aux_sym_283]
  exact D.le_of_matrix_det_lem (D.aux_sym_283 v) _ hg₀ hgx _ h_step_18853.1 D.aux_sym_1718 y hyI h_step_33282 hyc (D.ord v _) t ht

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
  have aux_sym_5417 := log_le_lem_376 hT (NumberField.house_nonneg _) (D.aux_sym_7599 D.c₀)
  have hκ : aux_sym_297 (fun o => (fun z : aux_sym_8728 w.D N => aux_sym_1850 (w.aux_decl_33 1) z) (D.aux_sym_7877.X o) ≠
      D.aux_sym_7877.V none o + D.ul D.c₀ * D.aux_sym_7877.V (some (.inr D.aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [AuxNs325.aux_eq_zero_lem_490 (fun o h => h (by simp [D.fld_1501, AuxNs4655.V, AuxNs1686.algHomDef_175]))]
    positivity
  obtain ⟨y, hyI, h_step_33282, hyc⟩ := D.cur.number_field_log_fld_2 (D.ul D.c₀) (D.off D.c₀) aux_sym_5417 D.lo h_step_11548 h_step_21650 (aux_sym_8728 w.D N) hcard
    D.aux_sym_7877.X hX (fun z => aux_sym_1850 (w.aux_decl_33 1) z) hκ ∅ (by simp) (by simp)
  rw [MeasurableMeasureNs111.aux_eq_lem_12014 D] at hyc
  have aux_sym_2202 : D.aux_sym_283 D.c₀ = ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) := by simp [AuxStruct29.aux_sym_283, D.fld_1501]
  have hg₀ : (auxDef_653 (D.aux_sym_7877.τ • D.ul D.c₀)).det = 1 := by simp [auxDef_653, Matrix.det_fin_two_of]
  have hgx : (auxDef_653 (D.aux_sym_7877.τ • D.ul D.c₀)).map p.1.ι = aux_sym_439 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) := by
    rw [← aux_sym_2202]; ext i j; fin_cases i <;> fin_cases j <;> simp [auxDef_653, aux_sym_439, AuxStruct29.aux_sym_283]
  have hOr : (w.res p).aux_sym_83 D.cur.D.aux_sym_228 (D.aux_sym_283 D.c₀) (2 * auxDef_5197 sc g) ≤ g.β ^ 2 * sc.T ^ 40 := D.ord D.c₀ _
  rw [aux_sym_2202] at hOr
  exact D.le_of_matrix_det_lem _ _ hg₀ hgx D.aux_sym_7877.X hX.1 D.sumDef_92 y hyI h_step_33282 hyc hOr t ht

end AuxStruct29

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601
