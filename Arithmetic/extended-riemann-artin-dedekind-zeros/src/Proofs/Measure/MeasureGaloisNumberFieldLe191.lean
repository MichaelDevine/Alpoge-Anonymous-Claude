module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs2
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.NumberField.NumberFieldZmodFinset
public import Proofs.Measure.MeasureGaloisNumberFieldLe136
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Metric.DistEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs1752.AuxNs2671
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_finset_lem_146 {E : AuxNs3964 L} {κ : Type} (s : Finset κ) (u : κ → E.w.W.M.F) :
    aux_sym_2804 (aux_sym_4518 s u) ≤ ∑ i ∈ s, aux_sym_2804 (u i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_le_lem_1798 _ _).trans (add_le_add le_rfl ih)

theorem aux_le_lem_5590 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 2 ≤ 4 * t ^ 2) : x ≤ 2 * t := by
  nlinarith [sq_nonneg (x - 2 * t), sq_nonneg (x + 2 * t)]

theorem aux_le_lem_3673 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (F : ℕ → AuxNs3964.AuxNs2220 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs232 m r F → ∀ h_step_46396 : ℕ, cF ≤ h_step_46396 → ∀ (K : AlgHomStruct3 E m r F h_step_46396) (j : Fin 2),
      ∀ (A : aux_sym_1797 → aux_sym_8728 E.w.D E.top), AuxNs2909 A →
      aux_sym_297 (fun ω => E.w.algHomDef_175 1 A ω ≠
        E.w.algHomDef_175 1 (aux_decl_574 (K.g j) fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)) ω) ≤ E.sc.τ / 4 →
      aux_sym_6129 (E.S.aux_sym_27 (finsetDef_332 E.ℛ K.G K.C.aux_sym_8338)) (K.g j • (E.aux_sym_74 (E.aux_sym_205 (F r)) (K.G.M 0) (fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)))) - (E.Z ^ k)⁻¹ / 3 ≤
        aux_sym_6129 (E.S.aux_sym_27 (finsetDef_332 E.ℛ K.G K.C.aux_sym_8338)) (E.aux_sym_74 (E.aux_sym_205 (F r)) E.top A) := by
  intro k
  refine ⟨k + 8, 0, ?_⟩
  intro E hE m r F hm h_step_38147 hmn hr h_step_25315 hF h_step_46396 _ K j A hA hpr
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < E.sc.T := by linarith
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hcR : k + 8 ≤ E.aux_sym_2847 := hE.1
  have hc1 : 1 ≤ E.aux_sym_2847 := by omega
  have aux_sym_514 : 2 ≤ E.aux_sym_2847 := by omega
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have h_step_28864 : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ aux_sym_1266 (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
    E.aux_sym_7415.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hE.1))
  have hn : K.G.n = r := K.n_eq
  have aux_sym_1930 : 0 < K.G.n := by omega
  have hrn : r ≤ K.G.n := hn.ge
  have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (E.aux_sym_205 (F r)) := by
    rw [← K.fld_2869 r hrn]; exact K.aux_sym_939 r hrn
  have h_step_44009 : aux_sym_7570 E.w E.sc m (K.G.M 0) := (K.adm 0 aux_sym_1930).2
  have h_step_38262 : aux_sym_7570 E.w E.sc m E.top := K.M_eq ▸ h_step_44009
  have h_step_23455 : AuxNs2909 (fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)) :=
    aux_sym_9833.Field.AuxNs6046.aux_lem_26744 K.G (Nat.zero_le _)
  have aux_sym_8118 := h_step_23455.aux_decl_574 (K.g j)
  have aux_sym_4717 : K.g j • E.aux_sym_74 (E.aux_sym_205 (F r)) (K.G.M 0) (fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)) =
      E.aux_sym_74 (E.aux_sym_205 (F r)) (K.G.M 0) (aux_decl_574 (K.g j) fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)) := by
    simp only [AuxNs3964.aux_sym_74]
    rw [← aux_sym_10207.AuxNs2966.aux_lem_5077 E.S, E.ℛ.eqv aux_sym_7163 h_step_44009 (K.g j) _ h_step_23455]
  rw [aux_sym_4717]
  have h_step_11269 : aux_sym_297 (fun o => E.w.algHomDef_175 1 A o ≠
      E.w.algHomDef_175 1 (aux_decl_574 (K.g j) fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)) o) ≤ E.sc.τ / 2 := by
    linarith [E.sc.aux_sym_3445]
  have hd := aux_sym_10207.AuxNs205.dist_le_lem_229 E.ℛ hc1 aux_sym_7163 h_step_38262 h_step_44009 hA aux_sym_8118 h_step_11269
  have hδ : dist (E.aux_sym_74 (E.aux_sym_205 (F r)) (K.G.M 0) (aux_decl_574 (K.g j) fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)))
      (E.aux_sym_74 (E.aux_sym_205 (F r)) E.top A) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [dist_comm]; exact (aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 E.S _ _).trans hd
  have key := le_of_dist_lem_5 (x := E.S.aux_sym_27 (finsetDef_332 E.ℛ K.G K.C.aux_sym_8338)) hδ
  have h_step_35987 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h1 : Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      (Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) E.aux_sym_10850)).le
    have h2 : ((E.P ^ Fintype.card E.w.D : ℕ) : ℝ) ≤ E.Z := by push_cast; exact E.pow_le
    exact le_trans (by exact_mod_cast h1) (h2.trans h_step_28864)
  have hsq : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T → x ≤ 2 * E.sc.T := by
    intro x hx h
    apply aux_le_lem_5590 hx aux_sym_4786.le
    nlinarith [mul_le_mul_of_nonneg_right h_step_35987 aux_sym_4786.le]
  have hny : aux_sym_2804 (E.aux_sym_74 (E.aux_sym_205 (F r)) (K.G.M 0) (aux_decl_574 (K.g j) fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)))
      ≤ 2 * E.sc.T := by
    simp only [AuxNs3964.aux_sym_74]
    rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442]
    exact hsq _ dist_nonneg (aux_sym_10207.AuxNs205.card_le_lem_167 E.ℛ hc1 aux_sym_514 aux_sym_7163 h_step_44009 aux_sym_8118)
  have h_step_52423 : aux_sym_2804 (E.S.aux_sym_27 (finsetDef_332 E.ℛ K.G K.C.aux_sym_8338)) ≤ r * (2 * E.sc.T) := by
    rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442]
    unfold finsetDef_332
    refine (le_of_finset_lem_146 (E := E) _ _).trans ?_
    have : ∀ i ∈ Finset.range K.G.n, aux_sym_2804 (E.ℛ.aux_sym_3555 (K.C.aux_sym_8338 (K.G.n - i)) (K.G.aux_sym_10933 i) (K.G.X i)) ≤ 2 * E.sc.T := by
      intro i hi
      have hi' : i < K.G.n := Finset.mem_range.1 hi
      exact hsq _ dist_nonneg (aux_sym_10207.AuxNs205.card_le_lem_167 E.ℛ hc1 aux_sym_514 (K.aux_sym_939 _ (Nat.sub_le _ _)) (K.adm i hi').1
        (aux_sym_9833.Field.AuxNs6046.NumberFieldZmodNs3.aux_lem_26675 K.G hi'))
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hn]
  have h_step_49552 : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  set t := E.sc.T with ht
  set u : ℝ := t ^ (k + 2) with hu
  have hu0 : 0 < u := by positivity
  have h_step_19514 : (r : ℝ) ≤ t ^ 3 := h_step_25315.trans (pow_le_pow_left₀ (by linarith) h_step_28864 3)
  have aux_sym_4785 : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ aux_sym_9572
  have hδ1 : E.sc.e * t ^ 2 ≤ 1 / (u * t ^ 4) := by
    have : (t ^ (k + 8))⁻¹ * t ^ 2 = 1 / (u * t ^ 4) := by
      rw [hu, show k + 8 = (k + 2) + 4 + 2 by ring, pow_add, pow_add]
      first | (field_simp; ring) | field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_right he (by positivity)
  have aux_sym_6035 : 0 ≤ E.sc.e * t ^ 2 := by have := E.sc.aux_sym_1729; positivity
  have h_step_900 : E.sc.e * t ^ 2 ≤ t ^ 4 := by
    refine hδ1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ u := one_le_pow₀ aux_sym_9572
    nlinarith [mul_le_mul aux_sym_4785 (mul_le_mul this aux_sym_4785 zero_le_one (by positivity)) (by norm_num) (by positivity)]
  have hsum : aux_sym_2804 (E.S.aux_sym_27 (finsetDef_332 E.ℛ K.G K.C.aux_sym_8338)) +
      2 * aux_sym_2804 (E.aux_sym_74 (E.aux_sym_205 (F r)) (K.G.M 0) (aux_decl_574 (K.g j) fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω))) +
      E.sc.e * t ^ 2 ≤ 7 * t ^ 4 := by
    have h1 : (r : ℝ) * (2 * t) ≤ 2 * t ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_right h_step_19514 (by positivity : (0 : ℝ) ≤ 2 * t)]
    have h2 : t ≤ t ^ 4 := le_self_pow₀ aux_sym_9572 (by norm_num)
    linarith
  have hS0 : 0 ≤ aux_sym_2804 (E.S.aux_sym_27 (finsetDef_332 E.ℛ K.G K.C.aux_sym_8338)) +
      2 * aux_sym_2804 (E.aux_sym_74 (E.aux_sym_205 (F r)) (K.G.M 0) (aux_decl_574 (K.g j) fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω))) +
      E.sc.e * t ^ 2 := add_nonneg (add_nonneg dist_nonneg (mul_nonneg (by norm_num) dist_nonneg)) aux_sym_6035
  have hmul := mul_le_mul hδ1 hsum hS0 (by positivity)
  have h7 : 1 / (u * t ^ 4) * (7 * t ^ 4) = 7 / u := by
    first | (field_simp; ring) | field_simp
  have aux_sym_8200 := hmul.trans h7.le
  have h_step_45489 : 21 * E.Z ^ k ≤ u := by
    have h1 : E.Z ^ k ≤ t ^ k := pow_le_pow_left₀ (by linarith) h_step_28864 k
    have h2 : (21 : ℝ) ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_step_49552 2
      linarith
    rw [hu, pow_add, mul_comm (21 : ℝ)]
    exact mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hfin : 7 / u ≤ (E.Z ^ k)⁻¹ / 3 := by
    have hz : 0 < E.Z ^ k := by positivity
    rw [div_le_iff₀ hu0]
    calc (7 : ℝ) = (E.Z ^ k)⁻¹ / 3 * (21 * E.Z ^ k) := by first | (field_simp; ring) | field_simp
      _ ≤ (E.Z ^ k)⁻¹ / 3 * u := mul_le_mul_of_nonneg_left h_step_45489 (by positivity)
  linarith

end aux_sym_10207.AuxNs1752.AuxNs2671

end
