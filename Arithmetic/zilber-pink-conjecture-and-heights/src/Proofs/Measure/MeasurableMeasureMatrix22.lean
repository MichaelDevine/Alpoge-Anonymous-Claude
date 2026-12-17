module
public import Proofs.Measure.MeasurableMeasureZmod54
public import Proofs.Measure.MeasurePrimeEventuallyEq4
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Measure.MeasurableMeasureMatrixEq10
public import Proofs.Measure.MeasureMatrixRingHom5
public import Proofs.Measure.MeasureLinIndepZmodEq3
public import Proofs.Measure.MeasurableMeasureZmodLe23

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs6610
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem AuxNs6901.aux_lem_10183 {v : OnePoint (ZMod p)} {L L' : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (hF : AuxNs6901 E₁ E₂ v L L') : AuxNs2909 (aux_sym_352 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  refine AuxNs2909.aux_lem_15845 hE fun ω ω' => ?_
  constructor
  · intro h
    simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
    simp [aux_sym_378, Fin.sum_univ_two, h.1, h.2]
  · intro h
    simp only [aux_sym_352, aux_sym_378, Fin.sum_univ_two, Prod.mk.injEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at h ⊢
    have hx : g.mulVec ![E₁ ω, E₂ ω] = g.mulVec ![E₁ ω', E₂ ω'] := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h.1, h.2]
    have h2 := congrArg (fun x => g⁻¹.mulVec x) hx
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hg, Matrix.one_mulVec] at h2
    exact ⟨by simpa using congrFun h2 0, by simpa using congrFun h2 1⟩

theorem nnreal_card_le_of_measurable_lem_4 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {v : OnePoint (ZMod p)} (aux_sym_6589 : v ∉ N) (θ : ℝ≥0) (hθ : θ ≤ 1) :
    θ * aux_sym_2804 (zmodNnrealFinsetDef S n N U m E₁ E₂) ^ 2 ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v)
        (θ • zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (zmodNnrealFinsetDef S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne θ 0 with rfl | h_step_54337
  · simp [AuxNs4528.aux_eq_zero_lem_1836]
  set u := zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with h_step_37092
  set Φ' : OnePoint (aux_sym_7932 p) → W.M.F := fun w => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂
    (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) w) with h_step_43071
  set H := aux_sym_48 p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) Φ' with h_step_41540
  have hξ : zmodNnrealFinsetDef S n N U m E₁ E₂ = (N.card : ℝ≥0)⁻¹ • H := rfl
  have aux_sym_6142 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have h2 : 2 ≤ (N.map (aux_sym_138 (K := aux_sym_7932 p) p)).card := by rw [Finset.card_map]; omega
  have hs : aux_sym_138 (K := aux_sym_7932 p) p v ∉ N.map (aux_sym_138 (K := aux_sym_7932 p) p) := by
    rw [Finset.mem_map' ]; exact aux_sym_6589
  have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div]
    exact le_div_self (by positivity) (by positivity) (by exact_mod_cast hθ)
  have h_step_26704 : ((N.map (aux_sym_138 (K := aux_sym_7932 p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [Finset.card_map]; linarith
  have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero aux_sym_6142 h_step_54337
  have hct := le_of_nnreal_card_lem p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) h_step_26704 h0
    (zmodNnrealFinsetDef S n N U m E₁ E₂)
  have h_step_23817 : aux_sym_10283 p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) Φ' (aux_sym_138 (K := aux_sym_7932 p) p v) =
      (N.card : ℝ≥0) • u := nnreal_card_of_measurable_lem S hW hU hUI hm hk hE v
  have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
    rw [smul_smul, inv_div, div_mul_cancel₀ _ aux_sym_6142]
  rw [h_step_23817, e1] at hct
  refine le_trans (le_of_eq ?_) hct
  rw [hξ, eq_of_nnreal_lem_359, aux_sym_2604, aux_eq_lem_14871]
  have h_step_20869 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have h_step_14683 : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr h_step_54337
  push_cast
  field_simp
  ring

theorem dist_nnreal_le_of_measurable_lem (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) ≤
      2 * (N.card : ℝ)⁻¹ * √(integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) := by
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hb := of_measurable_lem_11 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := of_measurable_lem_11 (n := n) hW hU hUI (j := m) (by omega)
  have h_step_21788 := of_measurable_nnreal_lem_31 hW hU hUI hm (N.card : ℝ≥0)⁻¹
  have h_step_43532 := of_measurable_nnreal_lem_12 hW hU hUI hm hε
  have hl := (aux_lem_14401 (p := p) hE v).1
  have h1 : AuxNs2909 (aux_sym_4010 E₁ E₂ v) := AuxNs2909.aux_decl_90 hl
  have h2 : AuxNs2909 (aux_sym_8286 E₁ E₂ v) := AuxNs2909.snd hl
  have h_step_18868 : 0 ≤ integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := integral_nonneg fun μ => by positivity
  have hε0 : (0 : ℝ) ≤ ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  have key : ∀ {x y : W.M.F}, dist x y ^ 2 = (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) →
      dist x y ≤ (N.card : ℝ)⁻¹ * √(integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) := by
    intro x y h
    rw [← Real.sqrt_sq dist_nonneg, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε0]
    push_cast
    exact le_rfl
  unfold zmodNnrealDef_14 aux_sym_5829
  refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
  have d1 := key (by rw [dist_eq_lem_91 S h_step_21788 hb h1, eq_of_nnreal_lem_104 hUI hm hε])
  have d2 := key (by rw [dist_eq_lem_91 S h_step_43532 he h2, eq_of_nnreal_lem_540 hUI hm])
  linarith


theorem of_measurable_lem_48 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L')
    (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (h_step_13206 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L' =
      θ • zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v ⊞₂
        (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ * auxDef_5939 (m + 1) (aux_sym_9676 U) i μ) L ⊞₂
          zmodPrimeNnrealDef_6 S n (fun i μ => c i μ - θ * auxDef_5939 m (aux_sym_9676 U) i μ) L') := by
  classical
  have h_step_14446 := AuxNs6901.aux_lem_10183 hE hF
  have hL : AuxNs2909 L := AuxNs2909.aux_decl_90 h_step_14446
  have hL' : AuxNs2909 L' := AuxNs2909.snd h_step_14446
  have hi : Indep L L' := AuxNs2909.aux_lem_150 h_step_14446
  have hb := of_measurable_lem_11 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := of_measurable_lem_11 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ aux_decl_165 p, auxDef_5939 m (aux_sym_9676 U) i μ ≤ auxDef_5939 (m + 1) (aux_sym_9676 U) i μ ∧
      auxDef_5939 (m + 1) (aux_sym_9676 U) (i + 1) μ ≤ auxDef_5939 m (aux_sym_9676 U) i μ := by
    intro i μ _
    simp only [auxDef_5939]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := of_measurable_lem_49 hW hU hUI hm ha hac h_step_13206
  have hc' := of_measurable_lem_23 hW hU hUI hm hc hac h_step_13206
  have aux_sym_4595 : ∀ {j : ℕ}, AuxNs5949 n (auxDef_5939 j (aux_sym_9676 U)) → AuxNs5949 n (θ • auxDef_5939 j (aux_sym_9676 U)) := by
    intro j h
    obtain ⟨B, hB⟩ := h.2.1
    refine ⟨fun i => (h.1 i).const_smul θ, ⟨θ * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h.2.2.1 i μ) zero_le
    · rw [Pi.smul_apply, h.2.2.2 i hi, _root_.smul_zero]
  have h_step_50752 := aux_sym_4595 hb
  have h_step_4872 := aux_sym_4595 he
  have hanti : ∀ μ, Antitone fun k => a k μ := fun μ => antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  have hA : zmodPrimeNnrealDef_6 S n a L = zmodPrimeNnrealDef_6 S n (θ • auxDef_5939 (m + 1) (aux_sym_9676 U)) L ⊞₂
      zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ * auxDef_5939 (m + 1) (aux_sym_9676 U) i μ) L := by
    rw [← aux_eq_lem_14879 S h_step_50752 ha' hL]
    refine congrFun (aux_eq_lem_9027 S fun i μ hμ => ?_) L
    show a i μ = θ * auxDef_5939 (m + 1) (aux_sym_9676 U) i μ + (a i μ - θ * auxDef_5939 (m + 1) (aux_sym_9676 U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [auxDef_5939]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show aux_sym_9676 U μ = μ.toNNReal from Set.indicator_of_mem hμU _]
        exact (h_step_13206 μ hμU).trans (tsub_le_self.trans (hanti μ (by omega : i ≤ m)))
      · rw [show aux_sym_9676 U μ = 0 from Set.indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have hC : zmodPrimeNnrealDef_6 S n c L' = zmodPrimeNnrealDef_6 S n (θ • auxDef_5939 m (aux_sym_9676 U)) L' ⊞₂
      zmodPrimeNnrealDef_6 S n (fun i μ => c i μ - θ * auxDef_5939 m (aux_sym_9676 U) i μ) L' := by
    rw [← aux_eq_lem_14879 S h_step_4872 hc' hL']
    refine congrFun (aux_eq_lem_9027 S fun i μ hμ => ?_) L'
    show c i μ = θ * auxDef_5939 m (aux_sym_9676 U) i μ + (c i μ - θ * auxDef_5939 m (aux_sym_9676 U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [auxDef_5939]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show aux_sym_9676 U μ = μ.toNNReal from Set.indicator_of_mem hμU _]
        exact (h_step_13206 μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
      · rw [show aux_sym_9676 U μ = 0 from Set.indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have fx := (S.aux_lem_5543 hL).2 _ (aux_sym_6999 S h_step_50752 (E := L))
  have fx' := (S.aux_lem_5543 hL).2 _ (aux_sym_6999 S ha' (E := L))
  have h_step_1982 := (S.aux_lem_5543 hL).2 _ (aux_sym_6999 S ha (E := L))
  have aux_sym_10730 := (S.aux_lem_5543 hL').2 _ (aux_sym_6999 S h_step_4872 (E := L'))
  have h_step_11047 := (S.aux_lem_5543 hL').2 _ (aux_sym_6999 S hc' (E := L'))
  rw [eq_of_zmod_lem_261 S hb he hint hE hF, aux_sym_7451, ← aux_lem_17964 S hb θ hL, ← aux_lem_17964 S he θ hL', hA, hC]
  rw [hA] at h_step_1982
  exact (dist_eq_lem_155 hi fx.1 fx'.1 h_step_1982.1 fx.2 fx'.2 aux_sym_10730.2 h_step_11047.2).2.2.symm

theorem le_of_measurable_zmod_lem_2 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L')
    (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (h_step_13206 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) {w : OnePoint (ZMod p)} (hw : w ≠ v) :
    aux_decl_156 p n a (auxDef_5939 m (aux_sym_9676 U)) + aux_decl_156 p n c (auxDef_5939 (m + 1) (aux_sym_9676 U)) - 2 * θ * m * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) ≤
      aux_sym_6129 (zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ * auxDef_5939 (m + 1) (aux_sym_9676 U) i μ) L ⊞₂
               zmodPrimeNnrealDef_6 S n (fun i μ => c i μ - θ * auxDef_5939 m (aux_sym_9676 U) i μ) L')
        (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) := by
  classical
  have hb := of_measurable_lem_11 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := of_measurable_lem_11 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ aux_decl_165 p, auxDef_5939 m (aux_sym_9676 U) i μ ≤ auxDef_5939 (m + 1) (aux_sym_9676 U) i μ ∧
      auxDef_5939 (m + 1) (aux_sym_9676 U) (i + 1) μ ≤ auxDef_5939 m (aux_sym_9676 U) i μ := by
    intro i μ _
    simp only [auxDef_5939]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := of_measurable_lem_49 hW hU hUI hm ha hac h_step_13206
  have hc' := of_measurable_lem_23 hW hU hUI hm hc hac h_step_13206
  refine le_trans (le_of_eq ?_) (finset_sum_le_of_zmod_lem_6 S ha' hc' hb he hint hE hF w)
  have h_step_24235 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => lt_of_measurable_lem_2 hW hU hUI hm ha hc hac h_step_13206 i
  have hs : ∑ i ∈ Finset.range n, (if i < m then 2 * (θ : ℝ) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) else 0) =
      2 * θ * m * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]; ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs] at h_step_24235
  unfold aux_decl_156
  exact h_step_24235.symm

end aux_sym_9833.Cone.AuxNs6610
