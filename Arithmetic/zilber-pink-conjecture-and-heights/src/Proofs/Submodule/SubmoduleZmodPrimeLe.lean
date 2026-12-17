module

public import Proofs.Polynomial.PolySubmoduleLinearMapEq5
public import Proofs.Measure.MeasureSubmoduleZmod
public import Proofs.Metric.ZmodPrimeDistEq10
import Proofs.Measure.MeasurePolyMatrixNeZero2
import Proofs.Measure.MeasureIntegrableEventuallyDefs
import Proofs.Measure.MeasurableMeasureIntegrableLe61

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs6626
open aux_sym_10033 aux_sym_3844 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs1007

section Limits
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem le_of_tendsto_eventually_lem_2 {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ}
    (h : ∀ᶠ n in atTop, AuxStruct315.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => AuxStruct315.aux_le_lem_4638 ?_
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / (a - c) ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _)
  refine ge_of_tendsto lim (h.mono fun n hn => ?_)
  have hs := aux_sym_6440.aux_le_lem_2020 (x n) x₀ a (sub_pos.2 hc)
  rw [sub_sub_cancel, ← le_div_iff₀' (pow_pos (sub_pos.2 hc) 2)] at hs
  linarith [AuxStruct315.aux_le_lem_7259 A ((x n).step a) (x₀.step c)]

theorem tendsto_nhds_lem_124 {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (aux_decl_664 R z) z) atTop (𝓝 0) := by
  have e (R : ℕ) : aux_decl_664 R z = z.aux_decl_133 R := aux_sym_6440.ext (funext fun a => by
    have k (m : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ m ↔ a ≤ m := by rw [Int.cast_le, Int.ceil_le]
    simp only [aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525, sub_zero, div_one, one_mul, zero_add,
      NNReal.coe_natCast, ← hz a, ← Int.cast_natCast (R := ℝ), ← Int.cast_neg, k])
  simpa only [e, dist_comm] using aux_sym_6440.tendsto_nhds_lem_263 z

theorem tendsto_nhds_lem_239 (G : AuxStruct56 M) :
    Tendsto (fun R : ℕ => aux_sym_3844.aux_sym_332 (1 - G.aux_sym_297 (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have e (R : ℕ) : G.aux_sym_297 (Set.Icc (-R : ℤ) R) = ∑ i ∈ Finset.Icc (-R : ℤ) R, G.π i :=
    G.aux_eq_lem_1357 fun l => by simp only [G.aux_eq_lem_15655, sum_eq_of_finset_lem_90, Finset.mem_Icc, Set.mem_Icc]
  simp only [e]
  exact G.tendsto_nhds_mem_lem_8.comp (tendsto_atTop_finset_of_monotone
    (fun R S h => Finset.Icc_subset_Icc (by omega) (by omega)) fun i =>
      ⟨i.natAbs, by simp only [Finset.mem_Icc]; omega⟩)

theorem aux_le_lem_9823 {u e : M.toAuxStruct26.subalgebraDef_25} {P B : M.Sub Unit}
    (h : ∀ v ∈ aux_sym_241 P, e.1 v = v → u.1 v ∈ aux_sym_241 B) :
    AuxStruct315.rel (P.linearMapDef_4 u : M.Sub Unit) B ≤ aux_sym_3844.aux_sym_332 (1 - e) := by
  have h₁ := aux_le_lem_7417 u (inf_le_left (b := AuxStruct26.Sub.linearMapComapDef_2 (1 - e) ⊥)) (P' := B) (B := ⊥) <| by
    rintro _ ⟨x, ⟨hxP, hx⟩, rfl⟩
    have h0 := congrFun ((Submodule.mem_bot K).1 hx) ()
    simp [sub_eq_zero] at h0
    exact le_sup_left (a := B) (aux_iff_lem_1499.2 (h _ (aux_iff_lem_1499.1 hxP) h0.symm))
  have h₃ : aux_sym_6360 (P.linearMapDef_4 (1 - e) : M.Sub Unit) ≤ aux_sym_3844.aux_sym_332 (1 - e) :=
    aux_le_lem_1915 (AuxStruct26.Sub.aux_le_lem_3456 _ le_top)
  linarith [aux_eq_lem_3533 (1 - e) P, aux_eq_zero_lem_1398 (M := M) (ι := Unit)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)}

@[simp] theorem aux_eq_lem_5371 (a b c : M.F) : aux_sym_8347 a b c ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = a := by
  simp [aux_sym_8347]
@[simp] theorem aux_eq_lem_7447 (a b c : M.F) : aux_sym_8347 a b c ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = b := by
  simp [aux_sym_8347]
@[simp] theorem aux_eq_lem_1041 (a b c : M.F) : aux_sym_8347 a b c OnePoint.infty = c := by
  simp [aux_sym_8347]

theorem aux_sym_4214 {v : OnePoint (aux_sym_7932 p)} :
    v ∈ auxDef_8627 p ↔ v = (0 : aux_sym_7932 p) ∨ v = (1 : aux_sym_7932 p) ∨ v = OnePoint.infty := by
  simp [auxDef_8627]

theorem sum_eq_lem_241 (f : OnePoint (aux_sym_7932 p) → ℝ) :
    ∑ v ∈ auxDef_8627 p, f v = f (0 : aux_sym_7932 p) + f (1 : aux_sym_7932 p) + f OnePoint.infty := by
  simp [auxDef_8627, add_assoc]

theorem aux_eq_lem_1958 (T : aux_sym_6093 M) (t : aux_sym_7932 p) :
    aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 T.x₀ T.x₁ T.x') t = T.aux_decl_135.aux_sym_228.aux_sym_347 (t, 1) := by
  refine aux_eq_lem_16461 p _ _ _ T.aux_decl_135 ![(0 : aux_sym_7932 p), OnePoint.infty, (1 : aux_sym_7932 p)] (fun v => ?_)
    (fun v => ?_) fun v => ?_
  · simp [aux_sym_4214, Fin.exists_fin_succ, eq_comm, or_assoc, or_comm, or_left_comm]
  · fin_cases v <;> simp [AuxStruct29.aux_sym_378, aux_sym_6093.aux_decl_135, aux_sym_6093.aux_decl_114, aux_sym_283]
  · fin_cases v <;> simp [aux_sym_6093.aux_decl_135]

theorem dist_le_lem_284 (a b c a' b' c' : M.F) (s : OnePoint (aux_sym_7932 p)) :
    dist (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 a b c) s) (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  exact (dist_sum_le_lem_6 p _ _ _ s).trans_eq (by simp [sum_eq_lem_241])

theorem aux_le_lem_4021 {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ))
    (s : OnePoint (aux_sym_7932 p)) (r : ℝ) :
    (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 a b c) s).step r ≤
      (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let w : OnePoint (aux_sym_7932 p) → ℝ := fun v =>
    if v = (0 : aux_sym_7932 p) then α else if v = (1 : aux_sym_7932 p) then β else γ
  rw [show α + β + γ = ∑ v ∈ auxDef_8627 p, w v by simp [sum_eq_lem_241, w], ← aux_sym_6440.aux_sym_3903,
    ← sum_eq_lem_288]
  refine aux_le_lem_2728 _ _ _ _ _ (fun v aux_sym_6589 a => ?_) r
  rcases aux_sym_4214.1 aux_sym_6589 with rfl | rfl | rfl <;> simp [w, ha, hb, hc]

theorem nnreal_lem_15 (a b c : M.F) (e : ℕ) (t : aux_sym_7932 p) :
    aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 a b c) (t ^ p ^ e : aux_sym_7932 p) := by
  classical
  refine (aux_eq_lem_12947 _ _ _ (fun v => (p : ℝ≥0) ^ e • aux_sym_8347 a b c v) _ fun v _ => ?_).trans ?_
  · unfold aux_sym_8347; split_ifs <;> rfl
  rw [show auxDef_8627 p = Finset.map (aux_sym_138 p) {↑(0 : ZMod p), ↑(1 : ZMod p), OnePoint.infty} by
    ext v; simp [aux_sym_4214, aux_sym_138], ← AuxNs1811.aux_eq_lem_2871 p e t, ← nnreal_of_zmod_finset_lem]
  exact congrArg (aux_sym_10283 p _ _) (AuxNs1460.aux_eq_lem_7641 _ e _).symm

variable (G : AuxStruct56 M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem tendsto_nhds_lem_92 (t : aux_sym_7932 p) :
    Tendsto (fun R => (aux_sym_5829 G b R).aux_decl_135.aux_sym_228.aux_sym_347 (t, 1)) atTop
      (𝓝 (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 (aux_sym_326 G) b (aux_sym_5988 G)) t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun R => ?_) (by
    simpa using ((tendsto_nhds_lem_124 (z := aux_sym_326 G) fun a => by simp [aux_eq_lem_11730]).add
      (tendsto_nhds_lem_124 int)).add
      (tendsto_nhds_lem_124 (z := aux_sym_5988 G) fun a => by simp [aux_eq_lem_7691]))
  rw [← aux_eq_lem_1958]
  exact dist_le_lem_284 ..

theorem aux_eq_lem_15029
    (low : ∀ n, AuxNs3274 (fun l : ℤ => b.step l) n (G.aux_sym_262 (auxDef_8940 (aux_sym_7932 p) (-1) (-1) n))) {t : aux_sym_7932 p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.toAuxStruct26.subalgebraDef_25ˣ} (hu : u.1 = G.aux_sym_262 fun H => t⁻¹ ^ H) :
    aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 (aux_sym_326 G) b (aux_sym_5988 G)) t = aux_decl_795 u b := by
  refine (aux_sym_6440.aux_eq_lem_2248 (fun a => ?_) ?_).symm
  · rw [aux_eq_lem_7525, int a]
    refine (le_of_tendsto_eventually_lem_2 (tendsto_nhds_lem_92 G int t) (tendsto_nhds_lem_239 G) ?_).trans
      ((aux_sym_10283 ..).anti (Int.le_ceil a))
    filter_upwards [eventually_ge_atTop ⌈a⌉.toNat] with R hR
    refine aux_le_lem_9823 fun v aux_sym_6589 hpr => ?_
    rw [hu]
    exact aux_mem_lem_381 G low hpr ((Int.self_le_toNat _).trans (by exact_mod_cast hR)) aux_sym_6589 h₀ h₁
  · simp only [sum_eq_lem_879, sum_eq_lem_241, aux_eq_lem_5371, aux_eq_lem_7447, aux_eq_lem_1041]
    unfold aux_decl_795 aux_sym_3844.aux_decl_926
    rw [aux_sym_6440.aux_eq_lem_4859]
    linarith [aux_eq_zero_lem_2028 G]

end aux_sym_4249.AuxNs4096.AuxNs6626
