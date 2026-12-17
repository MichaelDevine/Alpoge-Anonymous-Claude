module

public import Proofs.Polynomial.PolySubmoduleLinearMapEq
public import Proofs.Measure.MeasureSubmoduleZmod
public import Proofs.Metric.AlgHomZmodPrimeEq
import Proofs.Measure.MeasurePolyMatrixNe
import Proofs.Measure.MeasureIntegrableFilterDefs
import Proofs.Measure.MeasureIntegrableIntegralLe20

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs6626
open aux_sym_10033 aux_sym_3844 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs1007

section Limits
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem le_of_tendsto_eventually_lem_2 {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ} (h : ∀ᶠ n in atTop, AuxStruct315.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => AuxStruct315.aux_le_lem_4638 ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, c = a - r := ⟨a - c, sub_pos.2 hc, by ring⟩
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / r ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((hx.dist (tendsto_const_nhds (x := x₀))).pow 2).div_const (r ^ 2))
  refine ge_of_tendsto lim (h.mono fun n hn => (AuxStruct315.aux_le_lem_7259 _ _ _).trans (add_le_add hn ?_))
  exact (le_div_iff₀' (by positivity)).2 (aux_sym_6440.aux_le_lem_2020 (x n) x₀ a hr)

theorem tendsto_nhds_lem_124 {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (aux_decl_664 R z) z) atTop (𝓝 0) := by
  refine (aux_sym_6440.tendsto_nhds_lem_263 z).congr fun R => ?_
  rw [dist_comm]
  congr 1
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [(aux_lem_6400 R z).1 a, aux_lem_14072, aux_sym_6440.aux_sym_7525, ← hz]
  simp only [Int.ceil_le, NNReal.coe_natCast, Int.cast_neg, Int.cast_natCast]

theorem tendsto_nhds_lem_239 (G : AuxStruct56 M) :
    Tendsto (fun R : ℕ => aux_sym_3844.aux_sym_332 (1 - G.aux_sym_297 (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have lim : Tendsto (fun R : ℕ => Finset.Icc (-R : ℤ) R) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun R R' h => Finset.Icc_subset_Icc (by omega) (by omega))
      fun i => ⟨i.natAbs, Finset.mem_Icc.2 (by omega)⟩
  refine (G.tendsto_nhds_mem_lem_8.comp lim).congr fun R => ?_
  refine congrArg (fun e => aux_sym_3844.aux_sym_332 (1 - e)) (G.aux_eq_lem_1357 fun i => ?_)
  rw [sum_eq_of_finset_lem_90, G.aux_eq_lem_15655]
  simp only [Finset.mem_Icc, Set.mem_Icc]

theorem aux_le_lem_9823 {u e : M.toAuxStruct26.subalgebraDef_25} {P B : M.Sub Unit} (h : ∀ v ∈ aux_sym_241 P, e.1 v = v → u.1 v ∈ aux_sym_241 B) :
    AuxStruct315.rel (P.linearMapDef_4 u : M.Sub Unit) B ≤ aux_sym_3844.aux_sym_332 (1 - e) := by
  have le : (P ⊓ AuxStruct26.Sub.linearMapComapDef_2 (1 - e) ⊥).linearMapDef_4 u ≤ B ⊔ ⊥ := by
    rintro _ ⟨x, hx, rfl⟩
    have : (1 - e).1 (x ()) = 0 := congrFun (AuxStruct26.Sub.aux_sym_334.1 hx.2) ()
    exact aux_lem_11169 le_sup_left (h _ hx.1 (sub_eq_zero.1 this).symm)
  have := aux_le_lem_7417 u inf_le_left le
  rw [aux_eq_zero_lem_1398, aux_eq_lem_3533 (1 - e) P] at this
  linarith [aux_le_lem_1915 (aux_le_lem_3203 (1 - e) P), aux_lem_28019 (1 - e)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)}

@[simp] theorem aux_eq_lem_5371 (a b c : M.F) : aux_sym_8347 a b c ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = a := by simp [aux_sym_8347]
@[simp] theorem aux_eq_lem_7447 (a b c : M.F) : aux_sym_8347 a b c ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = b := by simp [aux_sym_8347]
@[simp] theorem aux_eq_lem_1041 (a b c : M.F) : aux_sym_8347 a b c OnePoint.infty = c := by simp [aux_sym_8347]

theorem aux_sym_4214 {v : OnePoint (aux_sym_7932 p)} :
    v ∈ auxDef_8627 p ↔ v = (0 : aux_sym_7932 p) ∨ v = (1 : aux_sym_7932 p) ∨ v = OnePoint.infty := by simp [auxDef_8627]

theorem sum_eq_lem_241 (f : OnePoint (aux_sym_7932 p) → ℝ) :
    ∑ v ∈ auxDef_8627 p, f v = f (0 : aux_sym_7932 p) + f (1 : aux_sym_7932 p) + f OnePoint.infty := by
  classical
  rw [auxDef_8627, Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]

theorem aux_eq_lem_1958 (T : aux_sym_6093 M) (t : aux_sym_7932 p) :
    aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 T.x₀ T.x₁ T.x') t = T.aux_decl_135.aux_sym_228.aux_sym_347 (t, 1) := by
  refine aux_eq_lem_16461 p _ _ _ T.aux_decl_135 ![(0 : aux_sym_7932 p), OnePoint.infty, (1 : aux_sym_7932 p)] (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp [aux_sym_4214]
    tauto
  · fin_cases v <;> simp [AuxStruct29.aux_sym_378, aux_sym_6093.aux_decl_135, aux_sym_6093.aux_decl_114, aux_sym_283]
  · fin_cases v <;> simp [aux_sym_6093.aux_decl_135]

theorem dist_le_lem_284 (a b c a' b' c' : M.F) (s : OnePoint (aux_sym_7932 p)) :
    dist (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 a b c) s) (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  simpa [sum_eq_lem_241] using dist_sum_le_lem_6 p (auxDef_8627 p) (aux_sym_8347 a b c) (aux_sym_8347 a' b' c') s

theorem aux_le_lem_4021 {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ)) (s : OnePoint (aux_sym_7932 p)) (r : ℝ) :
    (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 a b c) s).step r ≤ (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let k : OnePoint (aux_sym_7932 p) → ℝ := fun v => if v = (0 : aux_sym_7932 p) then α else if v = (1 : aux_sym_7932 p) then β else γ
  have sum : ∑ v ∈ auxDef_8627 p, k v = α + β + γ := by simp [sum_eq_lem_241, k]
  rw [← aux_sym_6440.aux_sym_3903, ← sum, ← sum_eq_lem_288]
  refine aux_le_lem_2728 p _ _ _ s (fun v aux_sym_6589 => ?_) r
  rcases aux_sym_4214.1 aux_sym_6589 with rfl | rfl | rfl <;> simpa [k]

theorem nnreal_lem_15 (a b c : M.F) (e : ℕ) (t : aux_sym_7932 p) :
    aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 a b c) (t ^ p ^ e : aux_sym_7932 p) := by
  classical
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (aux_sym_138 p) = auxDef_8627 p := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, aux_sym_3539, aux_sym_8146, aux_sym_2753, auxDef_8627]
  have h := nnreal_of_zmod_finset_lem p (aux_sym_8347 a b c) ((AuxNs1460.aux_decl_111 (aux_sym_7932 p) p).up e t)
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rw [aux_sym_196, AuxNs1460.aux_eq_lem_7641, nodes, AuxNs1811.aux_eq_lem_2871] at h
  rw [← h]
  refine aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_
  rcases aux_sym_4214.1 aux_sym_6589 with rfl | rfl | rfl <;> simp

variable (G : AuxStruct56 M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem tendsto_nhds_lem_92 (t : aux_sym_7932 p) :
    Tendsto (fun R => (aux_sym_5829 G b R).aux_decl_135.aux_sym_228.aux_sym_347 (t, 1)) atTop (𝓝 (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 (aux_sym_326 G) b (aux_sym_5988 G)) t)) := by
  have lim := ((tendsto_nhds_lem_124 (z := aux_sym_326 G) fun a => by rw [aux_eq_lem_11730, aux_eq_lem_11730, Int.ceil_intCast]).add
    (tendsto_nhds_lem_124 int)).add (tendsto_nhds_lem_124 (z := aux_sym_5988 G) fun a => by rw [aux_eq_lem_7691, aux_eq_lem_7691, Int.ceil_intCast])
  rw [add_zero, add_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun R => ?_) lim)
  rw [← aux_eq_lem_1958]
  exact dist_le_lem_284 ..

theorem aux_eq_lem_15029 (low : ∀ n, AuxNs3274 (fun l : ℤ => b.step l) n (G.aux_sym_262 (auxDef_8940 (aux_sym_7932 p) (-1) (-1) n))) {t : aux_sym_7932 p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.toAuxStruct26.subalgebraDef_25ˣ} (hu : u.1 = G.aux_sym_262 fun H => t⁻¹ ^ H) :
    aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 (aux_sym_326 G) b (aux_sym_5988 G)) t = aux_decl_795 u b := by
  have aux_sym_3266 : ∀ l : ℤ, (b.step l).linearMapDef_4 u.1 ≤ (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 (aux_sym_326 G) b (aux_sym_5988 G)) t).step l := fun l => by
    refine le_of_tendsto_eventually_lem_2 (tendsto_nhds_lem_92 G int t) (tendsto_nhds_lem_239 G) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop l] with R hR
    exact aux_le_lem_9823 fun v hb aux_sym_6589 => hu ▸ aux_mem_lem_381 G low aux_sym_6589 hR hb h₀ h₁
  refine (aux_sym_6440.aux_eq_lem_2248 (fun a => ?_) (le_of_eq ?_)).symm
  · rw [aux_eq_lem_7525, int]
    exact (aux_sym_3266 _).trans (aux_sym_6440.anti _ (Int.le_ceil a))
  · rw [sum_eq_lem_879, sum_eq_lem_241, aux_eq_lem_5371, aux_eq_lem_7447, aux_eq_lem_1041, add_right_comm, aux_eq_zero_lem_2028, zero_add]
    rw [aux_decl_795, aux_sym_3844.aux_decl_926, aux_sym_6440.aux_eq_lem_4859]

end aux_sym_4249.AuxNs4096.AuxNs6626
