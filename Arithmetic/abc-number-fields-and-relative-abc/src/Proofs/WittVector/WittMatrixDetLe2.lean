import Proofs.WittVector.WittMatrixDet18
import Proofs.General.AuxLemmas1373
import Proofs.Measure.MeasureLinearMapZmodEqZero
import Proofs.Measure.MeasurableMeasureSubmodule2
import Mathlib.RingTheory.WittVector.TeichmullerSeries

section

open Filter Topology
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs4096

namespace AuxNs3848
variable {L : Type} [aux_sym_7861 L]

theorem dist_le_lem_74 {x y : aux_sym_6440 L} {δ : ℝ} (hδ : 0 ≤ δ) (h : aux_sym_7087 x y δ) : dist x y ≤
    δ * √(aux_sym_127 L) :=
  aux_sym_6440.dist_le_lem_143 hδ (fun a => h.1 a) fun a => h.2 a

theorem aux_lem_17020 (x : aux_sym_6440 L) (δ : ℝ) : IsClosed {z : aux_sym_6440 L | aux_sym_7087 x z δ} := by
  have eq : {z : aux_sym_6440 L | aux_sym_7087 x z δ} = {z | x.aux_sym_366 (-δ) ≤ z} ∩ {z | z ≤ x.aux_sym_366 δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [aux_sym_6440.aux_sym_3903, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [aux_sym_6440.aux_sym_3903, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (aux_sym_6440.aux_sym_320.preimage (continuous_const.prodMk continuous_id)).inter
    (aux_sym_6440.aux_sym_320.preimage (continuous_id.prodMk continuous_const))

theorem aux_sym_7972 (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem aux_eq_lem_8815 (p : ℕ) [Fact p.Prime] {y y' : aux_sym_6440 L} {c : ℝ}
    (h : ∀ᶠ D in atTop, aux_sym_7087 y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (aux_sym_7972 p |c|).mul_const √(aux_sym_127 L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact dist_le_lem_74 (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end AuxNs3848

open AuxNs3848 in
theorem aux_lem_12912 : AuxNs3848 := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D :=
        fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have aux_sym_3169 : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((aux_sym_7972 p |c|).mul_const √(aux_sym_127 (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (dist_le_lem_74 (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := aux_sym_6440.aux_lem_277 (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete aux_sym_3169
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (aux_lem_17020 (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine aux_eq_lem_8815 p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := dist_le_lem_74 hc h
    rwa [show aux_sym_127 (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end aux_sym_5167.aux_sym_10058

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058
namespace AuxNs3316

open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

variable {p : ℕ} [Fact p.Prime]

theorem lin_indep_coeff_of_matrix_lem {A σ : Type} [Fintype A] (w : Matrix σ A (AuxNs265 p)) (hw : AuxNs564 w) :
    ∃ (i : σ ↪ A) (v : A → A → aux_sym_7932 p), LinearIndependent (aux_sym_7932 p) v ∧ ∀ α l, v (i α) l =
        (w α l).coeff 0 := by
  let r : σ → A → aux_sym_7932 p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (aux_sym_7932 p) r := hw
  have hs : LinearIndepOn (aux_sym_7932 p) id (Set.range r) :=
      (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (aux_sym_7932 p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h =>
        hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → aux_sym_7932 p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem det_of_matrix_lin_indep_lem {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (AuxNs265 p))
    (v : A → A → aux_sym_7932 p)
    (aux_sym_6589 : LinearIndependent (aux_sym_7932 p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have aux_sym_5060 : (WittVector.constantCoeff : AuxNs265 p →+* aux_sym_7932 p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have aux_sym_6395 : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← aux_sym_5060, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [aux_sym_6395]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp aux_sym_6589)).ne_zero

theorem matrix_det_eq_lem_65 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (AuxNs265 p))
    (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : AuxNs265 p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (AuxNs265 p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : AuxNs265 p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0
      (Matrix.of fun _ _ => (↑hu.unit⁻¹ : AuxNs265 p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : AuxNs265 p))]
  exact hu.mul_val_inv

end AuxNs3316

open AuxNs3316 in
theorem aux_lem_20725 : AuxNs3316 := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, aux_sym_6589, hvw⟩ := lin_indep_coeff_of_matrix_lem w hw
  let h : Matrix A A (AuxNs265 p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have aux_sym_10077 : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [aux_sym_10077, hvw]
    · simp [h, hx]
  have hu := det_of_matrix_lin_indep_lem h v aux_sym_6589 hres
  exact ⟨i, _, matrix_det_eq_lem_65 h hu, fun α => ⟨rfl, fun l => aux_sym_10077 α l⟩⟩

end aux_sym_5167.aux_sym_10058

end

section

open Filter
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs2134
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019)

variable {p : ℕ} [Fact p.Prime]

private theorem aux_lem_17766 (D e : ℕ) (t : aux_sym_7932 p) : auxDef_13542 (D + e) t ^ p ^ e =
    auxDef_13542 D t := by
  apply (iterateFrobeniusEquiv (aux_sym_7932 p) p D).injective
  conv_rhs => rw [auxDef_13542, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (aux_sym_7932 p) p (D + e)).apply_symm_apply t]
  simp only [auxDef_13542, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add,
      add_comm e D]

private theorem aux_eq_lem_16611 (D e : ℕ) (a : ℝ) :
    auxDef_820 p (D + e) (a + 1 / (p : ℝ) ^ D) = auxDef_820 p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold auxDef_820
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def AuxNs6599 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (N : AuxNs5727 M) (p D : ℕ)
    (u : (aux_sym_340 M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, AuxNs3632 φ ∧ AuxStruct325 p D φ ∧ u.1 = N.aux_sym_262 fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {N : AuxNs5727 M} {D : ℕ}

omit [Fact p.Prime] in
private theorem AuxNs6599.aux_decl_130 {u : (aux_sym_340 M)ˣ} (h : AuxNs6599 N p D u) :
    AuxNs6599 N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a],
      Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, AuxNs5727.aux_sym_262, AuxNs5727.aux_sym_262, ← aux_eq_lem_7004 (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← aux_eq_lem_3111 (C := N.aux_decl_89)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem AuxNs6599.aux_sym_3679 {u : (aux_sym_340 M)ˣ} (h : AuxNs6599 N p D u) {c : ℝ} {y : M.F}
    (hy : N.aux_sym_122 p D c y) :
    aux_sym_7087 (auxDef_4375 u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', h_step_12871, hu'⟩ := AuxNs6599.aux_decl_130 ⟨φ, hs, hper, hu⟩
  refine aux_iff_lem_300.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [h_step_12871 a]
end Periodic

section aux_sym_8238
variable {m : ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

private theorem aux_lem_23882 (D e : ℕ) (s : (aux_sym_7932 p)ˣ) :
    AuxNs6599 (X.aux_sym_1545 0) p D (((X.aux_sym_1545 0).tor p D (s ^ p ^ e))⁻¹ * (X.aux_sym_1545 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (auxDef_820 p (D + e) a - ((p ^ e : ℕ) : ℤ) * auxDef_820 p D a),
    ((AuxNs3632.aux_lem_555 (measurable_id.mul_const _).floor).map₂
        (AuxNs3632.aux_lem_555 (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := aux_eq_lem_16611 (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [aux_eq_lem_16611, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, AuxNs5727.aux_eq_lem_13575, AuxNs5727.aux_eq_lem_13575, AuxNs5727.aux_sym_262, AuxNs5727.aux_sym_262, ← aux_eq_lem_7004]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (AuxNs3632.aux_lem_555 (measurable_id.mul_const _).floor).map _
    · exact (AuxNs3632.aux_lem_555 (measurable_id.mul_const _).floor).map _

private theorem aux_lem_4682 (D e : ℕ) (w : aux_sym_7019 p m) (t : aux_sym_7932 p) : ∃ u : (aux_sym_340 Ω)ˣ,
    AuxNs6599 (X.aux_sym_1545 0) p D u ∧
    X.aux_sym_9676 0 w (D + e) (auxDef_13542 (D + e) t) =
        auxDef_4375 u⁻¹ * X.aux_sym_9676 0 w D (auxDef_13542 D t) * auxDef_4375 u := by
  by_cases ht : auxDef_13542 (D + e) t = 0
  · have ht' : auxDef_13542 D t = 0 := by rw [← aux_lem_17766 D e, ht,
                                               zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, AuxNs3632.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (aux_eq_lem_3111 (C := (X.aux_sym_1545 0).aux_decl_89)).symm
    · rw [ht, ht', aux_sym_10530, aux_sym_10530, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : auxDef_13542 D t ≠ 0 := by
      rw [← aux_lem_17766 D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, aux_lem_17766])
    refine ⟨_, aux_lem_23882 X D e s, ?_⟩
    simp only [AuxNs2134.aux_sym_9676, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem eq_of_list_lem_136 (D : ℕ) (l : aux_sym_7019 p m × aux_sym_7932 p) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    X.aux_sym_9569 D (listDef_31 D (l :: u)) = X.aux_sym_9676 0 l.1 D (auxDef_13542 D l.2) • X.aux_sym_9569 D (listDef_31 D u) := by
  simp only [aux_sym_9569, aux_sym_10449, listDef_31, List.map_cons, List.prod_cons, mul_smul]

private theorem eventually_filter_exists_of_list_lem (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.aux_sym_1545 0).aux_sym_122 p D c (X.aux_sym_9569 D (listDef_31 D u)) := by
  obtain ⟨c, hc⟩ := X.aux_lem_19074 (u.map fun l => (l.1, fun k : ℕ => auxDef_13542 k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.aux_decl_298 (u.map fun l => (l.1, fun k : ℕ => auxDef_13542 k l.2)) D D =
      X.aux_sym_9569 D (listDef_31 D u) := by
    simp only [aux_decl_298, AuxNs2790.at, listDef_31, List.map_map]
    rfl
  exact e ▸ hD D

private theorem aux_lem_19188 : eventuallyFilterListDef_2 X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact aux_sym_7087.aux_sym_169 _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := eventually_filter_exists_of_list_lem X u
    obtain ⟨c₂, h₂⟩ := eventually_filter_exists_of_list_lem X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, aux_sym_6589, hg⟩ := aux_lem_4682 X D e l.1 l.2
    rw [eq_of_list_lem_136] at h₂ ⊢
    rw [eq_of_list_lem_136, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (aux_sym_6589.aux_sym_3679 (h₁.aux_sym_3679 hxy)).trans hxy.symm
    have n₃ : aux_sym_7087 (X.aux_sym_9676 0 l.1 D (auxDef_13542 D l.2) • auxDef_4375 v • X.aux_sym_9569 (D + e) (listDef_31 (D + e) u))
        (X.aux_sym_9676 0 l.1 D (auxDef_13542 D l.2) • X.aux_sym_9569 D (listDef_31 D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := aux_sym_6589.aux_decl_130.aux_sym_3679 (h₂.aux_sym_3679 n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end aux_sym_8238

theorem aux_lem_9103 : auxDef_5936 := fun _ _ _ _ _ X _ => aux_lem_19188 X

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def wittPrimeFinsetDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : AuxNs265 p), ∃ t : ℕ → aux_sym_7932 p,
  (p : AuxNs265 p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : AuxNs265 p) ^ c * WittVector.teichmuller p (t c)

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

theorem aux_lem_11227 : wittPrimeFinsetDef_3 := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((_root_.frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end aux_sym_5167.aux_sym_10058.AuxNs4129

end
