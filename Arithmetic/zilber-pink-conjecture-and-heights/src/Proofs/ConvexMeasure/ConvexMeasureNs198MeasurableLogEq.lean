module

public import Proofs.ConvexMeasure.ConvexMeasureNs198TwoConvexMeasureNs90

public import Proofs.ConvexMeasure.MatrixLinearNs370AbsExistsPred256Part2

import Proofs.ConvexMeasure.ConvexMeasureNs2046ConvexMeasureEqPart4

import Proofs.CoreArithmetic.ConvexMeasureNs198CoreArithmetic1754

import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198 (integral_ne_zero_of_lin_indep_zmod_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046 (convex_measure_eq_zero_lem_476 convex_measure_eq_lem_2378 measurableLogExpDef logPrimeDef_10)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (CoreArithmeticInjNs2 IsCoreArithmeticEqPred2)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense]

open Set in
private theorem measurable_log_eq_lem_4 {p : ℕ} (c : ℝ) : Measurable (IsAbsExistsPred256 p c) := by
  unfold IsAbsExistsPred256
  have h : Measurable fun μ : ℝ => ⌊Real.logb p (c * μ)⌋ :=
    Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_const_mul c)).div_const _)
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp h)

open Set in
private theorem log_le_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {x : ℝ} (hx : 0 < x) :
    (p : ℝ) ^ ⌊Real.logb p x⌋ ≤ x ∧ x < (p : ℝ) ^ ⌊Real.logb p x⌋ * p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le hp hx]
    exact Int.floor_le _
  · rw [← Real.rpow_intCast, ← Real.rpow_add_one (by positivity), ← Real.logb_lt_iff_lt_rpow hp hx]
    exact Int.lt_floor_add_one _

open Set in
private theorem convex_measure_mem_of_prime_lem {p : ℕ} [Fact p.Prime] {c μ : ℝ} (h : 0 < c * μ) : IsAbsExistsPred256 p c μ ∈ Ico 1 (p : ℝ) := by
  obtain ⟨h1, h2⟩ := log_le_of_prime_lem_12 (p := p) h
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  unfold IsAbsExistsPred256
  constructor
  · rwa [le_div_iff₀ hpos, one_mul]
  · rw [div_lt_iff₀ hpos, mul_comm (p : ℝ)]
    exact h2

open Set in
private theorem convex_measure_mem_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (hc : 0 < c) (hμ : μ ∈ Ico 1 (p : ℝ)) :
    IsAbsExistsPred256 p c μ ∈ Ico 1 (p : ℝ) :=
  convex_measure_mem_of_prime_lem (mul_pos hc (lt_of_lt_of_le one_pos hμ.1))

open Set in
private theorem convex_measure_prop_of_prime_lem_34 {p : ℕ} [Fact p.Prime] {γ : ℝ → NNReal} (hγ : ConvexMeasureNs1140 p γ) {c : ℝ}
    (hc : 0 < c) : ConvexMeasureNs1140 p (γ ∘ IsAbsExistsPred256 p c) := by
  refine ⟨hγ.1.comp (measurable_log_eq_lem_4 c), ?_⟩
  obtain ⟨b, hb⟩ := hγ.2
  refine ⟨b, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact hb ⟨_, convex_measure_mem_of_prime_lem_2 hc hμ, rfl⟩



private theorem sum_mem_lem_914 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ τ : Type}
    {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} {K : Set X} (hK : CoreArithmeticNs488 K)
    (hu : ∀ i ∈ s, u i ∈ K) (core_arithmetic_eq_lem_15176 : ∀ j ∈ t, v j ∈ K) :
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 t v) = ∑ i ∈ s, ∑ j ∈ t, tensorLiouvilleDef_126 (u i) (v j) := by
  rw [hK.abs_sum_le_lem_160 (hK.core_arithmetic_mem_lem_430 hu) core_arithmetic_eq_lem_15176, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [convex_measure_eq_lem_500, hK.abs_sum_le_lem_160 (core_arithmetic_eq_lem_15176 j hj) hu]
  exact Finset.sum_congr rfl fun i _ => convex_measure_eq_lem_500 _ _


open Set in
private theorem abs_zmod_eq_lem_18 {p N : ℕ} [NeZero p] (hN : N = p) (c : ZMod p) :
    ∃ j : Fin N, {i : Fin N | ((i : ℕ) : ZMod p) = c} = {j} := by
  subst hN
  refine ⟨⟨c.val, c.val_lt⟩, Set.ext fun i => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    exact Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2])
  · rintro rfl
    exact ZMod.natCast_zmod_val c

open Set in
private theorem convex_measure_eq_of_prime_inj_lem {p : ℕ} [hp : Fact p.Prime] (hnm : Function.Injective (val_iff_lem_8 p)) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) : MatrixLinearNs1134 fun ω α => artinGaloisDef_50 p (n α) ω := by
  classical
  have two : 2 ≤ p := hp.out.two_le
  refine ⟨⟨Finset.univ.image fun α => val_iff_lem_8 p (n α), fun ω ω' h => funext fun α => ?_⟩, fun c => ?_⟩
  · simp only [artinGaloisDef_50]
    rw [h _ (by simp)]
  set S := Finset.univ.image fun α => val_iff_lem_8 p (n α)
  set T : (m : CombinatoricsGraphNs16) → Set (Fin (ConvexMeasureTypeclass.size m)) :=
    fun m => {i | ∀ α, val_iff_lem_8 p (n α) = m → ((i : ℕ) : ZMod p) = c α}
  have h_closed_hyp_32 : {ω : towerBound | (fun α => artinGaloisDef_50 p (n α) ω) = c} = (S : Set CombinatoricsGraphNs16).pi T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ,
      true_and, funext_iff, artinGaloisDef_50, T]
    constructor
    · rintro h m ⟨α, rfl⟩ β hβ
      rw [← hn (hnm hβ)]
      exact h β
    · exact fun h α => h _ ⟨α, rfl⟩ α rfl
  have factor : ∀ α, (PMF.uniformOfFintype (Fin (ConvexMeasureTypeclass.size (val_iff_lem_8 p (n α))))).toMeasure
      (T (val_iff_lem_8 p (n α))) = (p : ENNReal)⁻¹ := by
    intro α
    have hT : T (val_iff_lem_8 p (n α)) = {i : Fin (ConvexMeasureTypeclass.size (val_iff_lem_8 p (n α))) | ((i : ℕ) : ZMod p) = c α} := by
      ext i
      simp only [T, Set.mem_ofPred_eq]
      exact ⟨fun h => h α rfl, fun h β hβ => hn (hnm hβ) ▸ h⟩
    have hsize : ConvexMeasureTypeclass.size (val_iff_lem_8 p (n α)) = p := by
      change p - 2 + 2 = p
      omega
    obtain ⟨j, hj⟩ := abs_zmod_eq_lem_18 hsize (c α)
    rw [hT, hj, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      PMF.uniformOfFintype_apply, Fintype.card_fin, hsize]
  have hinj : Set.InjOn (fun α => val_iff_lem_8 p (n α)) (Finset.univ : Finset σ) := fun a _ b _ h => hn (hnm h)
  rw [card_abs_prod_le_lem, h_closed_hyp_32, Measure.real, CoreArithmeticInjNs2, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_image hinj]
  simp only [factor, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, one_div, inv_pow]

open Set in
private theorem convex_measure_eq_lem_6434 {p : ℕ} (k : ℕ) :
    sum_eq_lem_32 p (Function.Embedding.refl ℕ) (Finsupp.single k 1) = artinGaloisDef_50 p k := by
  funext ω
  simp [sum_eq_lem_32]

open Set in
private theorem convex_measure_prop_of_prime_lem_14 {p : ℕ} [Fact p.Prime] (k : ℕ) :
    MatrixLinearNs1134 (artinGaloisDef_50 p k) := by
  rw [← convex_measure_eq_lem_6434]
  exact ConvexMeasureNs2046.lin_indep_zmod_eq_lem_10 _ (by simp)

open Set in
private theorem convex_measure_prop_lem_966 {Γ : Type} [Fintype Γ] {Z Z' : towerBound → Γ} (h : MatrixLinearNs1134 Z) (h' : MatrixLinearNs1134 Z') :
    ConvexMeasureNs752 Z Z' :=
  fun c => (h.2 c).trans (h'.2 c).symm

open Set in
private theorem log_eq_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (h : 0 < c * μ) :
    Real.log (IsAbsExistsPred256 p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold IsAbsExistsPred256
  rw [Real.log_div h.ne' (by positivity), Real.log_zpow]

open Set in
private theorem convex_measure_mem_lem_168 {p : ℕ} {m : Measure ℝ} (hm : m (Ico 1 (p : ℝ))ᶜ = 0) :
    ∀ᵐ μ ∂m, μ ∈ Ico 1 (p : ℝ) := by
  rw [ae_iff]; exact hm

open Set in
open scoped BoundedContinuousFunction in
private theorem closed_abs_eq_lem_12 {L : ℝ} [Fact (0 < L)] (ν : Measure (AddCircle L))
    [IsFiniteMeasure ν] : IsClosed {g : AddCircle L | ν.map (g + ·) = ν} := by
  have key : {g : AddCircle L | ν.map (g + ·) = ν} =
      ⋂ f : AddCircle L →ᵇ ℝ, {g | ∫ x, f (g + x) ∂ν = ∫ x, f x ∂ν} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h f
      conv_rhs => rw [← h]
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
    · intro h
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
      exact h f
  rw [key]
  refine isClosed_iInter fun f => isClosed_eq ?_ continuous_const
  have hc := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun g x => f (g + x)) (by fun_prop) isCompact_univ
  simpa only [Measure.restrict_univ] using hc

open Set in
private def convexMeasureDef_180 {L : ℝ} (ν : Measure (AddCircle L)) : AddSubgroup (AddCircle L) where
  carrier := {g | ν.map (g + ·) = ν}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [mem_ofPred_eq] at *
    have : (fun x => a + b + x) = (a + ·) ∘ (b + ·) := by ext x; simp [add_assoc]
    rw [this, ← Measure.map_map (measurable_const_add a) (measurable_const_add b), hb, ha]
  neg_mem' := by
    intro a ha
    simp only [mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [Measure.map_map (measurable_const_add _) (measurable_const_add a)]
    have : ((-a + ·) ∘ (a + ·)) = id := by ext x; simp
    rw [this, Measure.map_id]

open Set in
private theorem convex_measure_eq_lem_6166 {L : ℝ} [Fact (0 < L)] {θ : AddCircle L}
    (hθ : DenseRange fun n : ℤ => n • θ) (ν : Measure (AddCircle L)) [IsFiniteMeasure ν]
    (hν : ν.map (θ + ·) = ν) (h_sum_hyp_258 : ν univ = ENNReal.ofReal L) : ν = volume := by
  have core_arithmetic_eq_lem_7230 : ∀ g : AddCircle L, ν.map (g + ·) = ν := by
    have hsub : range (fun n : ℤ => n • θ) ⊆ {g | ν.map (g + ·) = ν} := by
      rintro _ ⟨n, rfl⟩
      exact (convexMeasureDef_180 ν).zsmul_mem (show θ ∈ convexMeasureDef_180 ν from hν) n
    intro g
    have := (closed_abs_eq_lem_12 ν).closure_subset_iff.mpr hsub
    rw [hθ.closure_range] at this
    exact this (mem_univ g)
  have : ν.IsAddLeftInvariant := ⟨core_arithmetic_eq_lem_7230⟩
  have hs := Measure.isAddInvariant_eq_smul_of_compactSpace ν volume
  have hc : ν.addHaarScalarFactor volume = 1 := by
    have h := congrArg (fun μ : Measure (AddCircle L) => μ univ) hs
    simp only [Measure.smul_apply, AddCircle.measure_univ, h_sum_hyp_258] at h
    have hL : ENNReal.ofReal L ≠ 0 := by simpa using (Fact.out : 0 < L)
    have h' : (1 : ENNReal) * ENNReal.ofReal L = (ν.addHaarScalarFactor volume : ENNReal) *
        ENNReal.ofReal L := by rw [one_mul]; exact h
    have := (ENNReal.mul_left_inj hL ENNReal.ofReal_ne_top).mp h'
    exact_mod_cast this.symm
  rw [hs, hc, one_smul]

open Set in
private theorem measurable_prime_eq_lem {p : ℕ} : Measurable (ConvexMeasureNs2046.logPrimeDef_10 p) :=
  AddCircle.measurable_mk'.comp Real.measurable_log

open Set in
private theorem measurable_log_mem_of_prime_lem {p : ℕ} [Fact p.Prime] : Measurable (ConvexMeasureNs2046.measurableLogExpDef p) :=
  Real.measurable_exp.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ _).measurable)

open Set in
private theorem log_mem_lem_2 {p : ℕ} {μ : ℝ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    Real.log μ ∈ Ico 0 (0 + Real.log p) :=
  ⟨Real.log_nonneg hμ.1, by rw [zero_add]; exact Real.log_lt_log (by linarith [hμ.1]) hμ.2⟩

open Set in
private theorem convex_measure_eq_of_prime_lem_62 {p : ℕ} [Fact p.Prime] {μ : ℝ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    ConvexMeasureNs2046.measurableLogExpDef p (ConvexMeasureNs2046.logPrimeDef_10 p μ) = μ := by
  show Real.exp ((AddCircle.equivIco (Real.log p) 0 (Real.log μ : AddCircle (Real.log p))) : ℝ) = μ
  rw [AddCircle.equivIco_coe_of_mem (log_mem_lem_2 hμ), Real.exp_log (by linarith [hμ.1])]

open Set in
private theorem convex_measure_eq_of_prime_lem_52 {p : ℕ} [Fact p.Prime] {m : Measure ℝ}
    (hm : m (Ico 1 (p : ℝ))ᶜ = 0) : (m.map (ConvexMeasureNs2046.logPrimeDef_10 p)).map (ConvexMeasureNs2046.measurableLogExpDef p) = m := by
  rw [Measure.map_map measurable_log_mem_of_prime_lem measurable_prime_eq_lem]
  conv_rhs => rw [← Measure.map_id (μ := m)]
  exact Measure.map_congr ((convex_measure_mem_lem_168 hm).mono fun μ hμ => convex_measure_eq_of_prime_lem_62 hμ)

open Set in
private theorem convex_measure_eq_of_prime_lem_36 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    ConvexMeasureNs2046.logPrimeDef_10 p (IsAbsExistsPred256 p c μ) = ConvexMeasureNs2046.logPrimeDef_10 p c + ConvexMeasureNs2046.logPrimeDef_10 p μ := by
  show ((Real.log (IsAbsExistsPred256 p c μ) : ℝ) : AddCircle (Real.log p)) = (Real.log c : AddCircle _) + (Real.log μ : AddCircle _)
  rw [log_eq_of_prime_lem_16 (mul_pos hc hμ), Real.log_mul hc.ne' hμ.ne', ← zsmul_eq_mul, AddCircle.coe_sub,
    AddCircle.coe_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero, sub_zero]

open Set in
private theorem log_eq_of_prime_lem_22 {p : ℕ} [Fact p.Prime] :
    (zmodDef_38 p).map Real.log = volume.restrict (Ico 0 (0 + Real.log p)) := by
  ext s hs
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Measure.map_apply Real.measurable_log hs, Measure.restrict_apply hs]
  unfold zmodDef_38
  rw [withDensity_apply _ (Real.measurable_log hs), Measure.restrict_restrict (Real.measurable_log hs)]
  have himage : Real.log ⁻¹' s ∩ Ico 1 (p : ℝ) = Real.exp '' (s ∩ Ico 0 (0 + Real.log p)) := by
    ext x
    constructor
    · rintro ⟨hx, hxI⟩
      exact ⟨Real.log x, ⟨hx, log_mem_lem_2 hxI⟩, Real.exp_log (by linarith [hxI.1])⟩
    · rintro ⟨y, ⟨hy, hy0, hyp⟩, rfl⟩
      rw [zero_add] at hyp
      refine ⟨by simpa using hy, Real.one_le_exp hy0, ?_⟩
      calc Real.exp y < Real.exp (Real.log p) := Real.exp_lt_exp.mpr hyp
        _ = p := Real.exp_log hp
  rw [himage, lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ico)
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  rw [← setLIntegral_one]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ico) fun x _ => ?_
  rw [abs_of_pos (Real.exp_pos x), ← ENNReal.ofReal_mul (Real.exp_pos x).le,
    mul_inv_cancel₀ (Real.exp_pos x).ne', ENNReal.ofReal_one]

open Set in
private theorem log_eq_of_prime_lem_14 {p : ℕ} [Fact p.Prime] : (zmodDef_38 p).map (ConvexMeasureNs2046.logPrimeDef_10 p) = volume := by
  have h : ConvexMeasureNs2046.logPrimeDef_10 p = ((↑) : ℝ → AddCircle (Real.log p)) ∘ Real.log := rfl
  rw [h, ← Measure.map_map AddCircle.measurable_mk' Real.measurable_log, log_eq_of_prime_lem_22,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (AddCircle.measurePreserving_mk (Real.log p) 0).map_eq

open Set in
private theorem convex_measure_eq_of_prime_lem_14 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    DenseRange fun n : ℤ => n • ConvexMeasureNs2046.logPrimeDef_10 p √2 := by
  rw [AddCircle.denseRange_zsmul_iff, addOrderOf_eq_zero_iff']
  intro n hn h
  change n • ((Real.log √2 : ℝ) : AddCircle (Real.log p)) = 0 at h
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, nsmul_eq_mul, Real.log_sqrt (by norm_num)] at hk
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have combinatorics_graph_ne_zero_lem_98 : 0 < Real.log p := Real.log_pos hp1
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have core_arithmetic_exists_lem_758 : 0 < k := by
    by_contra core_arithmetic_exists_lem_758
    have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp core_arithmetic_exists_lem_758
    have h1 := mul_nonpos_of_nonpos_of_nonneg hk' combinatorics_graph_ne_zero_lem_98.le
    have h2 : 0 < (n : ℝ) * (Real.log 2 / 2) := by positivity
    linarith
  lift k to ℕ using core_arithmetic_exists_lem_758.le
  push_cast at hk
  have heq : ((p ^ (2 * k) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    refine Real.log_injOn_pos (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) ?_
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hdvd : p ∣ 2 ^ n := by
    rw [← Nat.cast_inj.mp heq]
    exact dvd_pow_self p (by omega)
  have := Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow hdvd)
  omega

open Set in
private theorem integral_eq_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W)
    {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) :
    ∫ μ, (γ μ : ℝ) * γ μ ∂D.m = ∫ μ, ((γ ∘ IsAbsExistsPred256 p √2) μ : ℝ) * (γ ∘ IsAbsExistsPred256 p √2) μ ∂D.m := by
  set t : (Σ _ : Unit, Fin 2) → ℕ ↪ ℕ :=
    fun a => ⟨fun k => 2 * k + a.2, fun k k' h => by simp only at h; omega⟩
  have hs : ConvexMeasureNs2046.CoreArithmeticNs1634 fun _ : Unit => Function.Embedding.refl ℕ :=
    fun a b hab => (hab (Subsingleton.elim a b)).elim
  have ht : ConvexMeasureNs2046.CoreArithmeticNs1634 t := by
    rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, rfl⟩ ⟨k', hk⟩
    change 2 * k' + (j : ℕ) = 2 * k + i at hk
    exact hij (by congr 1; exact Fin.ext (by omega))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ :=
    ConvexMeasureNs2046.core_arithmetic_exists_lem_1154 (q := fun _ : Unit => 2) (fun _ => two_pos) hs ht D
  obtain ⟨h1, h2⟩ := hx () ⟨γ, hγ⟩
  have hγ' : ConvexMeasureNs1140 p (γ ∘ IsAbsExistsPred256 p √2) := convex_measure_prop_of_prime_lem_34 hγ (by positivity)
  have h_step_hyp_61474 : ∀ l : ℕ, (D.B (Function.Embedding.refl ℕ)).F (γ ∘ IsAbsExistsPred256 p √2) (Finsupp.single l 1) =
      D.zmod_eq_of_measurable_lem_2 (γ ∘ IsAbsExistsPred256 p √2) (artinGaloisDef_50 p l) := fun l => by
    rw [D.link _ _ _ hγ' (by simp), convex_measure_eq_lem_6434]
  have hind : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : ArtinGaloisStruct14 p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun a b h =>
      ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩
  have h_step_hyp_7524 := ConvexMeasureNs198.integral_ne_zero_of_lin_indep_zmod_lem (D.B (Function.Embedding.refl ℕ)) hγ' hγ' hind
  simp only [h_step_hyp_61474] at h_step_hyp_7524
  obtain ⟨K, hK, hmem, -⟩ := ConvexMeasureNs90.flat D (E := fun l : Fin 2 => artinGaloisDef_50 p l)
    (convex_measure_eq_of_prime_inj_lem ConvexMeasureNs2046.inj_disjoint_eq_lem Fin.val_injective)
  have hsum : CoreArithmeticNs3666.tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun l : Fin 2 => D.zmod_eq_of_measurable_lem_2 (γ ∘ IsAbsExistsPred256 p √2) (artinGaloisDef_50 p l))
      (core_arithmetic_prop_lem_1546 Finset.univ fun l : Fin 2 => D.zmod_eq_of_measurable_lem_2 (γ ∘ IsAbsExistsPred256 p √2) (artinGaloisDef_50 p l)) =
      2 * ∫ μ, ((γ ∘ IsAbsExistsPred256 p √2) μ : ℝ) * (γ ∘ IsAbsExistsPred256 p √2) μ ∂D.m := by
    rw [sum_mem_lem_914 hK (fun i _ => hmem _ i hγ') (fun i _ => hmem _ i hγ')]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, h_step_hyp_7524, CoreArithmeticNs3666.convex_measure_eq_lem_500 _ (D.zmod_eq_of_measurable_lem_2 _ (artinGaloisDef_50 p 0)),
      ConvexMeasureNs90.integral_eq_lem_164 D hγ' hγ' (convex_measure_prop_of_prime_lem_14 _)]
    ring
  have e := (ConvexMeasureNs826.convex_measure_eq_lem_7356 φ hφ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).trans
    (ConvexMeasureNs826.convex_measure_eq_lem_7356 ψ hψ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).symm
  rw [h1, h2, CoreArithmeticNs3666.convex_measure_le_lem_1476, ConvexMeasureNs90.integral_eq_lem_164 D hγ hγ (convex_measure_prop_of_prime_lem_14 _)] at e
  have core_arithmetic_prop_lem_1342 : ∀ l : Fin 2, t ⟨(), l⟩ 0 = l := fun l => by
    change 2 * 0 + (l : ℕ) = l
    omega
  simp only [core_arithmetic_prop_lem_1342, Nat.cast_ofNat] at e
  have det_eq_lem_132 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) * NNReal.sqrt 2 = 2 := by
    rw [← NNReal.coe_mul, NNReal.mul_self_sqrt]
    norm_num
  rw [e, hsum, NNReal.coe_inv, ← mul_inv, det_eq_lem_132]
  ring

set_option linter.unusedSectionVars false in
theorem ConvexMeasureNs90.power_2 (D : ConvexMeasureNs90 W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → towerBound → ZMod p} {E' : (Σ α, Fin (q α)) → towerBound → ZMod p} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω a => E' a ω) : ∃ (M₀ : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (φ ψ : M₀.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170)
      (hφ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (φ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S)
      (hψ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (ψ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // ConvexMeasureNs1140 p γ} → M₀.F), FilteredRingGrading.ConvexMeasureNs1104 x x' ∧ ∀ α γ,
        ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x (α, γ)) = D.zmod_eq_of_measurable_lem_2 γ.1 (E α) ∧ ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun l => D.zmod_eq_of_measurable_lem_2 (γ.1 ∘ IsAbsExistsPred256 p √(q α)) (E' ⟨α, l⟩) := by
  have hnm := ConvexMeasureNs2046.inj_disjoint_eq_lem (p := p)
  obtain ⟨s, hs⟩ := ConvexMeasureNs2046.core_arithmetic_eq_lem_20384 σ
  obtain ⟨t, ht⟩ := ConvexMeasureNs2046.core_arithmetic_eq_lem_20384 ((α : σ) × Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ := ConvexMeasureNs2046.core_arithmetic_exists_lem_1154 hq hs ht D
  obtain ⟨g, hg⟩ := conj' (convex_measure_eq_of_prime_inj_lem hnm (ConvexMeasureNs2046.CoreArithmeticNs1634.inj_exists_lem hs)).1 hE.1
    (convex_measure_prop_lem_966 (convex_measure_eq_of_prime_inj_lem hnm (ConvexMeasureNs2046.CoreArithmeticNs1634.inj_exists_lem hs)) hE)
  obtain ⟨g', hg'⟩ := conj' (convex_measure_eq_of_prime_inj_lem hnm (ConvexMeasureNs2046.CoreArithmeticNs1634.inj_exists_lem ht)).1 h_exp_le_hyp_114.1
    (convex_measure_prop_lem_966 (convex_measure_eq_of_prime_inj_lem hnm (ConvexMeasureNs2046.CoreArithmeticNs1634.inj_exists_lem ht)) h_exp_le_hyp_114)
  have h_eq_hyp_4118 : ∀ α, E α = convex_measure_eq_lem_1760 g (artinGaloisDef_50 p (s α 0)) := fun α => funext fun ω => (congrFun (congrFun hg ω) α).symm
  have h_step_hyp_17150 : ∀ a, E' a = convex_measure_eq_lem_1760 g' (artinGaloisDef_50 p (t a 0)) :=
    fun a => funext fun ω => (congrFun (congrFun hg' ω) a).symm
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.prop_fld_1460 g Unit _).trans (hφ S),
    fun S => (W.prop_fld_1460 g' Unit _).trans (hψ S), x, x', hc, fun α γ => ⟨?_, ?_⟩⟩
  · change g • ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x (α, γ)) = _
    rw [(hx α γ).1, D.eqv γ γ.2 g _ (convex_measure_prop_of_prime_lem_14 _), h_eq_hyp_4118]
  · change g' • ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ (x (α, γ)) = _
    rw [(hx α γ).2, ConvexMeasureNs210.convex_measure_eq_lem_14, W.convex_measure_eq_lem_4068]
    congr 1
    refine (ConvexMeasureNs2046.convex_measure_eq_lem_2378 _ _ _ _).trans (congrArg _ (funext fun l => ?_))
    rw [h_step_hyp_17150]
    exact D.eqv _ (convex_measure_prop_of_prime_lem_34 γ.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))) g' _ (convex_measure_prop_of_prime_lem_14 _)

open Set in
theorem convex_measure_eq_of_log_lem_8 (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (IsAbsExistsPred256 p √2) = m) : m = zmodDef_38 p := by
  have hinv : (m.map (ConvexMeasureNs2046.logPrimeDef_10 p)).map (ConvexMeasureNs2046.logPrimeDef_10 p √2 + ·) =
      m.map (ConvexMeasureNs2046.logPrimeDef_10 p) := by
    rw [Measure.map_map (measurable_const_add _) measurable_prime_eq_lem]
    conv_rhs => rw [← h]
    rw [Measure.map_map measurable_prime_eq_lem (measurable_log_eq_lem_4 _)]
    refine Measure.map_congr ((convex_measure_mem_lem_168 h0).mono fun μ hμ => ?_)
    exact (convex_measure_eq_of_prime_lem_36 (Real.sqrt_pos.mpr two_pos) (by linarith [hμ.1])).symm
  have h_eq_hyp_8490 : m.map (ConvexMeasureNs2046.logPrimeDef_10 p) univ = ENNReal.ofReal (Real.log p) := by
    rw [Measure.map_apply measurable_prime_eq_lem MeasurableSet.univ, preimage_univ, ← h1,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hvol := convex_measure_eq_lem_6166 (convex_measure_eq_of_prime_lem_14 hp) _ hinv h_eq_hyp_8490
  calc m = (m.map (ConvexMeasureNs2046.logPrimeDef_10 p)).map (ConvexMeasureNs2046.measurableLogExpDef p) := (convex_measure_eq_of_prime_lem_52 h0).symm
    _ = ((zmodDef_38 p).map (ConvexMeasureNs2046.logPrimeDef_10 p)).map (ConvexMeasureNs2046.measurableLogExpDef p) := by
      rw [hvol, log_eq_of_prime_lem_14]
    _ = zmodDef_38 p := convex_measure_eq_of_prime_lem_52 ConvexMeasureNs2046.convex_measure_eq_zero_lem_476

open Set in
theorem ConvexMeasureNs90.convex_measure_eq_lem_2316 (D : ConvexMeasureNs90 W) (hp : 3 ≤ p) : D.m = zmodDef_38 p := by
  obtain ⟨hfin, hsupp, h_sum_hyp_258⟩ := ConvexMeasureNs90.log_eq_zero_lem_28 D
  refine convex_measure_eq_of_log_lem_8 hp D.m hsupp h_sum_hyp_258 ?_
  have h_step_hyp_53306 := measurable_log_eq_lem_4 (p := p) √2
  ext A hA
  have hγ : ConvexMeasureNs1140 p (A.indicator 1) :=
    ⟨measurable_one.indicator hA, ⟨1, by rintro _ ⟨μ, -, rfl⟩; by_cases h : μ ∈ A <;> simp [h]⟩⟩
  have key := integral_eq_of_prime_lem_8 D hγ
  have hcomp : A.indicator (1 : ℝ → ℝ≥0) ∘ IsAbsExistsPred256 p √2 = (IsAbsExistsPred256 p √2 ⁻¹' A).indicator 1 := by
    funext μ
    by_cases h : IsAbsExistsPred256 p √2 μ ∈ A <;> simp [h]
  have hsq : ∀ (B : Set ℝ) (μ : ℝ), ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) * ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
      B.indicator (1 : ℝ → ℝ) μ := by
    intro B μ
    by_cases h : μ ∈ B <;> simp [h]
  simp only [hcomp, hsq, integral_indicator_one hA, integral_indicator_one (h_step_hyp_53306 hA)] at key
  rw [Measure.map_apply h_step_hyp_53306 hA]
  rw [measureReal_def, measureReal_def] at key
  exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key).symm

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
