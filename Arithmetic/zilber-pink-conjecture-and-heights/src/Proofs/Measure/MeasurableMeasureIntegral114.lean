module

public import Proofs.Measure.MeasureIntegrableIntegralDefs14

public import Proofs.Measure.MeasurableMeasureIntegrable79

import Proofs.Measure.MeasurableMeasureIntegralEq46

import Proofs.Topology.PrimeEventuallyFilter11

import Proofs.Metric.DistNnrealFinsetEq12

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857
export _root_.aux_sym_4249.aux_sym_1256.AuxNs857 (aux_sym_2729)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs857
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6342
export _root_.aux_sym_4249.aux_sym_1256.AuxNs6342 (aux_eq_zero_lem_885 eq_of_finset_lem_145 primeExpLogDef logDef_117)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6342
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_7730 aux_sym_105)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense]

open Set in
private theorem measurable_lem_86 {p : ℕ} (c : ℝ) : Measurable (aux_sym_7321 p c) := by
  unfold aux_sym_7321
  have h : Measurable fun μ : ℝ => ⌊Real.logb p (c * μ)⌋ :=
    Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_const_mul c)).div_const _)
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp h)

open Set in
private theorem le_of_prime_lem_30 {p : ℕ} [Fact p.Prime] {x : ℝ} (hx : 0 < x) :
    (p : ℝ) ^ ⌊Real.logb p x⌋ ≤ x ∧ x < (p : ℝ) ^ ⌊Real.logb p x⌋ * p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le hp hx]
    exact Int.floor_le _
  · rw [← Real.rpow_intCast, ← Real.rpow_add_one (by positivity), ← Real.logb_lt_iff_lt_rpow hp hx]
    exact Int.lt_floor_add_one _

open Set in
private theorem mem_of_prime_lem_50 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (h : 0 < c * μ) : aux_sym_7321 p c μ ∈ Ico 1 (p : ℝ) := by
  obtain ⟨h1, h2⟩ := le_of_prime_lem_30 (p := p) h
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  unfold aux_sym_7321
  constructor
  · rwa [le_div_iff₀ hpos, one_mul]
  · rw [div_lt_iff₀ hpos, mul_comm (p : ℝ)]
    exact h2

open Set in
private theorem mem_of_prime_lem_56 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (hc : 0 < c) (hμ : μ ∈ Ico 1 (p : ℝ)) :
    aux_sym_7321 p c μ ∈ Ico 1 (p : ℝ) :=
  mem_of_prime_lem_50 (mul_pos hc (lt_of_lt_of_le one_pos hμ.1))

open Set in
private theorem of_prime_nnreal_lem_3 {p : ℕ} [Fact p.Prime] {γ : ℝ → NNReal} (hγ : aux_sym_5666 p γ) {c : ℝ}
    (hc : 0 < c) : aux_sym_5666 p (γ ∘ aux_sym_7321 p c) := by
  refine ⟨hγ.1.comp (measurable_lem_86 c), ?_⟩
  obtain ⟨b, hb⟩ := hγ.2
  refine ⟨b, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact hb ⟨_, mem_of_prime_lem_56 hc hμ, rfl⟩



private theorem sum_eq_of_finset_lem_76 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ τ : Type}
    {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} {K : Set X} (hK : AuxNs938 K)
    (hu : ∀ i ∈ s, u i ∈ K) (aux_sym_6589 : ∀ j ∈ t, v j ∈ K) :
    aux_sym_6129 (aux_sym_4518 s u) (aux_sym_4518 t v) = ∑ i ∈ s, ∑ j ∈ t, aux_sym_6129 (u i) (v j) := by
  rw [hK.sum_lem_175 (hK.aux_mem_lem_868 hu) aux_sym_6589, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [aux_sym_876, hK.sum_lem_175 (aux_sym_6589 j hj) hu]
  exact Finset.sum_congr rfl fun i _ => aux_sym_876 _ _


open Set in
private theorem zmod_eq_lem_263 {p N : ℕ} [NeZero p] (hN : N = p) (c : ZMod p) :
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
private theorem of_prime_lem_18 {p : ℕ} [hp : Fact p.Prime] (hnm : Function.Injective (aux_sym_225 p)) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) : AuxNs2909 fun ω α => aux_sym_271 p (n α) ω := by
  classical
  have two : 2 ≤ p := hp.out.two_le
  refine ⟨⟨Finset.univ.image fun α => aux_sym_225 p (n α), fun ω ω' h => funext fun α => ?_⟩, fun c => ?_⟩
  · simp only [aux_sym_271]
    rw [h _ (by simp)]
  set S := Finset.univ.image fun α => aux_sym_225 p (n α)
  set T : (m : aux_sym_247) → Set (Fin (AuxClass.size m)) :=
    fun m => {i | ∀ α, aux_sym_225 p (n α) = m → ((i : ℕ) : ZMod p) = c α}
  have h_step_10179 : {ω : aux_sym_1797 | (fun α => aux_sym_271 p (n α) ω) = c} = (S : Set aux_sym_247).pi T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ,
      true_and, funext_iff, aux_sym_271, T]
    constructor
    · rintro h m ⟨α, rfl⟩ β hβ
      rw [← hn (hnm hβ)]
      exact h β
    · exact fun h α => h _ ⟨α, rfl⟩ α rfl
  have factor : ∀ α, (PMF.uniformOfFintype (Fin (AuxClass.size (aux_sym_225 p (n α))))).toMeasure
      (T (aux_sym_225 p (n α))) = (p : ENNReal)⁻¹ := by
    intro α
    have hT : T (aux_sym_225 p (n α)) = {i : Fin (AuxClass.size (aux_sym_225 p (n α))) | ((i : ℕ) : ZMod p) = c α} := by
      ext i
      simp only [T, Set.mem_ofPred_eq]
      exact ⟨fun h => h α rfl, fun h β hβ => hn (hnm hβ) ▸ h⟩
    have hsize : AuxClass.size (aux_sym_225 p (n α)) = p := by
      change p - 2 + 2 = p
      omega
    obtain ⟨j, hj⟩ := zmod_eq_lem_263 hsize (c α)
    rw [hT, hj, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      PMF.uniformOfFintype_apply, Fintype.card_fin, hsize]
  have hinj : Set.InjOn (fun α => aux_sym_225 p (n α)) (Finset.univ : Finset σ) := fun a _ b _ h => hn (hnm h)
  rw [aux_sym_297, h_step_10179, Measure.real, aux_sym_7730, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_image hinj]
  simp only [factor, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, one_div, inv_pow]

open Set in
private theorem finsupp_eq_lem_151 {p : ℕ} (k : ℕ) :
    aux_sym_198 p (Function.Embedding.refl ℕ) (Finsupp.single k 1) = aux_sym_271 p k := by
  funext ω
  simp [aux_sym_198]

open Set in
private theorem of_prime_lem_59 {p : ℕ} [Fact p.Prime] (k : ℕ) :
    AuxNs2909 (aux_sym_271 p k) := by
  rw [← finsupp_eq_lem_151]
  exact AuxNs6342.aux_lem_22160 _ (by simp)

open Set in
private theorem aux_lem_18634 {Γ : Type} [Fintype Γ] {Z Z' : aux_sym_1797 → Γ} (h : AuxNs2909 Z) (h' : AuxNs2909 Z') :
    AuxNs2429 Z Z' :=
  fun c => (h.2 c).trans (h'.2 c).symm

open Set in
private theorem log_eq_of_prime_lem_3 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (h : 0 < c * μ) :
    Real.log (aux_sym_7321 p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold aux_sym_7321
  rw [Real.log_div h.ne' (by positivity), Real.log_zpow]

open Set in
private theorem mem_of_measure_lem {p : ℕ} {m : Measure ℝ} (hm : m (Ico 1 (p : ℝ))ᶜ = 0) :
    ∀ᵐ μ ∂m, μ ∈ Ico 1 (p : ℝ) := by
  rw [ae_iff]; exact hm

open Set in
open scoped BoundedContinuousFunction in
private theorem eq_of_measure_lem_13 {L : ℝ} [Fact (0 < L)] (ν : Measure (AddCircle L))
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
private def measureDef_3 {L : ℝ} (ν : Measure (AddCircle L)) : AddSubgroup (AddCircle L) where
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
private theorem measure_eq_of_ennreal_lem_2 {L : ℝ} [Fact (0 < L)] {θ : AddCircle L}
    (hθ : DenseRange fun n : ℤ => n • θ) (ν : Measure (AddCircle L)) [IsFiniteMeasure ν]
    (hν : ν.map (θ + ·) = ν) (h_step_42243 : ν univ = ENNReal.ofReal L) : ν = volume := by
  have aux_sym_3246 : ∀ g : AddCircle L, ν.map (g + ·) = ν := by
    have hsub : range (fun n : ℤ => n • θ) ⊆ {g | ν.map (g + ·) = ν} := by
      rintro _ ⟨n, rfl⟩
      exact (measureDef_3 ν).zsmul_mem (show θ ∈ measureDef_3 ν from hν) n
    intro g
    have := (eq_of_measure_lem_13 ν).closure_subset_iff.mpr hsub
    rw [hθ.closure_range] at this
    exact this (mem_univ g)
  have : ν.IsAddLeftInvariant := ⟨aux_sym_3246⟩
  have hs := Measure.isAddInvariant_eq_smul_of_compactSpace ν volume
  have hc : ν.addHaarScalarFactor volume = 1 := by
    have h := congrArg (fun μ : Measure (AddCircle L) => μ univ) hs
    simp only [Measure.smul_apply, AddCircle.measure_univ, h_step_42243] at h
    have hL : ENNReal.ofReal L ≠ 0 := by simpa using (Fact.out : 0 < L)
    have h' : (1 : ENNReal) * ENNReal.ofReal L = (ν.addHaarScalarFactor volume : ENNReal) *
        ENNReal.ofReal L := by rw [one_mul]; exact h
    have := (ENNReal.mul_left_inj hL ENNReal.ofReal_ne_top).mp h'
    exact_mod_cast this.symm
  rw [hs, hc, one_smul]

open Set in
private theorem measurable_lem_49 {p : ℕ} : Measurable (AuxNs6342.logDef_117 p) :=
  AddCircle.measurable_mk'.comp Real.measurable_log

open Set in
private theorem measurable_of_prime_lem_2 {p : ℕ} [Fact p.Prime] : Measurable (AuxNs6342.primeExpLogDef p) :=
  Real.measurable_exp.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ _).measurable)

open Set in
private theorem log_mem_lem {p : ℕ} {μ : ℝ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    Real.log μ ∈ Ico 0 (0 + Real.log p) :=
  ⟨Real.log_nonneg hμ.1, by rw [zero_add]; exact Real.log_lt_log (by linarith [hμ.1]) hμ.2⟩

open Set in
private theorem eq_of_prime_lem_143 {p : ℕ} [Fact p.Prime] {μ : ℝ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    AuxNs6342.primeExpLogDef p (AuxNs6342.logDef_117 p μ) = μ := by
  show Real.exp ((AddCircle.equivIco (Real.log p) 0 (Real.log μ : AddCircle (Real.log p))) : ℝ) = μ
  rw [AddCircle.equivIco_coe_of_mem (log_mem_lem hμ), Real.exp_log (by linarith [hμ.1])]

open Set in
private theorem eq_of_measure_prime_lem {p : ℕ} [Fact p.Prime] {m : Measure ℝ}
    (hm : m (Ico 1 (p : ℝ))ᶜ = 0) : (m.map (AuxNs6342.logDef_117 p)).map (AuxNs6342.primeExpLogDef p) = m := by
  rw [Measure.map_map measurable_of_prime_lem_2 measurable_lem_49]
  conv_rhs => rw [← Measure.map_id (μ := m)]
  exact Measure.map_congr ((mem_of_measure_lem hm).mono fun μ hμ => eq_of_prime_lem_143 hμ)

open Set in
private theorem eq_of_prime_lem_84 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    AuxNs6342.logDef_117 p (aux_sym_7321 p c μ) = AuxNs6342.logDef_117 p c + AuxNs6342.logDef_117 p μ := by
  show ((Real.log (aux_sym_7321 p c μ) : ℝ) : AddCircle (Real.log p)) = (Real.log c : AddCircle _) + (Real.log μ : AddCircle _)
  rw [log_eq_of_prime_lem_3 (mul_pos hc hμ), Real.log_mul hc.ne' hμ.ne', ← zsmul_eq_mul, AddCircle.coe_sub,
    AddCircle.coe_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero, sub_zero]

open Set in
private theorem measure_log_eq_of_prime_lem {p : ℕ} [Fact p.Prime] :
    (measureEnnrealDef p).map Real.log = volume.restrict (Ico 0 (0 + Real.log p)) := by
  ext s hs
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Measure.map_apply Real.measurable_log hs, Measure.restrict_apply hs]
  unfold measureEnnrealDef
  rw [withDensity_apply _ (Real.measurable_log hs), Measure.restrict_restrict (Real.measurable_log hs)]
  have himage : Real.log ⁻¹' s ∩ Ico 1 (p : ℝ) = Real.exp '' (s ∩ Ico 0 (0 + Real.log p)) := by
    ext x
    constructor
    · rintro ⟨hx, hxI⟩
      exact ⟨Real.log x, ⟨hx, log_mem_lem hxI⟩, Real.exp_log (by linarith [hxI.1])⟩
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
private theorem measure_eq_of_prime_lem {p : ℕ} [Fact p.Prime] : (measureEnnrealDef p).map (AuxNs6342.logDef_117 p) = volume := by
  have h : AuxNs6342.logDef_117 p = ((↑) : ℝ → AddCircle (Real.log p)) ∘ Real.log := rfl
  rw [h, ← Measure.map_map AddCircle.measurable_mk' Real.measurable_log, measure_log_eq_of_prime_lem,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (AddCircle.measurePreserving_mk (Real.log p) 0).map_eq

open Set in
private theorem of_prime_lem_51 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    DenseRange fun n : ℤ => n • AuxNs6342.logDef_117 p √2 := by
  rw [AddCircle.denseRange_zsmul_iff, addOrderOf_eq_zero_iff']
  intro n hn h
  change n • ((Real.log √2 : ℝ) : AddCircle (Real.log p)) = 0 at h
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, nsmul_eq_mul, Real.log_sqrt (by norm_num)] at hk
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have aux_sym_2101 : 0 < Real.log p := Real.log_pos hp1
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have aux_sym_6142 : 0 < k := by
    by_contra aux_sym_6142
    have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp aux_sym_6142
    have h1 := mul_nonpos_of_nonpos_of_nonneg hk' aux_sym_2101.le
    have h2 : 0 < (n : ℝ) * (Real.log 2 / 2) := by positivity
    linarith
  lift k to ℕ using aux_sym_6142.le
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
private theorem integral_eq_of_prime_nnreal_lem {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W)
    {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) :
    ∫ μ, (γ μ : ℝ) * γ μ ∂D.m = ∫ μ, ((γ ∘ aux_sym_7321 p √2) μ : ℝ) * (γ ∘ aux_sym_7321 p √2) μ ∂D.m := by
  set t : (Σ _ : Unit, Fin 2) → ℕ ↪ ℕ :=
    fun a => ⟨fun k => 2 * k + a.2, fun k k' h => by simp only at h; omega⟩
  have hs : AuxNs6342.AuxNs2807 fun _ : Unit => Function.Embedding.refl ℕ :=
    fun a b hab => (hab (Subsingleton.elim a b)).elim
  have ht : AuxNs6342.AuxNs2807 t := by
    rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, rfl⟩ ⟨k', hk⟩
    change 2 * k' + (j : ℕ) = 2 * k + i at hk
    exact hij (by congr 1; exact Fin.ext (by omega))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ :=
    AuxNs6342.sqrt_nnreal_eq_lem (q := fun _ : Unit => 2) (fun _ => two_pos) hs ht D
  obtain ⟨h1, h2⟩ := hx () ⟨γ, hγ⟩
  have hγ' : aux_sym_5666 p (γ ∘ aux_sym_7321 p √2) := of_prime_nnreal_lem_3 hγ (by positivity)
  have h_step_54397 : ∀ l : ℕ, (D.B (Function.Embedding.refl ℕ)).F (γ ∘ aux_sym_7321 p √2) (Finsupp.single l 1) =
      D.aux_sym_2265 (γ ∘ aux_sym_7321 p √2) (aux_sym_271 p l) := fun l => by
    rw [D.link _ _ _ hγ' (by simp), finsupp_eq_lem_151]
  have hind : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : auxDef_270 p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun a b h =>
      ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩
  have h_step_6597 := AuxNs857.aux_sym_2729 (D.B (Function.Embedding.refl ℕ)) hγ' hγ' hind
  simp only [h_step_54397] at h_step_6597
  obtain ⟨K, hK, hmem, -⟩ := AuxNs413.flat D (E := fun l : Fin 2 => aux_sym_271 p l)
    (of_prime_lem_18 AuxNs6342.aux_injective_lem_115 Fin.val_injective)
  have hsum : aux_sym_10020.aux_sym_6129 (aux_sym_4518 Finset.univ fun l : Fin 2 => D.aux_sym_2265 (γ ∘ aux_sym_7321 p √2) (aux_sym_271 p l))
      (aux_sym_4518 Finset.univ fun l : Fin 2 => D.aux_sym_2265 (γ ∘ aux_sym_7321 p √2) (aux_sym_271 p l)) =
      2 * ∫ μ, ((γ ∘ aux_sym_7321 p √2) μ : ℝ) * (γ ∘ aux_sym_7321 p √2) μ ∂D.m := by
    rw [sum_eq_of_finset_lem_76 hK (fun i _ => hmem _ i hγ') (fun i _ => hmem _ i hγ')]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, h_step_6597, aux_sym_10020.aux_sym_876 _ (D.aux_sym_2265 _ (aux_sym_271 p 0)),
      AuxNs413.aux_sym_4277 D hγ' hγ' (of_prime_lem_59 _)]
    ring
  have e := (aux_sym_3844.aux_eq_lem_15852 φ hφ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).trans
    (aux_sym_3844.aux_eq_lem_15852 ψ hψ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).symm
  rw [h1, h2, aux_sym_10020.aux_sym_3973, AuxNs413.aux_sym_4277 D hγ hγ (of_prime_lem_59 _)] at e
  have aux_sym_3877 : ∀ l : Fin 2, t ⟨(), l⟩ 0 = l := fun l => by
    change 2 * 0 + (l : ℕ) = l
    omega
  simp only [aux_sym_3877, Nat.cast_ofNat] at e
  have aux_sym_4074 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) * NNReal.sqrt 2 = 2 := by
    rw [← NNReal.coe_mul, NNReal.mul_self_sqrt]
    norm_num
  rw [e, hsum, NNReal.coe_inv, ← mul_inv, aux_sym_4074]
  ring

set_option linter.unusedSectionVars false in
theorem AuxNs413.aux_decl_196 (D : AuxNs413 W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → aux_sym_1797 → ZMod p} {E' : (Σ α, Fin (q α)) → aux_sym_1797 → ZMod p} (hE : AuxNs2909 fun ω α => E α ω)
    (h_step_42058 : AuxNs2909 fun ω a => E' a ω) : ∃ (M₀ : aux_sym_3844.{0} (aux_sym_7932 p)) (φ ψ : M₀.toAuxStruct26.Hom W.M.toAuxStruct26)
      (hφ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := W.M) (φ.app Unit S) = aux_sym_3844.aux_sym_6360 S)
      (hψ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := W.M) (ψ.app Unit S) = aux_sym_3844.aux_sym_6360 S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // aux_sym_5666 p γ} → M₀.F), aux_sym_6440.AuxNs3561 x x' ∧ ∀ α γ,
        aux_sym_3844.aux_decl_926 φ hφ (x (α, γ)) = D.aux_sym_2265 γ.1 (E α) ∧ aux_sym_3844.aux_decl_926 ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • aux_sym_4518 Finset.univ fun l => D.aux_sym_2265 (γ.1 ∘ aux_sym_7321 p √(q α)) (E' ⟨α, l⟩) := by
  have hnm := AuxNs6342.aux_injective_lem_115 (p := p)
  obtain ⟨s, hs⟩ := AuxNs6342.aux_exists_lem_461 σ
  obtain ⟨t, ht⟩ := AuxNs6342.aux_exists_lem_461 ((α : σ) × Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ := AuxNs6342.sqrt_nnreal_eq_lem hq hs ht D
  obtain ⟨g, hg⟩ := conj' (of_prime_lem_18 hnm (AuxNs6342.AuxNs2807.aux_injective_lem_2 hs)).1 hE.1
    (aux_lem_18634 (of_prime_lem_18 hnm (AuxNs6342.AuxNs2807.aux_injective_lem_2 hs)) hE)
  obtain ⟨g', hg'⟩ := conj' (of_prime_lem_18 hnm (AuxNs6342.AuxNs2807.aux_injective_lem_2 ht)).1 h_step_42058.1
    (aux_lem_18634 (of_prime_lem_18 hnm (AuxNs6342.AuxNs2807.aux_injective_lem_2 ht)) h_step_42058)
  have h_step_23314 : ∀ α, E α = aux_decl_574 g (aux_sym_271 p (s α 0)) := fun α => funext fun ω => (congrFun (congrFun hg ω) α).symm
  have h_step_15131 : ∀ a, E' a = aux_decl_574 g' (aux_sym_271 p (t a 0)) :=
    fun a => funext fun ω => (congrFun (congrFun hg' ω) a).symm
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.fld_1840 g Unit _).trans (hφ S),
    fun S => (W.fld_1840 g' Unit _).trans (hψ S), x, x', hc, fun α γ => ⟨?_, ?_⟩⟩
  · change g • aux_sym_3844.aux_decl_926 φ hφ (x (α, γ)) = _
    rw [(hx α γ).1, D.eqv γ γ.2 g _ (of_prime_lem_59 _), h_step_23314]
  · change g' • aux_sym_3844.aux_decl_926 ψ hψ (x (α, γ)) = _
    rw [(hx α γ).2, AuxStruct53.aux_eq_lem_22, W.eq_of_nnreal_lem_290]
    congr 1
    refine (AuxNs6342.eq_of_finset_lem_145 _ _ _ _).trans (congrArg _ (funext fun l => ?_))
    rw [h_step_15131]
    exact D.eqv _ (of_prime_nnreal_lem_3 γ.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))) g' _ (of_prime_lem_59 _)

open Set in
theorem eq_of_measure_log_lem_2 (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (aux_sym_7321 p √2) = m) : m = measureEnnrealDef p := by
  have hinv : (m.map (AuxNs6342.logDef_117 p)).map (AuxNs6342.logDef_117 p √2 + ·) =
      m.map (AuxNs6342.logDef_117 p) := by
    rw [Measure.map_map (measurable_const_add _) measurable_lem_49]
    conv_rhs => rw [← h]
    rw [Measure.map_map measurable_lem_49 (measurable_lem_86 _)]
    refine Measure.map_congr ((mem_of_measure_lem h0).mono fun μ hμ => ?_)
    exact (eq_of_prime_lem_84 (Real.sqrt_pos.mpr two_pos) (by linarith [hμ.1])).symm
  have h_step_48525 : m.map (AuxNs6342.logDef_117 p) univ = ENNReal.ofReal (Real.log p) := by
    rw [Measure.map_apply measurable_lem_49 MeasurableSet.univ, preimage_univ, ← h1,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hvol := measure_eq_of_ennreal_lem_2 (of_prime_lem_51 hp) _ hinv h_step_48525
  calc m = (m.map (AuxNs6342.logDef_117 p)).map (AuxNs6342.primeExpLogDef p) := (eq_of_measure_prime_lem h0).symm
    _ = ((measureEnnrealDef p).map (AuxNs6342.logDef_117 p)).map (AuxNs6342.primeExpLogDef p) := by
      rw [hvol, measure_eq_of_prime_lem]
    _ = measureEnnrealDef p := eq_of_measure_prime_lem AuxNs6342.aux_eq_zero_lem_885

open Set in
theorem AuxNs413.aux_sym_3515 (D : AuxNs413 W) (hp : 3 ≤ p) : D.m = measureEnnrealDef p := by
  obtain ⟨hfin, hsupp, h_step_42243⟩ := AuxNs413.log_eq_zero_lem_7 D
  refine eq_of_measure_log_lem_2 hp D.m hsupp h_step_42243 ?_
  have h_step_47203 := measurable_lem_86 (p := p) √2
  ext A hA
  have hγ : aux_sym_5666 p (A.indicator 1) :=
    ⟨measurable_one.indicator hA, ⟨1, by rintro _ ⟨μ, -, rfl⟩; by_cases h : μ ∈ A <;> simp [h]⟩⟩
  have key := integral_eq_of_prime_nnreal_lem D hγ
  have hcomp : A.indicator (1 : ℝ → ℝ≥0) ∘ aux_sym_7321 p √2 = (aux_sym_7321 p √2 ⁻¹' A).indicator 1 := by
    funext μ
    by_cases h : aux_sym_7321 p √2 μ ∈ A <;> simp [h]
  have hsq : ∀ (B : Set ℝ) (μ : ℝ), ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) * ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
      B.indicator (1 : ℝ → ℝ) μ := by
    intro B μ
    by_cases h : μ ∈ B <;> simp [h]
  simp only [hcomp, hsq, integral_indicator_one hA, integral_indicator_one (h_step_47203 hA)] at key
  rw [Measure.map_apply h_step_47203 hA]
  rw [measureReal_def, measureReal_def] at key
  exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key).symm

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
