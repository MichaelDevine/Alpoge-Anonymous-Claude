module

public import Proofs.Measure.MeasureTendstoNhdsEq
public import Proofs.Measure.MeasureFilterDistEqZero2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

namespace MeasureTendstoNs
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {y : M.F} {ρ ρ' : ℕ}

theorem aux_lem_27151 (h : aux_sym_10033.AuxNs2652 y ρ) (hρ : ρ ≤ ρ') : aux_sym_10033.AuxNs2652 y ρ' := by
  have h_step_39170 : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  refine ⟨h.1, top_le_iff.1 (h.2.1 ▸ y.anti (neg_le_neg h_step_39170)), le_bot_iff.1 (h.2.2 ▸ y.anti ?_)⟩
  linarith

theorem aux_lem_1490 {A : AuxStruct53 K} {y : A.M.F} (h : aux_sym_10033.AuxNs2652 y ρ) (g : aux_sym_4202) : aux_sym_10033.AuxNs2652 (A.aux_sym_192 g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [A.aux_sym_4406, A.aux_sym_4406, ← h.1 a]
  · rw [A.aux_sym_4406, h.2.1]; exact map_top _
  · rw [A.aux_sym_4406, h.2.2]; exact map_bot _

theorem aux_lem_24710 {A : aux_sym_279} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.AuxNs3690 lam c y) (hc : c ≤ c') :
    A.AuxNs3690 lam c' y := fun i => ⟨(h i).1, aux_lem_27151 (h i).2 (Nat.mul_le_mul_right _ hc)⟩

theorem aux_lem_15351 {A : aux_sym_279} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.AuxNs3690 lam c y) (g : aux_sym_7646) :
    A.AuxNs3690 lam c fun i => A.toAuxStruct53.aux_sym_192 (g i) (y i) := fun i => ⟨(h i).1.aux_sym_192 _, aux_lem_1490 (h i).2 _⟩
end MeasureTendstoNs

namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)

theorem aux_sym_4491 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.aux_sym_9372.mono_left R.hU)

theorem aux_le_lem_6335 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.aux_sym_4491.eventually_ge_atTop 1

theorem eventually_filter_le_lem_55 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.aux_sym_1290, AuxNs6363.tendsto_filter_lem_9.eventually_ge_atTop 1] with i hi aux_sym_5952
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_5952 (show (1 / 10 : ℝ) ≤ 1 by norm_num)

variable {S}
theorem aux_sym_96.eventually_filter_eq_lem {x : S.auxDef_11078} {y : ℕ → S.A.M.F} (h : S.aux_sym_96 y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.aux_sym_96 y' x ∧ (∀ i, aux_sym_10033.AuxNs2652 (y' i) (ρ i)) ∧ S.A.AuxNs3690 S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have aux_sym_7269 : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine IsBigO.of_bound c ?_
    filter_upwards [S.eventually_filter_le_lem_55, S.aux_le_lem_6335] with i hi h1
    have h₁ : (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
    have h₂ : (S.lam i : ℝ) ≤ ‖R.J i ^ (1 / 10 : ℝ)‖ := le_trans (by nlinarith) (hi.1.trans (le_abs_self _))
    rw [Real.norm_natCast]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  obtain ⟨y', adm, aux_sym_5829, e⟩ := eventually_filter_eq_lem_32 y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) aux_sym_7269 h.1.mean h.1.height
  refine ⟨y', h.aux_lem_546 adm (tendsto_const_nhds.congr' ?_), aux_sym_5829,
    fun i => ⟨adm.fin i, MeasureTendstoNs.aux_lem_27151 (aux_sym_5829 i) (hρ i)⟩, e⟩
  filter_upwards [e] with i hi
  rw [hi, dist_self, zero_div]

theorem eq_of_nnreal_lem_53 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.aux_decl_379 a) :
    ∃ y, S.aux_sym_96 y x.1 ∧ S.ht y = S.D x ∧ S.A.AuxNs3690 S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, h, hD, aux_sym_5829⟩ := S.eq_of_nnreal_lem_419 hx
  refine ⟨y, h, hD, fun i => ⟨h.1.fin i, MeasureTendstoNs.aux_lem_27151 (aux_sym_5829 i) (Nat.ceil_le.2 ?_)⟩⟩
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem le_of_i_union_lem {x z : S.X} (hx : x ∈ ⋃ a, S.aux_decl_379 a) (hz : z ∈ ⋃ a, S.aux_decl_379 a) :
    ∃ c y y', 1 ≤ c ∧ S.aux_sym_96 y x.1 ∧ S.aux_sym_96 y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.AuxNs3690 S.lam c y ∧ S.A.AuxNs3690 S.lam c y' := by
  obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, h, hD, sl⟩ := eq_of_nnreal_lem_53 hx
  obtain ⟨y', h', hD', sl'⟩ := eq_of_nnreal_lem_53 hz
  exact ⟨⌈(a : ℝ)⌉₊ + ⌈(a' : ℝ)⌉₊ + 1, y, y', by omega, h, h', hD, hD', MeasureTendstoNs.aux_lem_24710 sl (by omega),
    MeasureTendstoNs.aux_lem_24710 sl' (by omega)⟩

theorem i_union_mem_lem {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.aux_sym_96 y x.1) (sl : S.A.AuxNs3690 S.lam c y) :
    x ∈ ⋃ a, S.aux_decl_379 a := by
  refine Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => ?_⟩
  have := (sl i).2
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast]

theorem eq_of_continuous_lem_3 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.aux_sym_96 y x.1 → S.A.AuxNs3690 S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  refine congrFun (Continuous.ext_on S.i_union_lem_10 hf hg fun x hx => ?_) x
  obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := le_of_i_union_lem hx hx
  exact h x c y hy sl

theorem eq_of_continuous_lem_6 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.aux_sym_96 y x.1 → S.aux_sym_96 y' z.1 → S.A.AuxNs3690 S.lam c y →
      S.A.AuxNs3690 S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  refine congrFun (Continuous.ext_on (S.i_union_lem_10.prod S.i_union_lem_10) hf hg fun p hp => ?_) (x, z)
  obtain ⟨c, y, y', -, hy, hy', -, -, sl, sl'⟩ := le_of_i_union_lem hp.1 hp.2
  exact h p.1 p.2 c y y' hy hy' sl sl'

theorem aux_lem_10420 (g : aux_sym_7646) : Isometry fun x : S.X => g • x := Isometry.of_dist_eq fun x z => by
  have e : ∀ x z : S.X, AuxNs4291.aux_sym_6129 (g • x) (g • z) = AuxNs4291.aux_sym_6129 x z := fun x z => S.aux_eq_lem_15322 g x.1 z.1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, AuxNs4291.aux_sym_4449, AuxNs4291.aux_sym_4449, e, e, e]

theorem AuxNs3926.AuxNs263.continuous_lem_137 {v : S.AuxNs3926} (h : v.AuxNs263) : Continuous v.ν :=
  (LipschitzWith.of_dist_le' (K := 1) fun x y => by simpa using h.dist_fld_9 x y).continuous
end AuxStruct10

end aux_sym_4249.AuxNs1028
