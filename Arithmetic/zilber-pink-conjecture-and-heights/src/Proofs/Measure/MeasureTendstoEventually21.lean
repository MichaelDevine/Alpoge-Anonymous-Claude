module
public import Proofs.Measure.MeasureTendstoNhdsLe11
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

namespace MeasureTendstoNs
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {y : M.F} {ρ ρ' : ℕ}

theorem aux_lem_27151 (h : aux_sym_10033.AuxNs2652 y ρ) (hρ : ρ ≤ ρ') : aux_sym_10033.AuxNs2652 y ρ' := by
  have hc : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  exact ⟨h.1, top_le_iff.1 (h.2.1.ge.trans (y.anti (by linarith))),
    le_bot_iff.1 ((y.anti (by linarith)).trans h.2.2.le)⟩

theorem aux_lem_1490 {A : AuxStruct53 K} {y : A.M.F} (h : aux_sym_10033.AuxNs2652 y ρ) (g : aux_sym_4202) : aux_sym_10033.AuxNs2652 (A.aux_sym_192 g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (AuxStruct26.Hom.aux_eq_lem_15408 _),
    (congrArg _ h.2.2).trans (AuxStruct26.Hom.aux_sym_7875 _)⟩

theorem aux_lem_24710 {A : aux_sym_279} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.AuxNs3690 lam c y) (hc : c ≤ c') :
    A.AuxNs3690 lam c' y :=
  fun J => ⟨(h J).1, aux_lem_27151 (h J).2 (Nat.mul_le_mul_right _ hc)⟩

theorem aux_lem_15351 {A : aux_sym_279} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.AuxNs3690 lam c y) (g : aux_sym_7646) :
    A.AuxNs3690 lam c fun i => A.toAuxStruct53.aux_sym_192 (g i) (y i) :=
  fun J => ⟨(h J).1.aux_sym_192 _, aux_lem_1490 (h J).2 (g J)⟩
end MeasureTendstoNs

namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)

theorem aux_sym_4491 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.aux_sym_9372.mono_left R.hU)

theorem aux_le_lem_6335 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.aux_sym_4491.eventually_ge_atTop 1

theorem eventually_filter_le_lem_55 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.aux_sym_1290, (R.aux_sym_5952.mono_left R.hU).eventually_ge_atTop 1] with i hi aux_sym_5952
  refine ⟨?_, by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_5952 (show (1 / 10 : ℝ) ≤ 1 by norm_num)⟩
  calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    _ = R.J i ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num

variable {S}
theorem aux_sym_96.eventually_filter_eq_lem {x : S.auxDef_11078} {y : ℕ → S.A.M.F} (h : S.aux_sym_96 y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.aux_sym_96 y' x ∧ (∀ i, aux_sym_10033.AuxNs2652 (y' i) (ρ i)) ∧ S.A.AuxNs3690 S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have aux_sym_7269 : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine .of_bound (c : ℝ) ?_
    filter_upwards [S.eventually_filter_le_lem_55, S.aux_le_lem_6335] with i hi h1
    rw [Real.norm_natCast, Real.norm_eq_abs]
    calc (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
      _ ≤ c * (S.lam i : ℝ) ^ 2 := by gcongr; nlinarith
      _ ≤ c * |R.J i ^ (1 / 10 : ℝ)| := by gcongr; exact hi.1.trans (le_abs_self _)
  obtain ⟨y', adm, aux_sym_5829, aux_sym_1626⟩ :=
    S.eventually_filter_eq_lem_32 y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) aux_sym_7269 h.1.mean h.1.height
  refine ⟨y', h.aux_lem_546 adm ?_, aux_sym_5829,
    fun i => ⟨adm.fin i, MeasureTendstoNs.aux_lem_27151 (aux_sym_5829 i) (hρ i)⟩, aux_sym_1626⟩
  exact tendsto_const_nhds.congr' (aux_sym_1626.mono fun i hi => by simp only [hi, dist_self, zero_div])

theorem eq_of_nnreal_lem_53 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.aux_decl_379 a) :
    ∃ y, S.aux_sym_96 y x.1 ∧ S.ht y = S.D x ∧ S.A.AuxNs3690 S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, rep, ht, aux_sym_5829⟩ := S.eq_of_nnreal_lem_419 hx
  refine ⟨y, rep, ht, fun i => ⟨rep.1.fin i, MeasureTendstoNs.aux_lem_27151 (aux_sym_5829 i) (Nat.ceil_le.2 ?_)⟩⟩
  exact_mod_cast mul_le_mul_of_nonneg_right (Nat.le_ceil (a : ℝ)) (Nat.cast_nonneg (S.lam i))

theorem le_of_i_union_lem {x z : S.X} (hx : x ∈ ⋃ a, S.aux_decl_379 a) (hz : z ∈ ⋃ a, S.aux_decl_379 a) :
    ∃ c y y', 1 ≤ c ∧ S.aux_sym_96 y x.1 ∧ S.aux_sym_96 y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.AuxNs3690 S.lam c y ∧ S.A.AuxNs3690 S.lam c y' := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, ry, hy, aux_sym_4960⟩ := eq_of_nnreal_lem_53 ha
  obtain ⟨y', h_step_9242, hy', h_step_4574⟩ := eq_of_nnreal_lem_53 hb
  exact ⟨max 1 (max ⌈(a : ℝ)⌉₊ ⌈(b : ℝ)⌉₊), y, y', le_max_left _ _, ry, h_step_9242, hy, hy',
    MeasureTendstoNs.aux_lem_24710 aux_sym_4960 (le_max_of_le_right (le_max_left _ _)),
    MeasureTendstoNs.aux_lem_24710 h_step_4574 (le_max_of_le_right (le_max_right _ _))⟩

theorem i_union_mem_lem {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.aux_sym_96 y x.1) (sl : S.A.AuxNs3690 S.lam c y) :
    x ∈ ⋃ a, S.aux_decl_379 a :=
  Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => by
    simpa only [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] using (sl i).2⟩

theorem eq_of_continuous_lem_3 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.aux_sym_96 y x.1 → S.A.AuxNs3690 S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  have eq : Set.EqOn f g (⋃ a, S.aux_decl_379 a) := fun x hx => by
    obtain ⟨y, ry, -, aux_sym_4960⟩ := eq_of_nnreal_lem_53 (Set.mem_iUnion.1 hx).choose_spec
    exact h x _ y ry aux_sym_4960
  exact congrFun (Continuous.ext_on S.i_union_lem_10 hf hg eq) x

theorem eq_of_continuous_lem_6 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.aux_sym_96 y x.1 → S.aux_sym_96 y' z.1 → S.A.AuxNs3690 S.lam c y →
      S.A.AuxNs3690 S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  have eq : Set.EqOn f g ((⋃ a, S.aux_decl_379 a) ×ˢ (⋃ a, S.aux_decl_379 a)) := fun p hp => by
    obtain ⟨c, y, y', -, ry, h_step_9242, -, -, aux_sym_4960, h_step_4574⟩ := le_of_i_union_lem hp.1 hp.2
    exact h p.1 p.2 c y y' ry h_step_9242 aux_sym_4960 h_step_4574
  exact congrFun (Continuous.ext_on (S.i_union_lem_10.prod S.i_union_lem_10) hf hg eq) (x, z)

theorem aux_lem_10420 (g : aux_sym_7646) : Isometry fun x : S.X => g • x := by
  refine Isometry.of_dist_eq fun x z => ?_
  show dist (S.auxDef_6148 g x.1) (S.auxDef_6148 g z.1) = dist x.1 z.1
  refine tendsto_nhds_unique (((S.aux_lem_28598 x).aux_sym_192 g).1.tendsto_nhds_lem_268 ((S.aux_lem_28598 z).aux_sym_192 g).1)
    (((S.aux_lem_28598 x).tendsto_nhds_lem_268 (S.aux_lem_28598 z)).congr fun i => ?_)
  exact congrArg (· / (S.lam i : ℝ)) ((S.A.toAuxStruct53.aux_lem_11934 (g i)).dist_eq _ _).symm

theorem AuxNs3926.AuxNs263.continuous_lem_137 {v : S.AuxNs3926} (h : v.AuxNs263) : Continuous v.ν :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x z => by simpa using h.dist_fld_9 x z).continuous
end AuxStruct10

end aux_sym_4249.AuxNs1028
