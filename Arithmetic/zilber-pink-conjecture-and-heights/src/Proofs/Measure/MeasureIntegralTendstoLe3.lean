module

public import Proofs.Measure.MeasureTendstoNhds10
public import Proofs.Measure.MeasureIntegrableIntegralLe53
public import Proofs.Measure.MeasureIntegralFilter9
public import Proofs.Measure.MeasureMatrixTendstoEq6

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs2098
open aux_sym_279
variable {A : aux_sym_279} {σ : AuxNs4239} {d : AuxNs273 A} (R : (aux_sym_376 d σ).Real)
  {𝔏 : Type} [aux_sym_7861 𝔏] (𝔘 : aux_sym_7861.AuxNs398 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)

theorem aux_sym_1658 (A : aux_sym_279) (_J : ℕ) : aux_sym_127 (A.M.Sub Unit) ≤ 1 := A.mass.le
def aux_sym_205 (lam : ℕ → ℕ) (y : ℕ → A.M.F) : aux_sym_6440 𝔏 :=
  (𝔘.aux_lem_17194 1 (aux_sym_1658 A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J

structure AuxNs1035 (σ : AuxNs4239) (lam : ℕ → ℕ) : Prop where
  aux_sym_6638 : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J

variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
theorem AuxNs1035.aux_sym_356 (hl : AuxNs1035 σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 :=
  hl.aux_sym_6638.eventually_ne_atTop 0
private theorem aux_eq_lem_10710 (hy : A.AuxNs3690 lam c y) (J : ℕ) :
    ((lam J : ℝ≥0)⁻¹ • y J).aux_decl_133 c = (lam J : ℝ≥0)⁻¹ • y J :=
  aux_sym_6440.AuxNs381.aux_eq_lem_10710 (by rw [NNReal.coe_natCast]; exact hy.aux_sym_7862 J)
private theorem aux_lem_20090 (hy : A.AuxNs3690 lam c y) (hz : A.AuxNs3690 lam c z) :
    aux_sym_6129 (aux_sym_205 𝔘 lam y) (aux_sym_205 𝔘 lam z) =
             aux_sym_10758 σ.𝒰 (fun J => aux_sym_6129 ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.aux_lem_17194 1 (aux_sym_1658 A)).choose
          (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        aux_sym_205 𝔘 lam y ⊞₂ aux_sym_205 𝔘 lam z ∧
      ∀ a, (aux_sym_205 𝔘 lam y).step a =
        ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.aux_lem_17194 1 (aux_sym_1658 A)).choose_spec _ _ fun ε hε =>
    ⟨c, .of_forall fun J => by simp [aux_eq_lem_10710 hy, aux_eq_lem_10710 hz, hε.le]⟩
private theorem aux_sym_6996 (hy : A.AuxNs3690 lam c y) : aux_sym_6440.AuxNs2532 σ.𝒰 fun J => (lam J : ℝ≥0)⁻¹ • y J :=
  .aux_lem_250 c (.of_forall (aux_eq_lem_10710 hy))
private theorem nnreal_eq_lem_25 (hy : A.AuxNs3690 lam c y) :
    aux_sym_205 𝔘 lam y = 𝔘.aux_decl_25 fun J => (lam J : ℝ≥0)⁻¹ • y J :=
  aux_sym_6440.ext (funext fun a => ((aux_lem_20090 𝔘 hy hy).2.2 a).trans (𝔘.aux_sym_3316 (aux_sym_6996 hy) a).symm)
theorem aux_eq_lem_13347 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (β : ℝ) :
    (aux_sym_205 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(aux_lem_20090 𝔘 hy hy).2.2]
  refine iInf_congr fun b => iInf_congr fun _ => 𝔘.aux_eq_lem_16480 ?_
  filter_upwards [hl.aux_sym_356] with J aux_sym_5952 using aux_sym_6440.nnreal_eq_lem_18 aux_sym_5952 _ _
theorem aux_le_lem_2649 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) {b β : ℝ} (h : b < β) :
    (aux_sym_205 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [aux_eq_lem_13347 𝔘 hl hy]
  exact iInf₂_le b h
theorem aux_le_lem_7112 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (aux_sym_205 𝔘 lam y).step β := by
  rw [aux_eq_lem_13347 𝔘 hl hy]
  exact le_iInf₂ fun b hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (Nat.cast_nonneg _))
theorem aux_lem_15818 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) : (aux_sym_205 𝔘 lam y).AuxNs381 c := by
  have w := aux_sym_6440.of_nnreal_lem_371 (aux_sym_205 𝔘 lam y) c
  rw [NNReal.coe_natCast, nnreal_eq_lem_25 𝔘 hy, ← 𝔘.eq_of_nnreal_lem_91 (aux_sym_6996 hy)] at w
  rw [nnreal_eq_lem_25 𝔘 hy]
  simpa only [aux_eq_lem_10710 hy] using w
theorem aux_sym_9132 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (hz : A.AuxNs3690 lam c z) :
    Tendsto (fun J => aux_sym_6129 (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰
      (𝓝 (aux_sym_6129 (aux_sym_205 𝔘 lam y) (aux_sym_205 𝔘 lam z))) := by
  rw [nnreal_eq_lem_25 𝔘 hy, nnreal_eq_lem_25 𝔘 hz]
  refine (𝔘.tendsto_nhds_lem_260 (aux_sym_6996 hy) (aux_sym_6996 hz)).congr fun J => ?_
  rw [aux_sym_10020.aux_sym_1725, aux_sym_10020.aux_sym_876, aux_sym_10020.aux_sym_1725, aux_sym_10020.aux_sym_876 (z J)]
  push_cast
  ring
theorem aux_sym_6837 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) :
    Tendsto (fun J => (y J).aux_sym_181 / lam J) σ.𝒰 (𝓝 (aux_sym_205 𝔘 lam y).aux_sym_181) := by
  rw [nnreal_eq_lem_25 𝔘 hy]
  refine (𝔘.tendsto_nhds_lem_186 (aux_sym_6996 hy)).congr fun J => ?_
  rw [aux_sym_6440.aux_sym_1080]
  push_cast
  ring
theorem aux_sym_9150 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (hz : A.AuxNs3690 lam c z) :
    aux_sym_205 𝔘 lam (fun J => y J ⊞₂ z J) = aux_sym_205 𝔘 lam y ⊞₂ aux_sym_205 𝔘 lam z := by
  rw [← (aux_lem_20090 𝔘 hy hz).2.1]
  exact congrArg (𝔘.aux_lem_17194 1 (aux_sym_1658 A)).choose (funext fun J => aux_sym_10020.aux_sym_7451 _ _ _)
theorem aux_sym_8151 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (hz : A.AuxNs3690 lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰
      (𝓝 (dist (ξ • aux_sym_205 𝔘 lam y) (aux_sym_205 𝔘 lam z))) := by
  have hξ := 𝔘.of_nnreal_lem_300 (aux_sym_6996 hy) (t := fun _ => ξ) tendsto_const_nhds
  rw [nnreal_eq_lem_25 𝔘 hy, nnreal_eq_lem_25 𝔘 hz, ← hξ.2]
  refine (𝔘.tendsto_nhds_lem_268 hξ.1 (aux_sym_6996 hz)).congr fun J => ?_
  rw [smul_smul, mul_comm, ← smul_smul, aux_sym_10020.dist_eq_of_nnreal_lem]
  push_cast
  ring
theorem aux_eq_lem_11919 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (g : ℕ → aux_sym_4202 aux_sym_247) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (aux_sym_205 𝔘 lam fun J => A.toAuxStruct53.aux_sym_192 (g J) (y J)).step β = γ₀ ((aux_sym_205 𝔘 lam y).step β) := by
  have aux_sym_6360 : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S) = val S :=
    fun J => A.fld_1840 (g J) Unit
  obtain ⟨F, hF, -⟩ := 𝔘.aux_lem_12589 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [aux_sym_6360, aux_sym_6360, one_mul]⟩)
  have aux_sym_6589 : ∀ S, val (F S) = val S := fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [hF, 𝔘.fld_534, aux_sym_6360]
  have ht : F ⊤ = ⊤ := by
    rw [← 𝔘.aux_sym_3237, hF]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).aux_eq_lem_15408)
  have e := 𝔘.aux_eq_lem_5830 𝔘 (fun J => ⟨(A.act.hom (g J)).app Unit, OrderHomClass.mono _⟩)
    (fun J => A.fld_1840 (g J) Unit) (fun J => (A.act.hom (g J)).aux_eq_lem_15408) F aux_sym_6589 ht hF (aux_sym_6996 hy)
  simp only [aux_sym_6440.eq_of_nnreal_lem_495] at e
  obtain ⟨S, hS⟩ := 𝔘.surj ((aux_sym_205 𝔘 lam y).step β)
  rw [nnreal_eq_lem_25 𝔘 (hy.aux_sym_192 g), ← hS, h, ← hF, hS, nnreal_eq_lem_25 𝔘 hy, ← aux_sym_6440.aux_sym_824 F aux_sym_6589 ht, e]
  rfl
theorem aux_lem_27663 {r : ℕ → ℕ}
    (hy : ∀ J, A.AuxNs1526 (y J) ∧ aux_sym_10033.AuxNs2652 (y J) (r J) ∧ r J ≤ c * lam J) : A.AuxNs3690 lam c y :=
  fun J => ⟨(hy J).1, (hy J).2.1.aux_sym_224 (hy J).2.2⟩
theorem tendsto_nhds_of_nnreal_lem_6 (hl : AuxNs1035 σ lam) (hz : A.AuxNs3690 lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).aux_sym_181 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰
      (𝓝 (ξ • aux_sym_205 𝔘 lam z).aux_sym_181) := by
  rw [aux_sym_6440.aux_sym_1080, mul_comm (ξ : ℝ)]
  refine ((aux_sym_6837 𝔘 hl hz).mul hx).congr' ?_
  filter_upwards [hl.aux_sym_356] with J aux_sym_5952
  rw [div_mul_div_comm, mul_left_comm, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 aux_sym_5952)]
theorem aux_lem_713 (hl : AuxNs1035 σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.AuxNs1526 (z J) ∧ aux_sym_10033.AuxNs2652 (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : AuxNs2098 A σ, l.AuxNs6333 ∧ R.U l = ((aux_sym_195 R 𝔘).fld_2693 (ξ • aux_sym_205 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.AuxNs457 U →
        d.aux_decl_785 (l.S J) (l.t J) U = d.aux_decl_785 (auxDef_3996 (z J) (r J)) (matrixDef_321 (x J) (r J)) U := by
  have h : AuxNs6909 σ lam c z r x ξ := ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1,
    fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hy : A.AuxNs3690 lam c z := aux_lem_27663 fun J => ⟨(hz J).1, (hz J).2.1, (hz J).2.2.1⟩
  have hU := (h.aux_sym_9527.U R).1
  refine ⟨h.aux_sym_40, h.aux_sym_9527, (aux_sym_223.aux_eq_lem_1732 ((aux_sym_195 R 𝔘).fld_2693 _).pt.2 hU ?_
    ((h.aux_le_lem_2273 R (tendsto_nhds_of_nnreal_lem_6 𝔘 hl hy hx)).trans ((aux_sym_195 R 𝔘).aux_eq_lem_679 _).ge)).symm,
    fun _ _ _ => rfl⟩
  refine (aux_sym_195 R 𝔘).aux_le_lem_1704 ((aux_lem_15818 𝔘 hl hy).smul ξ) hU fun β =>
    aux_sym_223.aux_le_lem_6588 hU fun ε hε => ?_
  by_cases hbot : ξ = 0 ∧ 0 < β
  · obtain ⟨rfl, h0⟩ := hbot
    rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_6440.aux_sym_8603, if_neg (not_le.2 h0), aux_sym_9762.aux_eq_lem_7196, aux_sym_223.aux_eq_lem_13946]
    exact bot_le
  obtain ⟨b₀, b, hb, hβ, hs⟩ : ∃ b₀ b : ℝ, b < b₀ ∧ β ≤ ε + ξ * b ∧
      (ξ • aux_sym_205 𝔘 lam z).step β ≤ (aux_sym_205 𝔘 lam z).step b₀ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · refine ⟨-c, -c - 1, by linarith, ?_,
        le_top.trans_eq ((aux_lem_15818 𝔘 hl hy).low _ le_rfl).symm⟩
      simp only [NNReal.coe_zero, zero_mul, add_zero]
      linarith [not_lt.1 fun h => hbot ⟨rfl, h⟩]
    · have hp : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine ⟨β / ξ, (β - ε) / ξ, (div_lt_div_iff_of_pos_right hp).2 (by linarith), ?_,
        (aux_sym_6440.aux_sym_10291 hξ _ _).le⟩
      rw [mul_div_cancel₀ _ hp.ne']
      linarith
  have w : ∀ J, A.AuxNs457 ((z J).step (b * lam J)) := fun J => (hz J).1.2 _
  have hY := (tendsto_nhds_lem_7 R _ w).1.1
  calc R.C.aux_sym_9569 (-β) ((aux_sym_195 R 𝔘).aux_sym_2528 ((ξ • aux_sym_205 𝔘 lam z).step β))
    _ ≤ R.C.aux_sym_9569 (-β) (R.U (aux_sym_60 _ w)) := (aux_sym_223.aux_sym_4375 _ ((aux_sym_195 R 𝔘).pure _).1 hY).2
        (((aux_sym_195 R 𝔘).aux_sym_2528.mono (hs.trans (aux_le_lem_2649 𝔘 hl hy hb))).trans (aux_eq_lem_8129 R 𝔘 _ w).le)
    _ ≤ R.C.aux_sym_9569 (-ε + -(ξ * b)) (R.U (aux_sym_60 _ w)) := aux_sym_223.aux_sym_9837 (by linarith) hY
    _ = R.C.aux_sym_9569 (-ε) (R.U (aux_sym_76 (ξ * b) (aux_sym_60 _ w))) := by
      rw [aux_sym_223.aux_lem_19528 _ _ hY]; exact congrArg _ (R.aux_sym_6494 _ _).symm
    _ ≤ R.C.aux_sym_9569 (-ε) (R.U h.aux_sym_40) :=
      (aux_sym_223.aux_sym_4375 _ (R.mem _) (R.C.fld_1412 _ hU)).2 (R.mono (h.aux_le_lem_2612 b w fun _ => le_rfl))
theorem tendsto_nhds_lem_27 {l : AuxNs2098 A σ} (h : l.AuxNs6333) (U : ℕ → A.M.Sub Unit)
    (hU : ∀ J, A.AuxNs457 (U J)) :
    Tendsto (fun J => d.aux_decl_785 (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰
      (𝓝 (R.C.aux_sym_6907 (R.U (aux_sym_60 U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, aux_sym_10069⟩ := h.U R
  obtain ⟨pure, rk⟩ := tendsto_nhds_lem_7 R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ : ℝ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ :=
    ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (aux_sym_223.aux_mem_lem_1117 pure mem φ).2
  rw [← aux_sym_223.aux_eq_lem_8850 pure mem (aux_sym_223.aux_sym_388.mono hφ₀ h₁).2, aux_sym_223.aux_eq_lem_16223] at value
  have err := ((AuxNs4239.AuxNs322.aux_lem_188 l.rank 2).add σ.aux_lem_29520).tendsto_nhds_lem_117.const_mul 3
  rw [mul_zero] at err
  rw [value, mul_comm φ]
  refine ((aux_sym_10069.sub (matrix_tendsto_lem_4 R h hU φ)).add (rk.mul (σ.tendsto_nhds_lem_148 φ))).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.eventually_filter_eq_lem_33, σ.eventually_filter_lt_lem_2] with J aux_sym_5952 top hu
  have norm : matrixDef_16 (l.t J) (expDef_84 (σ.u J) φ) := fun k i => (aux_sym_5952 k i).trans <| by
    rw [expDef_84, if_pos h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have app := d.log_card_le_lem_99 (l.word J) top (hU J) (aux_lt_lem_1351 (σ.u J) φ) norm
  rw [Fintype.card_fin] at app
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div,
    abs_of_pos hu, abs_sub_comm]
  exact div_le_div_of_nonneg_right app hu.le
section Sum
variable {v : aux_sym_9762 𝔏} {n : v.T.toAuxStruct262.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.AuxNs457 (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.aux_sym_6907 (v.aux_sym_2528 (𝔘.cls U)) n.pt.1)))
include lim

theorem eventually_filter_le_lem_84 (hy : ∀ J, A.AuxNs1526 (y J)) (hb : v.T.aux_sym_388 n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  let E J a b := |χ J ((y J).step a) - χ J ((y J).step b)| ≤
    φ * (val ((y J).step a) - val ((y J).step b)) + ε
  have pick : ∀ J, ∃ a b, a ≤ b ∧ (E J a b → ∀ a b, a ≤ b → E J a b) := fun J => by
    by_contra! h
    obtain ⟨a, b, hab, aux_sym_8494⟩ := (h 0 0 le_rfl).2
    exact aux_sym_8494 (h a b hab).1
  choose a b hab hp using pick
  have lhs := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have rhs := (((𝔘.tendsto_nhds_lem_153 fun J => (y J).step (a J)).sub
    (𝔘.tendsto_nhds_lem_153 fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.aux_le_lem_2525 hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  filter_upwards [lhs.eventually_lt rhs lt] with J aux_sym_5952 using hp J aux_sym_5952.le
theorem integral_tendsto_lem_3 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (hφ : 0 ≤ φ)
    (hb : v.T.aux_sym_388 n.pt.1 φ) (h0 : v.aux_sym_10069 n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰
      (𝓝 (v.b (aux_sym_205 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h_step_17996⟩ := exists_pos_mul_lt (div_pos hε three_pos) (2 * dist n AuxNs423.o + 2 * φ)
  obtain ⟨K, hK⟩ := exists_nat_ge ((c + δ) / δ)
  rw [div_le_iff₀ hδ] at hK
  have h_step_42362 : (0 : ℝ) < δ * (2 * K) := by linarith [c.cast_nonneg (α := ℝ)]
  obtain ⟨η, hη, e⟩ : ∃ η : ℝ, 0 < η ∧ δ * (2 * K) * η = ε / 3 :=
    ⟨ε / 3 / (δ * (2 * K)), by positivity, mul_div_cancel₀ _ h_step_42362.ne'⟩
  have aux_sym_3679 := v.dist_finset_le_lem_7 (aux_lem_15818 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => aux_le_lem_2649 𝔘 hl hy (by push_cast; linarith)) (fun i => aux_le_lem_7112 𝔘 hl hy _) hK
  have aux_sym_10018 := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  filter_upwards [Metric.tendsto_nhds.1 aux_sym_10018 (ε / 3) (by positivity), hl.aux_sym_356,
    eventually_filter_le_lem_84 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne aux_sym_10973
  have h₂ := (hy.aux_sym_7862 J).integral_finset_le_lem_6 ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J)
    aux_sym_10973 (K := K) (by linarith)
  simp only [aux_sym_6440.nnreal_eq_lem_18 ne _ (_ * δ), show aux_sym_127 (A.M.Sub Unit) = 1 from A.mass, mul_one,
    mul_add δ] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ aux_sym_3679
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, aux_sym_3679.1, aux_sym_3679.2, e]
end Sum

theorem tendsto_nhds_mem_lem_2 (hl : AuxNs1035 σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), aux_sym_3844.aux_sym_6360 ((y J).step i) * a J) / (lam J * σ.u J))
      σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.aux_sym_356, σ.eventually_filter_lt_lem_2] with J aux_sym_5952 hu
  have hp : (0 : ℝ) < lam J * σ.u J := mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero aux_sym_5952)) hu
  have hs := Finset.sum_le_card_nsmul (Finset.Ioc (-(r J : ℤ)) (r J))
    (fun i => aux_sym_3844.aux_sym_6360 ((y J).step i)) 1 fun i _ =>
      (aux_sym_7861.aux_sym_630 ((y J).step i)).trans_eq A.mass
  rw [Int.card_Ioc, show ((r J : ℤ) - -(r J : ℤ)).toNat = 2 * r J by omega, nsmul_eq_mul,
    mul_one] at hs
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, ← Finset.sum_mul, abs_mul, div_le_iff₀ hp, abs_div,
    abs_of_pos hu, abs_of_nonneg (Finset.sum_nonneg fun (i : ℤ) _ =>
      show (0 : ℝ) ≤ aux_sym_3844.aux_sym_6360 ((y J).step i) from aux_sym_7861.aux_sym_10201 ((y J).step i))]
  have hr' : (r J : ℝ) ≤ c * lam J := by exact_mod_cast hr J
  calc _ ≤ 2 * c * lam J * |a J| := by gcongr; push_cast at hs; linarith
    _ = _ := by field_simp
theorem tendsto_nhds_mem_lem_7 (hl : AuxNs1035 σ lam) {l : AuxNs2098 A σ} (h : l.AuxNs6333) {r : ℕ → ℕ}
    (hy : ∀ J, A.AuxNs1526 (y J) ∧ aux_sym_10033.AuxNs2652 (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.aux_sym_9569 (R.C.toAuxStruct262.aux_sym_10069 (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toAuxStruct262.aux_sym_10069 (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.aux_decl_785 (l.S J) (l.t J) ((y J).step i) -
      aux_sym_3844.aux_sym_6360 ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, aux_sym_10069⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.aux_decl_785 (l.S J) (l.t J) U - aux_sym_3844.aux_sym_6360 U * d.matrixLogDef_4 (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.aux_eq_zero_lem_503 (l.word J), aux_sym_3844.aux_eq_zero_lem_1398]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by
    simp [χ, d.aux_eq_lem_10458, show aux_sym_3844.aux_sym_6360 (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.AuxNs457 (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.aux_sym_6907 ((aux_sym_195 R 𝔘).aux_sym_2528 (𝔘.cls U)) n.pt.1)) :=
    fun U hU => by
      obtain ⟨pure, rk⟩ := tendsto_nhds_lem_7 R U hU
      rw [aux_eq_lem_8129 R 𝔘 U hU, hn, ← neg_neg (R.C.toAuxStruct262.aux_sym_10069 _), aux_sym_223.aux_eq_lem_15594 pure mem,
        neg_mul, mul_comm, ← sub_eq_add_neg]
      exact ((tendsto_nhds_lem_27 R h U hU).sub (rk.mul aux_sym_10069)).congr fun J => by simp only [χ]; ring
  have h0 : (aux_sym_195 R 𝔘).aux_sym_10069 n = 0 := by
    change R.C.toAuxStruct262.aux_sym_10069 n.pt.1 = 0
    rw [hn, aux_sym_223.card_eq_lem_172 _ mem]
    simp
  have main := integral_tendsto_lem_3 𝔘 (v := aux_sym_195 R 𝔘) lim hl (aux_lem_27663 hy) (by positivity)
    (hn ▸ (aux_sym_223.aux_sym_388.mono hφ (le_abs_self φ)).aux_sym_9569 (R.mem l) _) h0 bot top
  have diff : Tendsto (fun J => (d.matrixLogDef_4 (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using aux_sym_10069.sub ha
  have sum := main.add (tendsto_nhds_mem_lem_2 (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' ?_
  filter_upwards [hl.aux_sym_356, σ.eventually_filter_lt_lem_2] with J aux_sym_5952 hu
  have h_step_17229 : (lam J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_5952
  simp only [aux_sym_6440.nnreal_eq_lem_18 aux_sym_5952]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)),
    (hy J).2.1.integral_lem_8 _ (bot J) (top J), abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
    smul_eq_mul, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [χ]; field_simp; ring
theorem tendsto_nhds_mem_lem_5 (hl : AuxNs1035 σ lam) {l : AuxNs2098 A σ} (h : l.AuxNs6333) {r : ℕ → ℕ}
    (hy : ∀ J, A.AuxNs1526 (y J) ∧ aux_sym_10033.AuxNs2652 (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.aux_sym_9569 (R.C.toAuxStruct262.aux_sym_10069 (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.aux_decl_785 (l.S J) (l.t J) ((y J).step i) -
      aux_sym_3844.aux_sym_6360 ((y J).step i) * (R.C.toAuxStruct262.aux_sym_10069 (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam y) n)) :=
  tendsto_nhds_mem_lem_7 R 𝔘 hl h hy n hn (tendsto_const_nhds.congr'
    (σ.eventually_filter_lt_lem_2.mono fun J hu => (mul_div_cancel_right₀ _ hu.ne').symm))
end AuxNs2098
end aux_sym_4249
