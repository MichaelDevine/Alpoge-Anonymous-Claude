module

public import Proofs.Measure.MeasureTendstoNhds3
public import Proofs.Measure.MeasureIntegrableIntegral25
public import Proofs.Measure.MeasureIntegralFilter2
public import Proofs.Measure.MeasureMatrixSubmoduleEq2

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
theorem AuxNs1035.aux_sym_356 (hl : AuxNs1035 σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 := hl.aux_sym_6638.eventually_ne_atTop 0

private theorem aux_lem_20090 (hy : A.AuxNs3690 lam c y) (hz : A.AuxNs3690 lam c z) :
    aux_sym_6129 (aux_sym_205 𝔘 lam y) (aux_sym_205 𝔘 lam z) = aux_sym_10758 σ.𝒰 (fun J => aux_sym_6129 ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.aux_lem_17194 1 (aux_sym_1658 A)).choose (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        aux_sym_205 𝔘 lam y ⊞₂ aux_sym_205 𝔘 lam z ∧
      ∀ a, (aux_sym_205 𝔘 lam y).step a = ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.aux_lem_17194 1 (aux_sym_1658 A)).choose_spec _ _ fun ε hε => ⟨c, .of_forall fun J => by
    rw [aux_sym_6440.AuxNs381.aux_eq_lem_10710 (hy.aux_sym_7862 J), aux_sym_6440.AuxNs381.aux_eq_lem_10710 (hz.aux_sym_7862 J), dist_self, dist_self]
    exact ⟨hε.le, hε.le⟩⟩

theorem aux_eq_lem_13347 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (β : ℝ) :
    (aux_sym_205 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(aux_lem_20090 𝔘 hy hy).2.2]
  exact iInf_congr fun b => iInf_congr fun _ =>
    𝔘.aux_eq_lem_16480 (hl.aux_sym_356.mono fun J aux_sym_5952 => aux_sym_6440.nnreal_eq_lem_18 aux_sym_5952 _ _)
theorem aux_le_lem_2649 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) {b β : ℝ} (h : b < β) :
    (aux_sym_205 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) :=
  (aux_eq_lem_13347 𝔘 hl hy β).le.trans (iInf₂_le b h)
theorem aux_le_lem_7112 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (aux_sym_205 𝔘 lam y).step β := by
  rw [aux_eq_lem_13347 𝔘 hl hy]
  exact le_iInf₂ fun _ hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (lam J).cast_nonneg)
theorem aux_lem_15818 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) : (aux_sym_205 𝔘 lam y).AuxNs381 c where
  low a ha := by
    refine top_le_iff.1 (𝔘.aux_sym_3237.ge.trans (le_trans (𝔘.aux_eq_lem_16480 ?_).le (aux_le_lem_7112 𝔘 hl hy a)))
    filter_upwards [hl.aux_sym_356] with J aux_sym_5952
    rw [← aux_sym_6440.nnreal_eq_lem_18 aux_sym_5952, (hy.aux_sym_7862 J).low a ha, Pi.top_apply]
  high a ha := by
    obtain ⟨b, h₁, h₂⟩ := exists_between ha
    refine le_bot_iff.1 ((aux_le_lem_2649 𝔘 hl hy h₂).trans ((𝔘.aux_eq_lem_16480 ?_).trans 𝔘.aux_eq_lem_16212).le)
    filter_upwards [hl.aux_sym_356] with J aux_sym_5952
    rw [← aux_sym_6440.nnreal_eq_lem_18 aux_sym_5952, (hy.aux_sym_7862 J).high b h₁, Pi.bot_apply]
theorem aux_sym_9132 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (hz : A.AuxNs3690 lam c z) :
    Tendsto (fun J => aux_sym_6129 (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰 (𝓝 (aux_sym_6129 (aux_sym_205 𝔘 lam y) (aux_sym_205 𝔘 lam z))) := by
  have bound : ∀ J, |aux_sym_6129 ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)| ≤ c * c := fun J =>
    (aux_le_lem_2748 _ _).trans (mul_le_mul ((hy.aux_sym_7862 J).aux_sym_9458 c.cast_nonneg (aux_sym_1658 A J))
      ((hz.aux_sym_7862 J).aux_sym_9458 c.cast_nonneg (aux_sym_1658 A J)) (aux_sym_6881 _) c.cast_nonneg)
  rw [(aux_lem_20090 𝔘 hy hz).1]
  refine (tendsto_nhds_lem_109 σ.𝒰 (.of_forall bound)).congr' (hl.aux_sym_356.mono fun J _ => ?_)
  simp only [aux_sym_3973, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem aux_eq_lem_7868 (hl : AuxNs1035 σ lam) : (aux_sym_205 𝔘 lam fun J => (aux_sym_6440.const (lam J) : A.M.F)) = aux_sym_6440.const 1 := by
  have hy := AuxNs3690.const A lam
  ext β
  rcases le_or_gt β 1 with h | h
  · rw [aux_sym_6440.aux_eq_lem_12571 h]
    refine top_le_iff.1 (𝔘.aux_sym_3237.ge.trans (le_trans (congrArg _ (funext fun J => ?_)).ge (aux_le_lem_7112 𝔘 hl hy β)))
    exact aux_sym_6440.aux_eq_lem_12571 (mul_le_of_le_one_left (lam J).cast_nonneg h)
  · rw [aux_sym_6440.aux_eq_lem_3421 h, (aux_lem_15818 𝔘 hl hy).high β (by simpa using h)]
theorem aux_sym_6837 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) :
    Tendsto (fun J => (y J).aux_sym_181 / lam J) σ.𝒰 (𝓝 (aux_sym_205 𝔘 lam y).aux_sym_181) := by
  have lim := aux_sym_9132 𝔘 hl ((AuxNs3690.const A lam).aux_sym_224 (Nat.le_add_left 1 c)) (hy.aux_sym_224 (Nat.le_add_right c 1))
  rw [aux_eq_lem_7868 𝔘 hl, aux_sym_6440.aux_eq_lem_2372, one_mul] at lim
  refine lim.congr' (hl.aux_sym_356.mono fun J aux_sym_5952 => ?_)
  simp only [aux_sym_6440.aux_eq_lem_2372]
  field_simp
theorem aux_sym_9150 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (hz : A.AuxNs3690 lam c z) :
    aux_sym_205 𝔘 lam (fun J => y J ⊞₂ z J) = aux_sym_205 𝔘 lam y ⊞₂ aux_sym_205 𝔘 lam z := by
  have _ := hl
  rw [← (aux_lem_20090 𝔘 hy hz).2.1, aux_sym_205]
  simp only [aux_sym_7451]
theorem aux_sym_8151 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (hz : A.AuxNs3690 lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰 (𝓝 (dist (ξ • aux_sym_205 𝔘 lam y) (aux_sym_205 𝔘 lam z))) := by
  have expand : ∀ {L : Type} [aux_sym_7861 L] (a b : aux_sym_6440 L), dist (ξ • a) b ^ 2 = ξ ^ 2 * aux_sym_6129 a a + aux_sym_6129 b b - 2 * ξ * aux_sym_6129 a b :=
    fun a b => by rw [dist_lem, aux_eq_lem_14871, aux_sym_1725, aux_sym_2604, aux_sym_2604]; ring
  have lim := ((((aux_sym_9132 𝔘 hl hy hy).const_mul ((ξ : ℝ) ^ 2)).add (aux_sym_9132 𝔘 hl hz hz)).sub
    ((aux_sym_9132 𝔘 hl hy hz).const_mul (2 * (ξ : ℝ)))).sqrt
  rw [← expand, Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun J => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (lam J).cast_nonneg), div_pow, expand]
  congr 1
  ring
theorem aux_eq_lem_11919 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (g : ℕ → aux_sym_4202 aux_sym_247) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (aux_sym_205 𝔘 lam fun J => A.toAuxStruct53.aux_sym_192 (g J) (y J)).step β = γ₀ ((aux_sym_205 𝔘 lam y).step β) := by
  obtain ⟨γ, hγ, aux_sym_10973⟩ := 𝔘.aux_lem_12589 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by simp only [aux_sym_3844.aux_eq_lem_4150, A.fld_1840, one_mul, le_refl]⟩)
  obtain rfl : γ₀ = γ := funext fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    rw [h, hγ]
  have anti : Antitone fun b : Set.Iio β => 𝔘.cls fun J => (y J).step (b * lam J) := fun _ _ hb =>
    OrderHomClass.mono 𝔘.cls fun J => (y J).anti (mul_le_mul_of_nonneg_right hb (lam J).cast_nonneg)
  rw [aux_eq_lem_13347 𝔘 hl hy, aux_eq_lem_13347 𝔘 hl (hy.aux_sym_192 g), iInf_subtype', iInf_subtype',
    aux_sym_7861.i_inf_eq_lem_5 γ.mono aux_sym_10973 anti.directed_ge]
  exact iInf_congr fun b => (hγ _).symm

theorem aux_lem_27663 {r : ℕ → ℕ} (hy : ∀ J, A.AuxNs1526 (y J) ∧ aux_sym_10033.AuxNs2652 (y J) (r J) ∧ r J ≤ c * lam J) :
    A.AuxNs3690 lam c y := fun J => ⟨(hy J).1, (hy J).2.1.aux_sym_224 (hy J).2.2⟩
theorem tendsto_nhds_of_nnreal_lem_6 (hl : AuxNs1035 σ lam) (hz : A.AuxNs3690 lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).aux_sym_181 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 (ξ • aux_sym_205 𝔘 lam z).aux_sym_181) := by
  rw [aux_sym_6440.aux_sym_1080]
  refine (hx.mul (aux_sym_6837 𝔘 hl hz)).congr' (hl.aux_sym_356.mono fun J aux_sym_5952 => ?_)
  field_simp

theorem aux_lem_713 (hl : AuxNs1035 σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.AuxNs1526 (z J) ∧ aux_sym_10033.AuxNs2652 (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : AuxNs2098 A σ, l.AuxNs6333 ∧ R.U l = ((aux_sym_195 R 𝔘).fld_2693 (ξ • aux_sym_205 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.AuxNs457 U →
        d.aux_decl_785 (l.S J) (l.t J) U = d.aux_decl_785 (auxDef_3996 (z J) (r J)) (matrixDef_321 (x J) (r J)) U := by
  have T : AuxNs6909 σ lam c z r x ξ :=
    ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1, fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hs : A.AuxNs3690 lam c z := aux_lem_27663 fun J => ⟨T.fin J, T.int J, T.range J⟩
  refine ⟨T.aux_sym_40, T.aux_sym_9527, ?_, fun _ _ _ => rfl⟩
  have mem := (T.aux_sym_9527.U R).1
  have aux_sym_495 := fun S => ((aux_sym_195 R 𝔘).pure S).1
  have low : ∀ b b', b' < b →
      R.C.aux_sym_9569 (-(ξ * b')) ((aux_sym_195 R 𝔘).aux_sym_2528 ((aux_sym_205 𝔘 lam z).step b)) ≤ R.U T.aux_sym_40 := fun b b' hb => by
    have word := fun J => (T.fin J).2 (b' * lam J)
    refine ((aux_sym_223.aux_sym_4375 _ (aux_sym_495 _) (aux_sym_495 _)).2 ((aux_sym_195 R 𝔘).aux_sym_2528.mono (aux_le_lem_2649 𝔘 hl hs hb))).trans ?_
    rw [aux_eq_lem_8129 R 𝔘 _ word]
    exact (R.aux_sym_6494 _ _).ge.trans (R.mono (T.aux_le_lem_2612 b' word fun _ => le_rfl))
  have le : ((aux_sym_195 R 𝔘).fld_2693 (ξ • aux_sym_205 𝔘 lam z)).pt.1 ≤ R.U T.aux_sym_40 := by
    refine (aux_sym_195 R 𝔘).aux_le_lem_1704 ((aux_lem_15818 𝔘 hl hs).smul ξ) mem fun β => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_6440.aux_sym_8603]
      split_ifs with hβ
      · have := low (-c) (-c - 1) (sub_one_lt _)
        rw [(aux_lem_15818 𝔘 hl hs).low _ le_rfl] at this
        exact (aux_sym_223.aux_sym_9837 (by simpa using hβ) (aux_sym_495 _)).trans this
      · rw [aux_sym_9762.aux_eq_lem_7196, aux_sym_223.aux_eq_lem_13946]
        exact bot_le
    · have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine aux_sym_223.aux_le_lem_6588 mem fun ε hε => ?_
      have := low (β / ξ) ((β - ε) / ξ) (by gcongr; linarith)
      rw [mul_div_cancel₀ _ pos.ne'] at this
      rw [aux_sym_6440.aux_sym_10291 hξ, show -β = -ε + -(β - ε) by ring, aux_sym_223.aux_lem_19528 _ _ (aux_sym_495 _)]
      exact (aux_sym_223.aux_sym_4375 _ (R.C.aux_sym_7336 _ _ (aux_sym_495 _)) (R.mem _)).2 this
  refine (aux_sym_223.aux_eq_lem_1732 ((aux_sym_195 R 𝔘).fld_2693 _).pt.2 mem le ?_).symm
  exact (T.aux_le_lem_2273 R (tendsto_nhds_of_nnreal_lem_6 𝔘 hl hs hx)).trans ((aux_sym_195 R 𝔘).aux_eq_lem_679 _).ge
theorem tendsto_nhds_lem_27 {l : AuxNs2098 A σ} (h : l.AuxNs6333) (U : ℕ → A.M.Sub Unit) (hU : ∀ J, A.AuxNs457 (U J)) :
    Tendsto (fun J => d.aux_decl_785 (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰 (𝓝 (R.C.aux_sym_6907 (R.U (aux_sym_60 U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, aux_sym_10069⟩ := h.U R
  obtain ⟨pure, rk⟩ := tendsto_nhds_lem_7 R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ := ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (aux_sym_223.aux_mem_lem_1117 pure mem φ).2
  rw [← aux_sym_223.aux_eq_lem_8850 pure mem (aux_sym_223.aux_sym_388.mono hφ₀ h₁).2, aux_sym_223.aux_eq_lem_16223, mul_comm] at value
  have lim := (aux_sym_10069.sub (matrix_tendsto_lem_4 R h hU φ)).add (rk.mul (σ.tendsto_nhds_lem_148 φ))
  have err := (((AuxNs4239.AuxNs322.aux_lem_188 l.rank 2).add σ.aux_lem_29520).tendsto_nhds_lem_117).const_mul 3
  rw [mul_zero] at err
  rw [value]
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.eventually_filter_eq_lem_33, σ.eventually_filter_lt_lem_2] with J aux_sym_5952 top hu
  have norm : matrixDef_16 (l.t J) (expDef_84 (σ.u J) φ) := fun k i => (aux_sym_5952 k i).trans <| by
    rw [expDef_84, ite_eq_left h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have h_step_16114 := d.log_card_le_lem_99 (l.word J) top (hU J) (aux_lt_lem_1351 (σ.u J) φ) norm
  rw [Fintype.card_fin] at h_step_16114
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hu,
    abs_sub_comm]
  gcongr

section Sum
variable {v : aux_sym_9762 𝔏} {n : v.T.toAuxStruct262.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.AuxNs457 (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.aux_sym_6907 (v.aux_sym_2528 (𝔘.cls U)) n.pt.1)))
include lim

theorem eventually_filter_le_lem_84 (hy : ∀ J, A.AuxNs1526 (y J)) (hb : v.T.aux_sym_388 n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  have aux_sym_10433 : ∀ J, ∃ a b, a ≤ b ∧ (|χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε → ∀ a b, a ≤ b →
        |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε) := fun J => by
    by_contra! h
    obtain ⟨-, a, b, hab, aux_sym_8494⟩ := h 0 0 le_rfl
    exact aux_sym_8494.not_ge (h a b hab).1
  choose a b hab aux_sym_10433 using aux_sym_10433
  have left := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have right := (((𝔘.tendsto_nhds_lem_153 fun J => (y J).step (a J)).sub
    (𝔘.tendsto_nhds_lem_153 fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.aux_le_lem_2525 hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  exact (left.eventually_lt right lt).mono fun J aux_sym_5952 => aux_sym_10433 J aux_sym_5952.le

theorem integral_tendsto_lem_3 (hl : AuxNs1035 σ lam) (hy : A.AuxNs3690 lam c y) (hφ : 0 ≤ φ) (hb : v.T.aux_sym_388 n.pt.1 φ)
    (h0 : v.aux_sym_10069 n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰 (𝓝 (v.b (aux_sym_205 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, small⟩ := ((eventually_ge_atTop (c + 1)).and ((tendsto_const_div_atTop_nhds_zero_nat
    ((c + 1) * (2 * dist n AuxNs423.o + 2 * φ))).eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  have hK' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have h_step_8677 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  obtain ⟨δ, hδ, h_step_23554⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = c + 1 := ⟨(c + 1) / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := le_of_mul_le_mul_left (by rw [h_step_23554, mul_one]; exact hK') h_step_8677
  rw [← h_step_23554, mul_assoc, mul_div_cancel_left₀ _ h_step_8677.ne'] at small
  have aux_sym_3679 := v.dist_finset_le_lem_7 (aux_lem_15818 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => aux_le_lem_2649 𝔘 hl hy (by push_cast; linarith)) (fun i => aux_le_lem_7112 𝔘 hl hy _) (K := K) (by linarith)
  have aux_sym_10018 := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  have hη : 0 < ε / 3 / (2 * (c + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 aux_sym_10018 (ε / 3) (by positivity), hl.aux_sym_356,
    eventually_filter_le_lem_84 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne aux_sym_10973
  have h₂ := (hy.aux_sym_7862 J).integral_finset_le_lem_6 ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J) aux_sym_10973 (K := K)
    (by linarith)
  have e : δ * (2 * K * (ε / 3 / (2 * (c + 1)))) = ε / 3 := by rw [← h_step_23554]; field_simp
  have m : aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  simp only [aux_sym_6440.nnreal_eq_lem_18 ne _ (_ * δ), m, mul_add δ, e] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ aux_sym_3679
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, aux_sym_3679.1, aux_sym_3679.2]
end Sum

theorem tendsto_nhds_mem_lem_2 (hl : AuxNs1035 σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), aux_sym_3844.aux_sym_6360 ((y J).step i) * a J) / (lam J * σ.u J)) σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.aux_sym_356] with J aux_sym_5952
  have pos : (0 : ℝ) < lam J := by positivity
  have bound : ∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), aux_sym_3844.aux_sym_6360 ((y J).step i) ≤ 2 * c * lam J := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (aux_sym_7861.aux_sym_630 _).trans (aux_sym_1658 A J)).trans ?_
    have := hr J
    rw [nsmul_eq_mul, mul_one, Int.card_Ioc, mul_assoc]
    exact_mod_cast (by omega : ((r J : ℤ) - -(r J : ℤ)).toNat ≤ 2 * (c * lam J))
  rw [← Finset.sum_mul, mul_div_mul_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => aux_sym_3844.aux_le_lem_9167 _) pos.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 bound) (abs_nonneg _)

theorem tendsto_nhds_mem_lem_7 (hl : AuxNs1035 σ lam) {l : AuxNs2098 A σ} (h : l.AuxNs6333) {r : ℕ → ℕ}
    (hy : ∀ J, A.AuxNs1526 (y J) ∧ aux_sym_10033.AuxNs2652 (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.aux_sym_9569 (R.C.toAuxStruct262.aux_sym_10069 (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toAuxStruct262.aux_sym_10069 (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.aux_decl_785 (l.S J) (l.t J) ((y J).step i) -
      aux_sym_3844.aux_sym_6360 ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰 (𝓝 ((aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, aux_sym_10069⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.aux_decl_785 (l.S J) (l.t J) U - aux_sym_3844.aux_sym_6360 U * d.matrixLogDef_4 (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.aux_eq_zero_lem_503 (l.word J), aux_sym_3844.aux_eq_zero_lem_1398]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by simp [χ, d.aux_eq_lem_10458, show aux_sym_3844.aux_sym_6360 (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.AuxNs457 (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.aux_sym_6907 ((aux_sym_195 R 𝔘).aux_sym_2528 (𝔘.cls U)) n.pt.1)) := fun U hU => by
    obtain ⟨pure, rk⟩ := tendsto_nhds_lem_7 R U hU
    rw [aux_eq_lem_8129 R 𝔘 U hU, hn, ← neg_neg (R.C.toAuxStruct262.aux_sym_10069 _), aux_sym_223.aux_eq_lem_15594 pure mem, neg_mul, mul_comm]
    exact ((tendsto_nhds_lem_27 R h U hU).sub (rk.mul aux_sym_10069)).congr fun J => by simp only [χ]; ring
  have hb : R.C.aux_sym_388 n.pt.1 (|φ| + |R.C.toAuxStruct262.aux_sym_10069 (R.U l)|) :=
    hn ▸ (aux_sym_223.aux_sym_388.mono hφ (le_abs_self φ)).aux_sym_9569 (R.mem l) _
  have h0 : (aux_sym_195 R 𝔘).aux_sym_10069 n = 0 := by
    change R.C.toAuxStruct262.aux_sym_10069 n.pt.1 = 0
    rw [hn, aux_sym_223.card_eq_lem_172 _ mem]
    simp
  have main := integral_tendsto_lem_3 𝔘 (v := aux_sym_195 R 𝔘) lim hl (aux_lem_27663 hy) (by positivity) hb h0 bot top
  have diff : Tendsto (fun J => (d.matrixLogDef_4 (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using aux_sym_10069.sub ha
  have sum := main.add (tendsto_nhds_mem_lem_2 (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' (hl.aux_sym_356.mono fun J aux_sym_5952 => ?_)
  simp only [aux_sym_6440.nnreal_eq_lem_18 aux_sym_5952]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)), (hy J).2.1.integral_lem_8 _ (bot J) (top J),
    abs_of_nonneg (by positivity), smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul, div_div, mul_comm (σ.u J),
    ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)

theorem tendsto_nhds_mem_lem_5 (hl : AuxNs1035 σ lam) {l : AuxNs2098 A σ} (h : l.AuxNs6333) {r : ℕ → ℕ}
    (hy : ∀ J, A.AuxNs1526 (y J) ∧ aux_sym_10033.AuxNs2652 (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.aux_sym_9569 (R.C.toAuxStruct262.aux_sym_10069 (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.aux_decl_785 (l.S J) (l.t J) ((y J).step i) -
      aux_sym_3844.aux_sym_6360 ((y J).step i) * (R.C.toAuxStruct262.aux_sym_10069 (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((aux_sym_195 R 𝔘).b (aux_sym_205 𝔘 lam y) n)) :=
  tendsto_nhds_mem_lem_7 R 𝔘 hl h hy n hn <| tendsto_const_nhds.congr' <|
    σ.eventually_filter_lt_lem_2.mono fun _ hu => (mul_div_cancel_right₀ _ hu.ne').symm

end AuxNs2098
end aux_sym_4249
