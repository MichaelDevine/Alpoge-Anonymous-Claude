module

public import Proofs.Measure.MeasurableMeasureIntegrableDefs7
public import Proofs.Measure.MeasureIntegralFilterDefs3

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 aux_sym_6440 AuxStruct315

variable {K : Type}

theorem AuxNs96.le_of_finset_sum_lem {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ}
    (hν : AuxNs96 ν π) {f : K → ℝ} (hf : ∀ s, 0 ≤ f s) {B : ℝ}
    (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hc : ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι :=
    fun c => by convert hν c
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hc (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hn, Finset.sum_comp]
  calc _ ≤ ∑ c ∈ Finset.univ.image ν, π * Fintype.card ι * f c :=
        Finset.sum_le_sum fun c _ => by
          rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hc c) (hf c)
    _ ≤ π * B * Fintype.card ι := by
        rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (hB _) hp).trans_eq (by ring)

namespace AuxNs2646
variable [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {hM : M.aux_sym_127 = 1} (L : AuxNs2646 M hM)

theorem aux_lem_30865 : AuxNs3394 L.dg where
  bot := by rw [← map_bot L.aux_sym_2745, L.aux_sym_6204]
  top := by rw [← TopHomClass.map_top L.aux_sym_2745, L.aux_sym_6204]
  sub x y := by simpa using L.drop x y ∅
  aux_sym_2982 := L.aux_sym_10317

theorem aux_eq_lem_16295 (s : K) : L.ev s ⊥ = ⊥ := by
  rw [← map_bot L.aux_sym_2745, L.fld_2068]

def aux_sym_7170 (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem aux_le_lem_10118 (s : K) (x y : L.S) : 0 ≤ L.aux_sym_7170 s x y := by
  rw [aux_sym_7170, sub_nonneg, ← L.aux_sym_4922 s (x ⊓ y)]
  exact AuxStruct315.aux_sym_5520 (le_inf ((L.ev s).monotone inf_le_left) ((L.ev s).monotone inf_le_right))

variable {L} in
theorem aux_ne_lem_173 {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) :
    L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ := by
  have h := L.drop x y ∅
  rw [Finset.sum_empty, add_zero] at h
  exact ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) h)

variable {L} in
theorem sum_le_of_finset_lem_36 {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, L.aux_sym_7170 s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := aux_ne_lem_173 hx hy
  have h : L.dg (x ⊔ y) + L.dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (L.aux_sym_7170 s x y) ≤ L.dg x + L.dg y :=
    L.drop x y T
  rw [← ENNReal.toReal_le_toReal (by simp [*]) (by simp [*]),
    ENNReal.toReal_add (by simp [*]) (by simp),
    ENNReal.toReal_add h₁ h₂, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hx hy] at h
  simp only [ENNReal.toReal_ofReal (L.aux_le_lem_10118 _ x y)] at h
  linarith

section AuxNs1675
variable {L} {ξ : aux_sym_6440 L.S} {R : ℝ}

theorem aux_ne_lem_215 (h : L.integralEnnrealNnrealDef ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top ((aux_lem_30865 L).measurable_lem_62 ξ) h).mono fun _ h => h.ne

theorem integrable_lem_21 (h : L.integralEnnrealNnrealDef ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top ((aux_lem_30865 L).measurable_lem_62 ξ).aemeasurable h

private theorem aux_subset_lem_6 (hξ : aux_sym_740 ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp [hξ.aux_lem_27591 h, (aux_lem_30865 L).top]
  · simp [hξ.2 a h, (aux_lem_30865 L).bot]

theorem integral_eq_lem_31 (hξ : aux_sym_740 ξ R) (h : L.integralEnnrealNnrealDef ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.integralEnnrealNnrealDef ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (aux_subset_lem_6 hξ), integralEnnrealNnrealDef,
    integral_toReal ((aux_lem_30865 L).measurable_lem_62 ξ).aemeasurable
      ((aux_ne_lem_215 h).mono fun _ h => h.lt_top)]

theorem ne_of_measure_lem (hξ : aux_sym_740 ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) :
    L.integralEnnrealNnrealDef ξ ≠ ∞ := by
  have e : L.integralEnnrealNnrealDef ξ = ∫⁻ a, ENNReal.ofReal (L.dg (ξ.step a)).toReal :=
    lintegral_congr fun a => (ENNReal.ofReal_toReal (fin a)).symm
  rw [e]; exact ((integrableOn_iff_integrable_of_support_subset (aux_subset_lem_6 hξ)).1
    int.1).lintegral_lt_top.ne

theorem le_of_nnreal_lem_79 (A : ℝ≥0) (ξ : aux_sym_6440 L.S) : L.integralEnnrealNnrealDef (ξ.aux_decl_133 A) ≤ L.integralEnnrealNnrealDef ξ :=
  lintegral_mono fun a => by
    rw [aux_sym_7525]
    split_ifs <;> simp [(aux_lem_30865 L).top, (aux_lem_30865 L).bot]

end AuxNs1675

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def aux_sym_5829 (x : L.S) : ℝ := 𝔼 i, aux_sym_6129 (z i) (aux_sym_294 (L.ev (ν i) x))

def auxDef_6505 (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.aux_sym_5829 ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem aux_lem_26810 (hR : 0 ≤ R) (hz : ∀ i, aux_sym_740 (z i) R) : AuxNs5475 R (L.aux_sym_5829 ν z) where
  bot := by
    have h0 : ∀ i, aux_sym_6129 (z i) (aux_sym_294 (⊥ : M.Sub Unit)) = 0 := fun i => ((hz i).aux_sym_700 hR).bot
    simp [aux_sym_5829, L.aux_eq_lem_16295, h0]
  abs_le {V W} h := by
    have b : ∀ i, |aux_sym_6129 (z i) (aux_sym_294 (L.ev (ν i) W)) - aux_sym_6129 (z i) (aux_sym_294 (L.ev (ν i) V))| ≤
        R * (val W - val V) := fun i => by
      simpa only [L.aux_sym_4922] using ((hz i).aux_sym_700 hR).abs_le ((L.ev (ν i)).monotone h)
    rw [aux_sym_5829, aux_sym_5829, ← Finset.expect_sub_distrib, abs_le]
    constructor
    · simpa using Finset.expect_le_expect (s := Finset.univ) fun i _ => (abs_le.1 (b i)).1
    · simpa using Finset.expect_le_expect (s := Finset.univ) fun i _ => (abs_le.1 (b i)).2

private theorem aux_le_lem_8772 {y : M.F} (hR : 0 ≤ R) (hy : aux_sym_740 y R) (s : K) (x x' : L.S) :
    aux_sym_6129 y (aux_sym_294 (L.ev s x)) + aux_sym_6129 y (aux_sym_294 (L.ev s x')) ≤
      aux_sym_6129 y (aux_sym_294 (L.ev s (x ⊔ x'))) + aux_sym_6129 y (aux_sym_294 (L.ev s (x ⊓ x'))) + 2 * R * L.aux_sym_7170 s x x' := by
  set a := L.ev s x
  set b := L.ev s x'
  have hi := fun V => measure_lem_11 y V (-R) R
  have hs := intervalIntegral.integral_mono_on (by linarith : -R ≤ R) ((hi a).add (hi b))
    ((hi (a ⊔ b)).add (hi (a ⊓ b))) fun c _ => aux_le_lem_10552 (y.step c) a b
  rw [intervalIntegral.integral_add (hi a) (hi b),
    intervalIntegral.integral_add (hi _) (hi _)] at hs
  have hm : aux_sym_6129 y (aux_sym_294 a) + aux_sym_6129 y (aux_sym_294 b) ≤ aux_sym_6129 y (aux_sym_294 (a ⊔ b)) + aux_sym_6129 y (aux_sym_294 (a ⊓ b)) := by
    simp only [hy.aux_eq_lem_11018 hR]
    nlinarith [AuxStruct315.aux_sym_4634 a b]
  have h₁ := (abs_le.1 ((hy.aux_sym_700 hR).abs_le ((L.ev s).monotone.le_map_sup x x'))).1
  have h₂ := (abs_le.1 ((hy.aux_sym_700 hR).abs_le ((L.ev s).monotone.map_inf_le x x'))).2
  have e₁ : val (L.ev s (x ⊔ x')) - val (a ⊔ b) = L.aux_sym_7170 s x x' := by
    rw [aux_sym_7170, L.aux_sym_4922]
    linarith [AuxStruct315.aux_sym_4634 a b, AuxStruct315.aux_sym_4634 x x', L.aux_sym_4922 s x, L.aux_sym_4922 s x']
  have e₂ : val (a ⊓ b) - val (L.ev s (x ⊓ x')) = L.aux_sym_7170 s x x' := by rw [aux_sym_7170, L.aux_sym_4922]
  rw [e₁] at h₁
  rw [e₂] at h₂
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem aux_eq_lem_3744 {x : L.S} (h : L.dg x ≠ ∞) :
    L.auxDef_6505 ν ϑ z x = (L.aux_sym_5829 ν z x - ϑ * (L.dg x).toReal : ℝ) := by
  simp [auxDef_6505, h]

omit [Nonempty ι] in
theorem aux_eq_lem_8938 : L.auxDef_6505 ν ϑ z ⊤ = L.aux_sym_5829 ν z ⊤ := by
  simp [auxDef_6505, (aux_lem_30865 L).top]

omit [Nonempty ι] in
theorem aux_le_lem_5169 (aux_sym_4395 : 0 ≤ ϑ) (x : L.S) : L.auxDef_6505 ν ϑ z x ≤ L.aux_sym_5829 ν z x := by
  unfold auxDef_6505
  split_ifs
  · exact bot_le
  · exact EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg aux_sym_4395 ENNReal.toReal_nonneg))

private theorem aux_le_lem_1445 (hν : AuxNs96 ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ)
    (hz : ∀ i, aux_sym_740 (z i) R) (x y : L.S) :
    L.auxDef_6505 ν ϑ z x + L.auxDef_6505 ν ϑ z y ≤ L.auxDef_6505 ν ϑ z (x ⊔ y) + L.auxDef_6505 ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · simp [auxDef_6505, hx]
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · simp [auxDef_6505, hy]
  obtain ⟨h₁, h₂⟩ := aux_ne_lem_173 hx hy
  rw [L.aux_eq_lem_3744 hx, L.aux_eq_lem_3744 hy, L.aux_eq_lem_3744 h₁, L.aux_eq_lem_3744 h₂, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hl : L.aux_sym_5829 ν z x + L.aux_sym_5829 ν z y ≤
      L.aux_sym_5829 ν z (x ⊔ y) + L.aux_sym_5829 ν z (x ⊓ y) + 2 * R * 𝔼 i, L.aux_sym_7170 (ν i) x y := by
    simp only [aux_sym_5829, ← Finset.expect_add_distrib, Finset.mul_expect]
    exact Finset.expect_le_expect fun i _ => L.aux_le_lem_8772 hR (hz i) (ν i) x y
  have hD := hν.le_of_finset_sum_lem (f := fun s => L.aux_sym_7170 s x y) (L.aux_le_lem_10118 · x y) (sum_le_of_finset_lem_36 hx hy)
  have h0 := sum_le_of_finset_lem_36 hx hy ∅
  rw [Finset.sum_empty] at h0
  nlinarith [mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 2 * R),
    mul_le_mul_of_nonneg_right hπ h0]

private theorem aux_lem_6155 (aux_sym_4395 : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, aux_sym_740 (z i) R) :
    @UpperSemicontinuous L.S _ (AuxStruct315.distDef_2 (L := L.S)).toUniformSpace.toTopologicalSpace _
      (L.auxDef_6505 ν ϑ z) := by
  let _ := AuxStruct315.distDef_2 (L := L.S)
  have e : L.auxDef_6505 ν ϑ z =
      fun x => ⨅ N : ℕ, ((L.aux_sym_5829 ν z x - ϑ * (ennrealNnrealIInfDef_2 L.dg N x).toReal : ℝ) : EReal) := by
    funext x
    refine le_antisymm (le_iInf fun N => by
      unfold auxDef_6505
      split_ifs with h
      exacts [bot_le, EReal.coe_le_coe_iff.2 (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono h (le_of_ennreal_nnreal_lem_3 _ N x)) aux_sym_4395.le) _)])
      (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
    obtain ⟨t, ht, htc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (L.aux_sym_5829 ν z x - t) / ϑ < (ennrealNnrealIInfDef_2 L.dg N x).toReal := by
      rcases lt_or_ge ((L.aux_sym_5829 ν z x - t) / ϑ) 0 with hs | hs
      · exact ⟨0, hs.trans_le ENNReal.toReal_nonneg⟩
      have : ENNReal.ofReal ((L.aux_sym_5829 ν z x - t) / ϑ) < L.dg x := by
        rcases eq_or_ne (L.dg x) ∞ with h | h
        · rw [h]; exact ENNReal.ofReal_lt_top
        rw [L.aux_eq_lem_3744 h, EReal.coe_lt_coe_iff] at ht
        rw [ENNReal.ofReal_lt_iff_lt_toReal hs h, div_lt_iff₀ aux_sym_4395]
        linarith
      rw [← (aux_lem_30865 L).i_sup_eq_lem_23 x, lt_iSup_iff] at this
      obtain ⟨N, hN⟩ := this
      exact ⟨N, (ENNReal.ofReal_lt_iff_lt_toReal hs ((aux_lem_30865 L).aux_ne_lem_29 N x)).1 hN⟩
    rw [div_lt_iff₀ aux_sym_4395] at hN
    exact (iInf_le _ N).trans (le_trans (EReal.coe_le_coe_iff.2 (by linarith)) htc.le)
  rw [e]
  refine upperSemicontinuous_iInf fun N => (continuous_coe_real_ereal.comp ?_).upperSemicontinuous
  refine LipschitzWith.continuous (K := ⟨R + ϑ * N, add_nonneg hR (mul_nonneg aux_sym_4395.le N.cast_nonneg)⟩)
    (LipschitzWith.of_dist_le_mul fun x y => ?_)
  have a := (L.aux_lem_26810 ν hR hz).aux_le_lem_2978 x y
  have b := ((aux_lem_30865 L).aux_lem_17774 N).aux_sym_10973 x y
  have c := ((aux_lem_30865 L).aux_lem_17774 N).aux_sym_10973 y x
  rw [aux_eq_lem_10867] at c
  change |_ - _| ≤ (R + ϑ * N) * aux_decl_247 x y
  rw [abs_le] at a ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left b aux_sym_4395.le, mul_le_mul_of_nonneg_left c aux_sym_4395.le]

private theorem sum_le_of_nnreal_finset_lem {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal}
    {g : κ → ℝ} (h : ∀ i, d i ≤ g i) :
    ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem aux_le_lem_10468 (hν : AuxNs96 ν π) (aux_sym_4395 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ)
    (hz : ∀ i, aux_sym_740 (z i) R) :
    ∃ h : aux_sym_6440 L.S, aux_sym_740 h R ∧
      (∀ x, L.dg x ≠ ∞ → L.aux_sym_5829 ν z x - ϑ * (L.dg x).toReal ≤ aux_sym_6129 (aux_sym_294 x) h) ∧
      ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.aux_sym_5829 ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = aux_sym_6129 (aux_sym_294 (h.step a)) h := by
  have hg := L.aux_lem_26810 ν hR hz
  have hb : L.auxDef_6505 ν ϑ z ⊥ = 0 := by simp [auxDef_6505, (aux_lem_30865 L).bot, hg.bot]
  obtain ⟨h, hle, heq⟩ := aux_lem_12197 (L.auxDef_6505 ν ϑ z) hb (by rw [L.aux_eq_lem_8938]; exact EReal.coe_ne_bot _)
    (fun a => ne_top_of_le_ne_top (EReal.coe_ne_top _) (L.aux_le_lem_5169 aux_sym_4395.le a))
    (L.aux_le_lem_1445 hν hR hπ hz) (L.aux_lem_6155 aux_sym_4395 hR hz) (3 * R) fun n S w c x hS hx => by
      refine (EReal.sub_le_sub (sum_le_of_nnreal_finset_lem _ w fun i => L.aux_le_lem_5169 aux_sym_4395.le (S i))
        le_rfl).trans ?_
      rw [L.aux_eq_lem_8938, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hg.bound hR L.fld_826 hS w c x hx
  refine ⟨h, hg.aux_lem_16079 ?_ fun a => ?_, fun x hx => ?_, fun a => ?_⟩
  · simpa [L.aux_eq_lem_8938] using hle ⊤
  · exact EReal.coe_le_coe_iff.1 ((heq a).symm.le.trans (L.aux_le_lem_5169 aux_sym_4395.le _))
  · exact EReal.coe_le_coe_iff.1 ((L.aux_eq_lem_3744 hx).symm.trans_le (hle x))
  · have hd : L.dg (h.step a) ≠ ∞ := fun hd => by simpa [auxDef_6505, hd] using heq a
    exact ⟨hd, EReal.coe_eq_coe_iff.1 ((L.aux_eq_lem_3744  hd).symm.trans (heq a))⟩

end AuxNs2646

end aux_sym_4249.aux_sym_1256
