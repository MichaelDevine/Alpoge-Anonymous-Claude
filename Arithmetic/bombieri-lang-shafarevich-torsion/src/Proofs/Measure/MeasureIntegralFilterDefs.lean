module

public import Proofs.Measure.MeasureIntegralTendstoEq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 aux_sym_6440 AuxStruct315

variable {L : Type*} [aux_sym_7861 L]

structure AuxNs5475 (R : ℝ) (g : L → ℝ) : Prop where
  bot : g ⊥ = 0
  abs_le : ∀ {V W}, V ≤ W → |g W - g V| ≤ R * (val W - val V)

theorem aux_sym_740.aux_sym_700 {z : aux_sym_6440 L} {R : ℝ} (hz : aux_sym_740 z R) (hR : 0 ≤ R) : AuxNs5475 R fun V => aux_sym_6129 z (aux_sym_294 V) where
  bot := by simp [hz.aux_eq_lem_11018 hR, aux_sym_7861.val_bot]
  abs_le {V W} h := by
    have hR' : -R ≤ R := by linarith
    have hi := (measure_lem_11 z W (-R) R).sub (measure_lem_11 z V (-R) R)
    have h₁ : 0 ≤ ∫ a in -R..R, (val (z.step a ⊓ W) - val (z.step a ⊓ V)) :=
      intervalIntegral.integral_nonneg hR' fun a _ => sub_nonneg.2 (AuxStruct315.aux_sym_5520 (inf_le_inf_left _ h))
    have h₂ := intervalIntegral.integral_mono_on hR' hi (intervalIntegrable_const (c := val W - val V))
      fun a _ => aux_le_lem_2061 (z.step a) h
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [intervalIntegral.integral_sub (measure_lem_11 z W _ _)
      (measure_lem_11 z V _ _)] at h₁ h₂
    rw [hz.aux_eq_lem_11018 hR, hz.aux_eq_lem_11018 hR, abs_le]
    constructor <;> linarith

namespace AuxNs5475
variable {R : ℝ} {g : L → ℝ}

theorem aux_le_lem_2978 (hg : AuxNs5475 R g) (V W : L) : |g V - g W| ≤ R * aux_decl_247 V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [aux_eq_lem_1684, _root_.abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def aux_sym_3781 (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem aux_le_lem_713 (hg : AuxNs5475 R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    aux_sym_3781 R g V S ≤ aux_sym_3781 R g V T := by
  rw [aux_sym_3781, aux_sym_3781, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).2]

private theorem aux_le_lem_7385 (hg : AuxNs5475 R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    aux_sym_3781 R g V T ≤ aux_sym_3781 R g V S := by
  rw [aux_sym_3781, aux_sym_3781, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).1]

private theorem aux_eq_zero_lem_1153 (hg : AuxNs5475 R g) (V : L) : aux_sym_3781 R g V ⊥ = 0 := by
  simp [aux_sym_3781, hg.bot, aux_sym_7861.val_bot]

private theorem sum_le_lem_221 (hg : AuxNs5475 R g) {n : ℕ} {S : Fin n → L} (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) :
    ∃ V, c * aux_sym_3781 R g V ⊤ ≤ ∑ i, w i * aux_sym_3781 R g V (S i) := by
  by_cases h : ∃ k, (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)
  · obtain ⟨k, hk, aux_sym_2099⟩ := (wellFounded_lt (α := Fin n)).has_min {k | (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)} h
    have low : ∑ i ∈ Finset.Iio k, (w i : ℝ) ≤ c := by
      rcases (Finset.Iio k).eq_empty_or_nonempty with e | ne
      · simp [e]
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id ne
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_Iic.2 (hmax i hi))
          fun i _ _ => (w i).coe_nonneg) (le_of_not_ge fun hc => aux_sym_2099 m hc (Finset.mem_Iio.1 hm))
    have nonneg : ∀ i, k ≤ i → 0 ≤ aux_sym_3781 R g (S k) (S i) := fun i hi =>
      (hg.aux_eq_zero_lem_1153 (S k)).ge.trans (hg.aux_le_lem_713 bot_le (hS hi))
    have top_le : ∀ i, i ≤ k → aux_sym_3781 R g (S k) ⊤ ≤ aux_sym_3781 R g (S k) (S i) := fun i hi =>
      hg.aux_le_lem_7385 le_top (hS hi)
    rw [mem_ofPred_eq, ← Finset.Iio_insert, Finset.sum_insert (by simp)] at hk
    refine ⟨S k, le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.Iic k))
      fun i _ hi => mul_nonneg (w i).coe_nonneg (nonneg i (le_of_not_ge (by simpa using hi))))⟩
    have h₁ : (∑ i ∈ Finset.Iio k, (w i : ℝ)) * aux_sym_3781 R g (S k) ⊤ ≤
        ∑ i ∈ Finset.Iio k, w i * aux_sym_3781 R g (S k) (S i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (top_le i (Finset.mem_Iio.1 hi).le) (w i).coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (top_le k le_rfl) (sub_nonneg.2 low)
    have h₃ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.2 hk) (nonneg k le_rfl)
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
    linarith
  · have hsum : ∑ i, (w i : ℝ) ≤ c := by
      rcases n with _ | n
      · simp
      · simpa using le_of_not_ge fun hc => h ⟨⊤, hc⟩
    have nonpos : aux_sym_3781 R g ⊥ ⊤ ≤ 0 := (hg.aux_le_lem_7385 le_top le_rfl).trans (hg.aux_eq_zero_lem_1153 ⊥).le
    refine ⟨⊥, (mul_le_mul_of_nonpos_right hsum nonpos).trans ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg.aux_le_lem_7385 le_top bot_le) (w i).coe_nonneg

theorem bound (hg : AuxNs5475 R g) (hR : 0 ≤ R) (hm : aux_sym_127 L = 1) {n : ℕ} {S : Fin n → L} (hS : Antitone S)
    (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : aux_sym_6440 L) (hx : ∀ z, aux_sym_6129 z x = ∑ i, w i * aux_sym_6129 z (aux_sym_294 (S i)) - c * z.aux_sym_181) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * aux_sym_2804 x := by
  obtain ⟨V, hV⟩ := hg.sum_le_lem_221 hS w c
  have aux_sym_2926 : ∀ U : L, |aux_sym_6129 (aux_sym_294 U) x| ≤ aux_sym_2804 x := fun U => by
    refine (aux_le_lem_2748 _ _).trans (mul_le_of_le_one_left (aux_sym_6881 x) ?_)
    rw [← sq_le_one_iff₀ (aux_sym_6881 _), aux_eq_lem_10643, ← hm]
    exact aux_sym_630 U
  have h₁ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (aux_sym_2926 V)).2 hR
  have h₂ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (aux_sym_2926 ⊤)).1 hR
  simp only [hx, aux_eq_lem_4130, aux_eq_lem_8348, top_inf_eq, mul_sub, Finset.mul_sum] at h₁ h₂
  simp only [aux_sym_3781, inf_top_eq, mul_sub, Finset.sum_sub_distrib] at hV
  have e₁ : ∑ i, (w i : ℝ) * (2 * R * val (V ⊓ S i)) = 2 * ∑ i, R * (w i * val (V ⊓ S i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e₂ : ∑ i, (w i : ℝ) * (R * val (S i)) = ∑ i, R * (w i * val (S i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem aux_lem_16079 (hg : AuxNs5475 R g) {h : aux_sym_6440 L} (htop : g ⊤ ≤ aux_sym_6129 (aux_sym_294 ⊤) h)
    (aux_sym_5024 : ∀ a, aux_sym_6129 (aux_sym_294 (h.step a)) h ≤ g (h.step a)) : aux_sym_740 h R := by
  refine ⟨?_, fun a ha => aux_sym_7861.aux_eq_lem_8696 ?_⟩
  · rw [h.left, eq_top_iff]
    refine le_iInf₂ fun a ha => (aux_sym_7861.aux_eq_lem_4176 ?_).ge
    have h₁ := aux_le_lem_6482 h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step a ≤ ⊤))).1
    have h₃ : 0 ≤ (a + R) * (aux_sym_127 L - val (h.step a)) := by
      rw [aux_sym_127] at *
      linarith [aux_sym_5024 a]
    exact sub_nonpos.1 (nonpos_of_mul_nonneg_right h₃ (by linarith [mem_Iio.1 ha]))
  · have h₁ := aux_le_lem_3973 h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, aux_sym_7861.val_bot] at h₂
    have h₃ : (a - R) * val (h.step a) ≤ 0 := by linarith [aux_sym_5024 a]
    exact nonpos_of_mul_nonpos_right h₃ (sub_pos.2 ha)

end AuxNs5475

end aux_sym_4249.aux_sym_1256
