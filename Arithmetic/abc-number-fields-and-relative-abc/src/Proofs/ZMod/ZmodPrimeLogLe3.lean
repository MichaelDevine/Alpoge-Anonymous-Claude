import Proofs.Metric.ZmodPrimeDist21
import Proofs.Measure.MeasurableZmodPrimeExists4
import Proofs.ZMod.AlgHomZmodPrime
import Proofs.Measure.MeasurableMeasureLinIndepNe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs765

theorem aux_le_lem_10325 {η η' l ρ μ : ℝ} (hl : 0 ≤ l) (hρ : 1 ≤ ρ) (hη : η = η' + 2 / ρ)
    (hμ : μ ∈ aux_sym_3054 η' l) :
    l ≤ ρ * (aux_sym_18 η l μ : ℝ) := by
  obtain ⟨h₁, h₂⟩ := hμ
  have ρ₀ : 0 < ρ := by linarith
  have key : l / ρ ≤ min (aux_sym_231 η l - μ) (2 * μ - 2 * lo η l) := by
    simp only [lo, aux_sym_231] at h₁ h₂ ⊢
    subst hη
    have e₁ : l * (1 + (η' + 2 / ρ) / 2) = l * (1 + η' / 2) + l / ρ := by ring
    have e₂ : l * (1 - (η' + 2 / ρ) / 4) = l * (1 - η' / 4) - l / ρ / 2 := by ring
    rw [e₁, e₂]
    exact le_min (by linarith) (by linarith)
  rw [aux_sym_18, Real.coe_toNNReal _ ((div_nonneg hl ρ₀.le).trans key)]
  calc l = ρ * (l / ρ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key ρ₀.le

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense]

theorem aux_sym_9458 {m n : ℕ} {x : aux_sym_6687 W m} (hx : AuxStruct273 x) (hle : Le x (aux_sym_9505 W)) {E : aux_sym_1797 → ZMod (p ^ m)}
    (hE : AuxNs2909 E)
    (hm : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (hn : n * Real.log p ≤ t ^ 2) : aux_sym_2804 (x E) ≤ t := by
  refine (log_card_le_lem_110 hx hle hE).trans ?_
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have : (m : ℝ) * Real.log p ≤ t ^ 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) lp).trans hn
  exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq ht)

end AuxNs765
open AuxNs765

theorem aux_lem_27221 : AuxNs765 := by
  intro p _ _ W _ n j l ρ t J η η' D L hN hη aux_sym_600 hρ he hj
  have hp := hN.aux_sym_650
  obtain ⟨O, hG', -, -⟩ := L.step j
  have hG := L.good j
  have hx₀ : O.Lift (l : ℝ).toNNReal ((aux_sym_3054 η' l).indicator fun _ => (l : ℝ).toNNReal)
      fun E => (l : ℝ).toNNReal • L.G (j + 1) E := by
    have := hG'.smul aux_sym_600 hG (l : ℝ).toNNReal
    convert this using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ aux_sym_3054 η' l <;> simp [aux_sym_6937, hμ]
  obtain ⟨q, hq, h_step_26491⟩ := zmod_indicator_exists_of_measurable_lem (S := aux_sym_3054 η' l) O aux_sym_600 hG hη (by exact measurableSet_Ioo) hx₀
  have hx : O.Lift l ((aux_sym_3054 η' l).indicator fun _ => l) fun E => l • L.G (j + 1) E := by
    simpa only [Real.toNNReal_coe] using hx₀
  simp only [Real.toNNReal_coe] at h_step_26491
  have h_step_39170 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : 0 ≤ t := by linarith [hN.aux_sym_6188.2.1]
  have mono : Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E := by
    refine hx.mono aux_sym_600 hG (hq.smul aux_sym_600 hG ρ) ?_ fun μ _ => ?_
    · have e0 := hη.aux_sym_5940
      have hi₀ : 0 ≤ aux_sym_231 η l := by rw [aux_sym_231]; nlinarith [l.2]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, aux_sym_5292, Real.coe_toNNReal _ hi₀]
      have a : (l : ℝ) ≤ aux_sym_231 η l := by rw [aux_sym_231]; nlinarith [l.2]
      nlinarith
    · by_cases hμ : μ ∈ aux_sym_3054 η' l
      · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul]
        rw [← NNReal.coe_le_coe, NNReal.coe_mul]
        exact aux_le_lem_10325 l.2 h_step_39170 he hμ
      · simp [Set.indicator_of_notMem hμ]
  have up := hG.zmod_lt_lem_8 aux_sym_600 j.le_succ
  have hl := O.of_nnreal_lem_43 aux_sym_600 hG l
  have hy := O.of_nnreal_lem_43 aux_sym_600 hG (aux_sym_11024 η l)
  refine ⟨q, ⟨⟨hG'.aux_sym_2841, hG.aux_sym_2841, hq.aux_sym_2841⟩, ⟨by simpa using hG'.le, hG.aux_sym_10656 aux_sym_600, hq.le⟩, ?_⟩, mono⟩
  intro Δ A₁ A₂ Z c hA hi hc
  obtain ⟨-, h_step_49254, -⟩ := aux_sym_3104.1 hA
  have shift : aux_sym_5838.AuxNs2008 (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hx.shift aux_sym_600 hG le_rfl hL
  have h_step_12281 : aux_sym_5838.AuxNs2008 q (fun E => aux_sym_11024 η l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hq.shift aux_sym_600 hG le_rfl hL
  have label : ∀ v, aux_sym_5829 (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) A₁ A₂
      (aux_sym_5838.aux_sym_118 p (aux_sym_1186 v)) = l • L.G (j + 1) (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l • (L.G j).up (j + 1) A₂ :=
    fun v => shift.eq_of_zmod_lem_144 hA _
  have aux_sym_843 : aux_sym_5838.aux_sym_118 p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [aux_sym_5838.aux_sym_118]
  have hu := aux_sym_5838.eq_of_zmod_lem_11 label 6
  have ext := (aux_sym_5838.aux_injective_lem_112 (aux_sym_5838.zmod_injective_lem_8 hp)).extend_apply c fun _ => 0
  have add : aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ))
      (fun v => (l • L.G (j + 1) (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ⊞₂ c v) 6 =
      aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) (fun v =>
          l • L.G (j + 1) (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6 ⊞₂
        aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) c 6 := by
    rw [aux_sym_5838.eq_of_zmod_lem_11 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v),
        aux_sym_5838.eq_of_zmod_lem_11 ext]
    refine (hx.of_zmod_lem_119 aux_sym_600 hG hA _ hi _ (fun v aux_sym_6589 => ?_) _).trans
        (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, aux_sym_5838.aux_sym_118 p (aux_sym_1186 i) = v := by simpa [aux_sym_5838.aux_decl_114] using aux_sym_6589
    exact (ext i).symm ▸ hc i
  set U := aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ))
    (fun v => l • L.G (j + 1) (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6
  have h_step_37041 : aux_sym_23 W (nnrealDef_214 η l) U = q (aux_decl_292 A₁ A₂ 6) ⊞₂ aux_sym_11024 η l • (L.G j).up (j + 1) A₂ := by
    have aux_sym_10106 : aux_sym_23 W (nnrealDef_214 η l) (aux_sym_312 p (aux_sym_1150 p) (aux_sym_5829 (fun E => l • L.G (j + 1) E)
        (fun E => l • (L.G j).up (j + 1) E) A₁ A₂) ((6 : ZMod p) : OnePoint (ZMod p))) =
        aux_sym_5829 q (fun E => aux_sym_11024 η l • (L.G j).up (j + 1) E) A₁ A₂ ((6 : ZMod p) : OnePoint (ZMod p)) :=
                h_step_26491 A₁ A₂ hA
    rw [← aux_sym_843, ← aux_sym_5838.aux_eq_lem_3067, ← hu, h_step_12281.eq_of_zmod_lem_144 hA] at aux_sym_10106
    exact aux_sym_10106
  obtain ⟨h_step_54936, -, iL⟩ := aux_sym_3104.1 (aux_lem_31063 hA 6)
  have aux_sym_8639 : AuxNs3846 (aux_sym_23 W (nnrealDef_214 η l) U) := h_step_37041 ▸
    (aux_eq_lem_716 iL (hq.aux_sym_2841.aux_sym_3123 _ h_step_54936) (hq.aux_sym_2841.eqv.aux_sym_35 h_step_54936) (hy.aux_sym_2841.eqv.aux_sym_35 h_step_49254)).2 (hy.aux_sym_2841.aux_sym_3123 _ h_step_49254)
  have aux_sym_6170 : AuxNs3846 U := by
    have := (hx.nnreal_card_lem_3 aux_sym_600 hG hA (aux_sym_1150 p) (AuxNs2796.card_eq_lem_58 aux_sym_600).ge
        (AuxNs2796.zmod_lem_42 aux_sym_600)).2 0
    rw [hu, aux_sym_5838.aux_eq_lem_3067, aux_sym_843]
    simpa using this
  have aux_sym_6232 : ∀ v : Fin 3, aux_sym_34 (aux_sym_352 A₁ A₂)
      (l • L.G (j + 1) (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) :=
    fun v => aux_sym_459 ((hx.aux_sym_2841.eqv.aux_sym_35 (aux_sym_3104.1 (aux_lem_31063 hA _)).1).mono
      (aux_lem_12929 (AuxNs1721.aux_sym_10186 _ _) (AuxNs1721.aux_sym_2975 _ _) _))
      ((hl.aux_sym_2841.eqv.aux_sym_35 h_step_49254).mono (AuxNs1721.aux_sym_2975 _ _))
  have box := dist_le_of_nnreal_lem_48 hA hi (of_zmod_lem_33 (zmod_injective_lem hp) aux_sym_6232 6) (of_zmod_lem_33 (zmod_injective_lem hp) hc 6) (nnrealDef_214 η l) aux_sym_6170 aux_sym_8639
  dsimp only [nnrealDef_28]
  rw [add, ← h_step_37041]
  refine box.trans (mul_le_mul_of_nonneg_right ?_ (aux_sym_6881 _))
  have lt : ∀ v : Fin 3, aux_sym_2804 (l • L.G (j + 1) (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ≤
      2 * l * t := by
    intro v
    have a := aux_sym_9458 hG'.aux_sym_2841 (by simpa using hG'.le)
        (aux_sym_3104.1 (aux_lem_31063 hA (aux_sym_1186 v))).1 hj ht hN.aux_sym_6188.1
    have b := aux_sym_9458 up.1 up.2.2.1 h_step_49254 hj ht hN.aux_sym_6188.1
    refine (aux_le_lem_3726 _ _).trans ?_
    rw [aux_eq_lem_14871, aux_eq_lem_14871]
    nlinarith [l.2]
  have h_step_13893 : aux_sym_2804 U ≤ 6 * l * t := by
    refine (sum_le_lem_52 p (zmod_injective_lem hp) _ 6).trans ?_
    refine (Finset.sum_le_sum fun v _ => lt v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have hH : √(H (aux_sym_352 A₁ A₂)) ≤ 3 / 2 * t := by
    rw [hA.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hj' : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    have : ((j + 1 : ℕ) : ℝ) * Real.log p ≤ t ^ 2 :=
        (mul_le_mul_of_nonneg_right hj' lp).trans hN.aux_sym_6188.1
    refine (Real.sqrt_le_sqrt (by nlinarith : _ ≤ (3 / 2 * t) ^ 2)).trans_eq
        (Real.sqrt_sq (by positivity))
  have hθ : (nnrealDef_214 η l : ℝ) ≤ 2 * l := by exact_mod_cast hN.le.1
  have h_step_24232 := mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  nlinarith
