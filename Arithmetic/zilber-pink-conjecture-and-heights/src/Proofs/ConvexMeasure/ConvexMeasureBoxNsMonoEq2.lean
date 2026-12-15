module

public import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208Part3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part6
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part3
public import Proofs.ConvexMeasure.Chain2ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.Chain2ConvexMeasure1676
public import Proofs.ConvexMeasure.Chain2PrimeCardPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEventuallyPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.ConvexMeasureBoxNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

section WittSubspaceNs138
variable [K : ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}

theorem mono_eq_lem_2 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in val_eq_lem_8,
    (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [convex_measure_lt_lem_288, convex_measure_le_lem_2518] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem ConvexMeasureNs1472.mono {j a a' c c' : ℕ} (h : ConvexMeasureNs1472 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    ConvexMeasureNs1472 d n C₀ j a' c' := by
  filter_upwards [h, mono_eq_lem_2 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem ConvexMeasureNs136.mono {C₁ : ℝ} {j a c c' : ℕ} (h : ConvexMeasureNs136 d n C₀ C₁ j a c) (hc : c ≤ c') :
    ConvexMeasureNs136 d n C₀ C₁ j a c' := by
  filter_upwards [h, mono_eq_lem_2 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

def absDef_26 : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * absDef_26 j + 1729
omit K in
theorem abs_le_lem_132 (j : ℕ) : absDef_26 j + 1729 = 1729 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [absDef_26, pow_succ]; omega

variable [AbelianHeightsNs314 (n : ℝ)] [AbelianHeightsNs314 (C₀ : ℝ)] [AbelianHeightsNs314 C]

theorem convex_measure_le_lem_872 (hA : d.IsLogLePred30 C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 3) ≤ K.al → absDef_26 j ≤ K.be → ConvexMeasureNs1472 d n C₀ j a (absDef_26 j) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => convex_measure_eq_zero_lem_510 hA a
  | succ j ih =>
    intro hj a₅ matrix_linear_ne_zero_lem_686 hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a₅ + 3) = 1755 ^ j * (1755 * a₅ + 5265) := by ring
    have low : 1755 * a₅ + 5265 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ matrix_linear_ne_zero_lem_686)
    rw [absDef_26] at hbe ⊢
    obtain ⟨a₄, e₄, h₅⟩ := zmod_exists_lem_60 hA h₀ hj a₅ (by omega)
    obtain ⟨a₃, e₃, h₄⟩ := card_prod_ne_zero_lem hA h₀ hj a₄ (by omega)
    obtain ⟨a₂, e₂, h₃⟩ := primeCardDef hA h₀ hj a₃ (by omega)
    obtain ⟨a₁, e₁, h₂⟩ := IsCoreArithmeticEqPred2 hA h₀ hj a₂ (by omega)
    have hc := ih (Nat.le_of_lt hj) a₁ ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ matrix_linear_ne_zero_lem_686)) (by omega)
    obtain ⟨c₂, f₂, k₂⟩ := h₂ (absDef_26 j) (by omega)
    obtain ⟨c₃, f₃, k₃⟩ := h₃ c₂ (by omega)
    obtain ⟨c₄, f₄, k₄⟩ := h₄ c₃ (by omega)
    obtain ⟨h_step_hyp_20200, f₅, h_le_hyp_6352⟩ := h₅ c₄ (by omega)
    exact (h_le_hyp_6352 (k₄ (k₃ (k₂ hc)) (hc.mono (by omega) (by omega)))).mono le_rfl (by omega)

theorem convex_measure_le_lem_3738 (hA : d.IsLogLePred30 C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [AbelianHeightsNs314 C₁] :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 12) ≤ K.al → absDef_26 j + 225 ≤ K.be → ConvexMeasureNs136 d n C₀ C₁ j a (absDef_26 j + 224) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => (convex_measure_eq_lem_3430 hA h₀ C₁ a).mono (Nat.zero_le _)
  | succ j ih =>
    intro hj a' matrix_linear_ne_zero_lem_686 hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a' + 12) = 1755 ^ j * (1755 * a' + 21060) := by ring
    have low : 1755 * a' + 21060 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ matrix_linear_ne_zero_lem_686)
    have hS : absDef_26 (j + 1) = 2 * absDef_26 j + 1729 := rfl
    obtain ⟨a, matrix_linear_eq_lem_13958, h⟩ := matrix_linear_eq_lem_13162 hA h₀ C₁ hj a' (by omega)
    have h₁ := convex_measure_le_lem_872 hA h₀ (j + 1) hj a ((Nat.mul_le_mul_left _ (by omega)).trans matrix_linear_ne_zero_lem_686) (by omega)
    have h₂ := ih (Nat.le_of_lt hj) a ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ matrix_linear_ne_zero_lem_686)) (by omega)
    obtain ⟨c, mvpoly_poly_eq_lem_1066, hc⟩ := h (absDef_26 (j + 1)) (by omega)
    exact mvpoly_poly_eq_lem_1066 ▸ hc h₁ (h₂.mono (by omega))

theorem convex_measure_le_lem_1092 (hA : d.IsLogLePred30 C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [AbelianHeightsNs314 C₁] (matrix_linear_ne_zero_lem_686 : 17 * 1755 ^ n ≤ K.al)
    {c : ℕ} (hc : 1729 * 2 ^ n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ j : Fin n,
    ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (z : ℝ), 10 * s.CoreArithmeticNs2686 n C₀ ≤ z → z ≤ C₁ * s.J →
      Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) 5) ((Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  refine eventually_all.2 fun j => ?_
  have h₁ : 1755 ^ ((j : ℕ) + 1) ≤ 1755 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₂ : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₃ := abs_le_lem_132 ((j : ℕ) + 1)
  exact (convex_measure_le_lem_3738 hA h₀ C₁ (j + 1) j.2 5 (by omega) (by omega)).mono (by omega)
end WittSubspaceNs138

open Classical in
def ArtinGaloisNs1272 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ConvexMeasureNs280 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ConvexMeasureNs280 (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').IsCardZmodLePred ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : towerBound → ℤ), C * t ≤ z → z ≤ C₁ * J → ConvexMeasureNs40 J z L →
        ∃ (y : A.M.F) (schemes_curves_prop_lem_1272 : Finset ℕ), A.ConvexMeasureReductionNs2 y ∧ y.integrable_integral_eq_of_tendsto_lem = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √t) * (j + 1) * lo (t⁻¹ ^ 2) l * absDef_16 (t⁻¹ ^ 2) * z +
            t ^ C ∧
          (schemes_curves_prop_lem_1272.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ schemes_curves_prop_lem_1272 → ∀ (E : towerBound → ZMod ((p : ℕ) ^ n)) (I : Finset CombinatoricsGraphNs16), MatrixLinearNs1134 E →
            ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker E) I → ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker L) I →
            convexMeasureDef_588 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.primeDef_126 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

theorem convex_measure_eq_of_log_lem_6 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {C : ℝ} (h : d.IsLogLePred30 C) {n C₀ m b c : ℕ} {C₁ J t : ℝ} (h₀ : 10 ≤ C₀)
    (mvpolyPolySumDef_62 : n ≤ m) (h_le_hyp_6068 : C₀ ≤ m) (h_le_hyp_7118 : C₁ ≤ m) (polynomialRingsDef_1172 : C ≤ m) (hb : 17 * 1755 ^ n + m + 5 ≤ b)
    (hc : 1729 * 2 ^ n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (h_step_hyp_47216 : t ^ (b * c) ≤ J) (diff_on_diff_exists_lem_8 : Real.log J ≤ t) :
    ArtinGaloisNs1272 d (fun p _ _ _ 𝒥 => CoreArithmeticPrimeNs (p := p) 𝒥) n C₀ C₁ b
      (max (b * c) (10 * ((n + 4) * C₀ + 21))) J t := by
  have two : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let K : ConvexMeasureSitesNs := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : AbelianHeightsNs314 (n : ℝ) := ⟨Nat.cast_le.2 mvpolyPolySumDef_62⟩
  have : AbelianHeightsNs314 (C₀ : ℝ) := ⟨Nat.cast_le.2 h_le_hyp_6068⟩
  have : AbelianHeightsNs314 C₁ := ⟨h_le_hyp_7118⟩
  have : AbelianHeightsNs314 C := ⟨polynomialRingsDef_1172⟩
  have all := convex_measure_le_lem_1798.1 ((convex_measure_le_lem_1092 (n := n) h h₀ C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((convex_measure_le_lem_2348 n (C₀ := C₀) (by omega)).and (convex_measure_le_lem_2518.and (convex_measure_le_lem_3066 2 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))))))
  have computable_eq_lem_80 : (7 : ℝ) ≤ t := (convex_measure_le_lem_308 (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have matrix_eq_zero_lem_168 : (7 : ℝ) ≤ J :=
    computable_eq_lem_80.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans h_step_hyp_47216)
  have ok : ∀ l : ℝ, t ^ b / 2 ≤ l → l ≤ t ^ b → ConvexMeasureSitesNs.ConvexMeasureSitesNs2 ⟨J, l⟩ := fun l hl hl' => by
    have deriv_coeff_nat_deg_le_lem_6 : t ^ (b - 1) ≤ l :=
      calc t ^ (b - 1) = t ^ (b - 1) * 2 / 2 := by ring
        _ ≤ t ^ (b - 1) * t / 2 := by gcongr; linarith
        _ = t ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, deriv_coeff_nat_deg_le_lem_6, ?_, diff_on_diff_exists_lem_8⟩
    calc l ^ c ≤ (t ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) deriv_coeff_nat_deg_le_lem_6) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT h_step_hyp_47216 computable_eq_lem_80
  have e_t : ∀ s : Sc, coeff_abs_eq_zero_lem s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have val_fld_128 : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    core_arithmetic_eq_lem_12324 (p := p) (A.res p) n _ Λ hη val_fld_128 (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (matrix_eq_zero_lem_168.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.CoreArithmeticNs2686 ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, schemes_curves_prop_lem_1272, h_step_hyp_23802, h_step_hyp_58940⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, schemes_curves_prop_lem_1272, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, h_step_hyp_23802, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108, Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred, e_t]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_lin_indep_not_hyp : DependsOn (fun ω => E ω ≠ matrixLinearDef_666 _ L ω) (I : Set CombinatoricsGraphNs16) := fun ω ω' hω => by
      simp only [matrixLinearDef_666, convex_measure_iff_lem_274.2 hI hω, convex_measure_iff_lem_274.2 hI' hω]
    have := h_step_hyp_58940 ⟨p, h₁, h₂⟩ hp E ⟨hE, (abs_eq_lem_698 h_lin_indep_not_hyp).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504, e_t]; linarith)

end Arithmetic2.ConvexMeasureBoxNs
