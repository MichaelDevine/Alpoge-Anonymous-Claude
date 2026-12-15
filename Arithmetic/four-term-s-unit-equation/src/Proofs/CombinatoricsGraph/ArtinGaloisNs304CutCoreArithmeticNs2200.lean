import Proofs.CoreArithmetic.ArtinGaloisNs304ConvexMeasureNs1206

noncomputable section

namespace Arithmetic2.ArtinGaloisNs304

open Arithmetic2.CoreArithmeticNs2070
open Classical

namespace CombinatoricsGraphNs606

def CoreArithmeticNs2200 {F : Type} [Field F] (T : Set F) (w w' : Valuation F Γ) : Prop :=
  ∃ len : ℝ, 0 < len ∧ ∀ g ∈ T, IsPolynomialRingsIffPred48 (w' g) = -IsPolynomialRingsIffPred48 (w g) ∧ matrixLinearDef_900 (w' g) = matrixLinearDef_900 (w g) - len * IsPolynomialRingsIffPred48 (w g) ∧
    (w g ≤ 1 ↔ w' g ≤ 1)

theorem combinatorics_graph_prop_lem_1062 {F : Type} [Field F] {T : Set F} {w w' : Valuation F Γ} (h : CoreArithmeticNs2200 T w w') :
    CoreArithmeticNs2200 T w' w := by
  obtain ⟨len, hl, h⟩ := h
  refine ⟨len, hl, fun g hg => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h g hg
  refine ⟨by rw [h1]; ring, ?_, h3.symm⟩
  rw [h2, h1]
  push_cast
  ring

structure ArtinGaloisNs1844 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (base : Set F) (T : A.I × PadicAlgCl p → Set F) (j : A.I) where
  V : Type
  finite : Finite V
  S : V → CoreArithmeticNs212 p (PadicAlgCl p) F D
  src : (Σ x, (S x).Dir) → A.I × PadicAlgCl p
  convex_measure_eq_lem_4730 : ∀ e, A.ConvexMeasureNs108 (src e) ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (A.H (src e).1).δ (src e).2 ∧
    A.drop (src e) ((S e.1).w e.2) ≤ 1
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  edge : ∀ e e', Edge e e' → src e = src e' ∧ CoreArithmeticNs2200 (T (src e)) ((S e.1).w e.2) ((S e'.1).w e'.2)
  port : Bool → Σ x, (S x).Dir
  prop_fld_382 : ∀ b, src (port b) = (j, 0)
  link : ∀ b, (b = false → A.c j ≠ 0) → ∀ w, (A.H j).Germ b w →
    CoreArithmeticNs2200 (T (j, 0)) w ((S (port b).1).w (port b).2)
  kinds : ∀ e, (∃ e', Edge e e') ∨ (∃ b, (b = false → A.c j ≠ 0) ∧ e = port b) ∨
    A.IsFinrankNatDegLePred base (src e) ((S e.1).w e.2) ∨ A.IsCoreArithmeticExistsPred140 (T (src e)) (src e) ((S e.1).w e.2)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) (port true).1 x
  core : V → Prop
  up : ∀ x, (S x).Dir
  coreArithmeticDef_2112 : ∀ x, Bool → (S x).Dir
  height : V → ℕ
  side : ∀ e e', Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨ (core e.1 ∧ core e'.1 ∧ TensorRestricts (S e.1) e.2 ∧
      A.drop (src e) ((S e.1).w e.2) ≤ 0 ∧ ∃ b, e.2 = coreArithmeticDef_2112 e.1 b)
  prop_fld_1640 : ∀ b, (b = false → A.c j ≠ 0) →
    (¬ core (port b).1 ∧ (port b).2 = up (port b).1) ∨
    (A.c j ≠ 0 ∧ core (port b).1 ∧ TensorRestricts (S (port b).1) (port b).2 ∧
      A.drop (j, 0) ((S (port b).1).w (port b).2) ≤ 0 ∧ ∃ b', (port b).2 = coreArithmeticDef_2112 (port b).1 b')
  IsCardSumLePred6 : ∀ x, ¬ core x → A.drop (src ⟨x, up x⟩) ((S x).w (up x)) ≤ 0
  full : ∀ g ∈ base, ∀ h ∈ base, ∀ a, ArtinGaloisNs846 (A.c j) a → 0 < IsPolynomialRingsIffPred48 ((A.H j).u a (g / h)) →
    ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ a, ArtinGaloisNs846 (A.c j) a → (∃ g ∈ base, IsPolynomialRingsIffPred48 ((A.H j).u a g) ≠ 0) →
    ∃ e, src e = (j, a) ∧ A.IsCoreArithmeticExistsPred140 (T (j, a)) (j, a) ((S e.1).w e.2)

section Cut
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D) (j : A.I)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def CombinatoricsGraphNs12 (c a ρ : K) (o : Bool) : Prop := (ArtinGaloisNs846 c a ∨ a = 0) ∧ ρ ≠ 0 ∧
  if o then ‖ρ‖ < 1 ∧ ‖c‖ ≤ max ‖a‖ ‖ρ‖ else ‖ρ‖ ≤ 1 ∧ ‖c‖ < max ‖a‖ ‖ρ‖
def SchemesCurvesNs40 (a ρ : K) (o : Bool) (w : Valuation F Γ) : Prop := ∀ g, g ≠ 0 → ∃ ε > (0 : ℝ), ∀ σ, ConvexMeasureNs1540 (A.c j) a σ →
  (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) → |Real.log ‖σ‖ - Real.log ‖ρ‖| < ε →
  matrixLinearDef_900 ((A.H j).v a σ g) = matrixLinearDef_900 (w g) - IsPolynomialRingsIffPred48 (w g) * |Real.log ‖σ‖ - Real.log ‖ρ‖|

structure NormNormStruct4 (a ρ : K) (pick : K → K) where
  S : CoreArithmeticNs212 p K F D
  matrix_linear_eq_lem_3254 : S.Dir → K
  top : S.Dir
  deriv_norm_integral_le_lem_2 : K → S.Dir
  polynomial_rings_lt_lem_158 : S.polynomial_rings_lt_lem_158 = (A.H j).v a ρ
  side : ∀ d, SchemesCurvesNs40 A j (matrix_linear_eq_lem_3254 d) ρ (d = top) (S.w d) ∧ S.δ d = (A.H j).δ (matrix_linear_eq_lem_3254 d)
  prop_fld_96 : matrix_linear_eq_lem_3254 top = a
  norm_ne_fld : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → deriv_norm_integral_le_lem_2 b ≠ top ∧ matrix_linear_eq_lem_3254 (deriv_norm_integral_le_lem_2 b) = pick b
  all : ∀ d, d ≠ top → ‖matrix_linear_eq_lem_3254 d - a‖ ≤ ‖ρ‖ ∧ d = deriv_norm_integral_le_lem_2 (matrix_linear_eq_lem_3254 d)

namespace CombinatoricsGraphCutNs2

theorem artin_galois_eq_lem_10274 {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [matrixLinearDef_900, IsPolynomialRingsIffPred48]

theorem val_iff_lem {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ matrixLinearDef_900 γ < matrixLinearDef_900 γ' ∨ (matrixLinearDef_900 γ = matrixLinearDef_900 γ' ∧ IsPolynomialRingsIffPred48 γ' ≤ IsPolynomialRingsIffPred48 γ) := by
  rw [artin_galois_eq_lem_10274 h, artin_galois_eq_lem_10274 h', WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  simp only [toAdd_ofAdd, Prod.Lex.toLex_le_toLex, neg_le_neg_iff]
  simp [matrixLinearDef_900, IsPolynomialRingsIffPred48]

theorem artin_galois_le_lem_1172 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) : matrixLinearDef_900 (γ * γ') = matrixLinearDef_900 γ + matrixLinearDef_900 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rfl

theorem matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 (1 : Γ) = 0 := by
  simp only [matrixLinearDef_900, one_ne_zero, ↓reduceDIte]
  rfl

theorem norm_eventually_lem_12 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  simp only [IsPolynomialRingsIffPred48, one_ne_zero, ↓reduceDIte]
  rfl

theorem combinatorics_graph_iff_lem_266 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : IsPolynomialRingsIffPred48 γ = 0) (ho' : IsPolynomialRingsIffPred48 γ' = 0) :
    γ ≤ γ' ↔ matrixLinearDef_900 γ ≤ matrixLinearDef_900 γ' := by
  rw [val_iff_lem h h', ho, ho']
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩

theorem core_arithmetic_le_lem_3692 {v : Valuation F Γ} {x y : F} (h : v (x / y - 1) < 1) : v x = v y := by
  have h1 : v (x / y) = 1 := by
    have := Valuation.map_add_eq_of_lt_right v (x := x / y - 1) (y := 1) (by simpa using h)
    simpa using this
  have hy : v y ≠ 0 := by
    intro hy
    rw [Valuation.zero_iff] at hy
    simp [hy] at h1
  rw [map_div₀] at h1
  exact (div_eq_one_iff_eq hy).1 h1

theorem artin_galois_exists_lem_8 {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h : r₁ < r₂) (h1 : r₂ ≤ 1) :
    ∃ x : K, r₁ < ‖x‖ ∧ ‖x‖ < r₂ := by
  obtain ⟨π, nat_deg_lt_fld_2, h_step_hyp_15080⟩ := NormedField.exists_norm_lt_one K
  have hr₂ : 0 < r₂ := h0.trans h
  have polynomial_rings_eq_lem_1442 : 0 ≤ r₁ / r₂ := (div_pos h0 hr₂).le
  have hq : r₁ / r₂ < 1 := (div_lt_one hr₂).2 h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one nat_deg_lt_fld_2 hq
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq π n.succ_pos
  have h_step_hyp_18182 : ‖y‖ ^ (n + 1) = ‖π‖ := by rw [← norm_pow, hy]
  have hs1 : ‖y‖ < 1 := by
    by_contra hc
    push_neg at hc
    have := one_le_pow₀ (n := n + 1) hc
    linarith
  have hsq : r₁ / r₂ < ‖y‖ := by
    by_contra hc
    push_neg at hc
    have h2 := pow_le_pow_left₀ (norm_nonneg y) hc (n + 1)
    have h3 : (r₁ / r₂) ^ (n + 1) ≤ (r₁ / r₂) ^ n := pow_le_pow_of_le_one polynomial_rings_eq_lem_1442 hq.le (Nat.le_succ n)
    linarith
  have hs0 : 0 < ‖y‖ := polynomial_rings_eq_lem_1442.trans_lt hsq
  have ex : ∃ k : ℕ, ‖y‖ ^ k < r₂ := exists_pow_lt_of_lt_one hr₂ hs1
  refine ⟨y ^ Nat.find ex, ?_, by rw [norm_pow]; exact Nat.find_spec ex⟩
  have hk : Nat.find ex ≠ 0 := by
    intro hk
    have := Nat.find_spec ex
    rw [hk, pow_zero] at this
    linarith
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have artin_galois_exists_of_submodule_matrix_lem : r₂ ≤ ‖y‖ ^ k := by
    have := Nat.find_min ex (m := k) (by omega)
    push_neg at this
    exact this
  rw [norm_pow, hk', pow_succ]
  have : r₁ / r₂ * r₂ = r₁ := div_mul_cancel₀ _ hr₂.ne'
  nlinarith

theorem sum_ne_zero_of_abs_lem {c a ρ : K} {o : Bool} (h : CombinatoricsGraphNs12 c a ρ o) {m : ℝ} (hm : 0 < m) :
    ∃ σ, ConvexMeasureNs1540 c a σ ∧ (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) ∧
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < m := by
  obtain ⟨core_arithmetic_prop_lem_2620, hρ, ho⟩ := h
  have h_lt_hyp_894 : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
  cases o
  · simp only [Bool.false_eq_true, ite_false] at ho ⊢
    set r₁ := max (‖ρ‖ * Real.exp (-m)) (if ‖c‖ < ‖ρ‖ then ‖c‖ else 0) with hr₁
    have h1 : 0 < r₁ := lt_max_of_lt_left (mul_pos h_lt_hyp_894 (Real.exp_pos _))
    have he : Real.exp (-m) < 1 := by
      have := Real.exp_lt_exp.2 (show -m < 0 by linarith)
      simpa using this
    have h2 : r₁ < ‖ρ‖ := by
      refine max_lt (by nlinarith) ?_
      split_ifs with hc
      · exact hc
      · exact h_lt_hyp_894
    obtain ⟨σ, hs1, det_eq_lem_132⟩ := artin_galois_exists_lem_8 (p := p) h1 h2 ho.1
    have h_le_hyp_11494 : 0 < ‖σ‖ := h1.trans hs1
    refine ⟨σ, ⟨core_arithmetic_prop_lem_2620, norm_pos_iff.1 h_le_hyp_11494, det_eq_lem_132.trans_le ho.1, ?_⟩, det_eq_lem_132, ?_⟩
    · by_cases hc : ‖c‖ < ‖ρ‖
      · have : ‖c‖ ≤ r₁ := by
          rw [hr₁, ite_eq_left_iff.mpr (fun h' => absurd hc h')]
          exact le_max_right _ _
        exact lt_max_of_lt_right (this.trans_lt hs1)
      · have : ‖c‖ < ‖a‖ := by
          rcases lt_max_iff.1 ho.2 with h | h
          · exact h
          · exact absurd h hc
        exact lt_max_of_lt_left this
    · have hl : Real.log ‖σ‖ < Real.log ‖ρ‖ := Real.log_lt_log h_le_hyp_11494 det_eq_lem_132
      have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log (‖ρ‖ * Real.exp (-m)) < Real.log ‖σ‖ :=
        Real.log_lt_log (mul_pos h_lt_hyp_894 (Real.exp_pos _)) ((le_max_left _ _).trans_lt hs1)
      rw [Real.log_mul h_lt_hyp_894.ne' (Real.exp_pos _).ne', Real.log_exp] at polynomial_rings_mem_of_mvpoly_poly_lem_170
      rw [abs_sub_lt_iff]
      constructor <;> linarith
  · simp only [ite_true] at ho ⊢
    have he : 1 < Real.exp m := by
      have := Real.exp_lt_exp.2 hm
      simpa using this
    have h2 : ‖ρ‖ < min 1 (‖ρ‖ * Real.exp m) := lt_min ho.1 (by nlinarith)
    obtain ⟨σ, hs1, det_eq_lem_132⟩ := artin_galois_exists_lem_8 (p := p) h_lt_hyp_894 h2 (min_le_left _ _)
    have h_le_hyp_11494 : 0 < ‖σ‖ := h_lt_hyp_894.trans hs1
    refine ⟨σ, ⟨core_arithmetic_prop_lem_2620, norm_pos_iff.1 h_le_hyp_11494, det_eq_lem_132.trans_le (min_le_left _ _), ?_⟩, hs1, ?_⟩
    · rcases core_arithmetic_prop_lem_2620 with ⟨-, hc0 | hca⟩ | rfl
      · rw [hc0, norm_zero]
        exact lt_max_of_lt_right h_le_hyp_11494
      · exact lt_max_of_lt_left hca
      · have := ho.2
        rw [norm_zero, max_eq_right (norm_nonneg _)] at this ⊢
        exact this.trans_lt hs1
    · have hl : Real.log ‖ρ‖ < Real.log ‖σ‖ := Real.log_lt_log h_lt_hyp_894 hs1
      have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log ‖σ‖ < Real.log (‖ρ‖ * Real.exp m) :=
        Real.log_lt_log h_le_hyp_11494 (det_eq_lem_132.trans_le (min_le_right _ _))
      rw [Real.log_mul h_lt_hyp_894.ne' (Real.exp_pos _).ne', Real.log_exp] at polynomial_rings_mem_of_mvpoly_poly_lem_170
      rw [abs_sub_lt_iff]
      constructor <;> linarith

end CombinatoricsGraphCutNs2

namespace CombinatoricsGraphCutNs2

theorem MatrixLinearNs108 {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : CombinatoricsGraphNs12 (A.c j) a ρ o)
    (hw : SchemesCurvesNs40 A j a ρ o w) {g : F} (hg : g ≠ 0) {α β δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ σ, ConvexMeasureNs1540 (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → matrixLinearDef_900 ((A.H j).v a σ g) = α + β * Real.log ‖σ‖) :
    (IsPolynomialRingsIffPred48 (w g) : ℝ) = if o then -β else β := by
  obtain ⟨ε, hε, hs⟩ := hw g hg
  obtain ⟨σ₁, ha₁, hs₁, hl₁⟩ := sum_ne_zero_of_abs_lem (p := p) h (lt_min hε hδ)
  have hp₁ : 0 < ‖σ₁‖ := norm_pos_iff.2 ha₁.2.1
  have hρ : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have coeff_ne_zero_of_val_lem : Real.log ‖σ₁‖ ≠ Real.log ‖ρ‖ := by
    intro he
    have := Real.log_injOn_pos (Set.mem_Ioi.2 hp₁) (Set.mem_Ioi.2 hρ) he
    cases o
    · simp only [Bool.false_eq_true, ite_false] at hs₁
      linarith
    · simp only [ite_true] at hs₁
      linarith
  have ht₁ : 0 < |Real.log ‖σ₁‖ - Real.log ‖ρ‖| := abs_pos.2 (sub_ne_zero.2 coeff_ne_zero_of_val_lem)
  obtain ⟨σ₂, ha₂, hs₂, hl₂⟩ := sum_ne_zero_of_abs_lem (p := p) h ht₁
  have hp₂ : 0 < ‖σ₂‖ := norm_pos_iff.2 ha₂.2.1
  have e₁ := hs σ₁ ha₁ hs₁ (hl₁.trans_le (min_le_left _ _))
  have f₁ := hf σ₁ ha₁ hs₁ (hl₁.trans_le (min_le_right _ _))
  have e₂ := hs σ₂ ha₂ hs₂ (hl₂.trans (hl₁.trans_le (min_le_left _ _)))
  have f₂ := hf σ₂ ha₂ hs₂ (hl₂.trans (hl₁.trans_le (min_le_right _ _)))
  cases o
  · simp only [Bool.false_eq_true, ite_false] at hs₁ hs₂ ⊢
    have l₁ : Real.log ‖σ₁‖ < Real.log ‖ρ‖ := Real.log_lt_log hp₁ hs₁
    have l₂ : Real.log ‖σ₂‖ < Real.log ‖ρ‖ := Real.log_lt_log hp₂ hs₂
    rw [abs_of_neg (sub_neg.2 l₁)] at e₁ hl₂
    rw [abs_of_neg (sub_neg.2 l₂)] at e₂ hl₂
    have key : (β - IsPolynomialRingsIffPred48 (w g)) * (Real.log ‖σ₁‖ - Real.log ‖σ₂‖) = 0 := by
      linear_combination f₁.symm.trans e₁ - f₂.symm.trans e₂
    rcases mul_eq_zero.1 key with k | k
    · linarith
    · linarith
  · simp only [ite_true] at hs₁ hs₂ ⊢
    have l₁ : Real.log ‖ρ‖ < Real.log ‖σ₁‖ := Real.log_lt_log hρ hs₁
    have l₂ : Real.log ‖ρ‖ < Real.log ‖σ₂‖ := Real.log_lt_log hρ hs₂
    rw [abs_of_pos (sub_pos.2 l₁)] at e₁ hl₂
    rw [abs_of_pos (sub_pos.2 l₂)] at e₂ hl₂
    have key : (β + IsPolynomialRingsIffPred48 (w g)) * (Real.log ‖σ₁‖ - Real.log ‖σ₂‖) = 0 := by
      linear_combination f₁.symm.trans e₁ - f₂.symm.trans e₂
    rcases mul_eq_zero.1 key with k | k
    · linarith
    · linarith

theorem mono {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : CombinatoricsGraphNs12 (A.c j) a ρ o)
    (hw : SchemesCurvesNs40 A j a ρ o w) (g g' : F)
    (hle : ∀ σ, ConvexMeasureNs1540 (A.c j) a σ → (A.H j).v a σ g ≤ (A.H j).v a σ g') : w g ≤ w g' := by
  by_cases hg : g = 0
  · simp [hg]
  have hg0 : ∀ σ, (A.H j).v a σ g ≠ 0 := fun σ => (Valuation.ne_zero_iff _).2 hg
  by_cases hg' : g' = 0
  · obtain ⟨σ, ha, -, -⟩ := sum_ne_zero_of_abs_lem (p := p) h one_pos
    have := hle σ ha
    rw [hg', map_zero, le_zero_iff] at this
    exact absurd this (hg0 σ)
  have h_ne_zero_hyp_436 : ∀ σ, (A.H j).v a σ g' ≠ 0 := fun σ => (Valuation.ne_zero_iff _).2 hg'
  obtain ⟨ε, hε, hs⟩ := hw g hg
  obtain ⟨ε', hε', hs'⟩ := hw g' hg'
  have key : ∀ m, 0 < m → ∃ t : ℝ, 0 < t ∧ t < m ∧
      matrixLinearDef_900 (w g) - IsPolynomialRingsIffPred48 (w g) * t ≤ matrixLinearDef_900 (w g') - IsPolynomialRingsIffPred48 (w g') * t := by
    intro m hm
    obtain ⟨σ, ha, artin_galois_eq_lem_3870, hl⟩ := sum_ne_zero_of_abs_lem (p := p) h (lt_min hm (lt_min hε hε'))
    refine ⟨|Real.log ‖σ‖ - Real.log ‖ρ‖|, abs_pos.2 (sub_ne_zero.2 ?_),
      hl.trans_le (min_le_left _ _), ?_⟩
    · intro he
      have := Real.log_injOn_pos (Set.mem_Ioi.2 (norm_pos_iff.2 ha.2.1))
        (Set.mem_Ioi.2 (norm_pos_iff.2 h.2.1)) he
      cases o
      · simp only [Bool.false_eq_true, ite_false] at artin_galois_eq_lem_3870
        linarith
      · simp only [ite_true] at artin_galois_eq_lem_3870
        linarith
    · have hl' := hl.trans_le (min_le_right _ _)
      rw [← hs σ ha artin_galois_eq_lem_3870 (hl'.trans_le (min_le_left _ _)),
        ← hs' σ ha artin_galois_eq_lem_3870 (hl'.trans_le (min_le_right _ _)),
        ← combinatorics_graph_iff_lem_266 (hg0 σ) (h_ne_zero_hyp_436 σ) ((A.H j).real _ _ _) ((A.H j).real _ _ _)]
      exact hle σ ha
  rw [val_iff_lem ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hg')]
  by_contra hn
  push_neg at hn
  obtain ⟨h1, h2⟩ := hn
  rcases h1.lt_or_eq with h1 | h1
  · set x : ℝ := (IsPolynomialRingsIffPred48 (w g) : ℝ) - IsPolynomialRingsIffPred48 (w g')
    set d := matrixLinearDef_900 (w g) - matrixLinearDef_900 (w g')
    have hd : 0 < d := sub_pos.2 h1
    obtain ⟨t, ht, htm, hk⟩ := key (d / (|x| + 1)) (div_pos hd (by positivity))
    rw [lt_div_iff₀ (by positivity)] at htm
    have : x * t ≤ |x| * t := mul_le_mul_of_nonneg_right (le_abs_self x) ht.le
    nlinarith
  · have h3 := h2 h1.symm
    obtain ⟨t, ht, -, hk⟩ := key 1 one_pos
    have h4 : ((IsPolynomialRingsIffPred48 (w g) : ℤ) : ℝ) < IsPolynomialRingsIffPred48 (w g') := by exact_mod_cast h3
    rw [h1] at hk
    nlinarith

theorem combinatorics_graph_eq_lem_2878 {a σ : K} (hσ : ConvexMeasureNs1540 (A.c j) a σ) :
    (A.H j).v a σ (A.z j - ι a) = (A.H j).v a σ (ι σ) := by
  have := (A.H j).matrix_linear_dvd_of_ideal_prime_lem a σ hσ Polynomial.X
  simp only [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
    Polynomial.coeff_X_one, map_one] at this
  have hs : (A.H j).v a σ (ι σ) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact hσ.2.1
  rw [map_div₀] at this
  exact (div_eq_one_iff_eq hs).1 this

theorem log_norm_eq_lem_18 (a σ t : K) : matrixLinearDef_900 ((A.H j).v a σ (ι t)) = Real.log ‖t‖ := (A.H j).norm a σ t

end CombinatoricsGraphCutNs2

namespace CombinatoricsGraphCutNs2

theorem log_norm_eq_lem_16 {a σ : K} (hσ : ConvexMeasureNs1540 (A.c j) a σ) :
    matrixLinearDef_900 ((A.H j).v a σ (A.z j)) = Real.log (max ‖a‖ ‖σ‖) := by
  by_cases ha : a = 0
  · subst ha
    have := combinatorics_graph_eq_lem_2878 A j hσ
    rw [map_zero, sub_zero] at this
    rw [this, log_norm_eq_lem_18, norm_zero, max_eq_right (norm_nonneg _)]
  have h_le_hyp_11494 : σ ≠ 0 := hσ.2.1
  have hsn : (A.H j).v a σ (ι σ) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact h_le_hyp_11494
  set b := a / σ with hb
  have polynomial_rings_eq_lem_496 : b ≠ 0 := div_ne_zero ha h_le_hyp_11494
  have hg := (A.H j).matrix_linear_dvd_of_ideal_prime_lem a σ hσ (Polynomial.X + Polynomial.C b)
  have e1 : Polynomial.aeval ((A.z j - ι a) / ι σ) (Polynomial.X + Polynomial.C b) =
      A.z j / ι σ := by
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, hb, map_div₀]
    rw [← add_div, sub_add_cancel]
  have hcf : ∀ n, (Polynomial.X + Polynomial.C b).coeff n =
      (if n = 1 then 1 else 0) + (if n = 0 then b else 0) := by
    intro n
    simp [Polynomial.coeff_X, Polynomial.coeff_C, eq_comm]
  have hsup : (Polynomial.X + Polynomial.C b).support.sup
      (fun n => (A.H j).v a σ (ι ((Polynomial.X + Polynomial.C b).coeff n))) =
      max ((A.H j).v a σ (ι b)) 1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro n _
      rw [hcf]
      rcases n with _ | _ | n
      · simp
      · simp
      · simp
    · apply max_le
      · have h0 : (0 : ℕ) ∈ (Polynomial.X + Polynomial.C b).support := by
          rw [Polynomial.mem_support_iff, hcf]
          simpa using polynomial_rings_eq_lem_496
        have := Finset.le_sup (f := fun n => (A.H j).v a σ
          (ι ((Polynomial.X + Polynomial.C b).coeff n))) h0
        simpa [hcf] using this
      · have h1 : (1 : ℕ) ∈ (Polynomial.X + Polynomial.C b).support := by
          rw [Polynomial.mem_support_iff, hcf]
          simp
        have := Finset.le_sup (f := fun n => (A.H j).v a σ
          (ι ((Polynomial.X + Polynomial.C b).coeff n))) h1
        simpa [hcf] using this
  rw [e1, hsup, map_div₀] at hg
  have core_arithmetic_prop_lem_3428 : (A.H j).v a σ (ι b) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact polynomial_rings_eq_lem_496
  have h_le_hyp_3124 : 0 < ‖σ‖ := norm_pos_iff.2 h_le_hyp_11494
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h_norm_ne_zero_hyp_2 : ‖b‖ = ‖a‖ / ‖σ‖ := by rw [hb, norm_div]
  rcases le_total ‖a‖ ‖σ‖ with hle | hle
  · have core_arithmetic_eq_lem_15176 : (A.H j).v a σ (ι b) ≤ 1 := by
      rw [combinatorics_graph_iff_lem_266 core_arithmetic_prop_lem_3428 one_ne_zero ((A.H j).real _ _ _) norm_eventually_lem_12, log_norm_eq_lem_18, matrix_linear_eq_zero_lem_146]
      apply Real.log_nonpos (norm_nonneg _)
      rw [h_norm_ne_zero_hyp_2]
      exact div_le_one_of_le₀ hle h_le_hyp_3124.le
    rw [max_eq_right core_arithmetic_eq_lem_15176] at hg
    rw [(div_eq_one_iff_eq hsn).1 hg, log_norm_eq_lem_18, max_eq_right hle]
  · have core_arithmetic_eq_lem_15176 : 1 ≤ (A.H j).v a σ (ι b) := by
      rw [combinatorics_graph_iff_lem_266 one_ne_zero core_arithmetic_prop_lem_3428 norm_eventually_lem_12 ((A.H j).real _ _ _), log_norm_eq_lem_18, matrix_linear_eq_zero_lem_146]
      apply Real.log_nonneg
      rw [h_norm_ne_zero_hyp_2]
      exact (one_le_div h_le_hyp_3124).2 hle
    rw [max_eq_left core_arithmetic_eq_lem_15176, hb, map_div₀, map_div₀] at hg
    rw [div_left_inj' hsn] at hg
    rw [hg, log_norm_eq_lem_18, max_eq_left hle]

end CombinatoricsGraphCutNs2

namespace CombinatoricsGraphCutNs2

theorem combinatorics_graph_ne_zero_lem_44 {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : CombinatoricsGraphNs12 (A.c j) a ρ o)
    (hw : SchemesCurvesNs40 A j a ρ o w) :
    (IsPolynomialRingsIffPred48 (w (D (A.z j))) = 0 ∨ IsPolynomialRingsIffPred48 (w (D (A.z j))) = IsPolynomialRingsIffPred48 (w (A.z j - ι a))) ∧
      (A.c j ≠ 0 → a = 0 → IsPolynomialRingsIffPred48 (w (D (A.z j))) = IsPolynomialRingsIffPred48 (w (A.z j - ι a))) := by
  obtain ⟨κ, hκ, hst⟩ := A.prop_fld_1790 j
  have hρ : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hDz : D (A.z j) ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := sum_ne_zero_of_abs_lem (p := p) h one_pos
    intro he
    have := hst a σ ha
    rw [he, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hL : ∀ σ, ConvexMeasureNs1540 (A.c j) a σ → matrixLinearDef_900 ((A.H j).v a σ (D (A.z j))) =
      Real.log ‖κ‖ + if A.c j = 0 then 0 else Real.log (max ‖a‖ ‖σ‖) := by
    intro σ ha
    have e := core_arithmetic_le_lem_3692 (hst a σ ha)
    have coeff_ne_zero_of_val_lem : (A.H j).v a σ (ι κ * if A.c j = 0 then 1 else A.z j) ≠ 0 := by
      rw [← e, Valuation.ne_zero_iff]
      exact hDz
    rw [map_mul] at coeff_ne_zero_of_val_lem
    rw [e, map_mul, artin_galois_le_lem_1172 (left_ne_zero_of_mul coeff_ne_zero_of_val_lem) (right_ne_zero_of_mul coeff_ne_zero_of_val_lem), log_norm_eq_lem_18]
    split_ifs
    · rw [map_one, matrix_linear_eq_zero_lem_146]
    · rw [log_norm_eq_lem_16 A j ha]
  have h_step_hyp_21172 : A.z j - ι a ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := sum_ne_zero_of_abs_lem (p := p) h one_pos
    intro he
    have := combinatorics_graph_eq_lem_2878 A j ha
    rw [he, map_zero] at this
    exact ((Valuation.ne_zero_iff _).2 ((map_ne_zero ι).2 ha.2.1)) this.symm
  have h1 := MatrixLinearNs108 A j h hw h_step_hyp_21172 (α := 0) (β := 1) one_pos
    (fun σ ha _ _ => by rw [combinatorics_graph_eq_lem_2878 A j ha, log_norm_eq_lem_18]; ring)
  have one : ∀ δ, 0 < δ → (∀ σ, ConvexMeasureNs1540 (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → A.c j ≠ 0 ∧ ‖a‖ ≤ ‖σ‖) →
      IsPolynomialRingsIffPred48 (w (D (A.z j))) = IsPolynomialRingsIffPred48 (w (A.z j - ι a)) := by
    intro δ hδ hσ
    have h2 := MatrixLinearNs108 A j h hw hDz (α := Real.log ‖κ‖) (β := 1) hδ (fun σ ha hs hl => by
      obtain ⟨hc, hle⟩ := hσ σ ha hs hl
      rw [hL σ ha, max_eq_right hle]
      simp [hc])
    rw [← h1] at h2
    exact_mod_cast h2
  have zero : ∀ δ, 0 < δ → (∀ σ, ConvexMeasureNs1540 (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → A.c j = 0 ∨ ‖σ‖ ≤ ‖a‖) →
      IsPolynomialRingsIffPred48 (w (D (A.z j))) = 0 := by
    intro δ hδ hσ
    have h2 := MatrixLinearNs108 A j h hw hDz (α := Real.log ‖κ‖ + if A.c j = 0 then 0 else Real.log ‖a‖)
      (β := 0) hδ (fun σ ha hs hl => by
        rw [hL σ ha]
        rcases hσ σ ha hs hl with hc | hle
        · simp [hc]
        · split_ifs
          · ring
          · rw [max_eq_left hle]
            ring)
    have : (IsPolynomialRingsIffPred48 (w (D (A.z j))) : ℝ) = 0 := by
      rw [h2]
      split_ifs <;> simp
    exact_mod_cast this
  by_cases hc : A.c j = 0
  · exact ⟨Or.inl (zero 1 one_pos fun _ _ _ _ => Or.inl hc), fun h' => absurd hc h'⟩
  by_cases ha0 : a = 0
  · have e := one 1 one_pos fun σ _ _ _ => ⟨hc, by rw [ha0, norm_zero]; exact norm_nonneg _⟩
    exact ⟨Or.inr e, fun _ _ => e⟩
  refine ⟨?_, fun _ h' => absurd h' ha0⟩
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha0
  rcases lt_trichotomy ‖a‖ ‖ρ‖ with hlt | heq | hgt
  · have diff_on_diff_exists_lem_8 : Real.log ‖a‖ < Real.log ‖ρ‖ := Real.log_lt_log hap hlt
    refine Or.inr (one _ (sub_pos.2 diff_on_diff_exists_lem_8) fun σ ha _ hl => ⟨hc, ?_⟩)
    have h_le_hyp_3124 : 0 < ‖σ‖ := norm_pos_iff.2 ha.2.1
    rw [abs_sub_lt_iff] at hl
    exact ((Real.log_lt_log_iff hap h_le_hyp_3124).1 (by linarith)).le
  · cases o
    · refine Or.inl (zero 1 one_pos fun σ _ hs _ => Or.inr ?_)
      simp only [Bool.false_eq_true, ite_false] at hs
      rw [heq]
      exact hs.le
    · refine Or.inr (one 1 one_pos fun σ _ hs _ => ⟨hc, ?_⟩)
      simp only [ite_true] at hs
      rw [heq]
      exact hs.le
  · have diff_on_diff_exists_lem_8 : Real.log ‖ρ‖ < Real.log ‖a‖ := Real.log_lt_log hρ hgt
    refine Or.inl (zero _ (sub_pos.2 diff_on_diff_exists_lem_8) fun σ ha _ hl => Or.inr ?_)
    have h_le_hyp_3124 : 0 < ‖σ‖ := norm_pos_iff.2 ha.2.1
    rw [abs_sub_lt_iff] at hl
    exact ((Real.log_lt_log_iff h_le_hyp_3124 hap).1 (by linarith)).le

end CombinatoricsGraphCutNs2

theorem CombinatoricsGraphCutNs2 {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : CombinatoricsGraphNs12 (A.c j) a ρ o) (hw : SchemesCurvesNs40 A j a ρ o w) :
    A.ConvexMeasureNs108 (j, a) w ∧ A.drop (j, a) w ≤ 1 ∧ (A.c j ≠ 0 → a = 0 → A.drop (j, a) w ≤ 0) ∧
      (o = true → A.drop (j, a) w ≤ 0) := by
  have h_step_hyp_21172 : A.z j - ι a ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := CombinatoricsGraphCutNs2.sum_ne_zero_of_abs_lem (p := p) h one_pos
    intro he
    have := CombinatoricsGraphCutNs2.combinatorics_graph_eq_lem_2878 A j ha
    rw [he, map_zero] at this
    exact ((Valuation.ne_zero_iff _).2 ((map_ne_zero ι).2 ha.2.1)) this.symm
  have h1 := CombinatoricsGraphCutNs2.MatrixLinearNs108 A j h hw h_step_hyp_21172 (α := 0) (β := 1) one_pos
    (fun σ ha _ _ => by rw [CombinatoricsGraphCutNs2.combinatorics_graph_eq_lem_2878 A j ha, CombinatoricsGraphCutNs2.log_norm_eq_lem_18]; ring)
  have hn1 : IsPolynomialRingsIffPred48 (w (A.z j - ι a)) = if o then -1 else 1 := by
    cases o
    · simp only [Bool.false_eq_true, ite_false] at h1 ⊢
      exact_mod_cast h1
    · simp only [ite_true] at h1 ⊢
      exact_mod_cast h1
  obtain ⟨h2, h3⟩ := CombinatoricsGraphCutNs2.combinatorics_graph_ne_zero_lem_44 A j h hw
  have hd : A.drop (j, a) w = IsPolynomialRingsIffPred48 (w (A.z j - ι a)) - IsPolynomialRingsIffPred48 (w (D (A.z j))) := rfl
  refine ⟨⟨h.1, ?_, fun g g' hle => CombinatoricsGraphCutNs2.mono A j h hw g g' hle⟩, ?_, ?_, ?_⟩
  · show Odd (IsPolynomialRingsIffPred48 (w (A.z j - ι a)))
    rw [hn1]
    cases o <;> decide
  · rw [hd]
    rcases h2 with e | e <;> rw [e] <;> cases o <;> simp [hn1]
  · intro hc ha
    rw [hd, h3 hc ha]
    simp
  · intro ho
    subst ho
    rw [hd]
    rcases h2 with e | e <;> rw [e] <;> simp [hn1]

theorem combinatorics_graph_prop_lem_846 {b : Bool} {w : Valuation F Γ} (hw : (A.H j).Germ b w) :
    SchemesCurvesNs40 A j 0 (if b then 1 else A.c j) (!b) w := by
  obtain ⟨hc, hw⟩ := hw
  intro g hg
  obtain ⟨r, hr1, hr⟩ := hw g hg
  have hm0 : (0 : ℝ) < max r (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hm1 : max r (1 / 2) < (1 : ℝ) := max_lt hr1 (by norm_num)
  have hlm : Real.log (max r (1 / 2)) < 0 := Real.log_neg hm0 hm1
  refine ⟨-Real.log (max r (1 / 2)), by linarith, ?_⟩
  intro σ hσ h_step_hyp_57970 hε
  have h_le_hyp_11494 : (0 : ℝ) < ‖σ‖ := norm_pos_iff.mpr hσ.2.1
  cases b with
  | true =>
    simp only [Bool.not_true, ite_true, norm_one, Real.log_one, sub_zero] at h_step_hyp_57970 hε ⊢
    simp only [Bool.false_eq_true, ite_false] at h_step_hyp_57970
    have diff_on_diff_exists_lem_8 : Real.log ‖σ‖ < 0 := Real.log_neg h_le_hyp_11494 h_step_hyp_57970
    rw [abs_of_neg diff_on_diff_exists_lem_8] at hε ⊢
    have hgt : max r (1 / 2) < ‖σ‖ := (Real.log_lt_log_iff hm0 h_le_hyp_11494).mp (by linarith)
    have h := hr σ hσ (by simpa using lt_of_le_of_lt (le_max_left _ _) hgt)
    simp only [ite_true] at h
    rw [h]
    ring
  | false =>
    have hc' : A.c j ≠ 0 := hc rfl
    have hc0 : (0 : ℝ) < ‖A.c j‖ := norm_pos_iff.mpr hc'
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at h_step_hyp_57970 hε ⊢
    have diff_on_diff_exists_lem_8 : Real.log ‖A.c j‖ < Real.log ‖σ‖ := Real.log_lt_log hc0 h_step_hyp_57970
    rw [abs_of_pos (by linarith)] at hε ⊢
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < ‖A.c j‖ / ‖σ‖ := div_pos hc0 h_le_hyp_11494
    have h_step_hyp_20832 : Real.log (‖A.c j‖ / ‖σ‖) = Real.log ‖A.c j‖ - Real.log ‖σ‖ :=
      Real.log_div hc0.ne' h_le_hyp_11494.ne'
    have hgt : max r (1 / 2) < ‖A.c j‖ / ‖σ‖ :=
      (Real.log_lt_log_iff hm0 polynomial_rings_eq_lem_1442).mp (by rw [h_step_hyp_20832]; linarith)
    have h := hr σ hσ (by
      simp only [Bool.false_eq_true, ite_false, norm_div]
      exact lt_of_le_of_lt (le_max_left _ _) hgt)
    simp only [Bool.false_eq_true, ite_false, norm_div] at h
    rw [h, h_step_hyp_20832]
    ring


namespace CombinatoricsGraphCutNs4
open Polynomial

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem polynomial_rings_ne_zero_lem_152 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem artin_galois_eq_lem_9110 (x : ℝ) (k : ℤ) : matrixLinearDef_900 (mk x k) = x := by
  unfold matrixLinearDef_900; rw [dif_neg (polynomial_rings_ne_zero_lem_152 x k)]; rfl

theorem artin_galois_ne_zero_lem_282 (x : ℝ) (k : ℤ) : IsPolynomialRingsIffPred48 (mk x k) = -k := by
  unfold IsPolynomialRingsIffPred48; rw [dif_neg (polynomial_rings_ne_zero_lem_152 x k)]; rfl

theorem combinatorics_graph_exists_lem_242 {γ : Γ} (h : γ ≠ 0) : ∃ x k, γ = mk x k :=
  ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, (WithZero.coe_unzero h).symm⟩

theorem artin_galois_eq_lem_10274 {γ : Γ} (h : γ ≠ 0) : γ = mk (matrixLinearDef_900 γ) (-IsPolynomialRingsIffPred48 γ) := by
  obtain ⟨x, k, rfl⟩ := combinatorics_graph_exists_lem_242 h
  rw [artin_galois_eq_lem_9110, artin_galois_ne_zero_lem_282, neg_neg]

theorem artin_galois_lt_of_ideal_norm_ideal_lem {x y : ℝ} {k m : ℤ} : mk x k < mk y m ↔ x < y ∨ x = y ∧ k < m := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 (1 : Γ) = 0 := artin_galois_eq_lem_9110 0 0

theorem artin_galois_le_lem_1172 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : matrixLinearDef_900 (γ * δ) = matrixLinearDef_900 γ + matrixLinearDef_900 δ := by
  obtain ⟨x, k, rfl⟩ := combinatorics_graph_exists_lem_242 hγ
  obtain ⟨y, m, rfl⟩ := combinatorics_graph_exists_lem_242 hδ
  show matrixLinearDef_900 (mk (x + y) (k + m)) = _
  rw [artin_galois_eq_lem_9110, artin_galois_eq_lem_9110, artin_galois_eq_lem_9110]

theorem polynomial_rings_eq_lem_1168 {u : Valuation F Γ} (hu : Place K u) {t : K} (ht : t ≠ 0) : u (ι t) = 1 := by
  have h0 : u (ι t) ≠ 0 := (Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero (algebraMap K F)).2 ht)
  rw [artin_galois_eq_lem_10274 h0, hu.1, hu.2, neg_zero]; rfl

theorem artin_galois_ne_zero_lem_628 {u : Valuation F Γ} (hu : Place K u) {x : F} (hx : IsPolynomialRingsIffPred48 (u x) = 1) :
    u x ≠ 0 ∧ u x < 1 := by
  have h0 : u x ≠ 0 := by
    intro h; rw [h] at hx; simp [IsPolynomialRingsIffPred48] at hx
  refine ⟨h0, ?_⟩
  rw [artin_galois_eq_lem_10274 h0, hu.1, hx]
  show mk 0 (-1) < mk 0 0
  rw [artin_galois_lt_of_ideal_norm_ideal_lem]; right; exact ⟨rfl, by norm_num⟩

theorem combinatorics_graph_eq_lem_2704 {u : Valuation F Γ} (hu : Place K u) {z : F} {a r : K}
    (ha : IsPolynomialRingsIffPred48 (u (z - ι a)) = 1) (hr : r ≠ a) : u (z - ι r) = 1 := by
  have h1 := (artin_galois_ne_zero_lem_628 hu ha).2
  have h2 : u (ι (a - r)) = 1 := polynomial_rings_eq_lem_1168 hu (sub_ne_zero.2 (Ne.symm hr))
  have e : z - ι r = (z - ι a) + ι (a - r) := by rw [map_sub]; ring
  rw [e, Valuation.map_add_eq_of_lt_right u (by rw [h2]; exact h1), h2]

theorem combinatorics_graph_eq_lem_5806 {u : Valuation F Γ} (hu : Place K u) {z : F} {a : K}
    (ha : IsPolynomialRingsIffPred48 (u (z - ι a)) = 1) (s : Multiset K) :
    u ((s.map fun r => z - ι r).prod) = u (z - ι a) ^ s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih, Multiset.count_cons]
    by_cases h : r = a
    · subst h; simp [pow_succ, mul_comm]
    · rw [combinatorics_graph_eq_lem_2704 hu ha h, if_neg (Ne.symm h), one_mul, add_zero]

theorem combinatorics_graph_eq_lem_4226 (z : F) (P : K[X]) :
    aeval z P = ι P.leadingCoeff * (P.roots.map fun r => z - ι r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  apply Multiset.map_congr rfl
  intro r _
  simp

theorem combinatorics_graph_ne_zero_of_norm_lem {D' : Derivation K F F} {z : F} {c : K} (H : CoreArithmeticNs228 D' z c) {g : F} {P Q : K[X]}
    {a t : K} (ha : ArtinGaloisNs846 c a) (ht : ‖t‖ < 1)
    (hu : H.u a (g * aeval z Q / aeval z P - 1 - ι t) < 1) :
    aeval z P ≠ 0 ∧ aeval z Q ≠ 0 ∧ (H.u a g ≤ 1 → Q.roots.count a ≤ P.roots.count a) := by
  obtain ⟨matrix_linear_eq_lem_8968, matrix_linear_eq_lem_1488⟩ := H.place a ha
  have h1t : 1 + t ≠ 0 := by
    intro h0
    have : t = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at ht; exact lt_irrefl _ ht
  have hc1 := polynomial_rings_eq_lem_1168 matrix_linear_eq_lem_8968 h1t
  have he : H.u a (g * aeval z Q / aeval z P) = 1 := by
    rw [← hc1]; apply Valuation.map_eq_of_sub_lt
    rw [hc1, map_add, map_one, ← sub_sub]; exact hu
  have coeff_ne_zero_of_val_lem : g * aeval z Q / aeval z P ≠ 0 := by
    intro h0; rw [h0, map_zero] at he; exact zero_ne_one he
  have hP : aeval z P ≠ 0 := by intro h0; apply coeff_ne_zero_of_val_lem; rw [h0, div_zero]
  have hQ : aeval z Q ≠ 0 := by intro h0; apply coeff_ne_zero_of_val_lem; rw [h0, mul_zero, zero_div]
  refine ⟨hP, hQ, fun hg => ?_⟩
  have hP0 : P ≠ 0 := by rintro rfl; exact hP (map_zero _)
  have h_ne_zero_hyp_604 : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  obtain ⟨h0, hlt⟩ := artin_galois_ne_zero_lem_628 matrix_linear_eq_lem_8968 matrix_linear_eq_lem_1488
  have coreArithmeticDef_660 : H.u a (aeval z P) = H.u a (z - ι a) ^ P.roots.count a := by
    rw [combinatorics_graph_eq_lem_4226, map_mul, polynomial_rings_eq_lem_1168 matrix_linear_eq_lem_8968 (leadingCoeff_ne_zero.2 hP0), one_mul,
      combinatorics_graph_eq_lem_5806 matrix_linear_eq_lem_8968 matrix_linear_eq_lem_1488]
  have coreArithmeticDef_482 : H.u a (aeval z Q) = H.u a (z - ι a) ^ Q.roots.count a := by
    rw [combinatorics_graph_eq_lem_4226, map_mul, polynomial_rings_eq_lem_1168 matrix_linear_eq_lem_8968 (leadingCoeff_ne_zero.2 h_ne_zero_hyp_604), one_mul,
      combinatorics_graph_eq_lem_5806 matrix_linear_eq_lem_8968 matrix_linear_eq_lem_1488]
  have key : H.u a g * H.u a (z - ι a) ^ Q.roots.count a =
      H.u a (z - ι a) ^ P.roots.count a := by
    rw [← coreArithmeticDef_660, ← coreArithmeticDef_482, ← map_mul]
    have : g * aeval z Q = (g * aeval z Q / aeval z P) * aeval z P := by field_simp
    rw [this, map_mul, he, one_mul]
  have : H.u a (z - ι a) ^ P.roots.count a ≤ H.u a (z - ι a) ^ Q.roots.count a := by
    rw [← key]; exact mul_le_of_le_one_left zero_le' hg
  exact (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 h0) hlt).1 this

theorem combinatorics_graph_lt_of_norm_lem {D' : Derivation K F F} {z : F} {c : K} (H : CoreArithmeticNs228 D' z c) (a σ : K) {x y : K}
    (h : ‖x‖ < ‖y‖) : H.v a σ (ι x) < H.v a σ (ι y) := by
  have hy : y ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg x))
  have hy' : H.v a σ (ι y) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hy)
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]; exact zero_lt_iff.2 hy'
  have hx' : H.v a σ (ι x) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hx)
  rw [artin_galois_eq_lem_10274 hx', artin_galois_eq_lem_10274 hy', H.norm, H.norm, H.real, H.real, artin_galois_lt_of_ideal_norm_ideal_lem]
  left; exact Real.log_lt_log (norm_pos_iff.2 hx) h

theorem combinatorics_graph_eq_lem_4690 {D' : Derivation K F F} {z : F} {c : K} (H : CoreArithmeticNs228 D' z c) {a σ : K}
    (h : ConvexMeasureNs1540 c a σ) : H.v a σ (z - ι a) = H.v a σ (ι σ) := by
  have hσ : ι σ ≠ 0 := (_root_.map_ne_zero _).2 h.2.1
  have e : aeval ((z - ι a) / ι σ) (C σ * X) = z - ι a := by
    rw [map_mul, aeval_C, aeval_X]; field_simp
  rw [← e, H.matrix_linear_dvd_of_ideal_prime_lem a σ h, support_C_mul_X h.2.1, Finset.sup_singleton]
  simp

theorem log_norm_ne_zero_lem_2 {D' : Derivation K F F} {z : F} {c : K} (H : CoreArithmeticNs228 D' z c) {b σ : K}
    (h : ConvexMeasureNs1540 c b σ) (r : K) (hr : ‖r - b‖ < ‖σ‖ ∨ ‖σ‖ < ‖r - b‖) :
    H.v b σ (z - ι r) ≠ 0 ∧
      matrixLinearDef_900 (H.v b σ (z - ι r)) = if ‖r - b‖ < ‖σ‖ then Real.log ‖σ‖ else Real.log ‖r - b‖ := by
  have e : z - ι r = (z - ι b) + ι (b - r) := by rw [map_sub]; ring
  rcases hr with hr | hr
  · have hlt : H.v b σ (ι (b - r)) < H.v b σ (z - ι b) := by
      rw [combinatorics_graph_eq_lem_4690 H h]; apply combinatorics_graph_lt_of_norm_lem; rwa [norm_sub_rev]
    rw [e, Valuation.map_add_eq_of_lt_left _ hlt, combinatorics_graph_eq_lem_4690 H h, if_pos hr, H.norm]
    exact ⟨(Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 h.2.1), rfl⟩
  · have hlt : H.v b σ (z - ι b) < H.v b σ (ι (b - r)) := by
      rw [combinatorics_graph_eq_lem_4690 H h]; apply combinatorics_graph_lt_of_norm_lem; rwa [norm_sub_rev]
    rw [e, Valuation.map_add_eq_of_lt_right _ hlt, if_neg (not_lt.2 hr.le), H.norm,
      norm_sub_rev]
    have hn : ‖r - b‖ ≠ 0 := (lt_of_le_of_lt (norm_nonneg _) hr).ne'
    refine ⟨(Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ?_), rfl⟩
    rw [← norm_ne_zero_iff, norm_sub_rev]; exact hn

theorem prod_le_lem_266 {D' : Derivation K F F} {z : F} {c : K} (H : CoreArithmeticNs228 D' z c) {b σ ρ : K}
    (h : ConvexMeasureNs1540 c b σ) (h_lt_hyp_702 : ‖σ‖ < ‖ρ‖) (s : Multiset K)
    (hs : ∀ r ∈ s, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) :
    H.v b σ ((s.map fun r => z - ι r).prod) ≠ 0 ∧
      matrixLinearDef_900 (H.v b σ ((s.map fun r => z - ι r).prod)) =
        (s.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
          ((s.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) * Real.log ‖σ‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [matrix_linear_eq_zero_lem_146]
  | cons r s ih =>
    have ih := ih (fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr'))
    have hr := hs r (Multiset.mem_cons_self r s)
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
    by_cases core_arithmetic_prop_lem_2620 : ‖r - b‖ < ‖ρ‖
    · obtain ⟨h1, h2⟩ := log_norm_ne_zero_lem_2 H h r (Or.inl (hr core_arithmetic_prop_lem_2620))
      refine ⟨mul_ne_zero h1 ih.1, ?_⟩
      rw [artin_galois_le_lem_1172 h1 ih.1, h2, ih.2, if_pos (hr core_arithmetic_prop_lem_2620), Multiset.map_cons, Multiset.sum_cons,
        if_pos core_arithmetic_prop_lem_2620, Multiset.filter_cons_of_pos (p := fun r => ‖r - b‖ < ‖ρ‖) _ core_arithmetic_prop_lem_2620,
        Multiset.card_cons]
      push_cast; ring
    · have hout : ‖σ‖ < ‖r - b‖ := lt_of_lt_of_le h_lt_hyp_702 (not_lt.1 core_arithmetic_prop_lem_2620)
      obtain ⟨h1, h2⟩ := log_norm_ne_zero_lem_2 H h r (Or.inr hout)
      refine ⟨mul_ne_zero h1 ih.1, ?_⟩
      rw [artin_galois_le_lem_1172 h1 ih.1, h2, ih.2, if_neg (not_lt.2 hout.le), Multiset.map_cons,
        Multiset.sum_cons, if_neg core_arithmetic_prop_lem_2620,
        Multiset.filter_cons_of_neg (p := fun r => ‖r - b‖ < ‖ρ‖) _ core_arithmetic_prop_lem_2620]
      ring

theorem log_norm_lt_lem {D' : Derivation K F F} {z : F} {c : K} (H : CoreArithmeticNs228 D' z c) {g : F} {P Q : K[X]}
    {b σ ρ : K} (h : ConvexMeasureNs1540 c b σ) (h_lt_hyp_702 : ‖σ‖ < ‖ρ‖) (matrixLinearDef_936 : g ≠ 0) (hP : aeval z P ≠ 0)
    (hQ : aeval z Q ≠ 0) (core_arithmetic_eq_lem_15176 : H.v b σ (g * aeval z Q / aeval z P - 1) < 1)
    (hs : ∀ r ∈ P.roots + Q.roots, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) :
    matrixLinearDef_900 (H.v b σ g) = Real.log ‖P.leadingCoeff‖ - Real.log ‖Q.leadingCoeff‖ +
      (P.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum -
      (Q.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
      (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
        ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ)) * Real.log ‖σ‖ := by
  have he : H.v b σ (g * aeval z Q / aeval z P) = 1 := by
    rw [← map_one (H.v b σ)]; apply Valuation.map_eq_of_sub_lt; rw [map_one]; exact core_arithmetic_eq_lem_15176
  have key : H.v b σ g * H.v b σ (aeval z Q) = H.v b σ (aeval z P) := by
    rw [← map_mul]
    have : g * aeval z Q = (g * aeval z Q / aeval z P) * aeval z P := by field_simp
    rw [this, map_mul, he, one_mul]
  have size : ∀ R : K[X], aeval z R ≠ 0 → (∀ r ∈ R.roots, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) →
      matrixLinearDef_900 (H.v b σ (aeval z R)) = Real.log ‖R.leadingCoeff‖ +
        (R.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
        ((R.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) * Real.log ‖σ‖ := by
    intro R hR hs'
    have h_step_hyp_14068 : R ≠ 0 := by rintro rfl; exact hR (map_zero _)
    obtain ⟨h1, h2⟩ := prod_le_lem_266 H h h_lt_hyp_702 R.roots hs'
    have hl : H.v b σ (ι R.leadingCoeff) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 h_step_hyp_14068))
    rw [combinatorics_graph_eq_lem_4226, map_mul, artin_galois_le_lem_1172 hl h1, H.norm, h2]; ring
  have hg0 : H.v b σ g ≠ 0 := (Valuation.ne_zero_iff _).2 matrixLinearDef_936
  have h_eq_hyp_7032 : H.v b σ (aeval z Q) ≠ 0 := (Valuation.ne_zero_iff _).2 hQ
  have e := congrArg matrixLinearDef_900 key
  rw [artin_galois_le_lem_1172 hg0 h_eq_hyp_7032, size P hP (fun r hr => hs r (Multiset.mem_add.2 (Or.inl hr))),
    size Q hQ (fun r hr => hs r (Multiset.mem_add.2 (Or.inr hr)))] at e
  linear_combination e

theorem bound (s : Multiset K) (b : K) {X : ℝ} (hX : 0 < X) :
    ∃ R : ℝ, 0 ≤ R ∧ R < X ∧ ∀ r ∈ s, ‖r - b‖ < X → ‖r - b‖ ≤ R := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, hX, by simp⟩
  | cons r s ih =>
    obtain ⟨R, h0, h1, h2⟩ := ih
    by_cases hr : ‖r - b‖ < X
    · refine ⟨max R ‖r - b‖, le_max_of_le_left h0, max_lt h1 hr, fun r' hr' hx => ?_⟩
      rcases Multiset.mem_cons.1 hr' with rfl | hr'
      · exact le_max_right _ _
      · exact le_max_of_le_left (h2 r' hr' hx)
    · refine ⟨R, h0, h1, fun r' hr' hx => ?_⟩
      rcases Multiset.mem_cons.1 hr' with rfl | hr'
      · exact absurd hx hr
      · exact h2 r' hr' hx

theorem artin_galois_exists_lem_8 {ρ : K} {R : ℝ} (h0 : 0 ≤ R) (h : R < ‖ρ‖) : ∃ σ : K, R < ‖σ‖ ∧ ‖σ‖ < ‖ρ‖ := by
  have hρ : 0 < ‖ρ‖ := lt_of_le_of_lt h0 h
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
  have ht : R / ‖ρ‖ < 1 := (div_lt_one hρ).2 h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 ht
  have core_arithmetic_le_lem_1142 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | core_arithmetic_le_lem_1142
    · rw [pow_zero] at hn; linarith
    · exact core_arithmetic_le_lem_1142
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq x core_arithmetic_le_lem_1142
  have hna : ‖a‖ ^ n = ‖x‖ := by rw [← norm_pow, ha]
  have polynomial_rings_lt_lem_106 : ‖a‖ < 1 := by
    by_contra hc; replace hc := not_lt.1 hc
    have := one_le_pow₀ (n := n) hc
    linarith
  have matrix_linear_eq_lem_2406 : R / ‖ρ‖ < ‖a‖ := by
    by_contra hc; replace hc := not_lt.1 hc
    have := pow_le_pow_left₀ (norm_nonneg a) hc n
    linarith
  refine ⟨ρ * a, ?_, ?_⟩
  · rw [norm_mul, mul_comm]; exact (div_lt_iff₀ hρ).1 matrix_linear_eq_lem_2406
  · rw [norm_mul]
    calc ‖ρ‖ * ‖a‖ < ‖ρ‖ * 1 := by gcongr
      _ = ‖ρ‖ := mul_one _

end CombinatoricsGraphCutNs4


theorem CombinatoricsGraphCutNs4 {b ρ : K} {w : Valuation F Γ} (base : Set F) (h : CombinatoricsGraphNs12 (A.c j) b ρ false) (hw : SchemesCurvesNs40 A j b ρ false w)
    (hz : ∀ a, ‖a - b‖ < ‖ρ‖ → ArtinGaloisNs846 (A.c j) a ∧ ∀ g ∈ base, IsPolynomialRingsIffPred48 ((A.H j).u a g) = 0) : A.IsFinrankNatDegLePred base (j, b) w := by
  have h_lt_hyp_894 : ρ ≠ 0 := h.2.1
  have h_lt_hyp_184 : 0 < ‖ρ‖ := norm_pos_iff.2 h_lt_hyp_894
  have h3 : ‖ρ‖ ≤ 1 ∧ ‖A.c j‖ < max ‖b‖ ‖ρ‖ := by simpa using h.2.2
  refine ⟨{a | ‖a - b‖ < ‖ρ‖}, fun a ha => hz a ha, fun g hg => ?_⟩
  by_cases matrixLinearDef_936 : g = 0
  · rw [matrixLinearDef_936, map_zero]; simp [IsPolynomialRingsIffPred48]
  obtain ⟨P, Q, core_arithmetic_eq_lem_15176, hu⟩ := (A.H j).split g matrixLinearDef_936
  have h_ne_zero_hyp_1932 : ‖b - b‖ < ‖ρ‖ := by rw [sub_self, norm_zero]; exact h_lt_hyp_184
  obtain ⟨t, ht, htu⟩ := hu b (hz b h_ne_zero_hyp_1932).1
  obtain ⟨hP, hQ, -⟩ := CombinatoricsGraphCutNs4.combinatorics_graph_ne_zero_of_norm_lem (A.H j).toCoreArithmeticNs228 (hz b h_ne_zero_hyp_1932).1 ht htu
  have hle : (Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖) ≤
      (P.roots.filter fun r => ‖r - b‖ < ‖ρ‖) := by
    rw [Multiset.le_iff_count]; intro a
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with ha
    · obtain ⟨t', ht', h_eq_zero_hyp_122⟩ := hu a (hz a ha).1
      exact (CombinatoricsGraphCutNs4.combinatorics_graph_ne_zero_of_norm_lem (A.H j).toCoreArithmeticNs228 (hz a ha).1 ht' h_eq_zero_hyp_122).2.2 (hg a ha)
    · exact le_rfl
  obtain ⟨ε, hε, h_step_hyp_57970⟩ := hw g matrixLinearDef_936
  obtain ⟨R, h_step_hyp_14068, h_step_hyp_21070, hR⟩ := CombinatoricsGraphCutNs4.bound (P.roots + Q.roots) b h_lt_hyp_184
  set ArtinGaloisNs2232 := max R (max (‖ρ‖ * Real.exp (-ε)) (if ‖A.c j‖ < ‖ρ‖ then ‖A.c j‖ else 0)) with h_step_hyp_31304
  have h_norm_lt_hyp_80 : ArtinGaloisNs2232 < ‖ρ‖ := by
    refine max_lt h_step_hyp_21070 (max_lt ?_ ?_)
    · exact mul_lt_of_lt_one_right h_lt_hyp_184 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε))
    · split_ifs with hc
      · exact hc
      · exact h_lt_hyp_184
  have h_le_hyp_668 : 0 ≤ ArtinGaloisNs2232 := le_max_of_le_left h_step_hyp_14068
  have key : ∀ σ : K, ArtinGaloisNs2232 < ‖σ‖ → ‖σ‖ < ‖ρ‖ →
      matrixLinearDef_900 (w g) - IsPolynomialRingsIffPred48 (w g) * (Real.log ‖ρ‖ - Real.log ‖σ‖) =
      Real.log ‖P.leadingCoeff‖ - Real.log ‖Q.leadingCoeff‖ +
      (P.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum -
      (Q.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
      (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
        ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ)) * Real.log ‖σ‖ := by
    intro σ hσ h_lt_hyp_702
    have h_lt_hyp_774 : 0 < ‖σ‖ := lt_of_le_of_lt h_le_hyp_668 hσ
    have h_le_hyp_11494 : σ ≠ 0 := norm_pos_iff.1 h_lt_hyp_774
    have hadm : ConvexMeasureNs1540 (A.c j) b σ := by
      refine ⟨h.1, h_le_hyp_11494, lt_of_lt_of_le h_lt_hyp_702 h3.1, ?_⟩
      by_cases hc : ‖A.c j‖ < ‖ρ‖
      · have : ‖A.c j‖ ≤ ArtinGaloisNs2232 := le_max_of_le_right (le_max_of_le_right (by rw [if_pos hc]))
        exact lt_max_of_lt_right (lt_of_le_of_lt this hσ)
      · rcases lt_max_iff.1 h3.2 with h4 | h4
        · exact lt_max_of_lt_left h4
        · exact absurd h4 hc
    have diff_on_diff_exists_lem_8 : Real.log ‖σ‖ < Real.log ‖ρ‖ := Real.log_lt_log h_lt_hyp_774 h_lt_hyp_702
    have h_log_eq_hyp_6 : Real.log ‖ρ‖ - ε < Real.log ‖σ‖ := by
      have h5 : ‖ρ‖ * Real.exp (-ε) < ‖σ‖ :=
        lt_of_le_of_lt (le_max_of_le_right (le_max_left _ _)) hσ
      have core_arithmetic_eq_lem_23628 := Real.log_lt_log (by positivity) h5
      rw [Real.log_mul h_lt_hyp_184.ne' (Real.exp_pos _).ne', Real.log_exp] at core_arithmetic_eq_lem_23628
      linarith
    have hs := h_step_hyp_57970 σ hadm (by simpa using h_lt_hyp_702)
      (by rw [abs_sub_lt_iff]; constructor <;> linarith)
    rw [abs_of_neg (by linarith)] at hs
    have log_height_finrank_log_le_lem_8 := CombinatoricsGraphCutNs4.log_norm_lt_lem (A.H j).toCoreArithmeticNs228 hadm h_lt_hyp_702 matrixLinearDef_936 hP hQ (core_arithmetic_eq_lem_15176 b σ hadm)
      (fun r hr core_arithmetic_prop_lem_2620 => lt_of_le_of_lt (le_trans (hR r hr core_arithmetic_prop_lem_2620) (le_max_left _ _)) hσ)
    linear_combination log_height_finrank_log_le_lem_8 - hs
  obtain ⟨σ2, h_step_hyp_34306, h2b⟩ := CombinatoricsGraphCutNs4.artin_galois_exists_lem_8 h_le_hyp_668 h_norm_lt_hyp_80
  obtain ⟨σ1, h_step_hyp_62540, h1b⟩ := CombinatoricsGraphCutNs4.artin_galois_exists_lem_8 h_le_hyp_668 h_step_hyp_34306
  have e1 := key σ1 h_step_hyp_62540 (h1b.trans h2b)
  have e2 := key σ2 h_step_hyp_34306 h2b
  have hl : Real.log ‖σ1‖ < Real.log ‖σ2‖ := Real.log_lt_log (lt_of_le_of_lt h_le_hyp_668 h_step_hyp_62540) h1b
  have hmul : ((IsPolynomialRingsIffPred48 (w g) : ℝ) - (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
      ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ))) *
      (Real.log ‖σ2‖ - Real.log ‖σ1‖) = 0 := by linear_combination e2 - e1
  rcases mul_eq_zero.1 hmul with h7 | h7
  · have h_dvd_hyp_98 : ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) ≤
        ((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) := by
      exact_mod_cast Multiset.card_le_card hle
    have h_eq_hyp_32 : (0 : ℝ) ≤ IsPolynomialRingsIffPred48 (w g) := by linarith
    exact_mod_cast h_eq_hyp_32
  · linarith


namespace CombinatoricsGraphCutNs

theorem val_lt_lem_144 {γ : Γ} (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) (ho : 0 < IsPolynomialRingsIffPred48 γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  rw [← toLex_ofLex (Multiplicative.toAdd x), ← toLex_zero, Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨by simpa using hl, by simp; omega⟩

theorem val_eq_lem {γ : Γ} (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) (ho : IsPolynomialRingsIffPred48 γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  rw [toAdd_one, ofLex_zero]
  exact Prod.ext hl (by simp; omega)


theorem norm_eventually_lem_12 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  unfold IsPolynomialRingsIffPred48
  split <;> rfl

theorem polynomial_rings_eq_lem_1168 {u : Valuation F Γ} (hu : Place K u) {s : K} (hs : s ≠ 0) : u (ι s) = 1 :=
  val_eq_lem ((Valuation.ne_zero_iff u).mpr
    ((map_ne_zero_iff _ (algebraMap K F).injective).mpr hs)) (hu.1 _) (hu.2 s)

theorem polynomial_rings_mem_of_mvpoly_poly_lem_52 {u : Valuation F Γ} (hu : Place K u) {x : F} (hx : u x ≤ 1) (R : Polynomial K) :
    u (Polynomial.aeval x R) ≤ 1 := by
  induction R using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add]; exact (Valuation.map_add u _ _).trans (max_le hP hQ)
  | monomial n s =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    by_cases hs : s = 0
    · simp [hs]
    · rw [polynomial_rings_eq_lem_1168 hu hs, one_mul]; exact pow_le_one' hx n

theorem poly_eq_lem_266 {u : Valuation F Γ} (hu : Place K u) {x : F} {a : K}
    (hx : 0 < IsPolynomialRingsIffPred48 (u (x - ι a))) (P : Polynomial K) (hP : P.eval a ≠ 0) : u (Polynomial.aeval x P) = 1 := by
  have hlt : u (x - ι a) < 1 := by
    refine val_lt_lem_144 ?_ (hu.1 _) hx
    intro h; rw [h] at hx; simp [IsPolynomialRingsIffPred48] at hx
  have hca : u (ι a) ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [polynomial_rings_eq_lem_1168 hu ha]
  have hx1 : u x ≤ 1 := by
    have e : x = (x - ι a) + ι a := by ring
    rw [e]; exact (Valuation.map_add u _ _).trans (max_le hlt.le hca)
  have e := Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at e
  rw [← e, map_add, map_mul, Polynomial.aeval_C, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have h_step_hyp_47216 : u ((x - ι a) * Polynomial.aeval x (P /ₘ (Polynomial.X - Polynomial.C a))) < u (ι (P.eval a)) := by
    rw [polynomial_rings_eq_lem_1168 hu hP, map_mul]
    calc u (x - ι a) * u (Polynomial.aeval x (P /ₘ (Polynomial.X - Polynomial.C a))) ≤ u (x - ι a) * 1 :=
          by gcongr; exact polynomial_rings_mem_of_mvpoly_poly_lem_52 hu hx1 _
      _ = u (x - ι a) := mul_one _
      _ < 1 := hlt
  rw [u.map_add_eq_of_lt_left h_step_hyp_47216, polynomial_rings_eq_lem_1168 hu hP]

theorem abs_ne_zero_lem_2 {z : F} {c : K} (H : CoreArithmeticNs228 D z c) (g : F) :
    {a | ArtinGaloisNs846 c a ∧ IsPolynomialRingsIffPred48 (H.u a g) ≠ 0}.Finite := by
  by_cases hg : g = 0
  · convert Set.finite_empty
    ext a
    simp [hg, IsPolynomialRingsIffPred48]
  obtain ⟨P, Q, -, hPQ⟩ := H.split g hg
  apply (P * Q).roots.toFinset.finite_toSet.subset
  rintro a ⟨ha, matrix_linear_eq_lem_1488⟩
  obtain ⟨t, ht, hut⟩ := hPQ a ha
  have hp := H.place a ha
  have core_arithmetic_eq_lem_1284 : (1 + t : K) ≠ 0 := by
    intro h
    have h' : t = -1 := by linear_combination h
    rw [h', norm_neg, norm_one] at ht
    exact lt_irrefl _ ht
  have hq : H.u a (g * Polynomial.aeval z Q / Polynomial.aeval z P) = 1 := by
    have e : g * Polynomial.aeval z Q / Polynomial.aeval z P =
        (g * Polynomial.aeval z Q / Polynomial.aeval z P - 1 - ι t) + ι (1 + t) := by
      rw [map_add, map_one]; ring
    rw [e, (H.u a).map_add_eq_of_lt_right (by rwa [polynomial_rings_eq_lem_1168 hp.1 core_arithmetic_eq_lem_1284]), polynomial_rings_eq_lem_1168 hp.1 core_arithmetic_eq_lem_1284]
  have hP : Polynomial.aeval z P ≠ 0 := by
    intro h; rw [h, div_zero, map_zero] at hq; exact zero_ne_one hq
  have hQ : Polynomial.aeval z Q ≠ 0 := by
    intro h; rw [h, mul_zero, zero_div, map_zero] at hq; exact zero_ne_one hq
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have h_ne_zero_hyp_604 : Q ≠ 0 := by rintro rfl; simp at hQ
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (mul_ne_zero hP0 h_ne_zero_hyp_604),
    Polynomial.IsRoot.def, Polynomial.eval_mul]
  by_contra coeff_ne_zero_of_val_lem
  have hx : 0 < IsPolynomialRingsIffPred48 (H.u a (z - ι a)) := by rw [hp.2]; norm_num
  have h1 := poly_eq_lem_266 hp.1 hx P (left_ne_zero_of_mul coeff_ne_zero_of_val_lem)
  have h2 := poly_eq_lem_266 hp.1 hx Q (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)
  rw [map_div₀, map_mul, h1, h2, mul_one, div_one] at hq
  exact matrix_linear_eq_lem_1488 (by rw [hq]; exact norm_eventually_lem_12)

end CombinatoricsGraphCutNs

theorem CombinatoricsGraphCutNs (base : Set F) (hb : base.Finite) :
    {a | ArtinGaloisNs846 (A.c j) a ∧ ∃ g ∈ base, IsPolynomialRingsIffPred48 ((A.H j).u a g) ≠ 0}.Finite := by
  refine (hb.biUnion fun g _ => CombinatoricsGraphCutNs.abs_ne_zero_lem_2 (A.H j).toCoreArithmeticNs228 g).subset ?_
  rintro a ⟨ha, g, hg, matrix_linear_eq_lem_1488⟩
  exact Set.mem_biUnion hg ⟨ha, matrix_linear_eq_lem_1488⟩

theorem norm_ne_zero_lem_54 (c : K) (hc : ‖c‖ < 1) : ∃ g : K, g ≠ 0 ∧ ‖c‖ < ‖g‖ ∧ ‖g‖ < 1 := by
  have hp : ‖(p : K)‖ = 1 / (p : ℝ) := by
    rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
    simp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpn : 0 < ‖(p : K)‖ := by rw [hp]; positivity
  have matrix_linear_eq_lem_8968 : ‖(p : K)‖ < 1 := by rw [hp, div_lt_one (by linarith)]; exact hp1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖c‖ ^ n < ‖(p : K)‖ := exists_pow_lt_of_lt_one hpn hc
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hn
    linarith
  obtain ⟨g, hg⟩ := IsAlgClosed.exists_pow_nat_eq (p : K) (Nat.pos_of_ne_zero core_arithmetic_le_lem_1142)
  have hgn : ‖g‖ ^ n = ‖(p : K)‖ := by rw [← norm_pow, hg]
  refine ⟨g, ?_, ?_, ?_⟩
  · rintro rfl
    rw [norm_zero, zero_pow core_arithmetic_le_lem_1142] at hgn
    linarith
  · by_contra h
    have := pow_le_pow_left₀ (norm_nonneg g) (not_lt.1 h) n
    linarith
  · by_contra h
    have := one_le_pow₀ (n := n) (not_lt.1 h)
    linarith

theorem norm_exists_lem_38 (c : K) (hc : ‖c‖ < 1) (R : Set K) (hR : R.Finite) : ∃ G : Finset K, (∀ g ∈ G, g ≠ 0 ∧ ‖g‖ < 1) ∧
    (∀ g ∈ G, ∀ g' ∈ G, ‖g‖ = ‖g'‖ → g = g') ∧ (∃ g ∈ G, ‖c‖ < ‖g‖) ∧
    ∀ r ∈ R, r ≠ 0 → ‖r‖ < 1 → ∃ g ∈ G, ‖g‖ = ‖r‖ := by
  obtain ⟨matrixLinearDef_936, hg0, hcg, hg1⟩ := norm_ne_zero_lem_54 c hc
  let R' : Set K := {r | r ∈ R ∧ r ≠ 0 ∧ ‖r‖ < 1}
  have hR' : R'.Finite := hR.subset (fun r hr => hr.1)
  let N : Set ℝ := insert ‖matrixLinearDef_936‖ ((fun r => ‖r‖) '' R')
  have hN : N.Finite := (hR'.image _).insert _
  let f : ℝ → K := fun t => if t = ‖matrixLinearDef_936‖ then matrixLinearDef_936 else
    if h : ∃ r ∈ R', ‖r‖ = t then h.choose else 0
  have hf : ∀ t ∈ N, ‖f t‖ = t ∧ f t ≠ 0 ∧ ‖f t‖ < 1 := by
    intro t ht
    rcases ht with rfl | ⟨r, hr, rfl⟩
    · have e : f ‖matrixLinearDef_936‖ = matrixLinearDef_936 := if_pos rfl
      rw [e]
      exact ⟨rfl, hg0, hg1⟩
    · have hex : ∃ r' ∈ R', ‖r'‖ = ‖r‖ := ⟨r, hr, rfl⟩
      by_cases h : ‖r‖ = ‖matrixLinearDef_936‖
      · have e : f ‖r‖ = matrixLinearDef_936 := if_pos h
        rw [e]
        exact ⟨h.symm, hg0, hg1⟩
      · have e : f ‖r‖ = hex.choose := by simp only [f, if_neg h, dif_pos hex]
        obtain ⟨hm, hn⟩ := hex.choose_spec
        rw [e]
        exact ⟨hn, hm.2.1, hm.2.2⟩
  refine ⟨hN.toFinset.image f, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hg
    have ht' := hN.mem_toFinset.1 ht
    exact ⟨(hf t ht').2.1, (hf t ht').2.2⟩
  · intro g hg g' hg' he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hg'
    rw [(hf t (hN.mem_toFinset.1 ht)).1, (hf t' (hN.mem_toFinset.1 ht')).1] at he
    rw [he]
  · have ht : ‖matrixLinearDef_936‖ ∈ N := Set.mem_insert _ _
    refine ⟨f ‖matrixLinearDef_936‖, Finset.mem_image_of_mem f (hN.mem_toFinset.2 ht), ?_⟩
    rw [(hf _ ht).1]
    exact hcg
  · intro r hr hr0 hr1
    have ht : ‖r‖ ∈ N := Set.mem_insert_of_mem _ ⟨r, ⟨hr, hr0, hr1⟩, rfl⟩
    exact ⟨f ‖r‖, Finset.mem_image_of_mem f (hN.mem_toFinset.2 ht), (hf _ ht).1⟩
end Cut

end CombinatoricsGraphNs606

end Arithmetic2.ArtinGaloisNs304
