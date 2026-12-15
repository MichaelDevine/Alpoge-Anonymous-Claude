import Proofs.SchemesCurves.ArtinGaloisNs780FinPlaceDet
import Proofs.CoreArithmetic.ArtinGaloisNs780PolynomialRingsNs712

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070

theorem artin_galois_le_of_val_lem {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : x ≤ y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y ≤ IsPolynomialRingsIffPred48 x := by
  lift x to Multiplicative (ℝ ×ₗ ℤ) using hx
  lift y to Multiplicative (ℝ ×ₗ ℤ) using hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [matrixLinearDef_900, IsPolynomialRingsIffPred48]

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)
local notation "ι" => algebraMap K F

theorem abs_ne_zero_lem_330 {g h : F} (d : S.Dir) (a : S.w d g ≤ S.w d h) : S.polynomial_rings_lt_lem_158 g ≤ S.polynomial_rings_lt_lem_158 h := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hh : h ≠ 0 := by rintro rfl; simp [hg] at a
  rw [artin_galois_le_of_val_lem (by simpa using hg) (by simpa using hh)] at a ⊢
  rw [S.size, S.size] at a
  rw [S.prop_fld_810, S.prop_fld_810]
  exact a.imp id fun b => ⟨b.1, le_rfl⟩
theorem core_arithmetic_lt_lem_164 {g h : F} (d : S.Dir) (a : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g < S.w d h :=
  lt_of_not_ge fun b => a.not_ge (abs_ne_zero_lem_330 S d b)
theorem core_arithmetic_lt_lem_446 {g : F} (d : S.Dir) (a : S.polynomial_rings_lt_lem_158 g < 1) : S.w d g < 1 := by
  simpa using core_arithmetic_lt_lem_164 S (h := 1) d (by simpa using a)
theorem core_arithmetic_iff_lem_824 {g : F} {c : K} (d : S.Dir) (hg : g ≠ 0) (a : S.polynomial_rings_lt_lem_158 g = S.polynomial_rings_lt_lem_158 (ι c)) :
    S.w d g ≤ S.w d (ι c) ↔ 0 ≤ IsPolynomialRingsIffPred48 (S.w d g) := by
  have hc : ι c ≠ 0 := fun e => by simp [e, hg] at a
  rw [artin_galois_le_of_val_lem (by simpa using hg) ((S.w d).ne_zero_iff.2 hc), S.size, S.size, a, S.const]
  simp

abbrev CoreArithmeticNs2294 : Type := IsLocalRing.ResidueField S.polynomial_rings_lt_lem_158.valuationSubring
def matrixLinearDef_666 (f : F) : CoreArithmeticNs2294 S := if h : S.polynomial_rings_lt_lem_158 f ≤ 1 then IsLocalRing.residue S.polynomial_rings_lt_lem_158.valuationSubring ⟨f, h⟩ else 0
variable {S} {f g : F}
theorem matrix_linear_eq_lem_8380 (a : S.polynomial_rings_lt_lem_158 f ≤ 1) : matrixLinearDef_666 S f = IsLocalRing.residue S.polynomial_rings_lt_lem_158.valuationSubring ⟨f, a⟩ := dif_pos a
theorem matrix_linear_mem_lem_1624 (a : S.polynomial_rings_lt_lem_158 f ≤ 1) (b : S.polynomial_rings_lt_lem_158 g ≤ 1) : matrixLinearDef_666 S (f + g) = matrixLinearDef_666 S f + matrixLinearDef_666 S g := by
  rw [matrix_linear_eq_lem_8380 a, matrix_linear_eq_lem_8380 b, matrix_linear_eq_lem_8380 (S.polynomial_rings_lt_lem_158.map_add_le a b), ← map_add]; rfl
theorem core_arithmetic_le_lem_110 (a : S.polynomial_rings_lt_lem_158 f ≤ 1) (b : S.polynomial_rings_lt_lem_158 g ≤ 1) : S.polynomial_rings_lt_lem_158 (f * g) ≤ 1 := by rw [map_mul]; exact mul_le_one' a b
theorem matrix_linear_mem_lem_1366 (a : S.polynomial_rings_lt_lem_158 f ≤ 1) (b : S.polynomial_rings_lt_lem_158 g ≤ 1) : matrixLinearDef_666 S (f * g) = matrixLinearDef_666 S f * matrixLinearDef_666 S g := by
  rw [matrix_linear_eq_lem_8380 a, matrix_linear_eq_lem_8380 b, matrix_linear_eq_lem_8380 (core_arithmetic_le_lem_110 a b), ← map_mul]; rfl
theorem matrix_linear_mem_lem_1402 : matrixLinearDef_666 S 1 = 1 := by rw [matrix_linear_eq_lem_8380 (by simp)]; exact map_one _
theorem matrix_linear_eq_zero_lem_638 (a : S.polynomial_rings_lt_lem_158 f ≤ 1) : matrixLinearDef_666 S f = 0 ↔ S.polynomial_rings_lt_lem_158 f < 1 := by
  rw [matrix_linear_eq_lem_8380 a, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
theorem core_arithmetic_eq_zero_lem_802 (a : S.polynomial_rings_lt_lem_158 f < 1) : matrixLinearDef_666 S f = 0 := (matrix_linear_eq_zero_lem_638 a.le).2 a
theorem matrix_linear_mem_lem_964 (a : S.polynomial_rings_lt_lem_158 f ≤ 1) (b : S.polynomial_rings_lt_lem_158 g ≤ 1) : matrixLinearDef_666 S (f - g) = matrixLinearDef_666 S f - matrixLinearDef_666 S g := by
  rw [eq_sub_iff_add_eq, ← matrix_linear_mem_lem_1624 (S.polynomial_rings_lt_lem_158.map_sub_le a b) b, sub_add_cancel]
theorem matrix_linear_iff_lem_860 (a : S.polynomial_rings_lt_lem_158 f ≤ 1) (b : S.polynomial_rings_lt_lem_158 g ≤ 1) : matrixLinearDef_666 S f = matrixLinearDef_666 S g ↔ S.polynomial_rings_lt_lem_158 (f - g) < 1 := by
  rw [← matrix_linear_eq_zero_lem_638 (S.polynomial_rings_lt_lem_158.map_sub_le a b), matrix_linear_mem_lem_964 a b, sub_eq_zero]
theorem val_iff_lem_400 (x : CoreArithmeticNs2294 S) : ∃ f, S.polynomial_rings_lt_lem_158 f ≤ 1 ∧ matrixLinearDef_666 S f = x := by
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective x
  exact ⟨f, f.2, matrix_linear_eq_lem_8380 f.2⟩
def up (x : CoreArithmeticNs2294 S) : F := (val_iff_lem_400 x).choose
theorem core_arithmetic_le_lem_72 (x : CoreArithmeticNs2294 S) : S.polynomial_rings_lt_lem_158 (up x) ≤ 1 := (val_iff_lem_400 x).choose_spec.1
theorem core_arithmetic_lt_lem_316 (a : S.polynomial_rings_lt_lem_158 f ≤ 1) : S.polynomial_rings_lt_lem_158 (up (matrixLinearDef_666 S f) - f) < 1 := (matrix_linear_iff_lem_860 (core_arithmetic_le_lem_72 _) a).1 (val_iff_lem_400 _).choose_spec.2
def polynomial_rings_eq_lem_2610 (d : S.Dir) (x : CoreArithmeticNs2294 S) : Γ := if x = 0 then 0 else S.w d (up x)
theorem core_arithmetic_eq_zero_lem_624 (d : S.Dir) (a : S.polynomial_rings_lt_lem_158 f = 1) : polynomial_rings_eq_lem_2610 d (matrixLinearDef_666 S f) = S.w d f := by
  rw [polynomial_rings_eq_lem_2610, if_neg (fun e => ((matrix_linear_eq_zero_lem_638 a.le).1 e).ne a)]
  exact (S.w d).map_eq_of_sub_lt (core_arithmetic_lt_lem_164 S d (a ▸ core_arithmetic_lt_lem_316 a.le))
theorem core_arithmetic_eq_zero_lem_590 (d : S.Dir) : polynomial_rings_eq_lem_2610 d 0 = 0 := if_pos rfl
theorem abs_exists_lem_370 (d : S.Dir) (a : S.polynomial_rings_lt_lem_158 f ≤ 1) : polynomial_rings_eq_lem_2610 d (matrixLinearDef_666 S f) ≤ S.w d f := by
  rcases a.lt_or_eq with b | b
  · rw [core_arithmetic_eq_zero_lem_802 b, core_arithmetic_eq_zero_lem_590]; exact zero_le'
  · exact (core_arithmetic_eq_zero_lem_624 d b).le
theorem core_arithmetic_exists_lem_896 (x : CoreArithmeticNs2294 S) : x = 0 ∨ ∃ f, S.polynomial_rings_lt_lem_158 f = 1 ∧ matrixLinearDef_666 S f = x := by
  obtain ⟨f, a, rfl⟩ := val_iff_lem_400 x
  exact a.lt_or_eq.imp core_arithmetic_eq_zero_lem_802 fun b => ⟨f, b, rfl⟩
def val (d : S.Dir) : Valuation (CoreArithmeticNs2294 S) Γ where
  toFun := polynomial_rings_eq_lem_2610 d
  map_zero' := core_arithmetic_eq_zero_lem_590 d
  map_one' := by rw [← matrix_linear_mem_lem_1402, core_arithmetic_eq_zero_lem_624 d (by simp), map_one]
  map_mul' x y := by
    rcases core_arithmetic_exists_lem_896 x with rfl | ⟨f, a, rfl⟩
    · rw [zero_mul, core_arithmetic_eq_zero_lem_590, zero_mul]
    rcases core_arithmetic_exists_lem_896 y with rfl | ⟨g, b, rfl⟩
    · rw [mul_zero, core_arithmetic_eq_zero_lem_590, mul_zero]
    rw [← matrix_linear_mem_lem_1366 a.le b.le, core_arithmetic_eq_zero_lem_624 d a, core_arithmetic_eq_zero_lem_624 d b, core_arithmetic_eq_zero_lem_624 d (by rw [map_mul, a, b, one_mul]), map_mul]
  map_add_le_max' x y := by
    show polynomial_rings_eq_lem_2610 d (x + y) ≤ max (polynomial_rings_eq_lem_2610 d x) (polynomial_rings_eq_lem_2610 d y)
    rcases core_arithmetic_exists_lem_896 x with rfl | ⟨f, a, rfl⟩
    · rw [zero_add]; exact le_max_right _ _
    rcases core_arithmetic_exists_lem_896 y with rfl | ⟨g, b, rfl⟩
    · rw [add_zero]; exact le_max_left _ _
    rw [← matrix_linear_mem_lem_1624 a.le b.le, core_arithmetic_eq_zero_lem_624 d a, core_arithmetic_eq_zero_lem_624 d b]
    exact (abs_exists_lem_370 d (S.polynomial_rings_lt_lem_158.map_add_le a.le b.le)).trans ((S.w d).map_add f g)
theorem core_arithmetic_eq_lem_46 (d : S.Dir) (x : CoreArithmeticNs2294 S) : val d x = polynomial_rings_eq_lem_2610 d x := rfl
variable (S) in
def IsAbelianHeightsLePred24 : Subfield (CoreArithmeticNs2294 S) where
  carrier := {x | ∃ c : K, S.polynomial_rings_lt_lem_158 (ι c) ≤ 1 ∧ matrixLinearDef_666 S (ι c) = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact core_arithmetic_le_lem_110 ha hb, by rw [map_mul, matrix_linear_mem_lem_1366 ha hb]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, matrix_linear_mem_lem_1402]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, by rw [map_add]; exact S.polynomial_rings_lt_lem_158.map_add_le ha hb, by rw [map_add, matrix_linear_mem_lem_1624 ha hb]⟩
  zero_mem' := ⟨0, by simp, core_arithmetic_eq_zero_lem_802 (by simp)⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨-a, by simpa using ha, ?_⟩
    rw [map_neg, ← zero_sub, matrix_linear_mem_lem_964 (by simp) ha, core_arithmetic_eq_zero_lem_802 (by simp), zero_sub]
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    rcases ha.lt_or_eq with b | b
    · exact ⟨0, by simp, by rw [core_arithmetic_eq_zero_lem_802 b, inv_zero, core_arithmetic_eq_zero_lem_802 (by simp)]⟩
    · have h0 : ι a ≠ 0 := fun e => by simp [e] at b
      have h1 : S.polynomial_rings_lt_lem_158 (ι a⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, b, inv_one]
      refine ⟨a⁻¹, h1, eq_inv_of_mul_eq_one_left ?_⟩
      rw [← matrix_linear_mem_lem_1366 h1 ha, map_inv₀, inv_mul_cancel₀ h0, matrix_linear_mem_lem_1402]

theorem norm_ne_zero_lem_56 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
theorem combinatorics_graph_iff_lem_358 (a : S.polynomial_rings_lt_lem_158 f < 1) (b : S.polynomial_rings_lt_lem_158 g ≤ 1) : S.polynomial_rings_lt_lem_158 (f * g) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le a b

theorem core_arithmetic_exists_lem_1214 (h : LevelSeven.IsCoreArithmeticExistsPred284 S ∅) : ∃ c : K, c ≠ 0 ∧ (∀ g, S.polynomial_rings_lt_lem_158 (D g / ι c) ≤ S.polynomial_rings_lt_lem_158 g) ∧
    (∀ g, S.polynomial_rings_lt_lem_158 g ≤ 1 → S.polynomial_rings_lt_lem_158 (D g / ι c) < 1 → ∃ a, S.polynomial_rings_lt_lem_158 a ≤ 1 ∧ S.polynomial_rings_lt_lem_158 (g - a * a) < 1) ∧
    ∀ g d, S.polynomial_rings_lt_lem_158 g = 1 → S.polynomial_rings_lt_lem_158 (D g / ι c) = 1 → S.w d g ≤ 1 → S.w d (D g / ι c) ≤ 1 := by
  obtain ⟨τ, ⟨⟨h0, h1, h2⟩, h3⟩, h4, h5⟩ := h
  obtain ⟨c, hc⟩ := S.scale (D τ / τ)
  have c0 : ι c ≠ 0 := fun e => by simp [e, h0, h4] at hc
  have p1 : 0 < S.polynomial_rings_lt_lem_158 (ι c) := zero_lt_iff.2 (S.polynomial_rings_lt_lem_158.ne_zero_iff.2 c0)
  have p2 : 0 < S.polynomial_rings_lt_lem_158 τ := zero_lt_iff.2 (S.polynomial_rings_lt_lem_158.ne_zero_iff.2 h0)
  have e : S.polynomial_rings_lt_lem_158 (D τ) = S.polynomial_rings_lt_lem_158 (ι c) * S.polynomial_rings_lt_lem_158 τ := by rw [← hc, ← map_mul, div_mul_cancel₀ _ h0]
  have hE : ∀ g, S.polynomial_rings_lt_lem_158 (D g / ι c) ≤ S.polynomial_rings_lt_lem_158 g := fun g => by
    have := h3 g
    rw [map_mul, e, ← mul_assoc] at this
    rw [map_div₀, div_le_iff₀ p1]; exact le_of_mul_le_mul_right this p2
  refine ⟨c, fun z => c0 (by rw [z, map_zero]), hE, fun g hg hD => ?_, fun g d hg hD hd => ?_⟩
  · obtain ⟨a, b, hr⟩ := h2 g
    have r1 : S.polynomial_rings_lt_lem_158 (g - a ^ 2 - τ * b ^ 2) < 1 := hr.trans_lt (mul_lt_one_of_lt_of_le norm_ne_zero_lem_56 hg)
    have r2 : S.polynomial_rings_lt_lem_158 (a ^ 2 + τ * b ^ 2) ≤ 1 := by
      have := S.polynomial_rings_lt_lem_158.map_sub_le hg r1.le
      rwa [show g - (g - a ^ 2 - τ * b ^ 2) = a ^ 2 + τ * b ^ 2 by ring] at this
    rw [h1, max_le_iff] at r2
    have ha : S.polynomial_rings_lt_lem_158 a ≤ 1 := (pow_le_one_iff_of_nonneg zero_le' two_ne_zero).1 r2.1
    have hb : S.polynomial_rings_lt_lem_158 (τ * b * (D b / ι c)) ≤ 1 := by
      refine le_trans ?_ r2.2
      rw [map_mul, map_mul, mul_assoc, pow_two]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hE b))
    have matrix_linear_le_lem_238 : S.polynomial_rings_lt_lem_158 (D τ / ι c * b ^ 2) < 1 := by
      have := S.polynomial_rings_lt_lem_158.map_sub_lt (S.polynomial_rings_lt_lem_158.map_sub_lt (S.polynomial_rings_lt_lem_158.map_sub_lt hD ((hE _).trans_lt r1))
        (combinatorics_graph_iff_lem_358 norm_ne_zero_lem_56 (core_arithmetic_le_lem_110 ha ((hE a).trans ha)))) (combinatorics_graph_iff_lem_358 norm_ne_zero_lem_56 hb)
      convert this using 2
      simp only [map_sub, pow_two, Derivation.leibniz, smul_eq_mul]; ring
    rw [map_mul, map_div₀, e, mul_div_cancel_left₀ _ p1.ne', ← map_mul] at matrix_linear_le_lem_238
    refine ⟨a, ha, ?_⟩
    have := S.polynomial_rings_lt_lem_158.map_add_lt r1 matrix_linear_le_lem_238
    rwa [show g - a ^ 2 - τ * b ^ 2 + τ * b ^ 2 = g - a * a by ring] at this
  · have matrixLinearDef_936 : g ≠ 0 := fun z => by simp [z] at hg
    rw [map_div₀, div_eq_one_iff_eq      p1.ne'] at hD
    have d0 : D g ≠ 0 := fun z => by     rw [z, map_zero] at hD; exact p1.ne hD
    have := (h5 g matrixLinearDef_936 (by rw [map_mul, hD, hg, one_mul, e]) d).2.1
      ((core_arithmetic_iff_lem_824 S (c := 1) d matrixLinearDef_936 (by simpa using hg)).1 (by simpa using hd))
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 c0))]
    exact (core_arithmetic_iff_lem_824 S d d0 hD).2 this

theorem core_arithmetic_eq_lem_19682 {c : K} (hE : ∀ g, S.polynomial_rings_lt_lem_158 (D g / ι c) ≤ S.polynomial_rings_lt_lem_158 g) (a : S.polynomial_rings_lt_lem_158 f ≤ 1) :
    matrixLinearDef_666 S (D (up (matrixLinearDef_666 S f)) / ι c) = matrixLinearDef_666 S (D f / ι c) := by
  rw [matrix_linear_iff_lem_860 ((hE _).trans (core_arithmetic_le_lem_72 _)) ((hE _).trans a), ← sub_div, ← map_sub]
  exact (hE _).trans_lt (core_arithmetic_lt_lem_316 a)

def toPolynomialRingsNs712 (h : LevelSeven.IsCoreArithmeticExistsPred284 S ∅) : PolynomialRingsNs712 (CoreArithmeticNs2294 S) where
  D := S.Dir
  v := val
  C := IsAbelianHeightsLePred24 S
  two := by rw [← one_add_one_eq_two, ← matrix_linear_mem_lem_1402, ← matrix_linear_mem_lem_1624 (by simp) (by simp), one_add_one_eq_two, core_arithmetic_eq_zero_lem_802 norm_ne_zero_lem_56]
  const := by
    rintro d _ ⟨c, hc, rfl⟩
    refine (abs_exists_lem_370 d hc).trans ?_
    rcases hc.lt_or_eq with b | b
    · exact (core_arithmetic_lt_lem_446 S d b).le
    · simpa using (core_arithmetic_iff_lem_824 S (c := 1) d (fun z => by simp [z] at b) (by simpa using b)).2 (S.const d c).ge
  reg x hx := by
    rcases core_arithmetic_exists_lem_896 x with rfl | ⟨f, a, rfl⟩
    · exact (IsAbelianHeightsLePred24 S).zero_mem
    obtain ⟨c, hc⟩ := S.regular f fun d => core_arithmetic_eq_zero_lem_624 d a ▸ hx d
    have h1 : S.polynomial_rings_lt_lem_158 (ι c) ≤ 1 := by simpa using S.polynomial_rings_lt_lem_158.map_sub_le a.le hc.le
    exact ⟨c, h1, ((matrix_linear_iff_lem_860 a.le h1).2 hc).symm⟩
  deriv_sum_eq_of_coeff_lem x := matrixLinearDef_666 S (D (up x) / ι (core_arithmetic_exists_lem_1214 h).choose)
  polynomial_rings_eq_lem_3376 x y := by
    have hE := (core_arithmetic_exists_lem_1214 h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := val_iff_lem_400 x
    obtain ⟨g, b, rfl⟩ := val_iff_lem_400 y
    rw [← matrix_linear_mem_lem_1624 a b, core_arithmetic_eq_lem_19682 hE a, core_arithmetic_eq_lem_19682 hE b, core_arithmetic_eq_lem_19682 hE (S.polynomial_rings_lt_lem_158.map_add_le a b), map_add, add_div,
      matrix_linear_mem_lem_1624 ((hE _).trans a) ((hE _).trans b)]
  prop_fld_2320 x y := by
    have hE := (core_arithmetic_exists_lem_1214 h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := val_iff_lem_400 x
    obtain ⟨g, b, rfl⟩ := val_iff_lem_400 y
    have a2 := core_arithmetic_le_lem_110 a a
    rw [pow_two, ← matrix_linear_mem_lem_1366 a a, ← matrix_linear_mem_lem_1366 a2 b, core_arithmetic_eq_lem_19682 hE b, core_arithmetic_eq_lem_19682 hE (core_arithmetic_le_lem_110 a2 b), ← matrix_linear_mem_lem_1366 a2 ((hE _).trans b),
      matrix_linear_iff_lem_860 ((hE _).trans (core_arithmetic_le_lem_110 a2 b)) (core_arithmetic_le_lem_110 a2 ((hE _).trans b))]
    convert combinatorics_graph_iff_lem_358 norm_ne_zero_lem_56 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 a b) ((hE f).trans a)) using 2
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  coeff_sum_exists_lem_4 := by
    rw [← matrix_linear_mem_lem_1402, core_arithmetic_eq_lem_19682 (core_arithmetic_exists_lem_1214 h).choose_spec.2.1 (by simp)]; exact core_arithmetic_eq_zero_lem_802 (by simp)
  ker x hx := by
    obtain ⟨-, hE, h2, -⟩ := (core_arithmetic_exists_lem_1214 h).choose_spec
    obtain ⟨f, a, rfl⟩ := val_iff_lem_400 x
    rw [core_arithmetic_eq_lem_19682 hE a, matrix_linear_eq_zero_lem_638 ((hE _).trans a)] at hx
    obtain ⟨b, hb, e⟩ := h2 f a hx
    exact ⟨matrixLinearDef_666 S b, by rw [pow_two, ← matrix_linear_mem_lem_1366 hb hb, matrix_linear_iff_lem_860 a (core_arithmetic_le_lem_110 hb hb)]; exact e⟩
  schemes_curves_le_lem_428 d x hx := by
    obtain ⟨-, hE, -, h3⟩ := (core_arithmetic_exists_lem_1214 h).choose_spec
    obtain ⟨f, a, rfl⟩ := val_iff_lem_400 x
    rw [core_arithmetic_eq_lem_19682 hE a]
    refine (abs_exists_lem_370 d ((hE _).trans a)).trans ?_
    rcases ((hE f).trans a).lt_or_eq with b | b
    · exact (core_arithmetic_lt_lem_446 S d b).le
    · have a1 : S.polynomial_rings_lt_lem_158 f = 1 := le_antisymm a (b ▸ hE f)
      exact h3 f d a1 b (core_arithmetic_eq_zero_lem_624 d a1 ▸ hx)

end Arithmetic2.ArtinGaloisNs780
