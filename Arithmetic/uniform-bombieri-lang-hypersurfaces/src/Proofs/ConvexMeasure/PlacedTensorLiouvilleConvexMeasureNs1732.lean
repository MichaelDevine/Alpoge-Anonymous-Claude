module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2
public import Proofs.CoreArithmetic.WittSubspaceNs50OutCoreArithmeticEq
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart8

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

def ConvexMeasureNs1732 (f : Nat.Primes → ℝ≥0∞) : Prop := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞

namespace ConvexMeasureNs1732
variable {f g : Nat.Primes → ℝ≥0∞}

theorem mvpoly_poly_eq_lem_20 : ConvexMeasureNs1732 fun _ => 0 := by simp [ConvexMeasureNs1732]
theorem mono (hg : ConvexMeasureNs1732 g) (h : ∀ ℓ, f ℓ ≤ g ℓ) : ConvexMeasureNs1732 f :=
  ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact h ℓ)
theorem add (hf : ConvexMeasureNs1732 f) (hg : ConvexMeasureNs1732 g) : ConvexMeasureNs1732 fun ℓ => f ℓ + g ℓ := by
  simp only [ConvexMeasureNs1732, mul_add, ENNReal.tsum_add]
  exact ENNReal.add_ne_top.2 ⟨hf, hg⟩
theorem core_arithmetic_exists_lem_6 (hf : ConvexMeasureNs1732 f) (ℓ : Nat.Primes) : f ℓ ≠ ∞ := fun h => by
  have hl : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have := ENNReal.ne_top_of_tsum_ne_top hf ℓ
  rw [h, ENNReal.mul_top (by simpa using hl)] at this
  exact this rfl
theorem log_prime_abs_le_lem (hf : ConvexMeasureNs1732 f) : Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using
    ENNReal.summable_toReal hf
theorem convex_measure_eq_of_log_prime_lem (hf : ConvexMeasureNs1732 f) {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    Summable fun ℓ => w ℓ * (f ℓ).toReal :=
  (hf.log_prime_abs_le_lem.mul_left c).of_norm_bounded fun ℓ => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw ℓ) ENNReal.toReal_nonneg
end ConvexMeasureNs1732

namespace MatrixLinearNs110
variable {A : MatrixLinearNs110}

private theorem matrix_eq_of_prime_lem_12 (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.matrixMatrixPrimeDef ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (matrix_linear_prop_lem_1388 S S') =
      (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (S ⊔ S')) (A.IsPolynomialRingsExistsPred102 ℓ S ⊔ A.IsPolynomialRingsExistsPred102 ℓ S') := by
  have : matrixMatrixDef_262 ℚ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [matrixMatrixDef_262]
  rw [matrixMatrixPrimeDef, this, A.prop_fld_1888, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem_624]
  simp only [CoreArithmeticNs170.Sub.matrix_eq_lem]

variable (A) in
abbrev ConvexMeasureNs1974 := A.M.Sub Unit × ∀ ℓ, (A.pl ℓ).T.toCoreArithmeticNs170.Sub Unit

instance : IsModularLattice A.ConvexMeasureNs1974 where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

def core_arithmetic_eq_lem_10314 (S : A.M.Sub Unit) : A.ConvexMeasureNs1974 := (S, fun ℓ => A.IsPolynomialRingsExistsPred102 ℓ S)

namespace ConvexMeasureNs1974
def propIndicator (a : A.ConvexMeasureNs1974) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ a.1) (a.2 ℓ)

structure CoreArithmeticNs3170 (a : A.ConvexMeasureNs1974) : Prop where
  word : A.ConvexMeasureNs104 a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.IsPolynomialRingsExistsPred102 ℓ a.1
  fin : ConvexMeasureNs1732 a.propIndicator

variable {a b : A.ConvexMeasureNs1974}

theorem convex_measure_eq_zero_of_prime_lem_4 (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (core_arithmetic_eq_lem_10314 S).propIndicator ℓ = 0 := (A.pl ℓ).T.convex_measure_eq_zero_lem_766 le_rfl

theorem prime_eq_lem_234 {S : A.M.Sub Unit} (h : A.ConvexMeasureNs104 S) : (core_arithmetic_eq_lem_10314 S).CoreArithmeticNs3170 :=
  ⟨h, fun _ => le_rfl, ConvexMeasureNs1732.mvpoly_poly_eq_lem_20.mono fun ℓ => (convex_measure_eq_zero_of_prime_lem_4 S ℓ).le⟩

theorem convex_measure_eq_of_prime_lem_30 (ha : a.CoreArithmeticNs3170) (hb : b.CoreArithmeticNs3170) (ℓ : Nat.Primes) :
    (a ⊔ b).propIndicator ℓ + (a ⊓ b).propIndicator ℓ =
      a.propIndicator ℓ + b.propIndicator ℓ + (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (a.1 ⊔ b.1)) (A.IsPolynomialRingsExistsPred102 ℓ a.1 ⊔ A.IsPolynomialRingsExistsPred102 ℓ b.1) := by
  have hle : A.IsPolynomialRingsExistsPred102 ℓ a.1 ⊔ A.IsPolynomialRingsExistsPred102 ℓ b.1 ≤ A.IsPolynomialRingsExistsPred102 ℓ (a.1 ⊔ b.1) := (A.IsPolynomialRingsExistsPred102 ℓ).mono.le_map_sup _ _
  simp only [propIndicator, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [matrix_eq_lem_1782, (A.pl ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.pl ℓ).T.core_arithmetic_eq_lem_17832 (ha.le ℓ) (hb.le ℓ), add_comm]

variable (d : ConvexMeasureNs62 A)
include d

theorem convex_measure_eq_lem_3358 (ha : a.CoreArithmeticNs3170) (hb : b.CoreArithmeticNs3170) :
    ConvexMeasureNs1732 fun ℓ => (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (a.1 ⊔ b.1)) (A.IsPolynomialRingsExistsPred102 ℓ a.1 ⊔ A.IsPolynomialRingsExistsPred102 ℓ b.1) := by
  simp only [← matrix_eq_of_prime_lem_12]
  exact d.summable _ _ (convex_measure_eq_lem_7706 ha.word hb.word)

theorem CoreArithmeticNs3170.abs_eq_lem_14 (ha : a.CoreArithmeticNs3170) (hb : b.CoreArithmeticNs3170) : (a ⊔ b).CoreArithmeticNs3170 where
  word := convex_measure_eq_lem_6516 ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.IsPolynomialRingsExistsPred102 ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (convex_measure_eq_lem_3358 d ha hb)).mono fun ℓ =>
    le_self_add.trans (convex_measure_eq_of_prime_lem_30 ha hb ℓ).le

theorem CoreArithmeticNs3170.convex_measure_prop_lem_8 (ha : a.CoreArithmeticNs3170) (hb : b.CoreArithmeticNs3170) : (a ⊓ b).CoreArithmeticNs3170 where
  word := convex_measure_eq_lem_690 ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (matrix_eq_lem_1782 ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (convex_measure_eq_lem_3358 d ha hb)).mono fun ℓ =>
    le_add_self.trans (convex_measure_eq_of_prime_lem_30 ha hb ℓ).le

theorem sum_eq_of_log_prime_lem_2 (ha : a.CoreArithmeticNs3170) (hb : b.CoreArithmeticNs3170) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).propIndicator ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).propIndicator ℓ).toReal =
      ∑' ℓ, w ℓ * (a.propIndicator ℓ).toReal + ∑' ℓ, w ℓ * (b.propIndicator ℓ).toReal + ∑' ℓ, w ℓ * A.matrixPrimeDef_8 ℓ a.1 b.1 := by
  have hs := convex_measure_eq_lem_3358 d ha hb
  rw [← ((ha.abs_eq_lem_14 d hb).fin.convex_measure_eq_of_log_prime_lem hw).tsum_add ((ha.convex_measure_prop_lem_8 d hb).fin.convex_measure_eq_of_log_prime_lem hw),
    ← (ha.fin.convex_measure_eq_of_log_prime_lem hw).tsum_add (hb.fin.convex_measure_eq_of_log_prime_lem hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.convex_measure_eq_of_log_prime_lem hw).add (hb.fin.convex_measure_eq_of_log_prime_lem hw)).tsum_add (hs.convex_measure_eq_of_log_prime_lem hw))
  rw [← mul_add, ← ENNReal.toReal_add ((ha.abs_eq_lem_14 d hb).fin.core_arithmetic_exists_lem_6 ℓ) ((ha.convex_measure_prop_lem_8 d hb).fin.core_arithmetic_exists_lem_6 ℓ),
    convex_measure_eq_of_prime_lem_30 ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).core_arithmetic_exists_lem_6 ℓ) (hs.core_arithmetic_exists_lem_6 ℓ),
    ENNReal.toReal_add (ha.fin.core_arithmetic_exists_lem_6 ℓ) (hb.fin.core_arithmetic_exists_lem_6 ℓ), mul_add, mul_add]
  rfl
end ConvexMeasureNs1974

variable {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}

theorem mono_eq_lem_114 : core_arithmetic_eq_lem_10314 (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => matrix_eq_lem_1346 ℓ)

theorem prime_mono_eq_zero_lem : Monotone (core_arithmetic_eq_lem_10314 : A.M.Sub Unit → A.ConvexMeasureNs1974) := fun _ _ h => ⟨h, fun ℓ => (A.IsPolynomialRingsExistsPred102 ℓ).mono h⟩

theorem core_arithmetic_eq_lem_3022 (hY : WittSubspaceNs50.CoreArithmeticStruct494 r Y) : WittSubspaceNs50.CoreArithmeticStruct494 r fun j => core_arithmetic_eq_lem_10314 (Y j) :=
  ⟨prime_mono_eq_zero_lem.comp_antitone hY.anti, fun j => prime_mono_eq_zero_lem (hY.top j), fun j hj => by rw [hY.bot j hj, mono_eq_lem_114]⟩

def convexMeasureDef_754 (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : A.ConvexMeasureNs1974 :=
  WittSubspaceNs50.conv r (fun j => core_arithmetic_eq_lem_10314 (Y j)) (fun j => core_arithmetic_eq_lem_10314 (Z j)) i

theorem core_arithmetic_eq_lem_2532 (i : ℤ) : (convexMeasureDef_754 r Y Z i).1 = WittSubspaceNs50.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : A.ConvexMeasureNs1974 => a.1) (fun _ _ => rfl) rfl

theorem convex_measure_eq_of_prime_lem_40 (i : ℤ) (ℓ : Nat.Primes) :
    (convexMeasureDef_754 r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.IsPolynomialRingsExistsPred102 ℓ (Y j ⊓ Z (i - j)) := by
  simp only [matrix_eq_lem_1782]
  exact Finset.apply_sup_eq_sup_comp (fun a : A.ConvexMeasureNs1974 => a.2 ℓ) (fun _ _ => rfl) rfl

theorem convex_measure_le_lem_1914 (d : ConvexMeasureNs62 A) (h : ∀ j, A.ConvexMeasureNs104 (Y j) ∧ A.ConvexMeasureNs104 (Z j)) (i : ℤ) : (convexMeasureDef_754 r Y Z i).CoreArithmeticNs3170 := by
  unfold convexMeasureDef_754 WittSubspaceNs50.conv
  exact Finset.sup_induction (mono_eq_lem_114 ▸ ConvexMeasureNs1974.prime_eq_lem_234 convex_measure_eq_lem_6724) (fun _ ha _ hb => ConvexMeasureNs1974.CoreArithmeticNs3170.abs_eq_lem_14 d ha hb)
    fun j _ => (ConvexMeasureNs1974.prime_eq_lem_234 (h j).1).convex_measure_prop_lem_8 d (ConvexMeasureNs1974.prime_eq_lem_234 (h (i - j)).2)

theorem sum_mem_of_log_prime_lem (d : ConvexMeasureNs62 A) (hY : WittSubspaceNs50.CoreArithmeticStruct494 r Y) (IsConvexMeasureExistsPred82 : WittSubspaceNs50.CoreArithmeticStruct494 r Z) {q : ℕ}
    (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r)) (h : ∀ j, A.ConvexMeasureNs104 (Y j) ∧ A.ConvexMeasureNs104 (Z j))
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    {e : ℝ} (hχ : ∀ S S', A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.matrixPrimeDef_8 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * ((convexMeasureDef_754 r Y Z i).propIndicator ℓ).toReal - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (WittSubspaceNs50.conv r Y Z i) := by
  have key := WittSubspaceNs50.sum_le_lem_928 (core_arithmetic_eq_lem_3022 hY) (core_arithmetic_eq_lem_3022 IsConvexMeasureExistsPred82) hq (congrArg core_arithmetic_eq_lem_10314 h0) ConvexMeasureNs1974.CoreArithmeticNs3170
    (fun j => ⟨ConvexMeasureNs1974.prime_eq_lem_234 (h j).1, ConvexMeasureNs1974.prime_eq_lem_234 (h j).2⟩) (fun _ _ => ConvexMeasureNs1974.CoreArithmeticNs3170.abs_eq_lem_14 d)
    (fun _ _ => ConvexMeasureNs1974.CoreArithmeticNs3170.convex_measure_prop_lem_8 d) (fun a => χ a.1 - ∑' ℓ, w ℓ * (a.propIndicator ℓ).toReal)
    (by rw [← mono_eq_lem_114]; simp only [ConvexMeasureNs1974.convex_measure_eq_zero_of_prime_lem_4]; simpa [core_arithmetic_eq_lem_10314] using h₀) e fun a b ha hb => by
      have := hχ _ _ ha.word hb.word
      have := ConvexMeasureNs1974.sum_eq_of_log_prime_lem_2 d ha hb hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [ConvexMeasureNs1974.convex_measure_eq_zero_of_prime_lem_4, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← core_arithmetic_eq_lem_2532]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [convexMeasureDef_754, core_arithmetic_eq_lem_10314] at this ⊢; linarith)

end MatrixLinearNs110
end PlacedTensorLiouville
