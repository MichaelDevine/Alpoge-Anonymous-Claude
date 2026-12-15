import Proofs.WittSubspace.RelativeFormCoreArithmeticModelPart2
import Proofs.WittSubspace.RelativeFormSumEqZeroPart2
import Proofs.ArtinGalois.RelativeFormArtinGaloisEqPart6
import Proofs.WittSubspace.RelativeFormWittSubspaceFinitePart2
import Proofs.WittSubspace.RelativeFormIdealNormIdealPart3
import Proofs.CombinatoricsGraph.CoreArithmeticNs138NormEq28Part3
import Proofs.PolynomialRings.RelativeFormWittSubspaceLePart2
import Proofs.PolynomialRings.RelativeFormPolynomialRingsEqPart8
import Mathlib.NumberTheory.Primorial
import Proofs.PolynomialRings.OneProdEqMatrix
import Proofs.WittSubspace.CoreArithmeticNs174WittSubspaceNs76Part2
import Proofs.WittSubspace.ArtinGaloisNs60Frames2Part2
import Proofs.WittSubspace.RelativeFormDefsOrderPart2
import Proofs.MatrixLinear.ArtinGaloisNs80MatrixLinearNs1008
import Proofs.PolynomialRings.ArtinGaloisNs80WittSubspaceMvpolyPart3
import Proofs.PolynomialRings.ArtinGaloisNs80PolynomialRingsStruct10Part2
import Proofs.PolynomialRings.ArtinGaloisNs80MvpolyPolyEqPart2
import Proofs.AbelianHeights.ArtinGaloisNs80WittSubspaceMvpolyPart2
import Proofs.PolynomialRings.PolynomialRingsNs52SplitPart3
import Proofs.PolynomialRings.PolynomialRingsNs52LawsMvpolyPolyEq
import Proofs.CoreArithmetic.PolynomialRingsNs52MatrixLinearLePart4
import Proofs.PolynomialRings.OneAlgebraMvpolyPoly50

namespace Arithmetic2.RelativeForm.CoreArithmeticNs2976

theorem core_arithmetic_eq_lem_22750 : IsWittSubspaceEqPred180 :=
  nat_deg_eq_lem_196 core_arithmetic_eq_lem_8486 polynomial_rings_eq_lem_4082

theorem core_arithmetic_eq_lem_5542 : IsWittSubspaceEqPred60 := fun polynomial_rings_prop_of_finrank_lem val_fld_1638 =>
  fin_place_eq_lem_24 artin_galois_eq_lem_5252 witt_subspace_eq_lem_748 witt_subspace_eq_lem_1266 (witt_subspace_eq_lem_952 polynomial_rings_prop_of_finrank_lem witt_subspace_eq_lem_748) witt_subspace_eq_lem_356
      (witt_subspace_eq_lem_2830 val_fld_1638) (fin_place_abs_ne_zero_lem_6 val_fld_1638)

theorem witt_subspace_prop_lem_782 : IsWittSubspaceEqPred1454 := fun polynomial_rings_prop_of_finrank_lem minor card_le_lem_860 matrixLinearDef_696 row =>
  witt_subspace_eq_lem_1608 minor card_le_lem_860 row (witt_subspace_eq_lem_3294 matrix_det_eq_lem_28 artin_galois_eq_lem_5252)
      (witt_subspace_le_lem_844 polynomial_rings_prop_of_finrank_lem Variants.PolynomialRingsNs2322.CoreArithmeticNs138.norm_prod_le_lem_22)
    (witt_subspace_eq_lem_316 card_le_lem_860 witt_subspace_eq_lem_462 supp_subset_lem_56) (finrank_lt_lem_120 card_le_lem_860 supp_subset_lem_56 matrixLinearDef_696) abs_eq_zero_lem_330

end Arithmetic2.RelativeForm.CoreArithmeticNs2976

noncomputable section
namespace Arithmetic2.RelativeForm.WittSubspaceNs546
open NumberField Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.One Real
variable {F : Type} [Field F]

theorem witt_subspace_le_of_abs_lem_4 (w : AbsoluteValue F ℝ) {u x : F} {W : ℕ} (u0 : u ≠ 0) (hx : x ≠ 0)
    (hu : 0 < -log (w u))
    (h : |log (w x)| ≤ W * -log (w u)) :
    ∃ e : ℤ, e.natAbs ≤ W ∧ w (x / 1 * u ^ (-e)) ≤ 1 ∧ w (1 / x * u ^ (e + 1)) ≤ 1 := by
  have p₁ := w.pos hx
  have p₂ := w.pos u0
  have h₁ := (le_div_iff₀ hu).1 (Int.floor_le (-log (w x) / -log (w u)))
  have h₂ := (div_lt_iff₀ hu).1 (Int.lt_floor_add_one (-log (w x) / -log (w u)))
  generalize ⌊-log (w x) / -log (w u)⌋ = e at h₁ h₂
  have h₃ : (e : ℝ) ≤ W := le_of_mul_le_mul_right (by linarith [(abs_le.1 h).1]) hu
  have h₄ : (-W : ℝ) < e + 1 := lt_of_mul_lt_mul_right (by linarith [(abs_le.1 h).2]) hu.le
  have h₅ : e ≤ W := by exact_mod_cast h₃
  have h₆ : -(W : ℤ) < e + 1 := by exact_mod_cast h₄
  refine ⟨e, by omega, ?_, ?_⟩ <;> rw [← log_nonpos_iff (w.nonneg _), map_mul, map_zpow₀, map_div₀,
      map_one,
    log_mul (by positivity) (by positivity), log_zpow, log_div (by positivity) (by positivity),
        log_one] <;>
    push_cast <;> linarith

variable [NumberField F]

def IsFinPlaceIdealNormIdealLtPred (w : FinitePlace F) : ℝ := log (Ideal.absNorm w.maximalIdeal.asIdeal)

theorem prime_spectrum_fin_place_ideal_ne_zero_lem (w : FinitePlace F) : 0 < IsFinPlaceIdealNormIdealLtPred w :=
  log_pos (Nat.one_lt_cast.2 (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))

theorem ideal_val_ne_zero_of_fin_place_lem (w : FinitePlace F) {x : F} (hx : x ≠ 0) : log (w x) =
    -(order w x * IsFinPlaceIdealNormIdealLtPred w) := by
  have core_arithmetic_eq_lem_15176 : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176,
    NNReal.coe_zpow, NNReal.coe_natCast, log_zpow, order, WithZero.toAdd_unzero_eq_log,
        Int.cast_neg, neg_mul, neg_neg,
    IsFinPlaceIdealNormIdealLtPred]

theorem witt_subspace_le_of_fin_place_lem_22 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem fin_place_ne_zero_lem_6 (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by simpa using witt_subspace_le_of_fin_place_lem_22 w n

theorem witt_subspace_eq_of_fin_place_lem_42 (w : FinitePlace F) {W : ℕ} (h : w (primorial W : F) = 1) {e : ℤ}
    (h₀ : e ≠ 0)
    (he : e.natAbs ≤ W) : w (e : F) = 1 := by
  have nat : ∀ m : ℕ, w (m : F) ≤ 1 := fun m => by simpa using fin_place_ne_zero_lem_6 w m
  have key : ∀ m : ℕ, m ≠ 0 → m ≤ W → w (m : F) = 1 := fun m => by
    induction m using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul p m hp ih =>
      intro h₁ h₂
      have m0 : m ≠ 0 := right_ne_zero_of_mul h₁
      obtain ⟨c, hc⟩ : p ∣ primorial W :=
          Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2
        (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right p m0.bot_lt).trans h₂)), hp⟩)
      rw [hc, Nat.cast_mul, map_mul] at h
      rw [Nat.cast_mul, map_mul, ih m0 ((Nat.le_mul_of_pos_left m hp.pos).trans h₂), mul_one]
      exact le_antisymm (nat p) (h.ge.trans (mul_le_of_le_one_right (apply_nonneg _ _) (nat c)))
  have := key e.natAbs (Int.natAbs_ne_zero.2 h₀) he
  rcases Int.natAbs_eq e with h' | h' <;> rw [h']
  · simpa using this
  · rw [Int.cast_neg, Int.cast_natCast]
    exact (w.1.map_neg _).trans this

theorem inf_place_fin_place_supp_ne_zero_lem (y : F) : (Function.support fun w : FinitePlace F => log (w y)).Finite := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w h e =>
        h ((congrArg log e).trans log_one)

theorem inf_place_log_eq_zero_of_fin_place_lem_4 {y : F} (hy : y ≠ 0) (T : Finset (FinitePlace F))
    (h : (Function.support fun w : FinitePlace F => log (w y)) ⊆ T) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) + ∑ w ∈ T, log (w y) = 0 :=
  ArtinGaloisNs60.inf_place_log_eq_zero_of_fin_place_lem y hy T fun w hw =>
    eq_one_of_pos_of_log_eq_zero (w.1.pos hy) (by_contra fun e => hw (h e))

theorem log_height_log_le_of_fin_place_lem_4 (y : F) (T : Finset (FinitePlace F)) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * |log (v y)| + ∑ w ∈ T, |log (w y)| ≤
        2 * (Module.finrank ℚ F * AbcStatement.ht y) := by
  have one : ∀ t : F, ∑ v : InfinitePlace F, (v.mult : ℝ) * posLog (v t) + ∑ w ∈ T, posLog (w t) ≤
      Height.logHeight₁ t := fun t => by
    classical
    obtain ⟨fin, le⟩ := CoreArithmeticNs174.fin_place_supp_eq_lem F Unit (fun _ => t) (fun _ => ()) fun _ => ()
    rw [finsum_eq_sum_of_support_subset (s := T ∪ fin.toFinset) _ fun w
        h => by simpa using Or.inr (by simpa using h),
      Fintype.sum_unique fun _ : Unit => Height.logHeight₁ t] at le
    exact le_trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left
      fun _ _ _ => posLog_nonneg)) le
  have := add_le_add (one y) (one y⁻¹)
  rw [AbcStatement.ht, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
  simp only [abs_log_eq_posLog_add_posLog_inv, mul_add, Finset.sum_add_distrib]
  simp only [map_inv₀, Height.logHeight₁_inv] at this
  linarith

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} {𝓛 : PolynomialRingsNs116 σ r} {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F}

theorem convex_measure_exists_lem_112 (h_le_hyp_8720 : ArtinGaloisNs1958 𝓛 c₀ x V A) (w : AbsoluteValue F ℝ) (inf_place_fld_8 : ComplexAnalyticNs64 σ s 𝓛.s r)
    (u : Bool × Bool → Fˣ) (D l' : ℕ)
    {W : ℕ} (convex_measure_eq_lem_6218 : inf_place_fld_8.IsLinearRecurrenceEqZeroPred W) (hu : ∀ b, w (u (b, inf_place_fld_8.real)) ≤ 1)
    (hw : if inf_place_fld_8.real then w 2 = 2 else IsNonarchimedean w)
    (hk : inf_place_fld_8.kind = 1 → w (inf_place_fld_8.e inf_place_fld_8.i₀) = 1 ∧ ∀ l, w (inf_place_fld_8.e l) ≤ 1)
    (hx : ∀ l, w (x l / 1 * (u (false, inf_place_fld_8.real) : F) ^ (-inf_place_fld_8.e l)) ≤ 1 ∧
      w (1 / x l * (u (false, inf_place_fld_8.real) : F) ^ (inf_place_fld_8.e l + if inf_place_fld_8.kind = 2 then 1 else 0)) ≤ 1)
    (hB : (A.submatrix id inf_place_fld_8.B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (inf_place_fld_8.B j) = 0) →
      ∀ l, w (u (true, inf_place_fld_8.real) * ((ν b + Matrix.vecMul y A) l / x l)) ≤ 1) {O : ℝ}
    (hO : ∀ C : Matrix σ σ F, C.det ≠ 0 →
        (∀ a, ∃ ρ : F, w (u (false, inf_place_fld_8.real) * ρ) ≤ 1 ∧ (inf_place_fld_8.kind ≠ 1 → ρ = 0) ∧
      ∀ l, w ((C * V) a l / x l - ρ * inf_place_fld_8.e l) ≤ 1) → O ≤ -log (w C.det)) :
    ∃ κ : ComplexAnalyticNs64 σ s 𝓛.s r, κ.Regular2 (matrixDef_466 ε x V A ν) W ∧
      (∀ i, w (coreArithmeticDef_68 u κ.real (κ.wittSubspaceDef_20 (matrixDef_466 ε x V A ν) i)) ≤ 1) ∧
      log (w (coreArithmeticDef_68 u κ.real (κ.wittSubspaceDef_534 (matrixDef_466 ε x V A ν) D W l'))) + l' * O ≤
        D * log (w (∏ l, x l)) - l' * log (w (∏ i, x (.inl i))) -
          (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w (u (true, inf_place_fld_8.real))) +
          (inf_place_fld_8.artin_galois_exists_lem_16 D W - if inf_place_fld_8.kind = 1 then (l' : ℝ) else 0) * -log (w (u (false, inf_place_fld_8.real))) := by
  have x0 := h_le_hyp_8720.ne_zero
  have hV : ∀ a b, (matrixDef_466 ε x V A ν).x (.inl (ε b)) * (matrixDef_466 ε x V A ν).V (.inl (ε b)) a =
      if a = b then 1 else 0 :=
    fun a b => (mul_div_cancel₀ _ (x0 _)).trans ((h_le_hyp_8720.dual _ _).trans (by simp))
  have base : inf_place_fld_8.ArtinGaloisStruct12 (matrixDef_466 ε x V A ν) ≠ 0 := by
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
      inv_ne_zero (x0 (inf_place_fld_8.B i))) hB.1)
    rw [← Matrix.det_transpose, ← Matrix.det_mul_column]
    exact congrArg Matrix.det (Matrix.ext fun i j => div_eq_inv_mul _ _)
  have col : ∀ a c l, (matrixDef_466 ε x V A ν).ν l a + ∑ k, (matrixDef_466 ε x V A ν).A l k * c k =
      (ν a + Matrix.vecMul c A) l / x l := fun a c l => by
    simp only [matrixDef_466, Pi.add_apply, Matrix.vecMul, dotProduct, add_div, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨τ, p0, he, C, hC, hρ⟩ := core_arithmetic_ne_zero_of_val_lem w inf_place_fld_8 (matrixDef_466 ε x V A ν) ε
      (u (false, inf_place_fld_8.real)).ne_zero (hu false)
    (hu true) hV hw hk hx base fun a c h l => by
      rw [col]
      exact hB.2 a c (fun j => (div_eq_zero_iff.1 ((col a c _).symm.trans (h j))).resolve_right
          (x0 _)) l
  refine ⟨{inf_place_fld_8 with τ := τ}, ⟨convex_measure_eq_lem_6218, base.isUnit, fun i => (p0 i).isUnit⟩, he, ?_⟩
  have h₁ := congrArg log (ComplexAnalyticNs64.prod_eq_lem_488 {inf_place_fld_8 with τ := τ} _ w ε (fun h => (hk h).1) hV)
  have h₂ := congrArg (fun y => log (w y)) hC
  have C0 := right_ne_zero_of_mul_eq_one hC
  have h₃ := hO (C.submatrix ε.symm ε.symm) (by rwa [Matrix.det_submatrix_equiv_self]) fun a => by
    obtain ⟨ρ, ρ₁, ρ₂, h_log_eq_hyp_38⟩ := hρ (ε.symm a)
    refine ⟨ρ, ρ₁, ρ₂, fun l => (congrArg (fun y => w (y - _)) ?_).trans_le (h_log_eq_hyp_38 l)⟩
    simp [Matrix.mul_apply, ← ε.sum_comp, Finset.sum_div, matrixDef_466, mul_div_assoc]
  have sum_mem_of_ideal_lem_10 : (ComplexAnalyticNs64.polynomialRingsDef_106 {inf_place_fld_8 with τ := τ} (s + r) : ℝ) * l' = if inf_place_fld_8.kind =
      1 then (l' : ℝ) else 0 := by
    simp [ComplexAnalyticNs64.polynomialRingsDef_106]
  have a₁ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 l)
  have a₂ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 (.inl l))
  have a₃ := w.pos (p0 (Fin.last _))
  have a₄ := w.pos (p0 ⟨s, by omega⟩)
  have a₅ := w.pos (u (false, inf_place_fld_8.real)).ne_zero
  have a₆ := w.pos (u (true, inf_place_fld_8.real)).ne_zero
  have a₇ := w.pos C0
  clear hO hB hx hk hw hu hρ he col base hV convex_measure_eq_lem_6218 hC
  rw [Matrix.det_submatrix_equiv_self] at h₃
  replace h₁ := (log_mul a₃.ne' a₂.ne').symm.trans (h₁.trans log_one)
  simp only [map_mul, map_zpow₀, map_one, log_one] at h₂
  rw [log_mul (by positivity) a₇.ne', log_mul (by positivity) a₄.ne', log_zpow] at h₂
  change log (w ((∏ l, x l) ^ D * _ ^ l' / _ ^ l' * _ ^ (_ - (inf_place_fld_8.artin_galois_exists_lem_16 D W : ℤ)) * _ ^ _)) + _ ≤ _
  rw [← sum_mem_of_ideal_lem_10, map_mul, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, map_zpow₀, map_zpow₀,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_zpow, log_zpow]
  simp only [ComplexAnalyticNs64.wittSubspaceDef_534]
  push_cast
  linear_combination (l' : ℝ) * h₁ - (l' : ℝ) * h₂ + mul_le_mul_of_nonneg_left h₃
      (Nat.cast_nonneg (α := ℝ) l')

theorem abs_eq_lem_258 (s' W : ℕ) : {κ : ComplexAnalyticNs64 σ s s' r | κ.IsLinearRecurrenceEqZeroPred W}.Finite :=
  (((Set.Finite.pi' fun _ : σ ⊕ Fin r => Set.finite_Icc (-W : ℤ) W).prod
      (Set.finite_univ (α := Fin 3 × Bool × (σ ⊕ Fin r) ×
    (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r)))).image
    fun y => ⟨y.2.1, y.2.2.1, y.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩).subset fun κ h =>
      ⟨⟨κ.e, κ.kind, κ.real, κ.i₀, κ.τ, κ.B⟩,
          ⟨fun l => by have := h.1 l; constructor <;> dsimp only <;> omega, trivial⟩, rfl⟩
end

end Arithmetic2.RelativeForm.WittSubspaceNs546

end

namespace Arithmetic2.RelativeForm
open ArtinGaloisNs80 Variants.PolynomialRingsNs2322.PolynomialRingsNs52

theorem core_arithmetic_eq_lem_6396 : IsWittSubspaceEqPred100 := fun bounded =>
  abelian_heights_eq_lem_2486 polynomial_rings_eq_lem_2882
    (polynomial_rings_eq_lem_1392 (polynomial_rings_le_lem_1542 bounded MatrixLinearNs66) polynomial_rings_eq_lem_7290 abs_lt_lem_194 polynomial_rings_eq_lem_6874
        abs_subset_lem_2) matrix_linear_eq_lem_8940
    abs_subset_lem_2 (polynomial_rings_eq_lem_1152 bounded polynomial_rings_eq_lem_3374 polynomial_rings_eq_lem_3956 polynomial_rings_eq_lem_3668 polynomial_rings_le_lem_700
        abs_lt_lem_194) core_arithmetic_exists_lem_522 bounded

end Arithmetic2.RelativeForm

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial NumberField PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.One
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612

section
variable {F : Type} [Field F] [NumberField F]

private theorem abelian_heights_prop_lem_492 {σ : Type} {e e' : ℕ} {h h' : ℝ} {t : σ → F}
    (H : IsMvpolyPolyExistsPred246 e h t) (he : e ≤ e') (hh : h ≤ h') :
    IsMvpolyPolyExistsPred246 e' h' t :=
  let ⟨P, h₁, h₂, h₃, h₄⟩ := H
  ⟨P, h₁, h₂.trans he, fun a => (h₃ a).trans hh, h₄⟩

omit [NumberField F] in
private theorem abelian_heights_eq_lem_2290 {Φ : Type} {v : Φ → F} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))}
    {y : F × F × ℤ × ℤ}
    (h : PolynomialRingsRepresentsNs v b μ y) (u : Bool × Bool → Fˣ) (h₀ : y.2.1 ≠ 0) : μ.elim 0 (prodDef_142 v u) =
        coreArithmeticDef_68 u b y := by
  refine mul_left_cancel₀ h₀ ((h.spec u).trans ?_)
  rw [coreArithmeticDef_68, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h₀, mul_assoc]
  simp

private theorem abelian_heights_ne_zero_lem {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' W : ℕ}
    {κ : ComplexAnalyticNs64 σ s s' r}
    {z : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' F} (h : κ.Regular2 z W) (hx : ∀ l, z.x l ≠ 0) : ∀ i,
        (κ.wittSubspaceDef_20 z i).2.1 ≠ 0 := by
  rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j))
  exacts [one_ne_zero, one_ne_zero, hx l, one_ne_zero, (h.2.2 _).ne_zero, h.2.1.ne_zero,
      (h.2.2 _).ne_zero, one_ne_zero,
    mul_ne_zero (by split_ifs <;> simp) (h.2.2 _).ne_zero]
end

theorem abelian_heights_eq_lem_2256 : IsWittSubspaceEqPred904 := by
  classical
  rintro IsLogPrimeEqPred witt_subspace_eq_of_mvpoly_poly_lem_350 h_card_hyp_78 h_step_hyp_7826 a G G' ⟨coreArithmeticDef_1626, up⟩ hM hF F _ _ σ _ _ r 𝓛 c₀ K k δ l y g Q x V A J Λ hr hs
      hk hK hδ hy hl ha hg h_le_hyp_8720
    ⟨γ', _, c', r', ν, h_step_hyp_18350, hc', hr', hq, hN⟩ matrix_eq_zero_lem_168 hH h_eq_hyp_1620
  obtain ⟨mono, tensorPower, add, -⟩ := (witt_subspace_eq_of_mvpoly_poly_lem_350 a).2.2 G coreArithmeticDef_1626
  obtain ⟨l', e₁, e₂, e₃, e₄⟩ := abelian_heights_exists_lem_126 hr (by omega : r ≤ K) hk hl
  have lt : l < 2 ^ l := Nat.lt_two_pow_self
  rw [pow_succ] at ha
  have sec := fun γ Φ ψ 𝓜 𝒩 j I => h_step_hyp_7826 σ γ Φ ψ
      (Fintype.card σ) r r' K δ l y l' 𝓛 𝓜 𝒩 j I hr hK hy e₁
  have h_le_hyp_8842 : l + 10 * K + 10 ≤ K * 2 ^ l * (l + 10 * K + 10) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have h_step_hyp_62816 : K * 2 ^ l * (l + 10 * K + 10) ≤ a ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  generalize K * 2 ^ l * (l + 10 * K + 10) = W at sec h_le_hyp_8842 h_step_hyp_62816
  generalize l + 10 * K + 10 = D at sec h_le_hyp_8842 e₂ e₃
  have pa : ∀ e ≤ 100, a ^ e ≤ G^[1] g :=
      fun e he => tensorPower 0 g a e (by omega) (he.trans (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
  have K1 : K ≤ G^[1] g := le_trans (by rw [pow_one]; omega) (pa 1 (by norm_num))
  have CoreArithmeticNs1616 : W ≤ G^[1] g := h_step_hyp_62816.trans (pa 3 (by norm_num))
  have n₁ : _ ≤ G^[2] g := (add 1 g K W K1 CoreArithmeticNs1616).1
  have n₂ : _ ≤ G^[2] g := (add 1 g (G g) K le_rfl K1).1
  have n₃ : _ ≤ G^[2] g := (add 1 g W W CoreArithmeticNs1616 CoreArithmeticNs1616).1
  have n₄ : _ ≤ G^[3] g := (add 2 g ((W + 1) ^ 2) (K + 1) (by nlinarith) (by omega)).1
  have h_le_hyp_5288 : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have h_le_hyp_4538 : _ ≤ G^[4] g := (add 3 g _ _ le_rfl le_rfl).1
  have h_step_hyp_60344 : G^[4] g ≤ G' g := (mono 4 9 g g (by norm_num) le_rfl).trans (up g)
  have h_step_hyp_5470 : G^[2] g ≤ G^[3] g := mono 2 3 g g (by norm_num) le_rfl
  clear mono tensorPower add pa up
  generalize G^[2] g = g₂ at *
  generalize G^[3] g = g₃ at *
  have h_eq_hyp_4494 : 0 ≤ Λ := by
    obtain ⟨-, -, m, -, h, -⟩ := hN
    exact (WittSubspaceNs70.log_height_ne_zero_lem_4 m).trans h
  have H1 : 1 + Λ ≤ height_2 c₀ + Λ := add_le_add
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))) le_rfl
  have E₁ : finrankLogDef_14 F ≤ mvpolyPolyIdealDef_30 (G' g) F := (IsLogPrimeEqPred F).1 ▸ ((IsLogPrimeEqPred F).2 1).2.2 _ (by omega)
  have E₃ : mvpolyPolyIdealDef_30 g₃ F ≤ mvpolyPolyIdealDef_30 (G' g) F := ((IsLogPrimeEqPred F).2 g₃).2.2 _ (by omega)
  have E₀ := ((IsLogPrimeEqPred F).2 (G' g)).1
  have matrix_linear_prop_lem_1956 : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (height_2 c₀ + Λ + mvpolyPolyIdealDef_30 (G' g) F) ≤ J :=
      fun t h => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) matrix_eq_zero_lem_168
    exact_mod_cast h.trans ((Nat.mul_le_mul_left _
        (Nat.lt_pow_self (by omega : 1 < Q + 2)).le).trans
      ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (height_2 c₀ + Λ) ≤ J := fun t h =>
    (mul_le_mul_of_nonneg_left (by linarith) t.cast_nonneg).trans (matrix_linear_prop_lem_1956 t h)
  have CoreArithmeticNs1878 : Q + 2 ≤ (Q + 2) ^ g₃ := Nat.le_self_pow (by omega) _
  have HJ : height_2 c₀ + Λ ≤ J := by simpa using matrix_linear_mem_of_mvpoly_poly_lem_134 1 (Nat.mul_pos (by omega) (by omega))
  have ConvexMeasureNs1902 : 0 ≤ J := by linarith
  obtain ⟨u, inf_place_fld_8, κ₁, u₁, tensorLiouvilleDef_56, u₃, u₄, u₅⟩ :=
      h_card_hyp_78 F σ r r' _ K k D W l' 𝓛 c₀ (Fintype.equivFin σ).symm x V A ν J Λ hr hK hk e₂
    h_le_hyp_8842 e₃ h_le_hyp_8720 hN ((mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans
      (matrix_linear_prop_lem_1956 _ (le_trans (by rw [mul_assoc, mul_comm (K + 1)]; omega)
          (Nat.le_mul_of_pos_left _ (by omega))))) hH h_eq_hyp_1620
  rcases hM F σ γ' _ r r' δ g D W l' 𝓛 c₀ (Fintype.equivFin σ).symm c' x V A ν Λ hs
      (by omega) hr' e₂ h_le_hyp_8842 h_step_hyp_62816 hg h_step_hyp_18350 hc' hδ h_le_hyp_8720
    hN hq with h | ⟨γ, Φ, ψ, _, _, _, 𝓜, I, c, j, 𝒩, ϑ, v, val, size, sat, hc, submoduleDef_50, pt, core_arithmetic_eq_lem_15176, hz, all⟩
  · refine abelian_heights_prop_lem_492 h (by omega) ((le_div_iff₀' (by positivity)).2 ?_)
    have := matrix_linear_mem_of_mvpoly_poly_lem_134 ((Q + 1) * G g) (Nat.mul_le_mul (by omega) (by omega))
    push_cast at this
    linarith
  choose f₀ hf₀ using fun w => all _ (tensorLiouvilleDef_56 _ (.inl ⟨w, rfl⟩))
  choose f₁ hf₁ using fun w => all _ (tensorLiouvilleDef_56 _ (.inr ⟨w, rfl⟩))
  obtain ⟨-, -, rep⟩ := submoduleDef_50 F c _ ϑ v sat pt
  rw [hz] at rep
  have artinGaloisDef_934 := fun f i => abelian_heights_eq_lem_2290 ((rep f).2.2 i) u (abelian_heights_ne_zero_lem (rep f).1 h_le_hyp_8720.ne_zero i)
  have wittSubspaceDef_534 := fun f => abelian_heights_eq_lem_2290 (rep f).2.1 u (pow_ne_zero _ ((rep f).1.2.2 _).ne_zero)
  have le : G g ≤ g₂ := by omega
  have IsMvpolyPolyCardExistsPred10 : ∀ {ι : Type} {P : MvPolynomial ι ℤ}, Bounded2 (G g) P → Bounded2 g₂ P := fun h =>
    ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩
  have deg : ∀ {p : ℕ} [Fact p.Prime] {ι : Type}
      {P : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => 2 ^ l + 1},
      P ∈ IsSubmoduleAbsLePred p _ _ 1 (20 * K * W : ℕ) → P ∈ IsSubmoduleAbsLePred p _ _ 1 g₂ := fun h =>
    supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 h b hb).trans (Nat.cast_le.2 (by linarith))
  obtain ⟨v₁, v₂, v₃, h_eq_hyp_874, h_step_hyp_20948, h_step_hyp_58156, h_step_hyp_53786⟩ := val
  have cs : 𝓛.s ≤ Fintype.card σ := (Fintype.card_fin _).ge.trans (Fintype.card_le_of_embedding 𝓛.e)
  refine abelian_heights_prop_lem_492 (hF γ Φ _ ψ _ _ 𝓜 I 𝒩.classes (2 ^ l + 1) g₂ Q
      ⟨v₁, v₂, v₃.trans le, IsMvpolyPolyCardExistsPred10 h_eq_hyp_874,
    ⟨h_step_hyp_20948.1.trans le, fun i => IsMvpolyPolyCardExistsPred10 (h_step_hyp_20948.2 i)⟩, fun f => ⟨(h_step_hyp_58156 f).1.trans le, fun i => IsMvpolyPolyCardExistsPred10 ((h_step_hyp_58156 f).2 i)⟩,
        fun b => IsMvpolyPolyCardExistsPred10 (h_step_hyp_53786 b)⟩
    ⟨size.1.trans le, fun f i => ⟨(size.2 f i).1.trans le, fun b μ h =>
        ((size.2 f i).2 b μ h).trans le⟩⟩ hs (Nat.succ_pos _)
    (by omega) (fun p _ hp c hc Ω _ _ T Θ v h₁ h₂ => ?_) F J c _ ϑ v u f₀ f₁ ?_ (fun i => ?_) sat pt
    (fun f => (core_arithmetic_eq_lem_15176 f).trans ?_) (fun b => (u₁ b).trans (mul_le_mul_of_nonneg_right ?_ ConvexMeasureNs1902))
        (fun w i => ?_) (fun w i => ?_) ?_)
    (by omega) le_rfl
  · obtain ⟨P, P₁, P₂, P₃⟩ := sec γ Φ ψ 𝓜 𝒩 j I submoduleDef_50 p (by omega) c hc Ω T Θ v h₁ h₂
    exact ⟨P, deg P₁, P₂, fun f => let ⟨R, R₁, R₂⟩ := P₃ f; ⟨R, deg R₁, R₂⟩⟩
  · have := matrix_linear_prop_lem_1956 ((Q + 2) ^ g₃) (Nat.le_mul_of_pos_right _ (by omega))
    rw [h_le_hyp_5288]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans this
  · have := matrix_linear_mem_of_mvpoly_poly_lem_134 ((Q + 2) ^ g₃ * G g) (Nat.mul_le_mul_left _ (by omega))
    rw [h_le_hyp_5288]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (hc i) (by positivity)).trans (by rwa [← mul_assoc])
  · have h₂ : (G g * (K + 1) : ℝ) ≤ g₂ := by exact_mod_cast (by linarith : G g * (K + 1) ≤ g₂)
    linarith [mul_le_mul_of_nonneg_left (add_le_add HJ hH) (Nat.cast_nonneg (α := ℝ) (G g)),
        mul_le_mul_of_nonneg_right h₂ ConvexMeasureNs1902]
  · exact_mod_cast (by omega : 6 * K + 1 ≤ g₂)
  · exact (congrArg w (artinGaloisDef_934 _ i)).trans_le (hf₀ w ▸ u₃ w i)
  · exact (congrArg w (artinGaloisDef_934 _ i)).trans_le (hf₁ w ▸ u₄ w i)
  · have e : ∀ f, 𝒩.classes.wittSubspaceDef_534 v u f = _ := wittSubspaceDef_534
    have h : Module.finrank ℚ F * J ≤ infPlaceFinPlaceDef_2 (𝒩.classes.wittSubspaceDef_534 v u) f₀ f₁ := by
      simpa only [infPlaceFinPlaceDef_2, e, hf₀, hf₁] using u₅
    exact h.trans (le_mul_of_one_le_left ((mul_nonneg (Nat.cast_nonneg _) ConvexMeasureNs1902).trans h)
        (Nat.one_le_cast.2 (by omega)))

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial NumberField Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.One Arithmetic2.One.AbelianHeightsAlgebraNs
  Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

private theorem tot_deg_le_of_mvpoly_poly_lem_340 {γ ι F : Type} [Field F] (c : γ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  rw [subst, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans
      (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  rcases i with i | i <;> simp

theorem tot_deg_le_lem_8 : AbelianHeightsAlgebraNs := by
  intro IsLogPrimeEqPred witt_subspace_eq_of_mvpoly_poly_lem_350 gate F _ _ K k L Q s r 𝓛 c x V A J hk h_lt_hyp_880 hs hr hK hs' size h_le_hyp_8720 matrix_eq_zero_lem_168 hsum h_eq_hyp_1620
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  have le : artinGaloisDef_40 (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ wittSubspaceDef_372 K k L :=
    (core_arithmetic_le_lem_2330 witt_subspace_eq_of_mvpoly_poly_lem_350 l _ _ (le_trans (by omega) (abelian_heights_le_lem_1134 L K l))).trans
      (core_arithmetic_le_lem_5722 (le_trans (Nat.le_add_right _ 2) (hl ▸ core_arithmetic_le_lem_6780 K k L hk)))
  have gate := gate (2 ^ (l + 1)) F (Fin s) r 𝓛 c K k (2 ^ L) l (2 * L + 4 * K + 40)
      (2 ^ 2 ^ L) Q x V A J 0 hr
    (hs.trans_eq hs'.symm) hk ((congrArg (· + r) (Fintype.card_fin s)).trans_le hK)
    (fun i => (tot_deg_le_of_mvpoly_poly_lem_340 _ _).trans (size.2.2 i).1) (hl ▸ abelian_heights_le_lem_518 K k L h_lt_hyp_880) hl.ge le_rfl
    size h_le_hyp_8720
  generalize artinGaloisDef_40 (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) = E at le gate
  generalize 2 ^ 2 ^ wittSubspaceDef_372 K k L = κ at le matrix_eq_zero_lem_168 ⊢
  have combinatorics_graph_eq_lem_462 : Function.Surjective 𝓛.e :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨𝓛.e.injective, by simp [hs']⟩).2
  have red : ∀ q, CombinatoricsGraphNs10 x A (Fin.elim0 : Matrix (Fin 0) _ F) q :=
      fun q => ⟨fun j => .inl (𝓛.e j), by
    rw [show A.submatrix id (fun j => Sum.inl (𝓛.e j)) = 1 from Matrix.ext fun i j => h_le_hyp_8720.submodule_exists_of_sum_prod_lem i j,
        Matrix.det_one]
    exact one_ne_zero, fun b => b.elim0⟩
  obtain ⟨H, H0, deg, coeffs, ev⟩ := gate
      ⟨Empty, inferInstance, Empty.elim, 0, Fin.elim0, by simp, fun j => j.elim, by simp,
    fun b => b.elim0, fun b => b.elim0, fun z => ⟨z ∘ 𝓛.e, 0, fun i => by
      obtain ⟨j, rfl⟩ := combinatorics_graph_eq_lem_462 i
      simp [Matrix.vecMul, dotProduct, h_le_hyp_8720.submodule_exists_of_sum_prod_lem]⟩, 1, one_ne_zero, by
      have : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
      simp [WittSubspaceNs70.logHeightFinrankDef_2, this], fun _ => red _, fun _ => red _⟩ (le_trans (by
      have h₀ : 0 ≤ height_2 c := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))
      have h₁ := (IsLogPrimeEqPred F).2 E
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith [Q.cast_nonneg (α := ℝ)]) le)
          (by linarith [h₁.2.2 κ le])
        (by linarith [h₁.1]) (by positivity)) matrix_eq_zero_lem_168) hsum h_eq_hyp_1620
  refine ⟨rename 𝓛.e H, fun h => H0 (rename_injective _ 𝓛.e.injective (by rwa [map_zero])),
    (totalDegree_rename_le _ _).trans (deg.trans le), fun α => ?_, by rwa [eval_rename]⟩
  obtain ⟨α, rfl⟩ := Finsupp.mapDomain_surjective combinatorics_graph_eq_lem_462 α
  rw [coeff_rename_mapDomain _ 𝓛.e.injective]
  exact coeffs α

end Arithmetic2.RelativeForm

end
