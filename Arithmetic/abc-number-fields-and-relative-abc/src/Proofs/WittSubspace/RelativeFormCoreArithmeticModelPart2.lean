import Proofs.WittSubspace.RelativeFormDefsOrderPart2
import Proofs.LinearRecurrence.OneDefsCoeffProdExists

noncomputable section
namespace Arithmetic2.RelativeForm
open Polynomial NumberField Module Arithmetic2.One Arithmetic2.AllDegreesForm
open AbcStatement (ht logarithmicRadical)

def CoreArithmeticModelNs2 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B)
    (W : FinitePlace B)
    (w : FinitePlace A) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, W (ι z) = w z ^ m

def matrixDef_786 {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    [Field L]
    [Algebra k L] {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (v : Matrix (Fin s) (Fin d) k) : L :=
  (Matrix.of fun b a => ψ a (MatrixLinearNs108 x₀ (v b))).det

open Classical in
def idealNormIdealLogDef_4 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) (e : FinitePlace F → ℤ)
    (P : FinitePlace F) : ℝ :=
  if P (d.factorial : F) = 1 then
    ((e P : ℝ) - 1 + if P x₀ = 1 ∧ P (1 - x₀) = 1 then 0 else 1) * Real.log
        (Ideal.absNorm P.maximalIdeal.asIdeal)
  else e P * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) + d * Real.log (4 * d * 4 ^ d) -
    d * Real.log (P (d.factorial : F))

def IsFinPlacePropPred8 (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ) (x₀ : F)
    (IsLogPrimeEqPred : FinitePlace F → ℝ) : Prop :=
  ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), LiesOver2 P w →
    (∀ t : k, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) (t • u) γ) → w c ≤
        Ideal.absNorm w.maximalIdeal.asIdeal →
    (∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 →
      w (polynomialRingsDef_630 (coeffDef_90 k d x₀) u f -
        c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f)) ≤ 1) →
    P (MatrixLinearNs108 x₀ u) ≤ Real.exp (IsLogPrimeEqPred P) * min (P x₀) (P (1 - x₀))

def IsMatrixPropPred36 (k : Type) {F ι : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s e : ℕ)
    (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k) : Prop :=
  finrank k F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent k v.row ∧
  (∀ c : Fin s → k, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f ∧
      ∀ b, V b l / x l = polynomialRingsDef_630 (coeffDef_90 k d x₀) (v b) f

def ArtinGaloisNs406 : Prop := ∀ (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B]
    (ι : A →+* B),
  (∀ W : FinitePlace B, ∃ w, CoreArithmeticModelNs2 ι W w) ∧ (∀ W w w', CoreArithmeticModelNs2 ι W w → CoreArithmeticModelNs2 ι W w' → w = w') ∧
    ∀ w : FinitePlace A, ∃ π : A, order w π = 1

def WittSubspaceNs306 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F),
  (∀ z : F, z ≠ 0 → P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z)) ∧
    ∀ y z : F, z ≠ 0 → P y < P z → P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z

def WittSubspaceNs118 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F), ∃ q : ℕ,
    q.Prime ∧ P q < 1 ∧
  (∀ m : ℕ, ¬ q ∣ m → P m = 1) ∧ (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal

def WittSubspaceNs930 : Prop := ∀ (L : Type) [Field L] [NumberField L] (M : L), M ≠ 0 →
  ∑ W : InfinitePlace L, W.mult * Real.log (W M) + ∑ᶠ W : FinitePlace L, Real.log (W M) = 0

def FinPlaceFinrankSuppStruct : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (f : FinitePlace F → ℝ),
  (∀ v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below W = v) ∧ finrank ℚ F * ∑ W ∈ t, m W =
      finrank ℚ L) →
  (Function.support f).Finite →
    (finrank ℚ F : ℝ) * ∑ᶠ W, (m W : ℝ) * f (below W) = finrank ℚ L * ∑ᶠ v, f v

def MvpolyPolyFinPlaceStruct : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (P : FinitePlace F) (w : FinitePlace k) (π : k) (u : Fin d → k) (c : k) (e : ℕ),
      finrank k F = d →
  x₀ ≠ 0 → x₀ ≠ 1 → LiesOver2 P w → order w π = 1 →
      (∀ t : k, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) (t • u) γ) →
  w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
  (∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 →
    w (polynomialRingsDef_630 (coeffDef_90 k d x₀) u f -
      c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f)) ≤ 1) →
  P (MatrixLinearNs108 x₀ u) * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P (MatrixLinearNs108 x₀ u) * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
        (P x₀ = 1 → P (MatrixLinearNs108 x₀ u) * P (algebraMap k F π) < 1)

def IsFinPlacePropPred10 (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    (e : FinitePlace F → ℤ) : Prop :=
  ∀ P, ∃ (w : FinitePlace k) (π : k), LiesOver2 P w ∧ order w π = 1 ∧
      order P (algebraMap k F π) = e P

def WittSubspaceNs476 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), IsFinPlacePropPred10 k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), idealNormIdealLogDef_4 d x₀ e P ≤
        finrank ℚ F * (10 * (d + 1) ^ 3)

def FinPlaceFinrankSumStruct : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), x₀ ≠ 0 → x₀ ≠ 1 →
      IsFinPlacePropPred10 k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) = 1), idealNormIdealLogDef_4 d x₀ e P ≤
        finrank ℚ F * (logarithmicRadical x₀ + discrFinrankLogDef_4 F)

def FinPlaceSuppStruct : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ), x₀ ≠ 0 → x₀ ≠ 1 → IsFinPlacePropPred10 k e →
    (Function.support (idealNormIdealLogDef_4 d x₀ e)).Finite

def WittSubspaceNs740 : Prop := ArtinGaloisNs406 → WittSubspaceNs306 → WittSubspaceNs118 → MvpolyPolyFinPlaceStruct → WittSubspaceNs476 → FinPlaceFinrankSumStruct →
    FinPlaceSuppStruct →
  FinPlaceIdealNormIdealStruct

def MatrixDetProdStruct8 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (s : ℕ)
    (N : Matrix (Fin s) (Fin s) L)
  (b : Fin s → ℝ), IsNonarchimedean v → (∀ a a', v (N a a') ≤ b a') → v N.det ≤ ∏ a', b a'

def IsFinPlaceMatrixEqPred : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k)
      (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (IsLogPrimeEqPred : FinitePlace F → ℝ) (W : FinitePlace L)
  (w : FinitePlace k)
  (P : Fin s → FinitePlace F) (m : Fin s → ℕ) (C : Matrix (Fin s) (Fin s) k),
      IsMatrixPropPred36 k d s e x₀ v x V →
  IsFinPlacePropPred8 k d x₀ IsLogPrimeEqPred → CoreArithmeticModelNs2 (algebraMap k L) W w → (∀ a z, W (ψ a z) = P a z ^ m a) →
  (∀ a, IsIdealNormIdealMatrixExistsPred w x ((C * V) a)) →
    W (matrixDef_786 x₀ ψ (C * v)) ≤ ∏ a, (Real.exp (IsLogPrimeEqPred (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a

def IsInfPlaceMatrixProdLePred : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k)
      (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L)
  (C : Matrix (Fin s) (Fin s) k),
  IsMatrixPropPred36 k d s e x₀ v x V → (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
    W (matrixDef_786 x₀ ψ (C * v)) ≤
      s.factorial * (4 * d * 4 ^ d) ^ (d * s) * ∏ a, min (W (ψ a x₀)) (W (1 - ψ a x₀))

def IsInfPlaceFinPlaceMatrixNeZeroPred : Prop := ∀ (k L σ ι : Type) [Field k] [NumberField k] [Field L] [NumberField L]
    [Algebra k L]
  [Fintype σ] [DecidableEq σ] (x : ι → k) (V : Matrix σ ι k) (M : L) (β : FinitePlace L → ℝ)
  (β' : InfinitePlace L → ℝ) (G : ℝ), M ≠ 0 → (Function.support β).Finite →
  (∀ C : Matrix σ σ k, C.det ≠ 0 →
    (∀ (w : FinitePlace k) (W : FinitePlace L), CoreArithmeticModelNs2 (algebraMap k L) W w →
        (∀ a, IsIdealNormIdealMatrixExistsPred w x ((C * V) a)) →
      β W ≤ -Real.log (W (algebraMap k L C.det * M))) ∧
    ∀ W : InfinitePlace L, (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
      β' W ≤ -Real.log (W (algebraMap k L C.det * M))) →
  finrank ℚ L * G ≤ ∑ᶠ W, β W + ∑ W, W.mult * β' W → IsInfPlaceFinPlaceFinrankExistsPred4 x V G

def FinPlaceSumStruct2 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (s : ℕ) (x₀ : F) (ψ : Fin s → F →ₐ[k] L)
      (IsLogPrimeEqPred : FinitePlace F → ℝ)
  (S : Finset (FinitePlace F)) (B : ℝ) (below : Fin s → FinitePlace L → FinitePlace F)
  (m : Fin s → FinitePlace L → ℕ),
  x₀ ≠ 0 → x₀ ≠ 1 → (∀ P ∉ S, IsLogPrimeEqPred P = 0) → ∑ P ∈ S, IsLogPrimeEqPred P ≤ B →
  (∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W) →
  (∀ a v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below a W = v) ∧
    finrank ℚ F * ∑ W ∈ t, m a W = finrank ℚ L) →
  ∑ᶠ W, ∑ a, (m a W : ℝ) * (IsLogPrimeEqPred (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) ≤
    s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)

def CoreArithmeticNs3678 : Prop := ∀ d s : ℕ, s ≤ d →
  s * (2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d)) + Real.log s.factorial ≤
      wittSubspaceDef_38 d

def WittSubspaceNs700 : Prop := FinrankLinIndepMatrixStruct → WittSubspaceNs834 → FinPlaceIdealNormIdealStruct → IsFinPlaceMatrixEqPred → IsInfPlaceMatrixProdLePred →
    IsInfPlaceFinPlaceMatrixNeZeroPred →
  FinPlaceSumStruct2 → CoreArithmeticNs3678 → MvpolyPolyFinrankStruct44

def IsWittSubspaceEqPred220 : Prop := ArtinGaloisNs2506 → WittSubspaceNs306 → MvpolyPolyFinPlaceStruct
def IsWittSubspaceEqPred122 : Prop := WittSubspaceNs342 → FinPlaceFinrankSumStruct
def WittSubspaceNs876 : Prop := WittSubspaceNs342 → FinPlaceSuppStruct
def WittSubspaceNs416 : Prop := MatrixDetProdStruct8 → ArtinGaloisNs406 → IsFinPlaceMatrixEqPred
def WittSubspaceNs346 : Prop := ArtinGaloisNs2506 → Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138.CombinatoricsGraphNs990 → IsInfPlaceMatrixProdLePred
def WittSubspaceNs566 : Prop := WittSubspaceNs834 → WittSubspaceNs930 → FinPlaceFinrankSuppStruct → IsInfPlaceFinPlaceMatrixNeZeroPred
def WittSubspaceNs1108 : Prop := WittSubspaceNs834 → FinPlaceFinrankSuppStruct → WittSubspaceNs200 → FinPlaceSumStruct2

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Module

theorem supp_subset_lem_56 : FinPlaceFinrankSuppStruct := by
  classical
  intro F L _ _ _ _ below m f h_step_hyp_26934 hf
  choose t ht hsum using h_step_hyp_26934
  have hsupp : Function.support (fun W => (m W : ℝ) * f (below W)) ⊆ ↑(hf.toFinset.biUnion t) := by
    intro W hW
    have coeff_ne_zero_of_val_lem : f (below W) ≠ 0 := right_ne_zero_of_mul hW
    rw [Finset.coe_biUnion]
    exact Set.mem_biUnion (hf.mem_toFinset.2 coeff_ne_zero_of_val_lem) ((ht _ W).2 rfl)
  have hdisj : (↑hf.toFinset : Set (FinitePlace F)).PairwiseDisjoint t := by
    intro v _ v' _ hvv'
    rw [Function.onFun, Finset.disjoint_left]
    intro W h h'
    exact hvv' (((ht v W).1 h).symm.trans ((ht v' W).1 h'))
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    finsum_eq_sum_of_support_subset f (fun v core_arithmetic_eq_lem_15176 => hf.mem_toFinset.2 core_arithmetic_eq_lem_15176),
    Finset.sum_biUnion hdisj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hcast : (finrank ℚ F : ℝ) * ∑ W ∈ t v, (m W : ℝ) = finrank ℚ L := by
    exact_mod_cast hsum v
  rw [Finset.sum_congr rfl fun W hW => by rw [(ht v W).1 hW], ← Finset.sum_mul, ← mul_assoc, hcast]

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Module
open AbcStatement (ht)

namespace WittSubspaceNs1108

theorem fin_place_log_supp_eq_lem_2 {F : Type} [Field F] [NumberField F] {y : F} (h0 : y ≠ 0)
    (h1 : y ≠ 1) :
    (Function.support fun P : FinitePlace F => Real.log (min (P y) (P (1 - y)))).Finite := by
  refine ((FinitePlace.hasFiniteMulSupport h0).union
    (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (Ne.symm h1)))).subset ?_
  intro P hP
  by_contra hn
  simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hn
  apply hP
  simp [hn.1, hn.2]

theorem supp_eq_of_fin_place_lem_2 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (g : FinitePlace F → ℝ)
    (h_step_hyp_26934 : ∀ v, ∃ t : Finset (FinitePlace L), ∀ W, W ∈ t ↔ below W = v)
    (hg : (Function.support g).Finite) :
    (Function.support fun W => (m W : ℝ) * g (below W)).Finite := by
  refine (hg.preimage' (f := below) fun v _ => ?_).subset ?_
  · obtain ⟨t, ht⟩ := h_step_hyp_26934 v
    exact t.finite_toSet.subset fun W hW => (ht W).mpr hW
  · intro W hW
    exact right_ne_zero_of_mul hW

end WittSubspaceNs1108

open WittSubspaceNs1108 in
theorem finrank_lt_lem_120 : WittSubspaceNs1108 := by
  intro h_eq_hyp_4406 hCS h_step_hyp_38564 k F L _ _ _ _ _ _ _ _ s x₀ ψ IsLogPrimeEqPred S B below m h0 h1 hS hB _ h_step_hyp_26934
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set g : FinitePlace F → ℝ := fun P => IsLogPrimeEqPred P + Real.log (min (P x₀) (P (1 - x₀))) with h_step_hyp_44526
  set h : InfinitePlace F → ℝ := fun v => Real.log (min (v x₀) (v (1 - x₀))) with h_step_hyp_23056
  have h_step_hyp_22378 : (Function.support IsLogPrimeEqPred).Finite :=
    S.finite_toSet.subset fun P hP => by_contra fun hn => hP (hS P hn)
  have h_supp_eq_hyp_60 : (Function.support g).Finite :=
    (h_step_hyp_22378.union (fin_place_log_supp_eq_lem_2 h0 h1)).subset (Function.support_add _ _)
  have h_sum_hyp_136 : ∑ᶠ P, IsLogPrimeEqPred P = ∑ P ∈ S, IsLogPrimeEqPred P :=
    finsum_eq_sum_of_support_subset _ fun P hP => by_contra fun hn => hP (hS P hn)
  have h_sum_le_hyp_116 : ∑ᶠ P, g P ≤ B + ∑ᶠ P : FinitePlace F, Real.log (min (P x₀) (P (1 - x₀))) := by
    rw [h_step_hyp_44526, finsum_add_distrib h_step_hyp_22378 (fin_place_log_supp_eq_lem_2 h0 h1), h_sum_hyp_136]
    linarith
  have hcusp := h_step_hyp_38564 F x₀ h0 h1
  have hcol : ∀ a, (finrank ℚ F : ℝ) * (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        finrank ℚ L * (B + finrank ℚ F * (2 - ht x₀)) := by
    intro a
    have hfin := hCS F L (below a) (m a) g (h_step_hyp_26934 a) h_supp_eq_hyp_60
    have hinf := (h_eq_hyp_4406 F L (ψ a).toRingHom).2 h
    rw [mul_add, hfin, hinf, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * h w =
        ∑ w : InfinitePlace F, w.mult * Real.log (min (w x₀) (w (1 - x₀))) := rfl
    linarith
  have hswap : ∑ᶠ W, ∑ a, (m a W : ℝ) * g (below a W) = ∑ a, ∑ᶠ W, (m a W : ℝ) * g (below a W) :=
    finsum_sum_comm _ _ fun a _ => supp_eq_of_fin_place_lem_2 (below a) (m a) g
      (fun v => (h_step_hyp_26934 a v).imp fun t ht => ht.1) h_supp_eq_hyp_60
  have h_sum_hyp_284 : ∑ W : InfinitePlace L, W.mult * ∑ a,
      Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
      ∑ a, ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [h_step_hyp_23056, InfinitePlace.comap_apply]
  have hLHS : ∑ᶠ W, ∑ a, (m a W : ℝ) * (IsLogPrimeEqPred (below a W) + Real.log
      (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
        ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) + ∑ W : InfinitePlace L,
            W.mult * h (W.comap (ψ a).toRingHom)) := by
    rw [hswap, h_sum_hyp_284, Finset.sum_add_distrib]
  rw [hLHS]
  have key : (finrank ℚ F : ℝ) * ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        (finrank ℚ F : ℝ) * (s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _a : Fin s, (finrank ℚ L : ℝ) * (B + finrank ℚ F * (2 - ht x₀)) :=
          Finset.sum_le_sum fun a _ => hcol a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
  exact le_of_mul_le_mul_left key hF

end Arithmetic2.RelativeForm

end

namespace Arithmetic2.RelativeForm

theorem matrix_det_eq_lem_28 : MatrixDetProdStruct8 := by
  intro L _ v s N b core_arithmetic_eq_lem_15176 hN
  classical
  rw [Matrix.det_apply']
  obtain ⟨σ, -, hσ⟩ := core_arithmetic_eq_lem_15176.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, N (σ i) i)
        Finset.univ_nonempty
  refine hσ.trans ?_
  have h_step_hyp_63322 : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, h_step_hyp_63322, one_mul, map_prod]
  gcongr with i
  exact hN _ _

end Arithmetic2.RelativeForm

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField

namespace WittSubspaceNs930

theorem fin_place_log_finite_lem {L : Type} [Field L] [NumberField L] {M : L} (hM : M ≠ 0) :
    Real.log (∏ᶠ W : FinitePlace L, W M) = ∑ᶠ W : FinitePlace L, Real.log (W M) := by
  have hfin : (Function.mulSupport fun W : FinitePlace L => W M).Finite :=
    FinitePlace.hasFiniteMulSupport hM
  have hsub : (Function.support fun W : FinitePlace L => Real.log (W M)) ⊆ hfin.toFinset := by
    intro W hW
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hW (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro W _
  exact (map_ne_zero W).mpr hM

end WittSubspaceNs930

theorem witt_subspace_eq_lem_462 : WittSubspaceNs930 := by
  intro L _ _ M hM
  have h := NumberField.prod_abs_eq_one hM
  have hinf : ∀ W : InfinitePlace L, W M ^ W.mult ≠ 0 := fun W =>
    pow_ne_zero _ (by simpa using hM)
  have hfin : (∏ᶠ W : FinitePlace L, W M) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have diff_on_diff_exists_lem_8 := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun W _ => hinf W) hfin,
    Real.log_prod (fun W _ => hinf W), WittSubspaceNs930.fin_place_log_finite_lem hM] at diff_on_diff_exists_lem_8
  simpa [Real.log_pow] using diff_on_diff_exists_lem_8

end Arithmetic2.RelativeForm

end
