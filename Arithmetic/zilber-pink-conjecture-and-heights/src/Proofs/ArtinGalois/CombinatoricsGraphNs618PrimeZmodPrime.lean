module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart77
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
public import Proofs.ConvexMeasure.IndepFramesSurjective
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232.ArtinGaloisNs2816
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}
  (T : w.ArtinGaloisNs2816 ω Y ζ)

def primeZmodPrimeDef (P : Nat.Primes) : 𝓞 L := T.H + (T.m₀ : 𝓞 L) * T.u P

def ackermannBound (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) :=
  (((w.matrix_linear_exists_lem_470 P (n + 1) (T.primeZmodPrimeDef P)).val / (P : ℕ) : ℕ) : ZMod ((P : ℕ) ^ (n + 1)))

def complexAnalyticDef_2 (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) := w.matrix_linear_exists_lem_470 P (n + 1) T.H

def idealIdealDef (P : Nat.Primes) (n : ℕ) (l : Bool × 𝓞 L) : ℤ :=
  (((T.ackermannBound P n)⁻¹ * w.matrix_linear_exists_lem_470 P (n + 1) (T.coreArithmeticDef_22 l)).val : ℤ)

def mvpolyPolyIdealDef_200 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) :
    towerBound → ZMod ((P : ℕ) ^ (n + 1)) := fun o =>
  T.ackermannBound P n * (T.complexAnalyticDef_2 P n)⁻¹ * w.matrix_linear_exists_lem_470 P (n + 1) (T.U' β N' o - T.U β N' o)

def primeZmodPrimeDef_2 (P : Nat.Primes) (n : ℕ) (E : towerBound → ZMod ((P : ℕ) ^ n)) : towerBound → ZMod ((P : ℕ) ^ n) := fun o =>
  ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.ackermannBound P n * (T.complexAnalyticDef_2 P n)⁻¹) * E o

def IsPrimePrimeLePred (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) : Fin 2 → towerBound → ℤ :=
  ![fun o => ((w.matrix_linear_exists_lem_470 P (n + 1) (T.U β N' o)).val : ℤ), fun o => ((T.mvpolyPolyIdealDef_200 β N' P n o).val : ℤ)]

variable {P : Nat.Primes} {n : ℕ}

theorem artin_galois_prop_lem_92 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') (i : Fin 2) :
    DependsOn (T.IsPrimePrimeLePred β N' P n i) (w.artinGaloisDef_768 Y N' : Set CombinatoricsGraphNs16) := by
  have hM : IsConvexMeasureEqPred184 (T.IsPrimePrimeLePred β N' P n i) (IsPrimeLePred116 (w.artinGaloisDef_768 Y N')) := by
    intro a b hab
    have h0 : a (val_iff_lem_8 Y 0) = b (val_iff_lem_8 Y 0) := congrFun hab ⟨val_iff_lem_8 Y 0, by simp [CombinatoricsGraphNs232.artinGaloisDef_768, AnalyticZeroFree.coreArithmeticDef_112]⟩
    have h1 : a (val_iff_lem_8 (w.cardDef_12 Y N') 1) = b (val_iff_lem_8 (w.cardDef_12 Y N') 1) :=
      congrFun hab ⟨val_iff_lem_8 (w.cardDef_12 Y N') 1, by simp [CombinatoricsGraphNs232.artinGaloisDef_768, AnalyticZeroFree.coreArithmeticDef_112]⟩
    have h2 : a (val_iff_lem_8 (w.cardDef_12 Y N') 2) = b (val_iff_lem_8 (w.cardDef_12 Y N') 2) :=
      congrFun hab ⟨val_iff_lem_8 (w.cardDef_12 Y N') 2, by simp [CombinatoricsGraphNs232.artinGaloisDef_768, AnalyticZeroFree.coreArithmeticDef_112]⟩
    have hU : T.artinGaloisDef_634 β N' a = T.artinGaloisDef_634 β N' b := by simp only [artinGaloisDef_634, artinGaloisDef_50, h0, h1]
    have hU' : T.artinGaloisDef_460 β N' a = T.artinGaloisDef_460 β N' b := by simp only [artinGaloisDef_460, artinGaloisDef_50, h0, h2]
    have combinatoricsGraphDef_120 : T.U β N' a = T.U β N' b := by simp only [U, artinGaloisDef_1058, hU]
    have h_step_hyp_9164 : T.U' β N' a = T.U' β N' b := by simp only [U', artinGaloisDef_1058, hU']
    fin_cases i
    · simp [IsPrimePrimeLePred, combinatoricsGraphDef_120]
    · simp [IsPrimePrimeLePred, mvpolyPolyIdealDef_200, combinatoricsGraphDef_120, h_step_hyp_9164]
  exact CombinatoricsGraphNs104.convex_measure_prop_lem_664 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 _) hM

theorem zmod_eq_lem_1050 (l : Bool × 𝓞 L) :
    ((T.idealIdealDef P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) = (T.ackermannBound P n)⁻¹ * w.matrix_linear_exists_lem_470 P (n + 1) (T.coreArithmeticDef_22 l) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  simp only [idealIdealDef, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem artin_galois_eq_lem_8416 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (o : towerBound) :
    T.H * T.IsArtinGaloisLtPred22 β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hmem : T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
    ((T.mvpoly_poly_prop_of_scheme_lem_2 β N').choose_spec (artinGaloisDef_50 Y 0 o) (artinGaloisDef_50 Y 0 o) (artinGaloisDef_50 (w.cardDef_12 Y N') 2 o)
      (artinGaloisDef_50 (w.cardDef_12 Y N') 1 o)).2 rfl
  have hd := T.dvd _ hmem
  simp only [IsArtinGaloisLtPred22, dif_pos hd]
  exact hd.choose_spec.symm

theorem artin_galois_eq_lem_3432 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) (o : towerBound) :
    T.H * (T.IsFinrankExistsPred28 β N' l o - T.U β N' o) = T.coreArithmeticDef_22 l * (T.U' β N' o - T.U β N' o) := by
  have hY := T.artin_galois_eq_lem_8416 β N' o
  rcases l with ⟨b, u⟩
  cases b
  · show T.H * (T.U β N' o + u * T.IsArtinGaloisLtPred22 β N' o - T.U β N' o) = (T.m₀ : 𝓞 L) * u * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY
  · show T.H * (T.U' β N' o + u * T.IsArtinGaloisLtPred22 β N' o - T.U β N' o) =
      (T.H + (T.m₀ : 𝓞 L) * u) * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY

theorem zmod_eq_lem_1082 (hIn : w.ArtinGaloisNs846 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) :
    IsUnit (T.ackermannBound P n) ∧ w.matrix_linear_exists_lem_470 P (n + 1) (T.primeZmodPrimeDef P) = ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * T.ackermannBound P n := by
  have hS : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.zmod_eq_lem_788 hS (show 1 ≤ n + 1 by omega) (T.primeZmodPrimeDef P)
  have h2 := w.zmod_eq_lem_788 hS (show 2 ≤ n + 1 by omega) (T.primeZmodPrimeDef P)
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1 h2
  have e1 : w.matrix_linear_exists_lem_470 P 1 (T.primeZmodPrimeDef P) = 0 := T.matrix_eq_lem_774 P hP
  have e2 : w.matrix_linear_exists_lem_470 P 2 (T.primeZmodPrimeDef P) ≠ 0 := T.matrix_linear_eq_zero_of_deriv_deg_lem P hP
  rw [← h1, ZMod.natCast_eq_zero_iff, pow_one] at e1
  rw [← h2, Ne, ZMod.natCast_eq_zero_iff] at e2
  obtain ⟨k, hk⟩ := e1
  have h_le_hyp_5810 : (w.matrix_linear_exists_lem_470 P (n + 1) (T.primeZmodPrimeDef P)).val / (P : ℕ) = k := by
    rw [hk]; exact Nat.mul_div_cancel_left k hp.pos
  have h_le_hyp_8318 : T.ackermannBound P n = (k : ZMod ((P : ℕ) ^ (n + 1))) := by
    unfold ackermannBound; rw [h_le_hyp_5810]
  refine ⟨?_, ?_⟩
  · rw [h_le_hyp_8318, ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_))
    rintro ⟨j, rfl⟩
    apply e2
    rw [hk]
    exact ⟨j, by ring⟩
  · rw [h_le_hyp_8318, ← ZMod.natCast_zmod_val (w.matrix_linear_exists_lem_470 P (n + 1) (T.primeZmodPrimeDef P)), hk, Nat.cast_mul]

theorem artin_galois_mem_lem_932 (hIn : w.ArtinGaloisNs846 ω) (hP : P ∈ ω.S) : IsUnit (T.complexAnalyticDef_2 P n) := by
  have hS : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.zmod_eq_lem_788 hS (show 1 ≤ n + 1 by omega) T.H
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  have hu := T.unit P hP
  rw [← h1, Ne, ZMod.natCast_eq_zero_iff, pow_one] at hu
  unfold complexAnalyticDef_2
  rw [← ZMod.natCast_zmod_val (w.matrix_linear_exists_lem_470 P (n + 1) T.H), ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu))

theorem zmod_eq_lem_228 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hIn : w.ArtinGaloisNs846 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (l : Bool × 𝓞 L) (o : towerBound) :
    w.matrix_linear_exists_lem_470 P (n + 1) (T.IsFinrankExistsPred28 β N' l o) =
      w.matrix_linear_exists_lem_470 P (n + 1) (T.U β N' o) + ((T.idealIdealDef P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) * T.mvpolyPolyIdealDef_200 β N' P n o := by
  have hS : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  have e1 := ZMod.inv_mul_of_unit _ (T.zmod_eq_lem_1082 hIn hP hn).1
  have e2 := ZMod.inv_mul_of_unit _ (T.artin_galois_mem_lem_932 (n := n) hIn hP)
  have hL := congrArg (w.prime_zmod_mem_fld P hS (n + 1)) (T.artin_galois_eq_lem_3432 β N' l o)
  simp only [map_mul, map_sub] at hL
  rw [T.zmod_eq_lem_1050]
  simp only [mvpolyPolyIdealDef_200, complexAnalyticDef_2, w.matrix_eq_lem_658 hS, map_sub] at e2 ⊢
  linear_combination
    (-(w.prime_zmod_mem_fld P hS (n + 1) (T.IsFinrankExistsPred28 β N' l o) - w.prime_zmod_mem_fld P hS (n + 1) (T.U β N' o)) *
        (w.prime_zmod_mem_fld P hS (n + 1) T.H)⁻¹ * w.prime_zmod_mem_fld P hS (n + 1) T.H) * e1 +
      (-(w.prime_zmod_mem_fld P hS (n + 1) (T.IsFinrankExistsPred28 β N' l o) - w.prime_zmod_mem_fld P hS (n + 1) (T.U β N' o))) * e2 +
      ((T.ackermannBound P n)⁻¹ * T.ackermannBound P n * (w.prime_zmod_mem_fld P hS (n + 1) T.H)⁻¹) * hL

theorem zmod_le_lem_36 (u : 𝓞 L) : T.coreArithmeticDef_22 (true, u + T.u P) = T.coreArithmeticDef_22 (false, u) + T.primeZmodPrimeDef P := by
  show T.H + (T.m₀ : 𝓞 L) * (u + T.u P) = (T.m₀ : 𝓞 L) * u + (T.H + (T.m₀ : 𝓞 L) * T.u P)
  ring

theorem zmod_eq_lem_774 (hIn : w.ArtinGaloisNs846 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (u : 𝓞 L) :
    ((T.idealIdealDef P n (true, u + T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.idealIdealDef P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
  have e1 := ZMod.inv_mul_of_unit _ (T.zmod_eq_lem_1082 hIn hP hn).1
  rw [T.zmod_eq_lem_1050, T.zmod_eq_lem_1050, T.zmod_le_lem_36, map_add, (T.zmod_eq_lem_1082 hIn hP hn).2]
  linear_combination ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * e1

theorem zmod_eq_lem_150 (hS : P ∈ w.IsMultiplicativeSpectrumPoint) (a : 𝓞 L) :
    w.ι P hS a = ZMod.castHom (dvd_pow_self (P : ℕ) (Nat.succ_ne_zero n)) (PrimeZmodPrimeStruct P) (w.matrix_linear_exists_lem_470 P (n + 1) a) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h1 := w.zmod_eq_lem_788 hS (show 1 ≤ n + 1 by omega) a
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  rw [w.prime_mem_fld_2 P hS a, ← w.matrix_eq_lem_658 hS, ← h1, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, pow_one,
    ← CharP.cast_eq_mod (PrimeZmodPrimeStruct P) (P : ℕ)]

theorem artin_galois_eq_lem_1390 (hIn : w.ArtinGaloisNs846 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (l : Bool × 𝓞 L) :
    w.ι P (hIn hP) (T.coreArithmeticDef_22 l) = (((T.ackermannBound P n).val : ℕ) : PrimeZmodPrimeStruct P) * ((T.idealIdealDef P n l : ℤ) : PrimeZmodPrimeStruct P) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have e1 := ZMod.mul_inv_of_unit _ (T.zmod_eq_lem_1082 hIn hP hn).1
  have hsplit : w.matrix_linear_exists_lem_470 P (n + 1) (T.coreArithmeticDef_22 l) =
      T.ackermannBound P n * ((T.ackermannBound P n)⁻¹ * w.matrix_linear_exists_lem_470 P (n + 1) (T.coreArithmeticDef_22 l)) := by
    linear_combination (-(w.matrix_linear_exists_lem_470 P (n + 1) (T.coreArithmeticDef_22 l))) * e1
  rw [zmod_eq_lem_150 (n := n) (hIn hP), hsplit, map_mul, ZMod.castHom_apply, ZMod.castHom_apply,
    ZMod.cast_eq_val, ZMod.cast_eq_val, idealIdealDef, Int.cast_natCast]

theorem artin_galois_prop_of_zmod_lem (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] [NeZero ((P : ℕ) ^ n)] (hIn : w.ArtinGaloisNs846 ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {τ : ℝ} {E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n)}
    (hE : w.CombinatoricsGraphNs150 P n τ E (T.V β N')) :
    AnalyticZeroFree.CombinatoricsGraphNs150 τ ![E 0, T.primeZmodPrimeDef_2 P n (E 1)] (T.IsPrimePrimeLePred β N' P n) := by
  have hS : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hk := (T.zmod_eq_lem_1082 hIn hP hn).1
  have hh := T.artin_galois_mem_lem_932 (n := n) hIn hP
  have hcu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.ackermannBound P n * (T.complexAnalyticDef_2 P n)⁻¹)) :=
    (hk.mul ⟨⟨(T.complexAnalyticDef_2 P n)⁻¹, T.complexAnalyticDef_2 P n, ZMod.inv_mul_of_unit _ hh, ZMod.mul_inv_of_unit _ hh⟩, rfl⟩).map
      (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)))
  have hcomp : ∀ a : 𝓞 L, (((w.matrix_linear_exists_lem_470 P (n + 1) a).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.matrix_linear_exists_lem_470 P n a := by
    intro a
    rw [Int.cast_natCast, w.matrix_eq_lem_658 hS, w.matrix_eq_lem_658 hS, w.prime_mem_fld P hS n a]
  have hy : ∀ o, (((T.mvpolyPolyIdealDef_200 β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.ackermannBound P n * (T.complexAnalyticDef_2 P n)⁻¹) *
        w.matrix_linear_exists_lem_470 P n (T.U' β N' o - T.U β N' o) := by
    intro o
    rw [Int.cast_natCast, ← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := pow_dvd_pow (P : ℕ) (Nat.le_succ n))]
    simp only [mvpolyPolyIdealDef_200, map_mul]
    rw [w.zmod_eq_lem_788 hS (Nat.le_succ n)]
  refine ⟨MatrixLinearNs1134.convex_measure_eq_lem_3554 hE.1 fun o o' => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, primeZmodPrimeDef_2]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0, by rw [h1]⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, hcu.mul_left_cancel h1⟩
  · refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 ?_) (hE.2 0)
    intro o ho h0
    apply ho
    show E 0 o = (((w.matrix_linear_exists_lem_470 P (n + 1) (T.U β N' o)).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hcomp, h0]
    rfl
  · refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 ?_) (hE.2 1)
    intro o ho h1
    apply ho
    show ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.ackermannBound P n * (T.complexAnalyticDef_2 P n)⁻¹) *
        E 1 o = (((T.mvpolyPolyIdealDef_200 β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hy, h1]
    rfl

end CombinatoricsGraphNs232.ArtinGaloisNs2816

end AnalyticZeroFree.Field.Quantitative
