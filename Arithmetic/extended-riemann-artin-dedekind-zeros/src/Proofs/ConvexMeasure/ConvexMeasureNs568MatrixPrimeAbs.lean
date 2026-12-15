module

public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.IsSaturatedConvexMeasure896

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs568

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full
open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

theorem matrix_prime_abs_le_lem_2 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : sumDef_528 (0 : R) Z = Z := by
  funext i
  simp only [sumDef_528, matrixDef_820, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp

theorem zmod_prop_of_prime_lem_24 {p : ℕ} (hp : p.Prime) (n : ℕ) {j k : ℕ} (hkj : k ≤ j) (h_le_hyp_1098 : j < p) :
    IsUnit ((j.choose k : ℕ) : ZMod (p ^ n)) := by
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have hc : j.choose k ∣ j.factorial :=
    ⟨k.factorial * (j - k).factorial, by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hkj]⟩
  have := (Nat.Prime.dvd_factorial hp).1 (hd.trans hc)
  omega

def IsPrimeSurjZmodLtPred (r k m : ℕ) (R : Type*) [CommRing R] : (Unit × Fin (r + 1) → R) →+ (Fin (m + 1) → R) :=
  AddMonoidHom.mk' (fun x => IsSaturated.core_arithmetic_prop_lem_12 r k m (fun l => x ((), l))) (fun a b => by
    funext i
    simp only [IsSaturated.core_arithmetic_prop_lem_12, Pi.add_apply]
    split_ifs <;> ring)

theorem surj_zmod_prop_of_prime_lem {p : ℕ} (hp : p.Prime) (n : ℕ) {r k m : ℕ} (artin_galois_eq_lem_782 : m + k = r) (hrp : r < p) :
    Function.Surjective (IsPrimeSurjZmodLtPred r k m (ZMod (p ^ n))) := by
  intro t
  let t' : Fin (r + 1) → ZMod (p ^ n) := fun j =>
    if h : k ≤ (j : ℕ) ∧ (j : ℕ) - k ≤ m then t ⟨(j : ℕ) - k, by omega⟩ else 0
  refine ⟨fun x => Ring.inverse (((x.2 : ℕ).choose k : ℕ) : ZMod (p ^ n)) * t' x.2, ?_⟩
  funext l
  have hl := l.isLt
  simp only [IsPrimeSurjZmodLtPred, AddMonoidHom.mk'_apply, IsSaturated.core_arithmetic_prop_lem_12]
  rw [dif_pos (by omega : (l : ℕ) + k ≤ r)]
  rw [← mul_assoc, Ring.mul_inverse_cancel _ (zmod_prop_of_prime_lem_24 (j := (l : ℕ) + k) (k := k) hp n (by omega) (by omega)), one_mul]
  simp only [t']
  rw [dif_pos ⟨by first | omega | simp, by first | omega | (simp; omega)⟩]
  congr 1
  ext
  simp

theorem convex_measure_prop_of_prime_zmod_lem_54 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {n r m k : ℕ} (artin_galois_eq_lem_782 : m + k = r) {P : Nat.Primes} [Fact (P : ℕ).Prime]
    (h7 : 7 ≤ (P : ℕ)) (h_poly_hyp_56 : r < (P : ℕ)) {a : AbsAbsStruct m} (ha : IsConvexMeasureEqPred56 n a)
    {y : (towerBound → Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F} {δ : ℝ}
    (h : IsConvexMeasureLePred118 δ (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n a) y) :
    IsConvexMeasureLePred118 δ (primeZmodDef_14 (w := w) n (IsSaturated.core_arithmetic_eq_lem_18000 r k a) P) fun E => y fun o i => IsSaturated.core_arithmetic_prop_lem_12 r k m (fun l => E o ((), l)) i := by
  unfold IsConvexMeasureLePred118 at h ⊢
  intro E E' h_step_hyp_45422
  have hP : (P : ℕ).Prime := P.prop
  obtain ⟨hE, -, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_45422
  let zmodZmodDef_122 : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) →+
      (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    AddMonoidHom.mk' (fun x => x.1 + x.2) (fun a b => by simp only [Prod.fst_add, Prod.snd_add]; abel)
  have h_exp_le_hyp_142 : Function.Surjective zmodZmodDef_122 := fun x => ⟨(x, 0), by simp [zmodZmodDef_122]⟩
  have hsum : MatrixLinearNs1134 (fun ω => E ω + E' ω) := MatrixLinearNs1134.comp h_step_hyp_45422 (convex_measure_prop_of_surj_lem_8 zmodZmodDef_122 h_exp_le_hyp_142)
  let combinatoricsGraphDef_120 : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f i => f ((), i), invFun := fun g x => g x.2,
      left_inv := fun f => by funext x; rfl, right_inv := fun g => rfl }
  have key : ∀ F : towerBound → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 F →
      primeZmodDef_14 (w := w) n (IsSaturated.core_arithmetic_eq_lem_18000 r k a) P F =
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n a (fun o => IsSaturated.core_arithmetic_prop_lem_12 r k m (fun l => F o ((), l))) := by
    intro F hF
    have hF' : MatrixLinearNs1134 (fun o (i : Fin (r + 1)) => F o ((), i)) := convex_measure_eq_lem_4042 hF combinatoricsGraphDef_120
    have ht := IsSaturated.convex_measure_eq_of_zmod_lem_634 (w.sys P h7) h_poly_hyp_56 artin_galois_eq_lem_782 ha hF' 0
    simp only [zmodZmodDef_46, Int.cast_zero, matrix_prime_abs_le_lem_2] at ht
    rw [primeZmodDef_14, dif_pos h7]
    exact ht
  have e1 : primeZmodDef_14 (w := w) n (IsSaturated.core_arithmetic_eq_lem_18000 r k a) P (fun ω => E ω + E' ω) =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n a (fun o => IsSaturated.core_arithmetic_prop_lem_12 r k m (fun l => E o ((), l)) +
        IsSaturated.core_arithmetic_prop_lem_12 r k m (fun l => E' o ((), l))) := by
    rw [key _ hsum]
    congr 1
    funext o
    exact map_add (IsPrimeSurjZmodLtPred r k m (ZMod ((P : ℕ) ^ n))) (E o) (E' o)
  rw [e1, key _ hE]
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => IsSaturated.core_arithmetic_prop_lem_12 r k m (fun l => E o ((), l)))
      (fun o => IsSaturated.core_arithmetic_prop_lem_12 r k m (fun l => E' o ((), l)))) := by
    have hs := surj_zmod_prop_of_prime_lem hP n artin_galois_eq_lem_782 h_poly_hyp_56
    have := MatrixLinearNs1134.comp h_step_hyp_45422 (convex_measure_prop_of_surj_lem_8 ((IsPrimeSurjZmodLtPred r k m (ZMod ((P : ℕ) ^ n))).prodMap
      (IsPrimeSurjZmodLtPred r k m (ZMod ((P : ℕ) ^ n)))) (by rw [AddMonoidHom.coe_prodMap]; exact hs.prodMap hs))
    exact this
  exact h _ _ h_step_hyp_18170

end ArtinDedekindLSeries.Full.ConvexMeasureNs568
