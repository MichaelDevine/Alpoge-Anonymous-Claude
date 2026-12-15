module

public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs1714

open PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

theorem convex_measure_prop_of_bij_lem_12 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) {f : Γ → Δ}
    (hf : Function.Bijective f) : MatrixLinearNs1134 (fun ω => f (E ω)) :=
  convex_measure_eq_lem_4042 h (Equiv.ofBijective f hf)

theorem convex_measure_eq_lem_5760 {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} [NeZero m] {Y : towerBound → J → ZMod m}
    (h : MatrixLinearNs1134 Y) (j : J) : MatrixLinearNs1134 (fun ω => Y ω j) :=
  ((convex_measure_iff_lem_316 (E := fun α ω => Y ω α)).mp h).1 j

theorem prime_zmod_le_lem_10 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono (fun ω hω => h ω hω)

theorem sum_exists_lem_126 {ι : Type} [Fintype ι] (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ i, A i o) ≤ ∑ i, card_abs_prod_le_lem (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold card_abs_prod_le_lem
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem card_mem_lem_14 {Γ : Type} [Fintype Γ] [DecidableEq Γ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (s : Finset Γ) :
    card_abs_prod_le_lem (fun ω => E ω ∈ s) = (s.card : ℝ) / Fintype.card Γ := by
  classical
  rw [combinatorics_graph_eq_lem_4750 h.1 (fun c => c ∈ s) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
  simp only [h.2, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  ring

theorem card_zmod_le_lem_48 (m S : ℕ) [NeZero m] :
    ((Finset.univ : Finset (ZMod m)).filter (fun x => x.val < S ∨ m ≤ x.val + S)).card ≤ 2 * S := by
  classical
  rw [Finset.filter_or]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ((Finset.univ : Finset (ZMod m)).filter (fun x => x.val < S)).card ≤ S := by
    calc _ ≤ (Finset.range S).card := by
          refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ ?_
          · intro x hx
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
            simpa using hx
          · intro x _ y _ hxy
            exact ZMod.val_injective m hxy
      _ = S := Finset.card_range S
  have h2 : ((Finset.univ : Finset (ZMod m)).filter (fun x => m ≤ x.val + S)).card ≤ S := by
    calc _ ≤ (Finset.range S).card := by
          refine Finset.card_le_card_of_injOn (fun x => m - 1 - x.val) ?_ ?_
          · intro x hx
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
            have := x.val_lt
            simp only [Finset.coe_range, Set.mem_Iio]
            omega
          · intro x _ y _ hxy
            have := x.val_lt
            have := y.val_lt
            simp only at hxy
            exact ZMod.val_injective m (by omega)
      _ = S := Finset.card_range S
  omega

theorem convex_measure_eq_of_abs_lem_24 {q m A B S : ℤ} (hq : 0 < q) (hm : 0 < m) (hA : |A| ≤ S * q) (h1 : S ≤ B % m)
    (h2 : B % m + S < m) : (A + q * B) / (q * m) = B / m := by
  have hqm : 0 < q * m := mul_pos hq hm
  have hB := Int.mul_ediv_add_emod B m
  have hA1 := abs_le.mp hA
  have linear_recurrence_eq_lem_486 : q * S ≤ q * (B % m) := mul_le_mul_of_nonneg_left h1 hq.le
  have linear_recurrence_eq_lem_500 : q * (B % m + S) < q * m := mul_lt_mul_of_pos_left h2 hq
  have artin_galois_eq_lem_6348 : B / m * (q * m) ≤ A + q * B := by
    have : A + q * B = A + q * (B % m) + q * m * (B / m) := by linear_combination (-q) * hB
    nlinarith
  have core_arithmetic_eq_of_matrix_lem_356 : A + q * B < (B / m + 1) * (q * m) := by
    have : A + q * B = A + q * (B % m) + q * m * (B / m) := by linear_combination (-q) * hB
    nlinarith
  have e1 : B / m ≤ (A + q * B) / (q * m) := (Int.le_ediv_iff_mul_le hqm).mpr artin_galois_eq_lem_6348
  have e2 : (A + q * B) / (q * m) < B / m + 1 := (Int.ediv_lt_iff_lt_mul hqm).mpr core_arithmetic_eq_of_matrix_lem_356
  exact le_antisymm (Int.lt_add_one_iff.mp e2) e1

theorem bij_zmod_prop_of_matrix_lem {J : Type} [Fintype J] [DecidableEq J] (q'' m : ℕ) [NeZero m]
    (g : Matrix J J ℤ) (hg : IsUnit (g.map (Int.cast : ℤ → ZMod (q'' * m)))) :
    Function.Bijective (g.map (Int.cast : ℤ → ZMod m)).mulVec := by
  have hd : m ∣ q'' * m := Dvd.intro_left q'' rfl
  have e : (g.map (Int.cast : ℤ → ZMod (q'' * m))).map (ZMod.castHom hd (ZMod m)) =
      g.map (Int.cast : ℤ → ZMod m) := by
    ext i k
    simp only [Matrix.map_apply, map_intCast]
  have hu : IsUnit (g.map (Int.cast : ℤ → ZMod m)) := by
    have := hg.map (ZMod.castHom hd (ZMod m)).mapMatrix
    rwa [RingHom.mapMatrix_apply, e] at this
  exact Finite.surjective_iff_bijective.mp (Matrix.mulVec_surjective_iff_isUnit.mpr hu)

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs1714
