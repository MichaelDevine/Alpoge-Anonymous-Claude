module

public import Proofs.Measure.MeasureFinsetCard2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.MeasureMatrixNs41

open aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

theorem aux_lem_15097 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) {f : Γ → Δ}
    (hf : Function.Bijective f) : AuxNs2909 (fun ω => f (E ω)) :=
  aux_lem_17925 h (Equiv.ofBijective f hf)

theorem aux_lem_25377 {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} [NeZero m] {Y : aux_sym_1797 → J → ZMod m}
    (h : AuxNs2909 Y) (j : J) : AuxNs2909 (fun ω => Y ω j) :=
  ((aux_iff_lem_1763 (E := fun α ω => Y ω α)).mp h).1 j

theorem aux_le_lem_6681 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono (fun ω hω => h ω hω)

theorem sum_le_lem_174 {ι : Type} [Fintype ι] (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ i, A i o) ≤ ∑ i, aux_sym_297 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold aux_sym_297
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem card_eq_of_finset_lem_3 {Γ : Type} [Fintype Γ] [DecidableEq Γ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (s : Finset Γ) :
    aux_sym_297 (fun ω => E ω ∈ s) = (s.card : ℝ) / Fintype.card Γ := by
  classical
  rw [aux_eq_lem_12531 h.1 (fun c => c ∈ s) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
  simp only [h.2, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  ring

theorem zmod_finset_le_lem_26 (m S : ℕ) [NeZero m] :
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

theorem aux_eq_lem_16082 {q m A B S : ℤ} (hq : 0 < q) (hm : 0 < m) (hA : |A| ≤ S * q) (h1 : S ≤ B % m)
    (h2 : B % m + S < m) : (A + q * B) / (q * m) = B / m := by
  have hqm : 0 < q * m := mul_pos hq hm
  have hB := Int.mul_ediv_add_emod B m
  have hA1 := abs_le.mp hA
  have aux_sym_5336 : q * S ≤ q * (B % m) := mul_le_mul_of_nonneg_left h1 hq.le
  have aux_sym_5555 : q * (B % m + S) < q * m := mul_lt_mul_of_pos_left h2 hq
  have aux_sym_6793 : B / m * (q * m) ≤ A + q * B := by
    have : A + q * B = A + q * (B % m) + q * m * (B / m) := by linear_combination (-q) * hB
    nlinarith
  have aux_sym_4295 : A + q * B < (B / m + 1) * (q * m) := by
    have : A + q * B = A + q * (B % m) + q * m * (B / m) := by linear_combination (-q) * hB
    nlinarith
  have e1 : B / m ≤ (A + q * B) / (q * m) := (Int.le_ediv_iff_mul_le hqm).mpr aux_sym_6793
  have e2 : (A + q * B) / (q * m) < B / m + 1 := (Int.ediv_lt_iff_lt_mul hqm).mpr aux_sym_4295
  exact le_antisymm (Int.lt_add_one_iff.mp e2) e1

theorem matrix_zmod_bijective_lem {J : Type} [Fintype J] [DecidableEq J] (q'' m : ℕ) [NeZero m]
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

end aux_sym_10207.AuxNs214.MeasureMatrixNs41
