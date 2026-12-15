import Proofs.ArtinGalois.LinearRecurrenceNs130CoeffTotDeg

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {R R' : Type} [CommRing R] [CommRing R']

theorem deriv_eq_lem_10 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.C c := by
  simp [HahnSeries.algebraMap_apply']

theorem core_arithmetic_eq_lem_13494 (c : R) (y : R⸨X⸩) : algebraMap R R⸨X⸩ c * y = c • y := by
  rw [deriv_eq_lem_10, HahnSeries.C_mul_eq_smul]

theorem core_arithmetic_eq_lem_11760 (c : R) (y z : R⸨X⸩) : (c • y) * z = c • (y * z) := by
  rw [← core_arithmetic_eq_lem_13494, ← core_arithmetic_eq_lem_13494, mul_assoc]

theorem core_arithmetic_eq_lem_5292 (c : R) (y z : R⸨X⸩) : y * (c • z) = c • (y * z) := by
  rw [← core_arithmetic_eq_lem_13494, ← core_arithmetic_eq_lem_13494, mul_left_comm]

theorem core_arithmetic_mem_lem_12 {A : Subalgebra R R⸨X⸩} (c : R) (y : A) : ((c • y : A) : R⸨X⸩) = c • (y : R⸨X⸩) := by
  rw [Algebra.smul_def, Subalgebra.coe_mul, ← core_arithmetic_eq_lem_13494]
  rfl

theorem artin_galois_mem_lem_26 {A : Subalgebra R R⸨X⸩} (c : R) {y : R⸨X⸩} (hy : y ∈ A) : c • y ∈ A :=
  core_arithmetic_eq_lem_13494 c y ▸ A.mul_mem (A.algebraMap_mem c) hy

theorem mvpoly_poly_exists_lem_72 {A : Subalgebra R R⸨X⸩} (φ : A) (q : R[X]) : ((aeval φ q : A) : R⸨X⸩) = aeval φ.1 q :=
  (aeval_algHom_apply A.val φ q).symm

def coreArithmeticDef_2080 (A : Subalgebra R R⸨X⸩) : A →ₗ[R] R⸨X⸩ where
  toFun y := y
  map_add' _ _ := rfl
  map_smul' := core_arithmetic_mem_lem_12

theorem coeff_sum_mem_of_nat_deg_lem_2 (φ : R⸨X⸩) {q : R[X]} {n : ℕ} (hn : q.natDegree < n) :
    aeval φ q = ∑ e ∈ Finset.range n, q.coeff e • φ ^ e := by
  rw [aeval_def, eval₂_eq_sum_range' _ hn]
  exact Finset.sum_congr rfl fun e _ => core_arithmetic_eq_lem_13494 _ _

theorem core_arithmetic_prop_of_sum_lem_122 {A : Subalgebra R R⸨X⸩} {k : ℕ} (c : CoreArithmeticNs30 k → R) (φ f : A) : ((coeff_tot_deg_le_of_abs_lem c φ f : A) : R⸨X⸩) =
    f.1 ^ k - φ.1 ^ (k + 1) + ∑ p : CoreArithmeticNs30 k, c p • (φ.1 ^ (p.1.1 : ℕ) * f.1 ^ (p.1.2 : ℕ)) := by
  simp only [coeff_tot_deg_le_of_abs_lem, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_pow, AddSubmonoidClass.coe_finsetSum,
    core_arithmetic_mem_lem_12, Subalgebra.coe_mul]

def CoreArithmeticEchelonNs4 (m : ℤ) (y : R⸨X⸩) : Prop := ∀ n < -m, y.coeff n = 0

namespace CoreArithmeticEchelonNs4
variable {m m' : ℤ} {y z : R⸨X⸩}

theorem mvpoly_poly_eq_lem_20 : CoreArithmeticEchelonNs4 m (0 : R⸨X⸩) := fun _ _ => rfl

theorem mono (h : CoreArithmeticEchelonNs4 m y) (hm : m ≤ m') : CoreArithmeticEchelonNs4 m' y := fun n hn => h n (by omega)

theorem add (hy : CoreArithmeticEchelonNs4 m y) (hz : CoreArithmeticEchelonNs4 m z) : CoreArithmeticEchelonNs4 m (y + z) := fun n hn => by
  rw [HahnSeries.coeff_add, hy n hn, hz n hn, add_zero]

theorem core_arithmetic_prop_lem_12 (hy : CoreArithmeticEchelonNs4 m y) (hz : CoreArithmeticEchelonNs4 m z) : CoreArithmeticEchelonNs4 m (y - z) := fun n hn => by
  rw [HahnSeries.coeff_sub, hy n hn, hz n hn, sub_zero]

theorem smul (c : R) (hy : CoreArithmeticEchelonNs4 m y) : CoreArithmeticEchelonNs4 m (c • y) := fun n hn => by
  rw [HahnSeries.coeff_smul, hy n hn, smul_zero]

theorem core_arithmetic_prop_lem_8 {ι : Type*} {s : Finset ι} {v : ι → R⸨X⸩} (h : ∀ i ∈ s, CoreArithmeticEchelonNs4 m (v i)) : CoreArithmeticEchelonNs4 m (∑ i ∈ s, v i) :=
  Finset.sum_induction v (CoreArithmeticEchelonNs4 m) (fun _ _ => add) mvpoly_poly_eq_lem_20 h

theorem mul (hy : CoreArithmeticEchelonNs4 m y) (hz : CoreArithmeticEchelonNs4 m' z) : CoreArithmeticEchelonNs4 (m + m') (y * z) := fun n hn => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
  by_cases h : p.1 < -m
  · exact absurd (hy _ h) h1
  · exact absurd (hz _ (by omega)) h2

theorem coeff_sum_mem_lem_2 (hy : CoreArithmeticEchelonNs4 m y) (hz : CoreArithmeticEchelonNs4 m' z) :
    (y * z).coeff (-(m + m')) = y.coeff (-m) * z.coeff (-m') := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (-m, -m') (fun p hp coeff_ne_zero_of_val_lem => ?_) fun h => ?_
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
    by_cases h : p.1 < -m
    · exact absurd (hy _ h) h1
    · by_cases h' : p.2 < -m'
      · exact absurd (hz _ h') h2
      · exact absurd (Prod.ext (by omega) (by omega)) coeff_ne_zero_of_val_lem
  · by_contra coeff_ne_zero_of_val_lem
    exact h (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul coeff_ne_zero_of_val_lem, right_ne_zero_of_mul coeff_ne_zero_of_val_lem, by simp only; omega⟩)

theorem abs_eq_lem_28 (hy : CoreArithmeticEchelonNs4 m y) (h : y.coeff (-m) = 0) : CoreArithmeticEchelonNs4 (m - 1) y := fun n hn => by
  rcases eq_or_ne n (-m) with rfl | coeff_ne_zero_of_val_lem
  · exact h
  · exact hy n (by omega)

theorem map (ρ : R →+* R') (hy : CoreArithmeticEchelonNs4 m y) : CoreArithmeticEchelonNs4 m (y.map ρ) := fun n hn => by
  rw [HahnSeries.map_coeff, hy n hn, map_zero]

end CoreArithmeticEchelonNs4

theorem coeff_exists_lem_18 (y : R⸨X⸩) : CoreArithmeticEchelonNs4 (-y.order) y := fun _ hn =>
  HahnSeries.coeff_eq_zero_of_lt_order (by simpa using hn)

theorem core_arithmetic_iff_lem_604 (y : R⸨X⸩) : ∃ m : ℕ, CoreArithmeticEchelonNs4 m y :=
  ⟨(-y.order).toNat, (coeff_exists_lem_18 y).mono (Int.self_le_toNat _)⟩

theorem coeff_iff_lem_20 {m : ℤ} {y : R⸨X⸩} (hy : y ≠ 0) : CoreArithmeticEchelonNs4 m y ↔ -m ≤ y.order :=
  (HahnSeries.le_order_iff_forall hy).symm

theorem coeff_eq_lem_324 {m : ℤ} {y : R⸨X⸩} (hy : CoreArithmeticEchelonNs4 m y) (h : y.coeff (-m) ≠ 0) : y.order = -m :=
  le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h)
    ((coeff_iff_lem_20 (HahnSeries.ne_zero_of_coeff_ne_zero h)).1 hy)

end Arithmetic2.MilnorWood.LinearRecurrenceNs130

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticEchelonNs2
open LinearRecurrenceNs130

variable {R R' : Type} [CommRing R] [CommRing R'] {k l : ℕ} {y z : R⸨X⸩}

theorem core_arithmetic_eq_lem_14618 (h : CoreArithmeticEchelonNs2 k y) : CoreArithmeticEchelonNs4 k y := h.2

theorem mvpoly_poly_eq_lem : CoreArithmeticEchelonNs2 0 (1 : R⸨X⸩) :=
  ⟨by simp, fun n hn => by rw [HahnSeries.coeff_one, ite_eq_right (by simpa using hn.ne)]⟩

theorem mul (hy : CoreArithmeticEchelonNs2 k y) (hz : CoreArithmeticEchelonNs2 l z) : CoreArithmeticEchelonNs2 (k + l) (y * z) :=
  ⟨by rw [Nat.cast_add, hy.core_arithmetic_eq_lem_14618.coeff_sum_mem_lem_2 hz.core_arithmetic_eq_lem_14618, hy.1, hz.1, mul_one],
    by rw [Nat.cast_add]; exact hy.core_arithmetic_eq_lem_14618.mul hz.core_arithmetic_eq_lem_14618⟩

theorem pow (hy : CoreArithmeticEchelonNs2 k y) (n : ℕ) : CoreArithmeticEchelonNs2 (n * k) (y ^ n) := by
  induction n with
  | zero => simpa using mvpoly_poly_eq_lem
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hy

theorem map (ρ : R →+* R') (hy : CoreArithmeticEchelonNs2 k y) : CoreArithmeticEchelonNs2 k (y.map ρ) :=
  ⟨by rw [HahnSeries.map_coeff, hy.1, map_one], hy.core_arithmetic_eq_lem_14618.map ρ⟩

theorem coeff_ne_zero_lem_2 (hy : CoreArithmeticEchelonNs2 k y) (hz : CoreArithmeticEchelonNs4 (k - 1) z) : CoreArithmeticEchelonNs2 k (y + z) :=
  ⟨by rw [HahnSeries.coeff_add, hy.1, hz _ (by omega), add_zero], hy.core_arithmetic_eq_lem_14618.add (hz.mono (by omega))⟩

theorem matrix_linear_ne_zero_lem_18 [Nontrivial R] (hy : CoreArithmeticEchelonNs2 k y) : y ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero)

theorem core_arithmetic_eq_zero_of_coeff_lem [Nontrivial R] (hy : CoreArithmeticEchelonNs2 k y) : y.order = -k :=
  coeff_eq_lem_324 hy.core_arithmetic_eq_lem_14618 (by rw [hy.1]; exact one_ne_zero)

theorem coeff_eq_lem_314 (hy : CoreArithmeticEchelonNs2 k y) (hz : CoreArithmeticEchelonNs4 k z) : CoreArithmeticEchelonNs4 (k - 1) (z - z.coeff (-k) • y) :=
  (hz.core_arithmetic_prop_lem_12 (hy.core_arithmetic_eq_lem_14618.smul _)).abs_eq_lem_28 (by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, hy.1, smul_eq_mul, mul_one, sub_self])

end Arithmetic2.MilnorWood.Genus.CoreArithmeticEchelonNs2

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {R R' : Type} [CommRing R] [CommRing R']

def IsTensorLiouvilleEqPred8 (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite ρ]
  map_add' y z := by ext; simp
  map_mul' y z := HahnSeries.map_mul ρ.toNonUnitalRingHom

theorem convex_measure_eq_lem_66 (ρ : R →+* R') (y : R⸨X⸩) : IsTensorLiouvilleEqPred8 ρ y = y.map ρ := rfl

theorem core_arithmetic_eq_lem_6704 (ρ : R →+* R') (c : R) (y : R⸨X⸩) : IsTensorLiouvilleEqPred8 ρ (c • y) = ρ c • IsTensorLiouvilleEqPred8 ρ y := by
  ext; simp [convex_measure_eq_lem_66]

theorem core_arithmetic_eq_lem_8884 (ρ : R →+* R') (c : R) :
    IsTensorLiouvilleEqPred8 ρ (algebraMap R R⸨X⸩ c) = algebraMap R' R'⸨X⸩ (ρ c) := by
  rw [← mul_one (algebraMap R _ c), core_arithmetic_eq_lem_13494, core_arithmetic_eq_lem_6704, map_one, ← core_arithmetic_eq_lem_13494, mul_one]

theorem mvpoly_poly_eq_lem_1858 (ρ : R →+* R') (φ : R⸨X⸩) (q : R[X]) :
    IsTensorLiouvilleEqPred8 ρ (aeval φ q) = aeval (IsTensorLiouvilleEqPred8 ρ φ) (q.map ρ) := by
  rw [aeval_def, aeval_def, hom_eval₂, eval₂_map]
  congr 1
  ext1 c
  exact core_arithmetic_eq_lem_8884 ρ c

section Echelon
variable {ι : Type*} {s : Finset ι} {v : ι → R⸨X⸩} {w : ι → ℕ} {c : ι → R} {m : ℤ}

theorem sum_mem_lem_1272 (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, CoreArithmeticEchelonNs2 (w i) (v i)) (hc : ∀ i ∈ s, m < w i → c i = 0) :
    CoreArithmeticEchelonNs4 m (∑ i ∈ s, c i • v i) := CoreArithmeticEchelonNs4.core_arithmetic_prop_lem_8 fun i hi => by
  by_cases h : m < w i
  · rw [hc i hi h, zero_smul]; exact CoreArithmeticEchelonNs4.mvpoly_poly_eq_lem_20
  · exact ((core_arithmetic_eq_lem_15176 i hi).core_arithmetic_eq_lem_14618.mono (not_lt.1 h)).smul _

theorem coeff_sum_mem_lem_14 (hw : InjOn w s) (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, CoreArithmeticEchelonNs2 (w i) (v i)) {i : ι} (hi : i ∈ s)
    (hc : ∀ j ∈ s, w i < w j → c j = 0) : (∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = c i := by
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [HahnSeries.coeff_smul, (core_arithmetic_eq_lem_15176 i hi).1, smul_eq_mul, mul_one]
  · intro j hj coeff_ne_zero_of_val_lem
    rw [HahnSeries.coeff_smul]
    rcases lt_trichotomy (w i) (w j) with h | h | h
    · rw [hc j hj h, zero_smul]
    · exact absurd (hw hi hj h).symm coeff_ne_zero_of_val_lem
    · rw [(core_arithmetic_eq_lem_15176 j hj).2 _ (by omega), smul_zero]

theorem core_arithmetic_eq_zero_of_coeff_sum_lem (hw : InjOn w s) (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, CoreArithmeticEchelonNs2 (w i) (v i))
    (h : ∀ i ∈ s, m < w i → (∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = 0) : ∀ i ∈ s, m < w i → c i = 0 := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  obtain ⟨i, hi, hmax⟩ := (s.filter fun i => m < w i ∧ c i ≠ 0).exists_max_image w
    (let ⟨i, h1, h2⟩ := coeff_ne_zero_of_val_lem; ⟨i, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  obtain ⟨hi, hm, hc⟩ := Finset.mem_filter.1 hi
  refine hc ((coeff_sum_mem_lem_14 hw core_arithmetic_eq_lem_15176 hi fun j hj hlt => ?_).symm.trans (h i hi hm))
  by_contra hj'
  exact absurd (hmax j (Finset.mem_filter.2 ⟨hj, by omega, hj'⟩)) (not_le.2 hlt)

theorem core_arithmetic_eq_zero_of_sum_lem_4 (hw : InjOn w s) (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, CoreArithmeticEchelonNs2 (w i) (v i))
    (h : CoreArithmeticEchelonNs4 m (∑ j ∈ s, c j • v j)) : ∀ i ∈ s, m < w i → c i = 0 :=
  core_arithmetic_eq_zero_of_coeff_sum_lem hw core_arithmetic_eq_lem_15176 fun _ _ hm => h _ (by omega)

theorem matrix_linear_eq_zero_of_inj_sum_lem (hw : InjOn w s) (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, CoreArithmeticEchelonNs2 (w i) (v i))
    (h : ∑ j ∈ s, c j • v j = 0) : ∀ i ∈ s, c i = 0 := fun i hi =>
  core_arithmetic_eq_zero_of_sum_lem_4 (m := -1) hw core_arithmetic_eq_lem_15176 (h ▸ CoreArithmeticEchelonNs4.mvpoly_poly_eq_lem_20) i hi (by omega)

theorem coeff_sum_eq_zero_lem_10 (hw : InjOn w s) (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, CoreArithmeticEchelonNs2 (w i) (v i)) (z : R⸨X⸩) :
    ∃ c : ι → R, ∀ i ∈ s, (z + ∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = 0 := by
  classical
  induction s using Finset.induction_on_max_value w generalizing z with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha hmax ih =>
    have hva := core_arithmetic_eq_lem_15176 a (Finset.mem_insert_self a s)
    have hvs : ∀ i ∈ s, CoreArithmeticEchelonNs2 (w i) (v i) := fun i hi => core_arithmetic_eq_lem_15176 i (Finset.mem_insert_of_mem hi)
    obtain ⟨c, hc⟩ := ih (hw.mono (by simp)) hvs (z + (-z.coeff (-(w a : ℤ))) • v a)
    refine ⟨Function.update c a (-z.coeff (-(w a : ℤ))), fun i hi => ?_⟩
    rw [Finset.sum_insert ha, Function.update_self, ← add_assoc,
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have hlt : ∀ j ∈ s, (w i : ℤ) - 1 < w j → c j = 0 := fun j hj h => absurd
        (hw (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i s) (by have := hmax j hj; omega))
        (ne_of_mem_of_not_mem hj ha)
      rw [HahnSeries.coeff_add, sum_mem_lem_1272 hvs hlt _ (by omega), HahnSeries.coeff_add, HahnSeries.coeff_smul,
        hva.1, smul_eq_mul, mul_one, add_neg_cancel, add_zero]
    · exact hc i hi

end Echelon

theorem deg_nat_deg_eq_lem_16 {d : ℕ} (b : Fin d → ℂ) : (coeff_le_lem_2 b).Monic :=
  monic_X_pow_add (degree_sum_fin_lt b)

theorem coeff_nat_deg_lt_lem {d : ℕ} (b : Fin d → ℂ) : (coeff_le_lem_2 b).natDegree = d := by
  rw [coeff_le_lem_2, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt b

theorem linear_recurrence_lt_of_coeff_lem_2 {d : ℕ} (b : Fin d → ℂ) (i : Fin d) : (coeff_le_lem_2 b).coeff i = b i := by
  rw [coeff_le_lem_2, coeff_add, coeff_X_pow, ite_eq_right i.2.ne, zero_add, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right fun h => hj (Fin.ext h).symm]
  · simp

theorem coeff_eq_of_nat_deg_lem_54 {d : ℕ} {D : ℂ[X]} (hD : D.Monic) (hd : D.natDegree = d) :
    coeff_le_lem_2 (fun i : Fin d => D.coeff i) = D := by
  subst hd
  conv_rhs => rw [hD.as_sum]
  rw [coeff_le_lem_2, Finset.sum_range fun i => C (D.coeff i) * X ^ i]

theorem inj_eq_lem_164 {d : ℕ} : Function.Injective (coeff_le_lem_2 : (Fin d → ℂ) → ℂ[X]) := fun b b' h =>
  funext fun i => by rw [← linear_recurrence_lt_of_coeff_lem_2 b, h, linear_recurrence_lt_of_coeff_lem_2]

section Gaps
variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ γ' : ℕ}

theorem CoreArithmeticEchelonNs.convex_measure_mem_lem_14 (h : CoreArithmeticEchelonNs A γ) (h' : CoreArithmeticEchelonNs A γ') : γ = γ' :=
  Nat.cast_injective (h.2.symm.trans h'.2)

theorem CoreArithmeticEchelonNs.polynomial_rings_eq_zero_lem_8 (h : CoreArithmeticEchelonNs A γ) {y : ℂ⸨X⸩} (hy : y ∈ A) (h0 : CoreArithmeticEchelonNs4 (-1) y) : y = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have h1 := (coeff_iff_lem_20 coeff_ne_zero_of_val_lem).1 h0
  have h2 := h.1 y hy
  omega

theorem abs_iff_lem_132 {j : ℕ} : (∀ y ∈ A, y.order ≠ -j) ↔ ¬∃ y ∈ A, CoreArithmeticEchelonNs2 j y := by
  refine ⟨fun h ⟨y, hy, hm⟩ => h y hy hm.core_arithmetic_eq_zero_of_coeff_lem, fun h y hy e => h ?_⟩
  rcases eq_or_ne y 0 with rfl | coeff_ne_zero_of_val_lem
  · obtain rfl : j = 0 := by simpa using e.symm
    exact ⟨1, A.one_mem, CoreArithmeticEchelonNs2.mvpoly_poly_eq_lem⟩
  · have hc : y.coeff (-j) ≠ 0 := fun e' => coeff_ne_zero_of_val_lem (HahnSeries.coeff_order_eq_zero.1 (e ▸ e'))
    refine ⟨(y.coeff (-j))⁻¹ • y, artin_galois_mem_lem_26 _ hy, ?_, CoreArithmeticEchelonNs4.smul _ ((coeff_iff_lem_20 coeff_ne_zero_of_val_lem).2 e.ge)⟩
    rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc]

theorem core_arithmetic_eq_lem_20908 (x : A →ₐ[ℂ] ℂ) (φ : A) (q : ℂ[X]) : x (aeval φ q) = q.eval (x φ) := by
  rw [← aeval_algHom_apply, coe_aeval_eq_eval]

end Gaps

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
