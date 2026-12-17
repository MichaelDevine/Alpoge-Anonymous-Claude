import Proofs.IntermediateField.IntermediateFieldMvpolyPoly92

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {R R' : Type} [CommRing R] [CommRing R']

theorem laurent_alg_hom_eq_lem_2 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.C c := by
  simp [HahnSeries.algebraMap_apply']

theorem laurent_alg_hom_eq_lem_17 (c : R) (y : R⸨X⸩) : algebraMap R R⸨X⸩ c * y = c • y := by
  rw [laurent_alg_hom_eq_lem_2, HahnSeries.C_mul_eq_smul]

theorem eq_of_laurent_lem_16 (c : R) (y z : R⸨X⸩) : (c • y) * z = c • (y * z) := by
  rw [← laurent_alg_hom_eq_lem_17, ← laurent_alg_hom_eq_lem_17, mul_assoc]

theorem eq_of_laurent_lem_7 (c : R) (y z : R⸨X⸩) : y * (c • z) = c • (y * z) := by
  rw [← laurent_alg_hom_eq_lem_17, ← laurent_alg_hom_eq_lem_17, mul_left_comm]

theorem laurent_eq_of_subalgebra_lem {A : Subalgebra R R⸨X⸩} (c : R) (y : A) : ((c • y : A) : R⸨X⸩) = c • (y : R⸨X⸩) := by
  rw [Algebra.smul_def, Subalgebra.coe_mul, ← laurent_alg_hom_eq_lem_17]
  rfl

theorem aux_lem_590 {A : Subalgebra R R⸨X⸩} (c : R) {y : R⸨X⸩} (hy : y ∈ A) : c • y ∈ A :=
  laurent_alg_hom_eq_lem_17 c y ▸ A.mul_mem (A.algebraMap_mem c) hy

theorem aeval_eq_lem_38 {A : Subalgebra R R⸨X⸩} (φ : A) (q : R[X]) : ((aeval φ q : A) : R⸨X⸩) = aeval φ.1 q :=
  (aeval_algHom_apply A.val φ q).symm

def laurentLinearMapSubalgebraDef (A : Subalgebra R R⸨X⸩) : A →ₗ[R] R⸨X⸩ where
  toFun y := y
  map_add' _ _ := rfl
  map_smul' := laurent_eq_of_subalgebra_lem

theorem finset_coeff_eq_of_poly_lem_5 (φ : R⸨X⸩) {q : R[X]} {n : ℕ} (hn : q.natDegree < n) :
    aeval φ q = ∑ e ∈ Finset.range n, q.coeff e • φ ^ e := by
  rw [aeval_def, eval₂_eq_sum_range' _ hn]
  exact Finset.sum_congr rfl fun e _ => laurent_alg_hom_eq_lem_17 _ _

theorem laurent_sum_of_subalgebra_lem {A : Subalgebra R R⸨X⸩} {k : ℕ} (c : AuxStruct7 k → R) (φ f : A) : ((aux_decl_124 c φ f : A) : R⸨X⸩) =
    f.1 ^ k - φ.1 ^ (k + 1) + ∑ p : AuxStruct7 k, c p • (φ.1 ^ (p.1.1 : ℕ) * f.1 ^ (p.1.2 : ℕ)) := by
  simp only [aux_decl_124, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_pow, AddSubmonoidClass.coe_finsetSum,
    laurent_eq_of_subalgebra_lem, Subalgebra.coe_mul]

def AuxNs3860 (m : ℤ) (y : R⸨X⸩) : Prop := ∀ n < -m, y.coeff n = 0

namespace AuxNs3860
variable {m m' : ℤ} {y z : R⸨X⸩}

theorem aux_sym_256 : AuxNs3860 m (0 : R⸨X⸩) := fun _ _ => rfl

theorem mono (h : AuxNs3860 m y) (hm : m ≤ m') : AuxNs3860 m' y := fun n hn => h n (by omega)

theorem add (hy : AuxNs3860 m y) (hz : AuxNs3860 m z) : AuxNs3860 m (y + z) := fun n hn => by
  rw [HahnSeries.coeff_add, hy n hn, hz n hn, add_zero]

theorem aux_sym_60 (hy : AuxNs3860 m y) (hz : AuxNs3860 m z) : AuxNs3860 m (y - z) := fun n hn => by
  rw [HahnSeries.coeff_sub, hy n hn, hz n hn, sub_zero]

theorem smul (c : R) (hy : AuxNs3860 m y) : AuxNs3860 m (c • y) := fun n hn => by
  rw [HahnSeries.coeff_smul, hy n hn, smul_zero]

theorem aux_sym_39 {ι : Type*} {s : Finset ι} {v : ι → R⸨X⸩} (h : ∀ i ∈ s, AuxNs3860 m (v i)) : AuxNs3860 m (∑ i ∈ s, v i) :=
  Finset.sum_induction v (AuxNs3860 m) (fun _ _ => add) aux_sym_256 h

theorem mul (hy : AuxNs3860 m y) (hz : AuxNs3860 m' z) : AuxNs3860 (m + m') (y * z) := fun n hn => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
  by_cases h : p.1 < -m
  · exact absurd (hy _ h) h1
  · exact absurd (hz _ (by omega)) h2

theorem coeff_lem (hy : AuxNs3860 m y) (hz : AuxNs3860 m' z) :
    (y * z).coeff (-(m + m')) = y.coeff (-m) * z.coeff (-m') := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (-m, -m') (fun p hp aux_sym_8036 => ?_) fun h => ?_
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
    by_cases h : p.1 < -m
    · exact absurd (hy _ h) h1
    · by_cases h' : p.2 < -m'
      · exact absurd (hz _ h') h2
      · exact absurd (Prod.ext (by omega) (by omega)) aux_sym_8036
  · by_contra aux_sym_8036
    exact h (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul aux_sym_8036, right_ne_zero_of_mul aux_sym_8036, by simp only; omega⟩)

theorem aux_lem_478 (hy : AuxNs3860 m y) (h : y.coeff (-m) = 0) : AuxNs3860 (m - 1) y := fun n hn => by
  rcases eq_or_ne n (-m) with rfl | aux_sym_8036
  · exact h
  · exact hy n (by omega)

theorem map (ρ : R →+* R') (hy : AuxNs3860 m y) : AuxNs3860 m (y.map ρ) := fun n hn => by
  rw [HahnSeries.map_coeff, hy n hn, map_zero]

end AuxNs3860

theorem of_laurent_lem_6 (y : R⸨X⸩) : AuxNs3860 (-y.order) y := fun _ hn =>
  HahnSeries.coeff_eq_zero_of_lt_order (by simpa using hn)

theorem exists_of_laurent_lem_2 (y : R⸨X⸩) : ∃ m : ℕ, AuxNs3860 m y :=
  ⟨(-y.order).toNat, (of_laurent_lem_6 y).mono (Int.self_le_toNat _)⟩

theorem iff_of_laurent_lem_4 {m : ℤ} {y : R⸨X⸩} (hy : y ≠ 0) : AuxNs3860 m y ↔ -m ≤ y.order :=
  (HahnSeries.le_order_iff_forall hy).symm

theorem eq_of_laurent_coeff_lem_5 {m : ℤ} {y : R⸨X⸩} (hy : AuxNs3860 m y) (h : y.coeff (-m) ≠ 0) : y.order = -m :=
  le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h)
    ((iff_of_laurent_lem_4 (HahnSeries.ne_zero_of_coeff_ne_zero h)).1 hy)

end aux_sym_5167.aux_sym_7962.AuxNs5282

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs2916
open AuxNs5282

variable {R R' : Type} [CommRing R] [CommRing R'] {k l : ℕ} {y z : R⸨X⸩}

theorem aux_lem_18922 (h : AuxNs2916 k y) : AuxNs3860 k y := h.2

theorem aux_sym_62 : AuxNs2916 0 (1 : R⸨X⸩) :=
  ⟨by simp, fun n hn => by rw [HahnSeries.coeff_one, ite_eq_right (by simpa using hn.ne)]⟩

theorem mul (hy : AuxNs2916 k y) (hz : AuxNs2916 l z) : AuxNs2916 (k + l) (y * z) :=
  ⟨by rw [Nat.cast_add, hy.aux_lem_18922.coeff_lem hz.aux_lem_18922, hy.1, hz.1, mul_one],
    by rw [Nat.cast_add]; exact hy.aux_lem_18922.mul hz.aux_lem_18922⟩

theorem pow (hy : AuxNs2916 k y) (n : ℕ) : AuxNs2916 (n * k) (y ^ n) := by
  induction n with
  | zero => simpa using aux_sym_62
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hy

theorem map (ρ : R →+* R') (hy : AuxNs2916 k y) : AuxNs2916 k (y.map ρ) :=
  ⟨by rw [HahnSeries.map_coeff, hy.1, map_one], hy.aux_lem_18922.map ρ⟩

theorem aux_lem_985 (hy : AuxNs2916 k y) (hz : AuxNs3860 (k - 1) z) : AuxNs2916 k (y + z) :=
  ⟨by rw [HahnSeries.coeff_add, hy.1, hz _ (by omega), add_zero], hy.aux_lem_18922.add (hz.mono (by omega))⟩

theorem aux_sym_356 [Nontrivial R] (hy : AuxNs2916 k y) : y ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero)

theorem aux_lem_301 [Nontrivial R] (hy : AuxNs2916 k y) : y.order = -k :=
  eq_of_laurent_coeff_lem_5 hy.aux_lem_18922 (by rw [hy.1]; exact one_ne_zero)

theorem coeff_lem_25 (hy : AuxNs2916 k y) (hz : AuxNs3860 k z) : AuxNs3860 (k - 1) (z - z.coeff (-k) • y) :=
  (hz.aux_sym_60 (hy.aux_lem_18922.smul _)).aux_lem_478 (by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, hy.1, smul_eq_mul, mul_one, sub_self])

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs2916

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {R R' : Type} [CommRing R] [CommRing R']

def aux_decl_402 (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite ρ]
  map_add' y z := by ext; simp
  map_mul' y z := HahnSeries.map_mul ρ.toNonUnitalRingHom

theorem eq_of_laurent_ring_hom_lem (ρ : R →+* R') (y : R⸨X⸩) : aux_decl_402 ρ y = y.map ρ := rfl

theorem eq_of_laurent_ring_hom_lem_6 (ρ : R →+* R') (c : R) (y : R⸨X⸩) : aux_decl_402 ρ (c • y) = ρ c • aux_decl_402 ρ y := by
  ext; simp [eq_of_laurent_ring_hom_lem]

theorem laurent_alg_hom_eq_of_ring_hom_lem (ρ : R →+* R') (c : R) :
    aux_decl_402 ρ (algebraMap R R⸨X⸩ c) = algebraMap R' R'⸨X⸩ (ρ c) := by
  rw [← mul_one (algebraMap R _ c), laurent_alg_hom_eq_lem_17, eq_of_laurent_ring_hom_lem_6, map_one, ← laurent_alg_hom_eq_lem_17, mul_one]

theorem aeval_eq_of_laurent_ring_hom_lem_2 (ρ : R →+* R') (φ : R⸨X⸩) (q : R[X]) :
    aux_decl_402 ρ (aeval φ q) = aeval (aux_decl_402 ρ φ) (q.map ρ) := by
  rw [aeval_def, aeval_def, hom_eval₂, eval₂_map]
  congr 1
  ext1 c
  exact laurent_alg_hom_eq_of_ring_hom_lem ρ c

section Echelon
variable {ι : Type*} {s : Finset ι} {v : ι → R⸨X⸩} {w : ι → ℕ} {c : ι → R} {m : ℤ}

theorem sum_mem_lem_28 (aux_sym_6589 : ∀ i ∈ s, AuxNs2916 (w i) (v i)) (hc : ∀ i ∈ s, m < w i → c i = 0) :
    AuxNs3860 m (∑ i ∈ s, c i • v i) := AuxNs3860.aux_sym_39 fun i hi => by
  by_cases h : m < w i
  · rw [hc i hi h, zero_smul]; exact AuxNs3860.aux_sym_256
  · exact ((aux_sym_6589 i hi).aux_lem_18922.mono (not_lt.1 h)).smul _

theorem coeff_sum_eq_lem_7 (hw : InjOn w s) (aux_sym_6589 : ∀ i ∈ s, AuxNs2916 (w i) (v i)) {i : ι} (hi : i ∈ s)
    (hc : ∀ j ∈ s, w i < w j → c j = 0) : (∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = c i := by
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [HahnSeries.coeff_smul, (aux_sym_6589 i hi).1, smul_eq_mul, mul_one]
  · intro j hj aux_sym_8036
    rw [HahnSeries.coeff_smul]
    rcases lt_trichotomy (w i) (w j) with h | h | h
    · rw [hc j hj h, zero_smul]
    · exact absurd (hw hi hj h).symm aux_sym_8036
    · rw [(aux_sym_6589 j hj).2 _ (by omega), smul_zero]

theorem eq_zero_of_coeff_sum_lem (hw : InjOn w s) (aux_sym_6589 : ∀ i ∈ s, AuxNs2916 (w i) (v i))
    (h : ∀ i ∈ s, m < w i → (∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = 0) : ∀ i ∈ s, m < w i → c i = 0 := by
  classical
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  obtain ⟨i, hi, hmax⟩ := (s.filter fun i => m < w i ∧ c i ≠ 0).exists_max_image w
    (let ⟨i, h1, h2⟩ := aux_sym_8036; ⟨i, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  obtain ⟨hi, hm, hc⟩ := Finset.mem_filter.1 hi
  refine hc ((coeff_sum_eq_lem_7 hw aux_sym_6589 hi fun j hj hlt => ?_).symm.trans (h i hi hm))
  by_contra hj'
  exact absurd (hmax j (Finset.mem_filter.2 ⟨hj, by omega, hj'⟩)) (not_le.2 hlt)

theorem eq_zero_of_sum_lem_13 (hw : InjOn w s) (aux_sym_6589 : ∀ i ∈ s, AuxNs2916 (w i) (v i))
    (h : AuxNs3860 m (∑ j ∈ s, c j • v j)) : ∀ i ∈ s, m < w i → c i = 0 :=
  eq_zero_of_coeff_sum_lem hw aux_sym_6589 fun _ _ hm => h _ (by omega)

theorem eq_zero_of_sum_lem_22 (hw : InjOn w s) (aux_sym_6589 : ∀ i ∈ s, AuxNs2916 (w i) (v i))
    (h : ∑ j ∈ s, c j • v j = 0) : ∀ i ∈ s, c i = 0 := fun i hi =>
  eq_zero_of_sum_lem_13 (m := -1) hw aux_sym_6589 (h ▸ AuxNs3860.aux_sym_256) i hi (by omega)

theorem coeff_sum_eq_zero_of_laurent_lem (hw : InjOn w s) (aux_sym_6589 : ∀ i ∈ s, AuxNs2916 (w i) (v i)) (z : R⸨X⸩) :
    ∃ c : ι → R, ∀ i ∈ s, (z + ∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = 0 := by
  classical
  induction s using Finset.induction_on_max_value w generalizing z with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha hmax ih =>
    have hva := aux_sym_6589 a (Finset.mem_insert_self a s)
    have hvs : ∀ i ∈ s, AuxNs2916 (w i) (v i) := fun i hi => aux_sym_6589 i (Finset.mem_insert_of_mem hi)
    obtain ⟨c, hc⟩ := ih (hw.mono (by simp)) hvs (z + (-z.coeff (-(w a : ℤ))) • v a)
    refine ⟨Function.update c a (-z.coeff (-(w a : ℤ))), fun i hi => ?_⟩
    rw [Finset.sum_insert ha, Function.update_self, ← add_assoc,
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have hlt : ∀ j ∈ s, (w i : ℤ) - 1 < w j → c j = 0 := fun j hj h => absurd
        (hw (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i s) (by have := hmax j hj; omega))
        (ne_of_mem_of_not_mem hj ha)
      rw [HahnSeries.coeff_add, sum_mem_lem_28 hvs hlt _ (by omega), HahnSeries.coeff_add, HahnSeries.coeff_smul,
        hva.1, smul_eq_mul, mul_one, add_neg_cancel, add_zero]
    · exact hc i hi

end Echelon

theorem poly_of_complex_lem_3 {d : ℕ} (b : Fin d → ℂ) : (aux_decl_332 b).Monic :=
  monic_X_pow_add (degree_sum_fin_lt b)

theorem poly_eq_of_complex_lem_7 {d : ℕ} (b : Fin d → ℂ) : (aux_decl_332 b).natDegree = d := by
  rw [aux_decl_332, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt b

theorem coeff_of_complex_lem {d : ℕ} (b : Fin d → ℂ) (i : Fin d) : (aux_decl_332 b).coeff i = b i := by
  rw [aux_decl_332, coeff_add, coeff_X_pow, ite_eq_right i.2.ne, zero_add, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right fun h => hj (Fin.ext h).symm]
  · simp

theorem coeff_eq_of_poly_complex_lem_4 {d : ℕ} {D : ℂ[X]} (hD : D.Monic) (hd : D.natDegree = d) :
    aux_decl_332 (fun i : Fin d => D.coeff i) = D := by
  subst hd
  conv_rhs => rw [hD.as_sum]
  rw [aux_decl_332, Finset.sum_range fun i => C (D.coeff i) * X ^ i]

theorem aux_injective_lem_125 {d : ℕ} : Function.Injective (aux_decl_332 : (Fin d → ℂ) → ℂ[X]) := fun b b' h =>
  funext fun i => by rw [← coeff_of_complex_lem b, h, coeff_of_complex_lem]

section Gaps
variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ γ' : ℕ}

theorem AuxNs923.aux_lem_392 (h : AuxNs923 A γ) (h' : AuxNs923 A γ') : γ = γ' :=
  Nat.cast_injective (h.2.symm.trans h'.2)

theorem AuxNs923.aux_eq_zero_lem_13 (h : AuxNs923 A γ) {y : ℂ⸨X⸩} (hy : y ∈ A) (h0 : AuxNs3860 (-1) y) : y = 0 := by
  by_contra aux_sym_8036
  have h1 := (iff_of_laurent_lem_4 aux_sym_8036).1 h0
  have h2 := h.1 y hy
  omega

theorem aux_iff_lem_1233 {j : ℕ} : (∀ y ∈ A, y.order ≠ -j) ↔ ¬∃ y ∈ A, AuxNs2916 j y := by
  refine ⟨fun h ⟨y, hy, hm⟩ => h y hy hm.aux_lem_301, fun h y hy e => h ?_⟩
  rcases eq_or_ne y 0 with rfl | aux_sym_8036
  · obtain rfl : j = 0 := by simpa using e.symm
    exact ⟨1, A.one_mem, AuxNs2916.aux_sym_62⟩
  · have hc : y.coeff (-j) ≠ 0 := fun e' => aux_sym_8036 (HahnSeries.coeff_order_eq_zero.1 (e ▸ e'))
    refine ⟨(y.coeff (-j))⁻¹ • y, aux_lem_590 _ hy, ?_, AuxNs3860.smul _ ((iff_of_laurent_lem_4 aux_sym_8036).2 e.ge)⟩
    rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc]

theorem aeval_eval_eq_of_poly_lem_20 (x : A →ₐ[ℂ] ℂ) (φ : A) (q : ℂ[X]) : x (aeval φ q) = q.eval (x φ) := by
  rw [← aeval_algHom_apply, coe_aeval_eq_eval]

end Gaps

end aux_sym_5167.aux_sym_7962.AuxNs5282
