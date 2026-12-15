import Proofs.ArtinGalois.EffectiveFormTensorLiouville22
import Proofs.ArtinGalois.Data2ConvexMeasureNs74

noncomputable section

namespace Arithmetic2.EffectiveForm.ArtinGaloisNs3138

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48
open scoped Classical

theorem artin_galois_eq_zero_of_finrank_lem_6 {L K : Type} [Field L] [Field K] [Algebra L K] [FiniteDimensional L K] (μ : K →ₗ[L] L) (u c : K)
    (h : ∀ i ≤ finrank L K, μ (u ^ i * c) = 0) (a : ℕ) : μ (u ^ a * c) = 0 := by
  have hu : IsIntegral L u := Algebra.IsIntegral.isIntegral u
  have h1 : u ^ a = Polynomial.aeval u (Polynomial.X ^ a %ₘ minpoly L u) := by
    rw [minpoly.aeval_modByMonic_minpoly]; simp
  have h2 : (Polynomial.X ^ a %ₘ minpoly L u).natDegree ≤ finrank L K :=
    (Polynomial.natDegree_modByMonic_le _ (minpoly.monic hu)).trans (minpoly.natDegree_le u)
  rw [h1, Polynomial.aeval_eq_sum_range, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [smul_mul_assoc, map_smul, h i (by have := Finset.mem_range.mp hi; omega), smul_zero]

variable {k K : Type} [Field k] [Field K] [Algebra k K] (pd : AbsFinrankStruct k K)
include pd

theorem card_prod_le_lem_24 {ι : Type} (S : Finset ι) (f : ι → K) {n : ℕ} (h : ∀ i, mvpolyPolyDef_1002 k (f i) ≤ n) :
    mvpolyPolyDef_1002 k (∏ i ∈ S, f i) ≤ S.card * n := by
  induction S using Finset.induction_on with
  | empty => simpa using pd.const 1
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (pd.mul _ _).trans (add_le_add (h i) ih)

theorem artin_galois_le_lem_1640 {f : K} {n a m : ℕ} (h : mvpolyPolyDef_1002 k f ≤ n) (ha : a ≤ m) : mvpolyPolyDef_1002 k (f ^ a) ≤ m * n :=
  le_trans (by simpa using card_prod_le_lem_24 pd (Finset.range a) (fun _ => f) fun _ => h) (Nat.mul_le_mul_right n ha)

theorem artin_galois_le_lem_1726 (f : K) (c : k) : mvpolyPolyDef_1002 k (f - algebraMap k K c) ≤ mvpolyPolyDef_1002 k f := by
  rw [sub_eq_add_neg, ← map_neg]
  exact (pd.add _ _).trans (by rw [pd.const]; rfl)

theorem val_ne_lem_10 [MatrixLinearNs232 k K] (cl : LinearRecurrenceNs64) (va : Val.CoreArithmeticNs134) (re : Regular2) {X : Frame k K} {s : ℕ} {b : Fin s → k}
    (hb : MatrixLinearNs118 X b) {z : Fin 2 → K} {w n e N : ℕ} (hz : adjoin k (Set.range z) = ⊤) (hn : ∀ j, mvpolyPolyDef_1002 k (z j) ≤ n)
    (hx : mvpolyPolyDef_1002 k X.x ≤ n) {φ : K} (hφ : φ ∈ X.R w 0) (he : mvpolyPolyDef_1002 k φ ≤ e)
    (hN : e + w * (s * n) + (n * (n + n * (2 * n * n)) + n * (n + n * (2 * n * n))) + (s + 2 * n) ≤ N)
    (h0 : ∀ J : ℕ × ℕ × ℕ, J ≤ (N, N, N) → (J.1 : k) ∉ Set.range b → core_arithmetic_iff_lem_726 X z J φ = 0) : φ = 0 := by
  have := MatrixLinearNs232.val_fld_5046 (k := k) K
  have : CharZero k⟮X.x⟯ := algebraRat.charZero _
  obtain ⟨-, _, -, fin, -⟩ := va.coreArithmeticDef_992 k K X s b hb
  obtain ⟨-, -, r1, r2⟩ := re k K X s b hb w φ hφ
  have hP (j) : {y : Place k K | ¬y.suppSumProdDef 0 (z j)}.Finite ∧ {y : Place k K | ¬y.suppSumProdDef 0 (z j)}.ncard ≤ n := by
    by_cases h : z j = 0
    · simp [h, Place.suppSumProdDef]
    · exact ⟨(pd.zeros _ h).2.2.1, (pd.zeros _ h).2.2.2.trans (hn j)⟩
  let T : Finset k := ((hP 0).1.toFinset ∪ (hP 1).1.toFinset).image fun y => y.val X.x
  have hT : T.card ≤ 2 * n := by
    refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
    rw [← Set.ncard_eq_toFinset_card _ (hP 0).1, ← Set.ncard_eq_toFinset_card _ (hP 1).1, two_mul]
    exact add_le_add (hP 0).2 (hP 1).2
  have hN' (y : Place k K) (j) : y.suppSumProdDef (-n) (z j) := .inr (by have := (pd.ord (z j) y).trans (hn j); omega)
  let m : K := (∏ c ∈ T, (X.x - algebraMap k K c)) ^ n
  have matrixLinearDef_510 (j) : mvpolyPolyDef_1002 k (z j * m) ≤ n + n * (2 * n * n) := (pd.mul _ _).trans (add_le_add (hn j) (artin_galois_le_lem_1640 pd
    ((card_prod_le_lem_24 pd T _ fun c => (artin_galois_le_lem_1726 pd _ c).trans hx).trans (Nat.mul_le_mul_right n hT)) le_rfl))
  have mvpoly_poly_det_exists_lem_2 : mvpolyPolyDef_1002 k (φ * derivDef_8 X b ^ w) ≤ e + w * (s * n) := (pd.mul _ _).trans (add_le_add he (artin_galois_le_lem_1640 pd
    ((card_prod_le_lem_24 pd Finset.univ _ fun i => (artin_galois_le_lem_1726 pd _ (b i)).trans hx).trans (by simp)) le_rfl))
  have hm (y : Place k K) (hy : y.suppSumProdDef 0 X.x) (U : Finset k) :=
    ConvexMeasureNs74.sum_prod_mem_of_mvpoly_poly_lem cl U fun c _ => ConvexMeasureNs74.core_arithmetic_prop_lem_12 cl ⟨hy, rfl⟩ (.const cl c)
  have off (y : Place k K) (h : y.val X.x ∉ T) (j) : y.suppSumProdDef 0 (z j) :=
    by_contra fun h' => h (Finset.mem_image.mpr ⟨y, by
      fin_cases j
      exacts [Finset.mem_union_left _ ((hP 0).1.mem_toFinset.mpr h'),
        Finset.mem_union_right _ ((hP 1).1.mem_toFinset.mpr h')], rfl⟩)
  have reg (y : Place k K) (hy : y.suppSumProdDef 0 X.x) (j) : ConvexMeasureNs74 y (z j * m) (y.val (z j * m)) := by
    refine ⟨?_, rfl⟩
    by_cases h : y.val X.x ∈ T
    · have := y.matrix_linear_le_lem_176 cl.val_eq_lem_308 (cl.val_fld_4816 k K y _ hy) (hm y hy (T.erase (y.val X.x))).1
      rw [Finset.mul_prod_erase T (fun c => X.x - algebraMap k K c) h] at this
      simpa using y.matrix_linear_le_lem_176 cl.val_eq_lem_308 (hN' y j) (abs_prod_eq_lem_20 cl this n)
    · exact (ConvexMeasureNs74.mul cl ⟨off y h j, rfl⟩ ((hm y hy T).pow cl n)).1
  have low (a a' : ℕ) (ha : a ≤ n) (ha' : a' ≤ n) :
      Algebra.trace k⟮X.x⟯ K (φ * derivDef_8 X b ^ w * ((z 0 * m) ^ a * (z 1 * m) ^ a')) = 0 := by
    have h1 (y : Place k K) (hy : y.suppSumProdDef 0 X.x) :=
      (ConvexMeasureNs74.mul cl ⟨r1 y hy, rfl⟩ (((reg y hy 0).pow cl a).mul cl ((reg y hy 1).pow cl a'))).1
    have d1 := (pd.mul _ _).trans (add_le_add mvpoly_poly_det_exists_lem_2 ((pd.mul _ _).trans
      (add_le_add (artin_galois_le_lem_1640 pd (matrixLinearDef_510 0) ha) (artin_galois_le_lem_1640 pd (matrixLinearDef_510 1) ha'))))
    have d2 := (va.coeffNatDegSumDef_16 k K X _ h1).2 (mvpolyPolyDef_1002 k (φ * derivDef_8 X b ^ w * ((z 0 * m) ^ a * (z 1 * m) ^ a'))) fun y hy => by
      have h2 : y.nat_deg_exists_lem X.x ≤ -1 := by
        by_contra h
        exact hy (.inr (by omega))
      have h3 := pd.ord (φ * derivDef_8 X b ^ w * ((z 0 * m) ^ a * (z 1 * m) ^ a')) y
      refine .inr ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans ?_)
      omega
    rw [← (va.coeffNatDegSumDef_16 k K X _ h1).1, Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (mvpoly_poly_eq_lem_4 X _)
      ((Finset.range (N + 1)).image Nat.cast \ (Finset.univ.image b ∪ T)), map_zero]
    · intro c hc
      obtain ⟨c1, c2⟩ := Finset.mem_sdiff.mp hc
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp c1
      have n1 : (l : k) ∉ Set.range b := fun ⟨i, hi⟩ =>
        c2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))
      have polynomial_rings_not_lem_24 : (l : k) ∉ T := fun h => c2 (Finset.mem_union_right _ h)
      have h2 : ∑ y ∈ (fin l).toFinset, y.val φ * y.val (z 0) ^ a * y.val (z 1) ^ a' = 0 :=
        (finsum_mem_eq_finite_toFinset_sum _ (fin l)).symm.trans (h0 (l, a, a')
          ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hl), (by omega : a ≤ N), (by omega : a' ≤ N)⟩ n1)
      refine (va.val_fld_5476 k K X s b hb _ h1 l n1).trans ((finsum_mem_eq_finite_toFinset_sum _ (fin l)).trans ?_)
      rw [← mul_zero ((∏ i, (l - b i)) ^ w * ((∏ c ∈ T, ((l : k) - c)) ^ n) ^ (a + a')), ← h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hx := ConvexMeasureNs74.artin_galois_eq_lem_3832 cl ((fin _).mem_toFinset.mp hy)
      have h3 (j) := ConvexMeasureNs74.mul cl ⟨off y (hx.2 ▸ polynomial_rings_not_lem_24) j, rfl⟩ ((hm y hx.1 T).pow cl n)
      rw [((ConvexMeasureNs74.mul cl ⟨(r2 y hx.1 (hx.2 ▸ n1)).1, rfl⟩ ((hx.derivDef_8 cl b).pow cl w)).mul cl
        (((h3 0).pow cl a).mul cl ((h3 1).pow cl a'))).2, hx.2]
      ring
    · refine lt_of_lt_of_le ?_ (Finset.le_card_sdiff _ _)
      have c1 := Finset.card_union_le (Finset.univ.image b) T
      have c2 : (Finset.univ.image b).card ≤ s := Finset.card_image_le.trans (by simp)
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega
  have rk : finrank k⟮X.x⟯ K ≤ n := (pd.rank _ (artin_galois_ne_lem_38 X)).1 ▸ hx
  have mon (a a' : ℕ) : Algebra.traceForm k⟮X.x⟯ K (φ * derivDef_8 X b ^ w) ((z 0 * m) ^ a * (z 1 * m) ^ a') = 0 := by
    refine artin_galois_eq_zero_of_finrank_lem_6 _ _ _ (fun i hi => ?_) a
    rw [mul_comm ((z 0 * m) ^ i)]
    refine artin_galois_eq_zero_of_finrank_lem_6 _ _ _ (fun i' hi' => ?_) a'
    rw [mul_comm ((z 1 * m) ^ i')]
    exact low i i' (hi.trans rk) (hi'.trans rk)
  have ne (c) : X.x - algebraMap k K c ≠ 0 := sub_ne_zero.mpr (artin_galois_ne_lem_38 X c)
  have m0 : m ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun c _ => ne c)
  have m1 : m ∈ k⟮X.x⟯ :=
    pow_mem (prod_mem fun c _ => sub_mem (mem_adjoin_simple_self k X.x) (k⟮X.x⟯.algebraMap_mem c)) n
  have top (f : K) : f ∈ adjoin k⟮X.x⟯ {z 0 * m, z 1 * m} := by
    have : adjoin k (Set.range z) ≤ (adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).restrictScalars k := by
      refine adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j => ?_)
      rw [← mul_div_cancel_right₀ (z j) m0]
      refine (adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).div_mem (subset_adjoin _ _ ?_)
        ((adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).algebraMap_mem ⟨m, m1⟩)
      fin_cases j <;> simp
    exact this (hz ▸ IntermediateField.mem_top)
  have : φ * derivDef_8 X b ^ w = 0 := (traceForm_nondegenerate k⟮X.x⟯ K).1 _ fun f => by
    have h1 : f ∈ Subalgebra.toSubmodule (adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).toSubalgebra := top f
    rw [adjoin_toSubalgebra_of_isAlgebraic fun x _ => Algebra.IsAlgebraic.isAlgebraic x, Algebra.adjoin_eq_span] at h1
    refine (Submodule.span_le (p := LinearMap.ker (Algebra.traceForm k⟮X.x⟯ K (φ * derivDef_8 X b ^ w)))).mpr ?_ h1
    intro g hg
    obtain ⟨a, a', rfl⟩ := (Submonoid.mem_closure_pair _ _ _).mp hg
    exact mon a a'
  exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => ne _))

end Arithmetic2.EffectiveForm.ArtinGaloisNs3138
