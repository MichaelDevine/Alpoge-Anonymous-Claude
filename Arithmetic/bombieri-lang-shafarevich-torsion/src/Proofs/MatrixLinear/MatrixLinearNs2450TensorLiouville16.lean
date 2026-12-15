import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.MatrixLinearNs2450
open Matrix Module
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def tensorLiouvilleDef_16 (X : ℕ) (c : ι → ι → Fin (2 * X + 1)) : Matrix ι ι ℤ :=
  Matrix.of fun i j => ((c i j : ℕ) : ℤ) - X

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_exists_of_matrix_abs_lem (X : ℕ) (a : Matrix ι ι ℤ) (h : ∀ i j, |a i j| ≤ X) : ∃ c, tensorLiouvilleDef_16 X c = a := by
  have h0 : ∀ i j, 0 ≤ a i j + X := fun i j => by have := abs_le.1 (h i j); omega
  refine ⟨fun i j => ⟨(a i j + X).toNat, by
    have := abs_le.1 (h i j); have := Int.toNat_of_nonneg (h0 i j); omega⟩, ?_⟩
  ext i j
  simp only [tensorLiouvilleDef_16, Matrix.of_apply]
  rw [Int.toNat_of_nonneg (h0 i j)]; ring

theorem ncard_abs_le_of_finrank_lem {α β : Type} [Fintype β] {s : Set α} (f : α → β) (hf : s.InjOn f) :
    s.encard ≤ (card β : ℕ∞) := by
  rw [← hf.encard_image]
  exact Set.encard_le_card.trans (by simp)

theorem sum_eq_lem_20 (X : ℕ) (A : Set (Matrix ι ι ℤ)) (h0 : (0 : Matrix ι ι ℤ) ∈ A) (hA : ConvexMeasurePermNs X A) :
    ∃ c : Fin (card ι * card ι) → ι → ι → Fin (2 * X + 1), (∀ k, tensorLiouvilleDef_16 X (c k) ∈ A) ∧
      ∀ u ∈ A, ∃ m : ℕ, 0 < m ∧ m • u ∈ AddSubgroup.closure (Set.range fun k => tensorLiouvilleDef_16 X (c k)) := by
  classical
  set S : Set (Matrix ι ι ℤ) := {a ∈ A | ∀ i j, |a i j| ≤ X} with h_step_hyp_43226
  have h_finite_hyp_166 : S.Finite := (Set.finite_range (tensorLiouvilleDef_16 X)).subset fun a ha => matrix_linear_exists_of_matrix_abs_lem X a ha.2
  have : Finite S := h_finite_hyp_166.to_subtype
  obtain ⟨I, hI, hmax⟩ := exists_maximal_linearIndepOn ℤ (Subtype.val : S → Matrix ι ι ℤ)
  haveI : Fintype I := Fintype.ofFinite I
  have hI' : LinearIndependent ℤ (fun x : I => ((x : S) : Matrix ι ι ℤ)) := hI
  have hcard : card I ≤ card ι * card ι := by
    have := hI'.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  let e := Fintype.equivFin I
  let f : Fin (card ι * card ι) → Matrix ι ι ℤ := fun k =>
    if hk : (k : ℕ) < card I then ((e.symm ⟨k, hk⟩ : S) : Matrix ι ι ℤ) else 0
  have artin_galois_exists_lem_314 : ∀ k, f k ∈ A ∧ ∀ i j, |f k i j| ≤ X := by
    intro k
    simp only [f]
    split_ifs with hk
    · exact (e.symm ⟨k, hk⟩ : S).2
    · exact ⟨h0, fun i j => by simp⟩
  have hIf : ∀ x ∈ I, (x : Matrix ι ι ℤ) ∈ Set.range f := by
    intro x hx
    have hk : ((e ⟨x, hx⟩ : Fin (card I)) : ℕ) < card I := (e ⟨x, hx⟩).2
    refine ⟨⟨e ⟨x, hx⟩, lt_of_lt_of_le hk hcard⟩, ?_⟩
    simp only [f]
    split_ifs
    simp
  set C := AddSubgroup.closure (Set.range f) with hC
  have hS : ∀ s ∈ S, ∃ m : ℕ, 0 < m ∧ m • s ∈ C := by
    intro s hs
    by_cases h_step_hyp_59778 : (⟨s, hs⟩ : S) ∈ I
    · exact ⟨1, one_pos, by rw [one_smul]; exact AddSubgroup.subset_closure (hIf _ h_step_hyp_59778)⟩
    · obtain ⟨a, ha, h_mem_hyp_2074⟩ := hmax _ h_step_hyp_59778
      have hle : Submodule.span ℤ (Subtype.val '' I) ≤ Submodule.span ℤ (Set.range f) :=
        Submodule.span_mono (by rintro _ ⟨x, hx, rfl⟩; exact hIf x hx)
      have hmem : a • s ∈ C := by
        have := hle h_mem_hyp_2074
        rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure] at this
        exact this
      refine ⟨a.natAbs, Int.natAbs_pos.2 ha, ?_⟩
      rcases Int.natAbs_eq a with h | h
      · rw [h, natCast_zsmul] at hmem; exact hmem
      · rw [h, neg_smul, natCast_zsmul] at hmem; simpa using C.neg_mem hmem
  have hP : ∀ u ∈ AddSubgroup.closure S, ∃ m : ℕ, 0 < m ∧ m • u ∈ C := by
    intro u hu
    refine AddSubgroup.closure_induction (p := fun u _ => ∃ m : ℕ, 0 < m ∧ m • u ∈ C)
      (fun x hx => hS x hx) ⟨1, one_pos, by simp [C.zero_mem]⟩ ?_ ?_ hu
    · rintro x y - - ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
      refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
      rw [smul_add]
      refine C.add_mem ?_ ?_
      · rw [mul_comm, mul_smul]; exact C.nsmul_mem hx n
      · rw [mul_smul]; exact C.nsmul_mem hy m
    · rintro x - ⟨m, hm, hx⟩
      exact ⟨m, hm, by rw [smul_neg]; exact C.neg_mem hx⟩
  choose c hc using fun k => matrix_linear_exists_of_matrix_abs_lem X (f k) (artin_galois_exists_lem_314 k).2
  refine ⟨c, fun k => by rw [hc k]; exact (artin_galois_exists_lem_314 k).1, fun u hu => ?_⟩
  have hr : (Set.range fun k => tensorLiouvilleDef_16 X (c k)) = Set.range f := by
    congr 1; funext k; exact hc k
  rw [hr]
  exact hP u (hA hu)

omit [DecidableEq ι] in
theorem matrix_det_eq_lem_276 {X : ℕ} (U : AddSubgroup (Matrix ι ι ℤ)) (hU : IsSaturated U)
    (c : Fin (card ι * card ι) → ι → ι → Fin (2 * X + 1)) (h1 : ∀ k, tensorLiouvilleDef_16 X (c k) ∈ (U : Set (Matrix ι ι ℤ)))
    (h2 : ∀ u ∈ (U : Set (Matrix ι ι ℤ)), ∃ m : ℕ, 0 < m ∧
      m • u ∈ AddSubgroup.closure (Set.range fun k => tensorLiouvilleDef_16 X (c k))) (a : Matrix ι ι ℤ) :
    a ∈ U ↔ ∃ m : ℕ, 0 < m ∧ m • a ∈ AddSubgroup.closure (Set.range fun k => tensorLiouvilleDef_16 X (c k)) := by
  refine ⟨h2 a, fun ⟨m, hm, ha⟩ => hU m a hm ?_⟩
  exact (AddSubgroup.closure_le U).2 (by rintro _ ⟨k, rfl⟩; exact h1 k) ha

theorem finrank_card_le_lem_54 (X : ℕ) :
    {O : Subring (Matrix ι ι ℤ) | ConvexMeasurePermNs X (O : Set (Matrix ι ι ℤ)) ∧ IsSaturated O.toAddSubgroup}.encard ≤
      (((2 * X + 1) ^ (card ι * card ι * (card ι * card ι)) : ℕ) : ℕ∞) := by
  classical
  refine (ncard_abs_le_of_finrank_lem (β := Fin (card ι * card ι) → ι → ι → Fin (2 * X + 1)) (fun (O : Subring (Matrix ι ι ℤ)) =>
    if h : ConvexMeasurePermNs X (O : Set (Matrix ι ι ℤ)) then
      Classical.choose (sum_eq_lem_20 X (O : Set (Matrix ι ι ℤ)) O.zero_mem h) else fun _ _ _ => 0) ?_).trans
    (le_of_eq ?_)
  · intro O hO O' h_eq_hyp_4800 he
    have h_step_hyp_37896 : ConvexMeasurePermNs X (O : Set (Matrix ι ι ℤ)) := And.left hO
    have h_step_hyp_5546 : IsSaturated O.toAddSubgroup := And.right hO
    have h_step_hyp_36728 : ConvexMeasurePermNs X (O' : Set (Matrix ι ι ℤ)) := And.left h_eq_hyp_4800
    have h_step_hyp_25852 : IsSaturated O'.toAddSubgroup := And.right h_eq_hyp_4800
    simp only [dif_pos h_step_hyp_37896, dif_pos h_step_hyp_36728] at he
    have s := Classical.choose_spec (sum_eq_lem_20 X (O : Set (Matrix ι ι ℤ)) O.zero_mem h_step_hyp_37896)
    have s' := Classical.choose_spec (sum_eq_lem_20 X (O' : Set (Matrix ι ι ℤ)) O'.zero_mem h_step_hyp_36728)
    rw [← he] at s'
    exact Subring.ext fun a =>
      (matrix_det_eq_lem_276 O.toAddSubgroup h_step_hyp_5546 _ s.1 s.2 a).trans (matrix_det_eq_lem_276 O'.toAddSubgroup h_step_hyp_25852 _ s'.1 s'.2 a).symm
  · congr 1
    simp only [Fintype.card_fun, Fintype.card_fin]
    ring

omit [DecidableEq ι] in
theorem mvpolyPolyDerivDef (q : Matrix ι ι ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ a : Matrix ι ι ℤ, ∀ i j, (a i j : ℚ) = N * q i j := by
  classical
  refine ⟨∏ p : ι × ι, (q p.1 p.2).den, Finset.prod_pos fun p _ => (q p.1 p.2).den_pos,
    fun i j => (q i j).num * (((∏ p : ι × ι, (q p.1 p.2).den) / (q i j).den : ℕ) : ℤ), fun i j => ?_⟩
  have hd : (q i j).den ∣ ∏ p : ι × ι, (q p.1 p.2).den :=
    Finset.dvd_prod_of_mem (fun p : ι × ι => (q p.1 p.2).den) (Finset.mem_univ (i, j))
  have hq := Rat.mul_den_eq_num (q i j)
  have h0 : ((q i j).den : ℚ) ≠ 0 := by exact_mod_cast (q i j).den_nz
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd h0, ← hq]
  field_simp

theorem matrix_linear_eq_lem_1150 {X : ℕ} (L : LieSubalgebra ℚ (Matrix ι ι ℚ)) (c : Fin (card ι * card ι) → ι → ι → Fin (2 * X + 1))
    (h1 : ∀ k, tensorLiouvilleDef_16 X (c k) ∈ {a : Matrix ι ι ℤ | a.map (Int.cast : ℤ → ℚ) ∈ L})
    (h2 : ∀ u ∈ {a : Matrix ι ι ℤ | a.map (Int.cast : ℤ → ℚ) ∈ L}, ∃ m : ℕ, 0 < m ∧
      m • u ∈ AddSubgroup.closure (Set.range fun k => tensorLiouvilleDef_16 X (c k)))
    (q : Matrix ι ι ℚ) :
    q ∈ L ↔ q ∈ Submodule.span ℚ (Set.range fun k => (tensorLiouvilleDef_16 X (c k)).map (Int.cast : ℤ → ℚ)) := by
  constructor
  · intro hq
    obtain ⟨N, hN, a, ha⟩ := mvpolyPolyDerivDef q
    have h_lt_hyp_154 : a.map (Int.cast : ℤ → ℚ) = (N : ℚ) • q := by
      ext i j; simp [ha]
    obtain ⟨m, hm, matrix_linear_mem_lem_2736⟩ := h2 a (by
      show a.map (Int.cast : ℤ → ℚ) ∈ L
      rw [h_lt_hyp_154]; exact L.smul_mem _ hq)
    have polynomial_rings_eq_lem_148 : ∀ z ∈ AddSubgroup.closure (Set.range fun k => tensorLiouvilleDef_16 X (c k)), z.map (Int.cast : ℤ → ℚ) ∈
        Submodule.span ℚ (Set.range fun k => (tensorLiouvilleDef_16 X (c k)).map (Int.cast : ℤ → ℚ)) := by
      intro z hz
      refine AddSubgroup.closure_induction (p := fun z _ => z.map (Int.cast : ℤ → ℚ) ∈
        Submodule.span ℚ (Set.range fun k => (tensorLiouvilleDef_16 X (c k)).map (Int.cast : ℤ → ℚ))) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩
      · simp
      · intro x y _ _ hx hy; rw [Matrix.map_add _ Int.cast_add]; exact Submodule.add_mem _ hx hy
      · intro x _ hx; rw [Matrix.map_neg _ Int.cast_neg]; exact Submodule.neg_mem _ hx
    have h3 := polynomial_rings_eq_lem_148 _ matrix_linear_mem_lem_2736
    have h4 : (m • a).map (Int.cast : ℤ → ℚ) = ((m * N : ℕ) : ℚ) • q := by
      ext i j
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
      simp only [nsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ha]
      ring
    rw [h4] at h3
    have h5 := Submodule.smul_mem _ (((m * N : ℕ) : ℚ)⁻¹) h3
    have coeff_ne_zero_of_val_lem : ((m * N : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hm hN).ne'
    rwa [smul_smul, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, one_smul] at h5
  · intro hq
    exact (Submodule.span_le (p := L.toSubmodule)).2 (by rintro _ ⟨k, rfl⟩; exact h1 k) hq

theorem matrix_linear_exists_lem_400 (X : ℕ) :
    {x : LieSubalgebra ℚ (Matrix ι ι ℚ) × Matrix ι ι ℤ | SchemesCurvesNs262 X x}.encard ≤
      (((2 * X + 1) ^ (card ι * card ι * (card ι * card ι + 1)) : ℕ) : ℕ∞) := by
  classical
  have hz : ∀ L : LieSubalgebra ℚ (Matrix ι ι ℚ),
      (0 : Matrix ι ι ℤ) ∈ {a : Matrix ι ι ℤ | a.map (Int.cast : ℤ → ℚ) ∈ L} := fun L => by simp
  refine (ncard_abs_le_of_finrank_lem (β := (Fin (card ι * card ι) → ι → ι → Fin (2 * X + 1)) × (ι → ι → Fin (2 * X + 1)))
    (fun x => if h : SchemesCurvesNs262 X x then
      (Classical.choose (sum_eq_lem_20 X _ (hz x.1) (And.left h)), Classical.choose (matrix_linear_exists_of_matrix_abs_lem X x.2 (And.left (And.right h))))
      else (fun _ _ _ => 0, fun _ _ => 0)) ?_).trans (le_of_eq ?_)
  · intro x hx y hy he
    have hx' : SchemesCurvesNs262 X x := hx
    have hy' : SchemesCurvesNs262 X y := hy
    simp only [dif_pos hx', dif_pos hy', Prod.mk.injEq] at he
    obtain ⟨he1, matrix_linear_eq_lem_6442⟩ := he
    have s := Classical.choose_spec (sum_eq_lem_20 X _ (hz x.1) (And.left hx'))
    have s' := Classical.choose_spec (sum_eq_lem_20 X _ (hz y.1) (And.left hy'))
    rw [← he1] at s'
    have t := Classical.choose_spec (matrix_linear_exists_of_matrix_abs_lem X x.2 (And.left (And.right hx')))
    have t' := Classical.choose_spec (matrix_linear_exists_of_matrix_abs_lem X y.2 (And.left (And.right hy')))
    rw [← matrix_linear_eq_lem_6442] at t'
    exact Prod.ext (LieSubalgebra.ext _ _ fun q => (matrix_linear_eq_lem_1150 x.1 _ s.1 s.2 q).trans (matrix_linear_eq_lem_1150 y.1 _ s'.1 s'.2 q).symm)
      (t.symm.trans t')
  · congr 1
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring

theorem core_arithmetic_lt_lem_330 (R X n : ℕ) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R) (hn : n ≤ R) : (2 * X + 1) ^ (n * n * (n * n + 1)) ≤ tensorPower 1 R X := by
  have h1 : 2 * (n * n * (n * n + 1)) ≤ CoreArithmeticNs1418.E 1 R := by
    apply CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR
    have a : CoreArithmeticNs1418.Le 0 R n := CoreArithmeticNs1418.Le.coreArithmeticDef_56 hn
    have b : CoreArithmeticNs1418.Le 1 R (n * n) := a.mul a
    have c : CoreArithmeticNs1418.Le 2 R (n * n + 1) := b.add CoreArithmeticNs1418.Le.abelian_heights_le_lem_14
    have d : CoreArithmeticNs1418.Le 3 R (n * n * (n * n + 1)) := (b.mono (k := 2)).mul c
    exact ((CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 : CoreArithmeticNs1418.Le 3 R 2).mul d).mono (k := 99)
  unfold tensorPower
  calc (2 * X + 1) ^ (n * n * (n * n + 1)) ≤ ((X + 2) ^ 2) ^ (n * n * (n * n + 1)) :=
        Nat.pow_le_pow_left (by nlinarith) _
    _ = (X + 2) ^ (2 * (n * n * (n * n + 1))) := by rw [← pow_mul]
    _ ≤ (X + 2) ^ CoreArithmeticNs1418.E 1 R := Nat.pow_le_pow_right (by omega) h1

end TorsionPoints.P.MatrixLinearNs2450

theorem TorsionPoints.P.card_le_of_mvpoly_poly_lem_20 : TorsionPoints.TensorLiouvilleNs22 := by
  intro ι _ _ R X hR hι
  have hb := TorsionPoints.P.MatrixLinearNs2450.core_arithmetic_lt_lem_330 R X (Fintype.card ι) hR hι
  have hm : (2 * X + 1) ^ (Fintype.card ι * Fintype.card ι * (Fintype.card ι * Fintype.card ι)) ≤
      (2 * X + 1) ^ (Fintype.card ι * Fintype.card ι * (Fintype.card ι * Fintype.card ι + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact ⟨(TorsionPoints.P.MatrixLinearNs2450.finrank_card_le_lem_54 X).trans (by exact_mod_cast hm.trans hb),
    (TorsionPoints.P.MatrixLinearNs2450.matrix_linear_exists_lem_400 X).trans (by exact_mod_cast hb)⟩
