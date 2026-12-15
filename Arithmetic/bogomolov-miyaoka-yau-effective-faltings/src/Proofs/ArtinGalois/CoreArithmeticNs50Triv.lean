import Proofs.CoreArithmetic.ArtinGaloisNs1662CoreArithmetic80
import Proofs.ArtinGalois.ArtinGaloisNs1662ArtinGaloisMem

namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V IsLocalRing IntermediateField Module
open scoped Classical

namespace ArtinGaloisNs1662
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {x : L}

noncomputable def triv (W : ValuationSubring K) (f : L) : MatrixLinearNs1722 W f where
  t _ := 1
  D := 0
  E _ := 0
  unit _ _ := map_one _
  generic Q := by simp [CoreArithmeticNs226.nat_deg_exists_lem]
  closed b _ := by simp [CoreArithmeticNs226.nat_deg_exists_lem, Comp2.ideal_iff_lem_106]

variable [IsAlgClosed K] [CoreArithmeticNs2252 K L] [CharZero K] (h : CoreArithmeticStruct142) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem abelian_heights_exists_lem_34 (hx : Transcendental K x) (T : Finset K) (hT : 1 < T.card) :
    ∃ (f : L) (S : Finset (MatrixLinearNs118 L W)), Transcendental K f ∧
      (∀ b, b ∈ S ↔ b.1 ∈ tot_deg_sum_prod_exists_lem W f ∧ ¬ Flat x T b.ring.toSubring) ∧
      (∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → Flat x T b.ring.toSubring → Flat x T (b.core_arithmetic_eq_lem_236 f)) ∧
      (finrank K⟮x⟯ L : ℤ) * (T.card - 1) ≤ ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (2 * V.g - 2) + S.card := by
  obtain ⟨C, a, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := card_exists_lem_20 (fun c c' : K => W.valuation (c - c')) T (Finset.card_pos.1 (by omega))
  let z : K → L := fun c => matrix_linear_prop_of_mvpoly_poly_lem_16 x (a c) (c - a c)
  have ne : ∀ c ∈ C, c - a c ≠ 0 := fun c hc => sub_ne_zero.2 (matrix_linear_eq_lem_12938 c hc).2.symm
  have MatrixLinearSizeNs : ∀ c ∈ C, Transcendental K (z c) := fun c hc => artin_galois_eq_lem_9042 hx (ne c hc)
  obtain ⟨f, hf, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := h.join K L W hq (C.image z) (.image (Finset.card_pos.1 (by omega)) _)
    (Finset.forall_mem_image.2 MatrixLinearSizeNs)
  have j : ∀ V, V ∈ tot_deg_sum_prod_exists_lem W f ↔ ∃ c ∈ C, ConvexMeasureNs1152 K V.V (z c) := fun V => by
    rw [mvpolyPolyDef_950]; simp [tot_deg_sum_prod_exists_lem]
  have fin := (h.closure K L W hq f hf).1
  choose S hS using core_arithmetic_iff_lem_550 h hq hx T
  refine ⟨f, fin.toFinset.sigma S, hf, fun b => ?_, fun b hb => ?_, ?_⟩
  · rw [Finset.mem_sigma, fin.mem_toFinset, hS]
  · obtain ⟨c, hc, m⟩ := (j _).1 hb
    exact core_arithmetic_prop_lem_1614 h hq hf b (matrix_linear_eq_lem_12938 c hc).1 m (core_arithmetic_eq_lem_9840 _ ((h.basic K L W hq).2.2.2.1 b).1 _ (Finset.mem_image_of_mem z hc))
  have e1 : ∀ c ∈ C, (finrank K⟮x⟯ L : ℤ) = ∑ V ∈ fin.toFinset with ConvexMeasureNs1152 K V.V (z c),
      (finrank (ResidueField W)⟮V.zmodZmodDef (z c)⟯ V.PolynomialRingsStruct14 : ℤ) := fun c hc => by
    have s : tot_deg_sum_prod_exists_lem W (z c) = ↑(fin.toFinset.filter fun V => ConvexMeasureNs1152 K V.V (z c)) := Set.ext fun V => by
      rw [Finset.mem_coe, Finset.mem_filter, fin.mem_toFinset, j]
      exact ⟨fun m => ⟨⟨c, hc, m⟩, m⟩, fun m => m.2⟩
    rw [← artin_galois_mem_lem_702 (a := a c) (ne c hc), ← (h.frame K L W hq _ (MatrixLinearSizeNs c hc)).1, s, finsum_mem_coe_finset,
      Nat.cast_sum]
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.card_sigma, Nat.cast_sum, ← Finset.sum_add_distrib, ← c2,
    Nat.cast_add_one, add_sub_cancel_right, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_congr rfl e1]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun V hV => ?_
  rw [← Finset.sum_filter]
  obtain ⟨c, hc⟩ := (j V).1 (fin.mem_toFinset.1 hV)
  have sub := Finset.filter_subset (fun c => ConvexMeasureNs1152 K V.V (z c)) C
  obtain ⟨c₀, d1, d2, d3⟩ := combinatoricsGraphDef_290 _ sub ⟨c, Finset.mem_filter.2 hc⟩
  exact IsMvpolyPolyCoeffLePred h hq V a _ (fun c hc => ⟨c1 (sub hc), (matrix_linear_eq_lem_12938 c (sub hc)).1⟩) (fun c hc => (Finset.mem_filter.1 hc).2)
    (fun c hc c' hc' => combinatoricsGraphDef_634 c (sub hc) c' (sub hc')) d1 d2 d3 (S V) fun P => (hS V P).2

end ArtinGaloisNs1662
open ArtinGaloisNs1662

theorem artin_galois_eq_lem_3584 (h : CoreArithmeticStruct142) : CoreArithmeticNs2408 := by
  intro K L _ _ _ _ _ _ W hq m Q hQ
  obtain ⟨x, hx, -⟩ := CoreArithmeticNs2252.ex (k := K) (F := L)
  obtain ⟨T₀, H⟩ := h.sum_le_lem_252 K L x hx
  let T : Finset K := {0, 1} ∪ T₀ ∪ Finset.univ.image fun j => (Q j).ev x
  have hT : 1 < T.card := Finset.one_lt_card.2 ⟨0, by simp [T], 1, by simp [T], zero_ne_one⟩
  obtain ⟨A, hA⟩ := log_eventually_lem_32 hx T
  have MatrixLinearNs900 : ∀ j, Q j ∈ A := fun j => (hA _).2 (.inr (by simp [T]))
  obtain ⟨f, S, hf, s1, s2, witt_subspace_eq_lem_2272⟩ := abelian_heights_exists_lem_34 h hq hx T hT
  rw [(H T A hA).2 fun t ht => by simp [T, ht]] at witt_subspace_eq_lem_2272
  have witt_subspace_eq_lem_3180 := h.val_fld_1770 K L W hq f hf (triv W f) S fun b hb => ((s1 b).1 hb).1
  have fin := (h.closure K L W hq f hf).1
  have e : ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (V.g - 1) := by
    simp only [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.mul_sum, mul_sub, mul_one]
  simp only [triv, map_zero, finsum_zero, zero_add] at witt_subspace_eq_lem_3180
  have up : ∀ U, WittSubspaceWeightNs2 W U → ¬ Flat x T U.toSubring → ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b.core_arithmetic_eq_lem_236 f = core_arithmetic_eq_lem_236 W f U →
      b ∈ S := fun U hU n b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 =>
    (s1 b).2 ⟨mvpoly_poly_eq_lem_1986, fun c => n (Flat.mono (h.val_fld_5898 K L W hq f hf U hU).2.2.1 (polynomial_rings_eq_lem_4406 ▸ s2 b mvpoly_poly_eq_lem_1986 c))⟩
  obtain ⟨-, -, -, WittSubspaceNs1172, SchemesCurvesNs650⟩ := h.basic K L W hq
  have a1 : ∀ P ∈ A, ∃ b ∈ S, b.core_arithmetic_eq_lem_236 f = core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W P) := fun P hP => by
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (h.val_fld_2490 K L W hq f hf _ (SchemesCurvesNs650 P).1 ((SchemesCurvesNs650 P).2 f).1).1
    exact ⟨b, up _ (SchemesCurvesNs650 P).1 (core_arithmetic_not_lem_8 h hq (Finset.card_pos.1 (by omega)) P ((hA P).1 hP)) b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_4406⟩
  obtain ⟨inj, N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := coreArithmeticDef_80 S A (fun b => b.core_arithmetic_eq_lem_236 f) (fun P => core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W P)) a1 (fun b hb => by
    have n := ((s1 b).1 hb).2
    exact by_contra fun c => n (core_arithmetic_prop_lem_3922 h hq hx hf b
      (fun b' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 => by_contra fun d => c (.inl ⟨b', up _ (WittSubspaceNs1172 b).1 n b' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406, d, polynomial_rings_eq_lem_4406⟩))
      fun P p1 p2 => c (.inr ⟨P, (hA P).2 p2, p1⟩))) (by omega)
  choose μ m1 log_sum_prod_exists_lem using fun j => a1 _ (MatrixLinearNs900 j)
  exact ⟨f, ⟨⟨N, μ, hf, fun b hb => ((s1 b).1 (n1 hb)).1, fun j => ((s1 _).1 (m1 j)).1, convexMeasureDef_106,
    fun j c => polynomial_rings_le_lem_1608 _ c _ (MatrixLinearNs900 j) (log_sum_prod_exists_lem j).symm,
    fun j j' c => hQ (inj (MatrixLinearNs900 j) (MatrixLinearNs900 j') ((log_sum_prod_exists_lem j).symm.trans (c ▸ log_sum_prod_exists_lem j'))), log_sum_prod_exists_lem, by omega⟩⟩⟩

end Arithmetic2.CoreArithmeticNs50
