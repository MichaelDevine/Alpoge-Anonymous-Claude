import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.MatrixLinear.MatrixLinearNs866MatrixLinearEq
set_option autoImplicit false
open Set Module Matrix
open Fintype (card)
namespace CanonicalHeights.P.MatrixLinearNs866

theorem submoduleDef_184 {Z J : Type} [Fintype J] (f : J → Z → Q) (A B : Set Z) (hA : ∀ g ∈ Submodule.span Q (range f), (∀ a ∈ A, g a = 0) → g = 0)
    (hB : ∀ g ∈ Submodule.span Q (range f), (∀ a ∈ B, g a = 0) → g = 0) (p : J → Q) : (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0 := by
  have m : (fun z => ∑ j, p j * f j z) ∈ Submodule.span Q (range f) := (Submodule.mem_span_range_iff_exists_fun Q).2 ⟨p, funext fun z => by simp⟩
  exact ⟨fun h z _ => congrFun (hA _ m h) z, fun h z _ => congrFun (hB _ m h) z⟩

theorem matrix_linear_le_lem_1266 (hk : IsMatrixLinearExistsPred430) {ι : Type} [Fintype ι] {k : ArtinGaloisNs220} {u v : ι → Q} (u0 : u ≠ 0) (v0 : v ≠ 0) (hu : ArtinGaloisNs2824 k u) (core_arithmetic_eq_lem_15176 : ArtinGaloisNs2824 k v) {c : Q} (c0 : c ≠ 0) {a b r : ℕ}
    (j : Fin r → (Fin a → ι) × (Fin b → ι)) : ArtinGaloisNs2824 k (fun l => c * sum_iff_lem_44 (prod_eq_lem_2 a u) (prod_eq_lem_2 b v) (j l)) ∧ ht (fun l => c * sum_iff_lem_44 (prod_eq_lem_2 a u) (prod_eq_lem_2 b v) (j l)) ≤ a * ht u + b * ht v := by
  constructor
  · obtain ⟨y, core_arithmetic_le_lem_4728, d, d0, rfl⟩ := hu
    obtain ⟨y', core_arithmetic_le_lem_2850, d', h_finrank_le_hyp_128, rfl⟩ := core_arithmetic_eq_lem_15176
    refine ⟨fun l => sum_iff_lem_44 (prod_eq_lem_2 a y) (prod_eq_lem_2 b y') (j l), fun l => mul_mem (prod_mem fun s _ => core_arithmetic_le_lem_4728 _) (prod_mem fun s _ => core_arithmetic_le_lem_2850 _), c * d ^ a * d' ^ b,
      mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ d0)) (pow_ne_zero _ h_finrank_le_hyp_128), funext fun l => ?_⟩
    simp only [sum_iff_lem_44, prod_eq_lem_2, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · have nz : ∀ (e : ℕ) (w : ι → Q), w ≠ 0 → prod_eq_lem_2 e w ≠ 0 := fun e w h h0 => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_ne_zero_iff.2 (fun _ _ => hi) (congrFun h0 fun _ => i)
    have h1 := (hk _ ι (fun l => c * sum_iff_lem_44 (prod_eq_lem_2 a u) (prod_eq_lem_2 b v) (j l)) u).2.1 (fun l => sum_iff_lem_44 (prod_eq_lem_2 a u) (prod_eq_lem_2 b v) (j l)) ⟨c, c0, rfl⟩
    have h2 := (hk _ _ (sum_iff_lem_44 (prod_eq_lem_2 a u) (prod_eq_lem_2 b v)) fun l => sum_iff_lem_44 (prod_eq_lem_2 a u) (prod_eq_lem_2 b v) (j l)).2.2.2.2.2.1 fun l => Or.inr ⟨j l, 1, IsOfFinOrder.one, (one_mul _).symm⟩
    rw [(hk _ _ (prod_eq_lem_2 a u) (prod_eq_lem_2 b v)).2.2.2.1 (nz _ _ u0) (nz _ _ v0), (hk _ ι u u).2.2.2.2.1, (hk _ ι v v).2.2.2.2.1] at h2
    exact h1.trans_le h2

theorem den (core_arithmetic_eq_lem_16508 : MatrixLinearStruct84) (mvpoly_poly_log_height_le_lem_8 : FinrankSubmoduleDetStruct) {ι T : Type} [Fintype ι] [AddCommGroup T] {x : T → ι → Q} {L : CoreArithmeticNs1810 ι} (IsCoreArithmeticLtPred24 : MatrixLinearStruct4 x L) {S : Set T}
    (dense : ∀ b, b ∈ core_arithmetic_eq_lem_154 x (AddSubgroup.closure S)) (e : ℕ) : ∃ W ⊆ ArtinGaloisJoinNs S ((2 * e + 1) ^ card ι), W.Finite ∧ ∀ g ∈ CoreArithmeticNs2252 e x, (∀ a ∈ W, g a = 0) → g = 0 := by
  have d : ∀ g ∈ CoreArithmeticNs2252 e x, (∀ a ∈ ArtinGaloisJoinNs S ((2 * e + 1) ^ card ι), g a = 0) → g = 0 := fun g hg h => by
    obtain ⟨p, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 hg
    have e1 : ∀ a, p ⬝ᵥ prod_eq_lem_2 e (x a) = (∑ w, p w • fun z => ∏ s, x z (w s)) a := fun a => by simp [dotProduct, prod_eq_lem_2]
    have e2 : ∀ a, (fun J => p J.1) ⬝ᵥ sum_iff_lem_44 (prod_eq_lem_2 e (x a)) (prod_eq_lem_2 0 (x a)) = p ⬝ᵥ prod_eq_lem_2 e (x a) := fun a => by simp [dotProduct, Fintype.sum_prod_type, sum_iff_lem_44, prod_eq_lem_2]
    have := core_arithmetic_eq_lem_16508 ι ι T x x L L e 0 (fun J => p J.1) S IsCoreArithmeticLtPred24 IsCoreArithmeticLtPred24 fun a ha => by
      rw [e2, e1]
      exact h a (by simpa using ha)
    exact funext fun b => (e1 b).symm.trans (dense b e p fun a ha => (e2 a).symm.trans (this a ha))
  obtain ⟨r, j, z, _, -, m, d0, -, s⟩ := mvpoly_poly_log_height_le_lem_8 T _ _ _ univ (submoduleDef_184 _ _ univ d fun g _ h => funext fun a => h a trivial)
  refine ⟨range z, range_subset_iff.2 fun i => (m i).1, finite_range z, fun g hg h => funext fun w => ?_⟩
  obtain ⟨c, hc⟩ := s g hg
  have : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero d0 (funext fun i => by
    have := (hc (z i) (Or.inr trivial)).symm.trans (h _ ⟨i, rfl⟩)
    simpa [mulVec, dotProduct, mul_comm] using this)
  simpa [this] using hc w (Or.inr trivial)
end CanonicalHeights.P.MatrixLinearNs866
open CanonicalHeights CanonicalHeights.P.MatrixLinearNs866

theorem CanonicalHeights.P.matrix_linear_eq_lem_3380 (core_arithmetic_eq_lem_17394 : IsMatrixLinearLePred100) (hk : IsMatrixLinearExistsPred430) (ql : ArtinGaloisRelNs) (mod : ArtinGaloisStruct8) (core_arithmetic_eq_lem_8388 : IsMatrixLinearLePred122) (core_arithmetic_eq_lem_16508 : MatrixLinearStruct84) (tac_step_34 : IsAbsEventuallyPred4) (core_arithmetic_le_lem_1342 : IsMatrixLinearEqPred532) (mvpoly_poly_log_height_le_lem_8 : FinrankSubmoduleDetStruct) (core_arithmetic_eq_lem_18518 : MatrixLinearStruct150) (IsSumPrimeExistsPred2 : IsMatrixDetLogNeZeroPred) (log_height_finrank_le_of_matrix_det_lem : IsFinrankMatrixDetNeZeroPred) : CanonicalHeights.IsFinrankLePred86 := by
  intro ι T D _ _ _ k R β x ξ τ M Z S t U ⟨t0, PolynomialRingsNs994, hS, hU⟩ IsConvexMeasureExistsPred82 dense
  obtain ⟨L, G, eq, artin_galois_eq_lem_252, -⟩ := mod ι T D k R β x ξ τ M
  have h_eq_hyp_6750 := ql T _ (core_arithmetic_eq_lem_8388 ι T D k R β x ξ τ M L G eq).1.2
  obtain ⟨c₀, coreArithmeticDef_926, ex⟩ := eq.exact
  have IsCoreArithmeticLtPred24 : MatrixLinearStruct4 x (c₀ • L) := M.ext _ ex
  have prop_fld_1972 : ∀ i, ArtinGaloisNs846 k ((c₀ • L) i) := fun i j => mul_mem coreArithmeticDef_926 (eq.prop_fld_1972 i j)
  generalize c₀ • L = L' at IsCoreArithmeticLtPred24 prop_fld_1972
  have core_arithmetic_prop_of_inj_lem_12 : CoreArithmeticNs1732 x (absDef_436 2 R) := core_arithmetic_le_lem_1342 ι T D k R β x ξ τ M
  have c1 := core_arithmetic_eq_lem_17394.2.1 2 R
  have matrix_linear_eq_lem_12938 := (core_arithmetic_eq_lem_17394.2.2.1 2 R _ le_rfl).trans (core_arithmetic_eq_lem_17394.1 (2 + 1) 4 R R (by omega) le_rfl)
  generalize absDef_436 2 R = C at core_arithmetic_prop_of_inj_lem_12 c1 matrix_linear_eq_lem_12938
  generalize absDef_436 4 R = PolynomialRingsNs1868 at matrix_linear_eq_lem_12938 ⊢
  have combinatoricsGraphDef_634 := (card_prod_ne_zero_lem (by omega)).trans matrix_linear_eq_lem_12938
  clear matrix_linear_eq_lem_12938
  have fd := M.fd
  have le := M.le
  have f1 : (1 : ℝ) ≤ finrank ℚ k := by exact_mod_cast (finrank_pos : 0 < finrank ℚ k)
  have ArtinGaloisNs2428 : 2 ≤ Z := by exact_mod_cast (show (2 : ℝ) ≤ Z by linarith)
  have derivDef_74 : finrank ℚ k ≤ Z := by exact_mod_cast (show (finrank ℚ k : ℝ) ≤ Z by linarith)
  by_contra h
  obtain ⟨ν, J, A, hA, matrix_eq_zero_lem_168, hN, hK⟩ := abelian_heights_le_lem_14 R C Z (by omega) c1 ArtinGaloisNs2428
  have matrixDef_284 : card ι ≤ R := by omega
  obtain ⟨finrankSubmoduleDef_8, matrix_linear_mem_lem_1292⟩ := core_arithmetic_eq_lem_18518 ι T x univ (C * 4 ^ ν) (A * 4 ^ ν) 1 J IsCoreArithmeticLtPred24.ne ⟨0, trivial⟩
  obtain ⟨i, hi, hr⟩ := matrix_linear_mem_lem_1292 one_pos ((Nat.pow_le_pow_right (Nat.succ_pos _) matrixDef_284).trans_lt hN)
  obtain ⟨c, c0, hc⟩ := core_arithmetic_prop_of_inj_lem_12 ν ((i + 1) * A) (C * 4 ^ ν) le_rfl
  rw [show (i + 1) * A * 4 ^ ν + C * 4 ^ ν = C * 4 ^ ν + i * (A * 4 ^ ν) + A * 4 ^ ν by ring] at hc
  have s0 : 0 < 4 ^ ν := by positivity
  have core_arithmetic_eq_lem_8390 : (i + 1) * A ≤ 4 ^ ν := (Nat.mul_le_mul_right A (by omega)).trans matrix_eq_zero_lem_168
  generalize 4 ^ ν = s at matrix_eq_zero_lem_168 hN hK hr hc s0 core_arithmetic_eq_lem_8390
  have h_step_hyp_33634 : C * s + i * (A * s) + A * s ≤ C * s + J * 1 * (A * s) := by
    have := Nat.mul_le_mul_right (A * s) (show i + 1 ≤ J * 1 from hi)
    rw [add_mul, one_mul] at this
    omega
  generalize C * s + i * (A * s) = k' at hr hc h_step_hyp_33634
  obtain ⟨K0, hK0⟩ : ∃ K0, 1 + K0 = k' + A * s := ⟨k' + A * s - 1, by have := Nat.mul_pos (show 0 < A by omega) s0; omega⟩
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := den core_arithmetic_eq_lem_16508 mvpoly_poly_log_height_le_lem_8 IsCoreArithmeticLtPred24 dense (1 + 65 * (k' + A * s))
  have n1 : (2 ^ ν * (2 * (1 + 65 * (k' + A * s)) + 1) ^ card ι) ^ 2 ≤ Z ^ PolynomialRingsNs1868 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) matrixDef_284)) 2).trans ((hK _ h_step_hyp_33634).trans (Nat.pow_le_pow_right (by omega) combinatoricsGraphDef_634))
  have n0 : 1 ≤ 2 ^ ν := Nat.one_le_two_pow
  generalize (2 * (1 + 65 * (k' + A * s)) + 1) ^ card ι = complexAnalyticDef_62 at abelianHeightsDef_260 n1
  generalize 2 ^ ν = n at hc n1 n0
  have polynomial_rings_not_lem_24 : ((n : ℝ) * complexAnalyticDef_62) ^ 2 * t ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast n1) t0).trans (not_le.1 h).le
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : AddSubgroup T, ∀ a, a ∈ Γ ↔ ArtinGaloisNs2824 k (x a) :=
    ⟨{ carrier := {a | ArtinGaloisNs2824 k (x a)}
       add_mem' := fun a b => ((tac_step_34 ι T x L' IsCoreArithmeticLtPred24).2 k prop_fld_1972 _ _ a b).1
       zero_mem' := artin_galois_eq_lem_252
       neg_mem' := fun a => by
         have := ((tac_step_34 ι T x L' IsCoreArithmeticLtPred24).2 k prop_fld_1972 _ _ artin_galois_eq_lem_252 a).2
         rwa [zero_sub] at this }, fun _ => Iff.rfl⟩
  have good : ∀ a ∈ W, ∀ n' ≤ n, ArtinGaloisNs2824 k (x (n' • a)) ∧ ht (x (n' • a)) ≤ 2 * Z := fun a ha n' hn => by
    have witt_subspace_eq_lem_336 := h_eq_hyp_6750.2.2 S complexAnalyticDef_62 t t0 (fun b hb => (hS b hb).2) a (abelianHeightsDef_260 ha)
    have core_arithmetic_exists_lem_182 := h_eq_hyp_6750.1 n' a
    rw [natCast_zsmul, Int.cast_natCast] at core_arithmetic_exists_lem_182
    obtain ⟨l, -, hl, rfl⟩ := abelianHeightsDef_260 ha
    refine ⟨(hΓ _).1 (Γ.nsmul_mem (Γ.list_sum_mem fun b hb => (hl b hb).elim (fun m => (hΓ _).2 (hS b m).1) fun m => neg_mem_iff.1 ((hΓ _).2 (hS _ m).1)) _), ?_⟩
    have matrix_linear_ne_zero_lem_334 : (n' : ℝ) ^ 2 ≤ n ^ 2 := by gcongr
    have core_arithmetic_exists_lem_1208 := (mul_le_mul_of_nonneg_left witt_subspace_eq_lem_336 (sq_nonneg (n' : ℝ))).trans (mul_le_mul_of_nonneg_right matrix_linear_ne_zero_lem_334 (by positivity))
    rw [← mul_assoc, ← mul_pow] at core_arithmetic_exists_lem_1208
    linarith [hU (n' • l.sum)]
  have matrixLinearDef_510 : CombinatoricsGraphNs12 x := matrix_linear_prop_of_mvpoly_poly_lem_2 M.matrix_linear_eq_of_mvpoly_poly_lem_274.complex_analytic_eq_zero_of_mvpoly_poly_lem_12
  obtain ⟨i0, core_arithmetic_le_lem_4728, ne⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < card ι by omega)
  have core_arithmetic_exists_lem_50 : (fun z => x z i0) ≠ 0 := by simpa using mvpoly_poly_abs_eq_lem_20 x M.matrix_linear_eq_of_mvpoly_poly_lem_274.lin ne.symm 0
  have h_step_hyp_36352 : ∀ d : Q, (fun z => x z core_arithmetic_le_lem_4728 - d * x z i0) ∈ CoreArithmeticNs2252 1 x := fun d => by
    have := (CoreArithmeticNs2252 1 x).sub_mem (mvpoly_poly_submodule_exists_lem_8 core_arithmetic_le_lem_4728) ((CoreArithmeticNs2252 1 x).smul_mem d (mvpoly_poly_submodule_exists_lem_8 i0))
    exact this
  obtain ⟨φ, v, core_arithmetic_eq_lem_15176⟩ := norm_exists_lem_136
  have tensorPower := fun d : Q => matrix_linear_ne_zero_lem_268 matrixLinearDef_510 (h_step_hyp_36352 d) (mvpoly_poly_submodule_exists_lem_8 i0) K0
  rw [hK0] at tensorPower
  obtain ⟨p, -, ρ, IsCoreArithmeticExistsPred468, cont_mem_lem_4, matrix_linear_eq_of_cont_lem_18⟩ := matrix_linear_eq_lem_10600 {a ∈ W | x a i0 ≠ 0} (complexAnalyticDef_38.subset fun a m => m.1) (fun a => φ (x a core_arithmetic_le_lem_4728 / x a i0))
    (fun Y => ∃ g ∈ CoreArithmeticNs2252 (k' + A * s) x, g ≠ 0 ∧ ∀ a ∈ Y, g a = 0) (fun Y Y' sub m => m.imp fun g q => ⟨q.1, q.2.1, fun a ha => q.2.2 a (sub ha)⟩)
    ⟨_, (tensorPower 0).1, (tensorPower 0).2 (mvpoly_poly_abs_eq_lem_20 x M.matrix_linear_eq_of_mvpoly_poly_lem_274.lin ne 0) core_arithmetic_exists_lem_50, fun a ha => ha.elim⟩
    (fun p _ => ⟨_, (tensorPower (x p core_arithmetic_le_lem_4728 / x p i0)).1, (tensorPower _).2 (mvpoly_poly_abs_eq_lem_20 x M.matrix_linear_eq_of_mvpoly_poly_lem_274.lin ne _) core_arithmetic_exists_lem_50, fun a ha => mul_eq_zero_of_left (by
      rw [← φ.injective ha.2]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ ha.1.2).symm) _⟩) fun Y hY sub => by
    choose g g1 g2 coreArithmeticDef_2204 using hY
    have q := card_prod_ne_zero_lem_2 matrixLinearDef_510 (mvpoly_poly_submodule_exists_lem_8 i0) Finset.univ g g1
    rw [show (Finset.univ : Finset (Option (Fin 8 × Fin 8))).card = 65 by simp] at q
    refine q.2 core_arithmetic_exists_lem_50 g2 (complexAnalyticDef_128 _ q.1 fun a ha => ?_)
    by_cases h0 : x a i0 = 0
    · exact mul_eq_zero_of_left h0 _
    obtain ⟨o, ho⟩ := mem_iUnion.1 (sub ⟨ha, h0⟩)
    rw [Pi.mul_apply, Finset.prod_apply]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ o) (coreArithmeticDef_2204 o a ho))
  replace cont_mem_lem_4 := fun g m q => by_contra fun q' => cont_mem_lem_4 ⟨g, m, q', q⟩
  replace matrix_linear_eq_of_cont_lem_18 := fun g m q => by_contra fun q' => matrix_linear_eq_of_cont_lem_18 ⟨g, m, q', q⟩
  obtain ⟨r, j, z, z', coreArithmeticDef_1504, witt_subspace_eq_lem_2366, d1, d2, sp⟩ := mvpoly_poly_log_height_le_lem_8 T _ _ _ _ (submoduleDef_184 (fun J z => c z * row x n ((i + 1) * A) (C * s) z J) _ _ (fun g m => cont_mem_lem_4 g (hc.le m)) fun g m => matrix_linear_eq_of_cont_lem_18 g (hc.le m))
  obtain ⟨S', T', inj, hst⟩ := matrix_linear_le_lem_32 matrixLinearDef_510 (k := k') (m := A * s) (fun l z => c z * row x n ((i + 1) * A) (C * s) z (j l)) _ (h_step_hyp_36352 (x p core_arithmetic_le_lem_4728 / x p i0)) (mvpoly_poly_submodule_exists_lem_8 i0) core_arithmetic_exists_lem_50 (fun g m => sp g (hc.ge m))
    fun g m q => matrix_linear_eq_of_cont_lem_18 g m fun a ha => q a (Or.inr ha)
  have ev : ∀ a, x a i0 ≠ 0 → v (((x a core_arithmetic_le_lem_4728 - x p core_arithmetic_le_lem_4728 / x p i0 * x a i0) / x a i0) ^ (A * s)) = ‖φ (x a core_arithmetic_le_lem_4728 / x a i0) - φ (x p core_arithmetic_le_lem_4728 / x p i0)‖ ^ (A * s) := fun a ha => by
    rw [map_pow, core_arithmetic_eq_lem_15176, sub_div, mul_div_cancel_right₀ _ ha, map_sub]
  have lo : ∀ q, (2 * ρ) ^ (A * s) ≤ v (((x (z q) core_arithmetic_le_lem_4728 - x p core_arithmetic_le_lem_4728 / x p i0 * x (z q) i0) / x (z q) i0) ^ (A * s)) := fun q => by
    rw [ev _ (witt_subspace_eq_lem_2366 q).1.1.2]
    exact pow_le_pow_left₀ (by positivity) (witt_subspace_eq_lem_2366 q).1.2 _
  have up : ∀ q, v (((x (z' q) core_arithmetic_le_lem_4728 - x p core_arithmetic_le_lem_4728 / x p i0 * x (z' q) i0) / x (z' q) i0) ^ (A * s)) ≤ ρ ^ (A * s) := fun q => by
    rw [ev _ (witt_subspace_eq_lem_2366 q).2.1.2]
    exact pow_le_pow_left₀ (norm_nonneg _) (witt_subspace_eq_lem_2366 q).2.2 _
  have E := IsSumPrimeExistsPred2 v r _ _ _ S' T' _ _ (((2 * ρ) ^ (A * s)) ^ finrank Q (CoreArithmeticNs2252 k' x)) ((ρ ^ (A * s)) ^ finrank Q (CoreArithmeticNs2252 k' x)) d1 d2 inj
    (fun q => v.pos_iff.1 (lt_of_lt_of_le (by positivity) (lo q))) (hst z fun q => ⟨Or.inl (witt_subspace_eq_lem_2366 q).1, (witt_subspace_eq_lem_2366 q).1.1.2⟩) (hst z' fun q => ⟨Or.inr (witt_subspace_eq_lem_2366 q).2, (witt_subspace_eq_lem_2366 q).2.1.2⟩)
    (by positivity) fun I hI => by
      have := card_prod_le_lem_40 I _ _ (by positivity) lo (fun q => v.nonneg _) up
      rwa [hI] at this
  have matrix_linear_le_lem_2338 : ∀ y : Fin r → T, (∀ q, y q ∈ W) → (of fun q l => c (y q) * row x n ((i + 1) * A) (C * s) (y q) (j l)).det ≠ 0 →
      CoreArithmeticNs2824 v (of fun q l => c (y q) * row x n ((i + 1) * A) (C * s) (y q) (j l)) ≤ Z * (r * ((s + C * s) * (2 * Z)) + r * Real.log r) := fun y hy d => by
    have g1 := fun q => good _ (hy q) n le_rfl
    have g2 := fun q => good _ (hy q) 1 n0
    simp only [one_smul] at g2
    have coreArithmeticDef_2204 := fun q => matrix_linear_le_lem_1266 hk (IsCoreArithmeticLtPred24.ne _) (IsCoreArithmeticLtPred24.ne _) (g1 q).1 (g2 q).1 (c0 (y q)) j
    refine ((log_height_finrank_le_of_matrix_det_lem k r Z _ fd derivDef_74 d fun q => (coreArithmeticDef_2204 q).1).2 φ v core_arithmetic_eq_lem_15176).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _))
    refine (Finset.sum_le_card_nsmul _ _ (((s : ℝ) + C * s) * (2 * Z)) fun q _ => (coreArithmeticDef_2204 q).2.trans ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have a1 : (((i + 1) * A : ℕ) : ℝ) ≤ s := by exact_mod_cast core_arithmetic_eq_lem_8390
    rw [add_mul (s : ℝ), Nat.cast_mul C]
    exact add_le_add ((mul_le_mul_of_nonneg_left (g1 q).2 (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right a1 (by positivity)))
      (mul_le_mul_of_nonneg_left (g2 q).2 (by positivity))
  have r1 : r ≤ artinGaloisDef_56 (k' + A * s) x univ := by
    have a := tensor_liouville_le_lem_2 (fun J z => c z * row x n ((i + 1) * A) (C * s) z J) (Subtype.val : {w ∈ {a ∈ W | x a i0 ≠ 0} | ‖φ (x w core_arithmetic_le_lem_4728 / x w i0) - φ (x p core_arithmetic_le_lem_4728 / x p i0)‖ ≤ ρ} → T)
    rw [hc] at a
    exact (coreArithmeticDef_1504.trans_le a).trans (tensor_liouville_le_lem_2 (fun w (z : (univ : Set T)) => prod_eq_lem_2 (k' + A * s) (x z) w) fun z : T => ⟨z, trivial⟩)
  have r2 : artinGaloisDef_56 k' x univ ≤ finrank Q (CoreArithmeticNs2252 k' x) := by
    have a := tensor_liouville_le_lem_2 (fun w z => prod_eq_lem_2 k' (x z) w) (Subtype.val : ↥(univ : Set T) → T)
    exact a
  have matrix_linear_le_lem_238 := (finrankSubmoduleDef_8 k').1
  refine fin IsCoreArithmeticExistsPred468 (matrix_linear_le_lem_238.trans_le r2) (by omega) ((r1.trans ((finrankSubmoduleDef_8 _).2.2.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) matrixDef_284).trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ h_step_hyp_33634) R)))).trans_lt hN) matrix_eq_zero_lem_168 s0 ArtinGaloisNs2428 hA le_rfl (matrix_linear_le_lem_2338 z (fun q => (witt_subspace_eq_lem_2366 q).1.1.1) d1) (matrix_linear_le_lem_2338 z' (fun q => (witt_subspace_eq_lem_2366 q).2.1.1) d2) ?_ E
  unfold wt
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
