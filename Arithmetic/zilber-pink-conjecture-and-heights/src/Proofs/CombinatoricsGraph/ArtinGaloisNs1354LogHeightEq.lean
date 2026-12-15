import Proofs.MatrixLinear.BMatrixLinearExpansion
import Proofs.CombinatoricsGraph.BAbsIff140
import Proofs.MatrixLinear.ArtinGaloisNs1354ContEq10
import Proofs.CoreArithmetic.CoreArithmeticNs3368CoreArithmeticIff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.ArtinGaloisNs1354
open Matrix PureShimura PureShimura.L
open CoreArithmeticNs1418 (ContainsSpecialLinear E Le)

variable {B j R : ℕ} {q : ℚ}
theorem log_height_eq_lem_14 (h : AbelianHeightsNs252 B q) : AbelianHeightsNs252 B q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | z
  · rwa [_root_.inv_zero]
  exact ⟨by simpa [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 z)] using h.2,
    by rw [Rat.den_inv_of_ne_zero z]; exact h.1⟩
theorem log_height_prod_le_lem_4 {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, AbelianHeightsNs252 B (f i)) : AbelianHeightsNs252 (B ^ s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact combinatorics_graph_eq_lem_3564 (h a) ih
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} (g : ContainsSpecialLinear R) (l : Fintype.card κ ≤ R) (h : MatrixLinearNs206 j R M)
include g l h
theorem det_card_eq_lem_8 : CombinatoricsGraphNs332 (j + 5) R M.det := by
  rw [det_apply]
  refine CombinatoricsGraphNs332.core_arithmetic_prop_lem_8 g (Fintype.card_perm (α := κ) ▸ (Le.coreArithmeticDef_56 l).core_arithmetic_eq_lem_178) fun σ => ?_
  have : CombinatoricsGraphNs332 (j + 2) R (∏ i, M (σ i) i) := ⟨_, log_height_prod_le_lem_4 _ fun i => (h _ i).core_arithmetic_eq_zero_lem_8 g, Le.pow (fun _ => le_rfl) (.coreArithmeticDef_56 l)⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact this.mvpoly_poly_eq_lem_14
theorem combinatorics_graph_eq_lem_72 : MatrixLinearNs206 (j + 6) R M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine MatrixLinearNs206.smul ((det_card_eq_lem_8 g l h).imp fun _ a => ⟨log_height_eq_lem_14 a.1, a.2⟩) fun x y => adjugate_apply M x y ▸ det_card_eq_lem_8 g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [CombinatoricsGraphNs332.mvpoly_poly_eq_lem, CombinatoricsGraphNs332.computable_eq_lem_50 False CombinatoricsGraphNs332.mvpoly_poly_eq_lem, h u v]
end
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 : SumStruct4 := fun a b _ _ R A g la lb h => by
  classical
  obtain ⟨κ, _, _, f, l, e⟩ := cont_eq_lem_10 A
  have m : ∀ j, MatrixLinearNs206 j R (A.submatrix id f) := fun j x y => .coreArithmeticDef_56 (h _ _) le_rfl
  have t : ∀ j, MatrixLinearNs206 j R (A.submatrix id f)ᵀ := fun j x y => m j y x
  exact ⟨_, e, fun x y => CombinatoricsGraphNs332.matrix_linear_eq_lem_192 (k := 0) g (MatrixLinearNs206.mul g (l.trans lb) (MatrixLinearNs206.mul g (l.trans lb) (fun x y => MatrixLinearNs206.mvpoly_poly_eq_lem x (f y))
    (combinatorics_graph_eq_lem_72 g (l.trans lb) (MatrixLinearNs206.mul g la (t 0) (m 0)))) (t _) x y)⟩
theorem combinatorics_graph_prop_lem_1072 {n R' : ℕ} {L : MatrixMatrixSumStruct n} (s : ConvexMeasurePermNs L R') (g : ContainsSpecialLinear R) (l : R' ≤ R) {v : IsPolynomialRingsEqPred490 n ℚ} (h : ∀ i, CombinatoricsGraphNs332 j R (v i)) :
    MatrixLinearNs206 (j + 4) R (ad L ℚ v) := MatrixLinearNs206.core_arithmetic_prop_lem_8 g ((Fintype.card_fin n).trans_le (s.1.trans l)) fun i => MatrixLinearNs206.smul (h i) fun x y =>
  .coreArithmeticDef_56 (finrank_le_of_norm_lem_4 ((s.2 i x y).trans (Nat.cast_le.2 l)) (lt_of_lt_of_le (by norm_num) g)) le_rfl
theorem matrix_linear_iff_of_submodule_lem_24 (lin : SumStruct4) {a : Type} [Fintype a] {n k : ℕ} (g : ContainsSpecialLinear R) (la : Fintype.card a ≤ E k R) (l : n ≤ R) {A : Matrix a (Fin n) ℚ}
    (h : ∀ x y, AbelianHeightsNs252 (E k R) (A x y)) : ∃ π : CoreArithmeticNs1920 n ℚ, MatrixLinearNs206 6 (E (k + 1) R) π ∧ (∀ i, A *ᵥ πᵀ i = 0) ∧ ∀ (K : Type) [Field K] [CharZero K]
      (v : IsPolynomialRingsEqPred490 n K), A.map (Rat.castHom K) *ᵥ v = 0 → v = ∑ i, v i • fun x => (πᵀ i x : K) := by
  obtain ⟨G, e, p⟩ := lin a _ _ A (g.E k) la ((Fintype.card_fin n).trans_le (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 k l)) h
  refine ⟨1 - G * A, MatrixLinearNs206.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 (MatrixLinearNs206.mul (j := 0) (g.E _) (CoreArithmeticNs1418.up la k.le_succ) (fun x y => .coreArithmeticDef_56 (p x y) le_rfl) fun x y =>
    .coreArithmeticDef_56 (h x y) (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 k.le_succ R)), fun i => funext fun x => show (A * (1 - G * A : CoreArithmeticNs1920 n ℚ) : Matrix a (Fin n) ℚ) x i = 0 by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e, sub_self]; rfl, fun K _ _ v z => ?_⟩
  have : (1 - G * A).map (Rat.castHom K) *ᵥ v = v := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, z, mulVec_zero, sub_zero]
  exact this.symm.trans (funext fun x => by simp [mulVec, dotProduct, mul_comm])
theorem artin_galois_eq_lem_5126 : IsMatrixLinearEqPred868 := fun lin D R ⟨g, s, y, m, b⟩ => by
  choose a a1 a2 using fun i => det_exists_lem_6 g (b i)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : IsPolynomialRingsEqPred490 D.n ℚ, ∀ i, (a i / (R ^ 8 : ℕ) : ℚ) = v i := ⟨_, fun _ => rfl⟩
  have p : ∀ i, CombinatoricsGraphNs332 4 R (v i) := fun i => ⟨_, abs_iff_lem_140.2 ⟨a i, _, a1 i, pow_pos (lt_of_lt_of_le (by norm_num) g) 8,
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) g)).trans (Nat.le_succ _), (core_arithmetic_eq_lem_15176 i).symm⟩,
    (((Le.coreArithmeticDef_56 (j := 0) le_rfl).pow .abelian_heights_le_lem_14).mul (.coreArithmeticDef_56 le_rfl)).add .abelian_heights_le_lem_14⟩
  simp only [core_arithmetic_eq_lem_15176] at a2
  obtain ⟨x, x1, -, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := CoreArithmeticNs3368.core_arithmetic_iff_lem_766 D y m (matrix_linear_prop_of_prime_lem_26 v) (by
    have := sum_ne_zero_of_abs_lem g s.1 (c := fun i => (D.L.c i).map Int.cast) (fun i j k => by rw [map_apply]; exact_mod_cast s.2 i j k) b (w := matrix_linear_prop_of_prime_lem_26 v - y) a2
    rwa [show (of fun i j => _) = matrix_linear_mem_lem_2370 D.L ℝ from Matrix.ext fun i j => by simp [matrix_linear_mem_lem_2370, trace, mul_apply]] at this)
  have c := (Fintype.card_fin D.n).trans_le s.1
  obtain ⟨π, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := matrix_linear_iff_of_submodule_lem_24 lin (k := 1) g (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 c) s.1 fun x y => CombinatoricsGraphNs332.matrix_linear_eq_lem_192 (k := 0) g (combinatorics_graph_prop_lem_1072 s g le_rfl p x y)
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := matrix_linear_iff_of_submodule_lem_24 lin (k := 3) (A := of fun (i : Option (Fin D.n) × Fin D.n) => ad D.L ℚ (i.1.elim v πᵀ) i.2) g
    (CoreArithmeticNs1418.up (j := 1) (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 g (by
      rw [Fintype.card_prod, Fintype.card_option]; exact (((Le.coreArithmeticDef_56 (j := 0) c).add .abelian_heights_le_lem_14).mul (.coreArithmeticDef_56 c)).mono))) s.1 fun i k =>
    CombinatoricsGraphNs332.matrix_linear_eq_lem_192 g (combinatorics_graph_prop_lem_1072 (j := 6) s (g.E 2) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 2 R) (fun l => by
      rcases i with ⟨_ | i, _⟩
      exacts [.coreArithmeticDef_56 (CombinatoricsGraphNs332.matrix_linear_eq_lem_192 (k := 0) g (p l)) (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 one_le_two R), p1 l i]) i.2 k)
  have z : ∀ (i : Option _) l, ad D.L ℚ (i.elim v πᵀ) *ᵥ uᵀ l = 0 := fun i l => funext fun k => congrFun (core_arithmetic_eq_lem_20322 l) (i, k)
  refine ⟨x, uᵀ, ⟨x1, fun k l => ?_, ?_⟩, fun k i => CombinatoricsGraphNs332.matrix_linear_eq_lem_192 g (u1 i k)⟩
  · rw [core_arithmetic_ne_zero_lem_70 ℚ (uᵀ k) (z none k), sum_mem_lem_2116, sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact smul_eq_zero_of_right _ (z (some i) l)
  · rw [wittMvpolyPolyDef_84 ℝ x (funext fun i => congrFun (show submoduleMatrixMatrixDef_2 (ad D.L ℚ (i.1.elim v πᵀ)) *ᵥ x = 0 by
      rw [← matrix_eq_lem_2154]
      rcases i with ⟨_ | i, _⟩
      · exact (core_arithmetic_le_lem_5742 x x1).2 rfl
      · exact (matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2 (core_arithmetic_le_lem_5916 _ ((matrix_linear_eq_lem_6016 _ _).trans ((congrArg matrix_linear_prop_of_prime_lem_26 (p2 i)).trans
          (funext fun _ => Rat.cast_zero)))))) i.2)]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end PureShimuraBounds.B.ArtinGaloisNs1354
