import Proofs.WittSubspace.MatrixLinearNs2554ComplexAnalyticNs58
import Proofs.ArtinGalois.ValExt
set_option autoImplicit false

namespace MatrixLinearNs2554.Val
open ArtinGaloisNs3042 PolynomialRingsNs1172 MatrixLinearNs2160 MatrixLinearNs2160.ArtinGaloisNs1114
attribute [local irreducible] PolynomialRingsNs1172.absDef_436

theorem combinatorics_graph_le_lem_406 (n g : ℕ) : IsMvpolyPolyCardExistsPred10 (T 8) n g ≤ T (31 * n) g := by
  induction n generalizing g with
  | zero => exact le_trans (by decide : 1 ≤ 65536) (core_arithmetic_le_lem_6122 _ _)
  | succ n ih =>
    have x : ∀ {j}, Le j (T 0 g) g := .coreArithmeticDef_56 (core_arithmetic_le_lem_3080 _ _)
    have a1 : Le 4 (T 0 g) (polynomial_rings_le_lem_8 g) := .add (.mul (.pow x x) x) .abelian_heights_le_lem_14
    have a2 : Le 18 (T 0 g) (polynomial_rings_not_lem_24 (T 8) g) := .add (Le.T 8 (j := 8) (.add (.mul x (.pow a1 x)) x)) .abelian_heights_le_lem_14
    have a3 : Le 21 (T 0 g) (convexMeasureDef_106 (T 8) g) := .add (.mul (.mul a1.mono a2) a2.mono) .abelian_heights_le_lem_14
    have a : artin_galois_le_lem_2234 (T 8) g ≤ T 28 g := tensorLiouvilleDef_134 28 0 (.add (Le.T 8 a2) (.add x (.add (.mul a1.mono a2.mono) (.mul a3.mono a3.mono))))
    have b : Le 0 (T (31 * n + 28 + 1) g) _ := .coreArithmeticDef_56 ((ih _).trans (core_arithmetic_le_lem_6424 a))
    have a' : Le 0 (T (31 * n + 28 + 1) g) _ := .coreArithmeticDef_56 (a.trans (core_arithmetic_le_lem_3260 (by omega) le_rfl))
    exact tensorLiouvilleDef_134 2 _ (.add (.mul a' b) (.add a' b)) (by omega)

theorem polynomial_rings_iff_lem_158 {k L τ : Type} [Field k] [Field L] [Algebra k L] {g : ℕ} {y : τ → L} {a : L} : MatrixLinearNs2008 k g y a ↔ ComplexAnalyticNs58 k g y a := .rfl
theorem mvpoly_poly_coeff_eq_lem_132 (alg : ArtinGaloisStruct436) (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] : PolynomialRingsNs410 k L (T 8) := by
  refine ⟨core_arithmetic_le_lem_3080 8, fun τ κ _ _ g y u P i l o a d => polynomial_rings_iff_lem_158.2 ?_⟩
  refine (alg k L τ κ g y u ⟨i, l, fun l => polynomial_rings_iff_lem_158.1 (a l)⟩).1 (Polynomial.X - Polynomial.C P) (MvPolynomial.aeval u P)
    ((Polynomial.natDegree_X_sub_C_le P).trans o) (fun i => ?_) ((Polynomial.monic_X_sub_C P).map _).ne_zero ?_
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;> split_ifs
    exacts [MvPolynomial.totalDegree_one.trans_le g.zero_le, MvPolynomial.totalDegree_zero.trans_le g.zero_le, d,
      MvPolynomial.totalDegree_zero.trans_le g.zero_le]
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  exact sub_self _
theorem abelian_heights_le_lem_14 {n g B z : ℕ} (b : B ≤ T (31 * n) g) (h : n ≤ g) (o : 0 < n) (l : z ≤ B) : z * B ^ n ≤ T (50 * g) g ∧ B ≤ T (50 * g) g :=
  ⟨tensorLiouvilleDef_134 3 (31 * n) (.mul (.coreArithmeticDef_56 (l.trans b)) (.pow (.coreArithmeticDef_56 b) (.coreArithmeticDef_56 (h.trans (core_arithmetic_le_lem_3080 _ g))))) (by omega), b.trans (core_arithmetic_le_lem_3260 (by omega) le_rfl)⟩
attribute [local irreducible] T IsMvpolyPolyCardExistsPred10
theorem core_arithmetic_eq_lem_236 (alg : ArtinGaloisStruct436) (matrix_linear_eq_lem_10868 : IsCardTotDegValExistsPred) : MatrixLinearNs2554.IsCompactNormExistsPred := fun k L _ _ _ _ _ n D y c g A f => by
  classical
  have matrix_linear_eq_lem_8260 : n + 1 + A.card ≤ g := by simpa using f.2.1
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := matrix_linear_mem_lem_1406 (mvpoly_poly_coeff_eq_lem_132 alg k L) (n + 1) y g A c.tb.1 matrix_linear_eq_lem_8260 fun a m => f.2.2 ⟨a, m⟩
  choose U u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 using fun z : Z => matrix_linear_eq_lem_10868 k L n D y c _ z.1 (matrix_linear_ne_zero_lem_38 z.1 z.2)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abelian_heights_le_lem_14 (combinatorics_graph_le_lem_406 (n + 1) g) (by omega) n.succ_pos ((Fintype.card_coe Z).trans_le matrix_linear_mem_lem_1776)
  refine ⟨Finset.univ.biUnion U, (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => u1 z).trans mvpoly_poly_eq_lem_1986, fun u m => ?_,
    fun O o ⟨a, a1, a2, a3⟩ => ?_⟩
  · obtain ⟨z, -, m⟩ := Finset.mem_biUnion.1 m
    exact ⟨(core_arithmetic_eq_lem_20322 z u m).1, fun i => ((core_arithmetic_eq_lem_20322 z u m).2 i).trans polynomial_rings_eq_lem_4406⟩
  obtain ⟨z, m, Ω, _, W, e, φ, rfl, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := matrix_linear_mem_lem_616 O
  obtain ⟨u, m', q⟩ := wittMvpolyPolyDef_84 ⟨z, m⟩ _ o
  refine ⟨u, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, m'⟩, fun γ mγ r l s abelianHeightsDef_526 ms reg => ?_⟩
  obtain ⟨z', t1, t2⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_814 k L n D y c γ r l s abelianHeightsDef_526 reg (W.comap φ) (fun c => (congrArg (· ∈ W) (abelianHeightsDef_260 c)).mpr (o c)) fun t => by
    have : ∀ p q : L, q ≠ 0 → W.valuation (φ p) ≤ W.valuation (φ q) := fun p q z =>
      (sum_iff_lem W φ p q).1 ((val_iff_lem _ p q).2 ⟨(absurd · z), t ▸ ValuationSubring.mem_top _⟩)
    have p := this a 1 one_ne_zero
    have q := this 1 a a2
    rw [complexAnalyticDef_38 a a1, map_one φ, ← map_one e, ← sum_iff_lem, map_one] at p q
    exact a3 (le_antisymm p q)
  obtain ⟨i, -, t2⟩ := Finset.lt_sup_iff.1 t2
  rw [← map_pow, ← not_le, sum_iff_lem, complexAnalyticDef_38 _ (ms i), not_le] at t2
  replace t2 : (W.comap e).valuation ((γ * ∏ j, z j) ^ r) < (W.comap e).valuation (s i) := not_le.1 fun t => t2.not_ge (((sum_iff_lem W e _ _).1 t).trans (by
    simp only [map_pow, map_mul, map_prod, complexAnalyticDef_38 γ mγ]
    exact pow_le_pow_left' (mul_le_mul_right (Finset.prod_le_prod' fun j _ => by simpa only [sub_sub_cancel] using complexAnalyticDef_128 j _ (t1 j).2) _) _))
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (t2.trans_le (Finset.le_sup (f := fun i => (W.comap e).valuation (s i))
    (Finset.mem_univ i))) (pow_pos ((Valuation.pos_iff _).2 (core_arithmetic_eq_lem_20322 _ u m').1) r))
  rw [map_pow, ← mul_pow, map_mul, mul_comm, mul_assoc]
  exact pow_le_pow_left' (le_mul_of_one_le_right' q) r

end MatrixLinearNs2554.Val
