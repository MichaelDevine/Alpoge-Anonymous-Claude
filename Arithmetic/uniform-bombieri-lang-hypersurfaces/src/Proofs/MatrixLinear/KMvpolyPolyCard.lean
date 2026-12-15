import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.MatrixLinearNs2212Mono
set_option autoImplicit false
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2964
open Fintype (card)
open scoped Classical
noncomputable section
namespace MatrixLinearNs2212.K

namespace PolynomialRingsChainNs4
variable {σ τ K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [Fintype τ] {g : ℕ} {M : τ → MvPolynomial σ ArtinGaloisStruct462}
theorem mvpoly_poly_card_le_lem_42 (h : ∀ i, ∃ ν, M i = monomial ν 1) (d : ∀ i, (M i).totalDegree ≤ g) (c : card τ < g) : PolynomialRingsNs8 g (∑ i, M i) := by
  refine ⟨totalDegree_finsetSum_le fun i _ => d i, fun m => ?_⟩
  choose ν e using h
  simp only [coeff_sum, e, coeff_monomial, Finset.sum_boole]
  rw [← Int.cast_natCast]
  exact artin_galois_le_lem_1626 ((Finset.card_le_univ _).trans_lt c)
theorem mvpoly_poly_eq_lem_2254 (h : 3 ≤ g) (i : σ) : PolynomialRingsNs8 g (X i + 1 : MvPolynomial σ ArtinGaloisStruct462) := by
  have := mvpoly_poly_card_le_lem_42 (g := g) (M := fun b : Bool => cond b (X i) 1) (Bool.forall_bool.2 ⟨⟨0, rfl⟩, _, rfl⟩)
    (Bool.forall_bool.2 ⟨(mvpoly_poly_le_lem_338 (by omega)).1, (mvpoly_poly_eq_lem_2430 (by omega) i).1⟩) h
  rwa [Fintype.sum_bool] at this
variable [Fintype σ]
theorem polynomial_rings_prop_lem_664 (matrixMatrixDef_114 : MatrixLinearNs502) {a : σ → K} (s : ArtinGaloisNs164 g (polyIdealPrimeDef ArtinGaloisStruct462 a)) (h : ∀ i, ∃ ν, M i = monomial ν 1) (d : ∀ i, (M i).totalDegree < g)
    (l : card τ + card σ < g) : CoreArithmeticNs2824 (U 9 g) {c : τ → ArtinGaloisStruct462 | aeval a (∑ i, c i • M i) = 0} := fun c c' matrix_linear_le_lem_2338 m => by
  refine (RingHom.ker_isPrime (aeval a : MvPolynomial σ ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] K)).isRadical
    ((vanishingIdeal_zeroLocus_eq_radical (K := ArtinGaloisStruct462) _).le fun z o => ?_)
  obtain ⟨w, u⟩ := (matrixMatrixDef_114 ArtinGaloisStruct462 τ σ g l.le inferInstance).1 ArtinGaloisStruct462 c' c z matrix_linear_le_lem_2338.symm
  have e : ∀ (c : τ → ArtinGaloisStruct462) (z : σ → ArtinGaloisStruct462), aeval (Sum.elim c z) (∑ i, X (.inl i) * rename Sum.inr (M i)) = aeval z (∑ i, c i • M i) := fun c z => by
    simp only [map_sum, map_mul, map_smul, aeval_X, aeval_rename]
    rfl
  have p : PolynomialRingsNs8 g (∑ i, X (.inl i) * rename Sum.inr (M i)) := mvpoly_poly_card_le_lem_42 (fun i => (h i).elim fun ν e => ⟨_, by
    rw [e, rename_monomial, X, monomial_mul, mul_one]⟩) (fun i => (totalDegree_mul _ _).trans (by
      have := totalDegree_rename_le (Sum.inr : σ → τ ⊕ σ) (M i)
      have := d i
      rw [totalDegree_X]; omega)) (by omega)
  have v : polyIdealPrimeDef ArtinGaloisStruct462 a ≤ polyIdealPrimeDef ArtinGaloisStruct462 w := s.le fun P n q => (aeval_rename Sum.inr (Sum.elim c w) P).symm.trans
    ((u _ (q.core_arithmetic_eq_lem_22754 (by omega) Sum.inr_injective)).1 ((aeval_rename Sum.inr (Sum.elim c' z) P).trans (o P n)))
  exact (e c' z).symm.trans ((u _ p).2 ((e c w).trans (v m)))
theorem abelian_heights_le_lem_14 (g : ℕ) : (g + 1) ^ g + (g + g + 9) ≤ U 1 g :=
  have x : ∀ j, PolynomialRingsNs1172.Le j (PolynomialRingsNs1172.T 0 (U 0 g)) g := fun _ => .coreArithmeticDef_56 ((core_arithmetic_le_lem_1462 0 g).trans (PolynomialRingsNs1172.core_arithmetic_le_lem_3080 0 _))
  core_arithmetic_le_lem_5758 0 4 ((((x 0).add .abelian_heights_le_lem_14).pow (x 1)).add (((x 1).add (x 1)).add .abelian_heights_le_lem_14))
theorem coreArithmeticDef_100 {P : MvPolynomial σ ArtinGaloisStruct462} (h : P.totalDegree ≤ g) (l : card σ ≤ g) : card P.support ≤ (g + 1) ^ g :=
  (Fintype.card_le_of_injective (fun (m : P.support) (i : σ) => (⟨m.1 i, Nat.lt_succ_of_le ((monomial_le_degreeOf i m.2).trans
    ((degreeOf_le_totalDegree P i).trans h))⟩ : Fin (g + 1))) fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans
    (by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_right g.succ_pos l)
end PolynomialRingsChainNs4
open PolynomialRingsChainNs4
theorem diff_deriv_eq_lem_8 (h_step_hyp_17284 : IsIdealSubmodulePrimeExistsPred) (matrixMatrixDef_114 : MatrixLinearNs502) : SumStruct4 := fun K σ κ _ _ _ _ g l a => by
  have n := PolynomialRingsChainNs4.abelian_heights_le_lem_14 g
  have n' := core_arithmetic_le_lem_1462 9 (U 1 g)
  refine ⟨fun s c m => ?_, fun P d s => ?_⟩
  · have e : ∀ c : σ → ArtinGaloisStruct462, c ∈ LinearMap.ker (Fintype.linearCombination ArtinGaloisStruct462 a) ↔ aeval a (∑ i, c i • (X i : MvPolynomial σ ArtinGaloisStruct462)) = 0 := fun c => by
      simp only [map_sum, map_smul, aeval_X]
      rfl
    have f := polynomial_rings_prop_lem_664 (M := X) matrixMatrixDef_114 (s.2.mono (core_arithmetic_le_lem_1462 1 g)) (fun i => ⟨_, rfl⟩) (fun i => by rw [totalDegree_X]; omega) (by omega)
    refine Submodule.span_mono ?_ (((h_step_hyp_17284 ArtinGaloisStruct462 σ κ (U 9 (U 1 g)) (by omega) inferInstance).2 (LinearMap.ker (Fintype.linearCombination ArtinGaloisStruct462 a))
      fun z z' u v => (e z').2 (f z z' u ((e z).1 v))).le m)
    exact fun c' o => ⟨o.1, fun i => (o.2 i).mono (MatrixLinearNs192 (MatrixLinearNs192 (c := 10) le_rfl))⟩
  have sp := coreArithmeticDef_100 d (by omega)
  have e : ∀ c : Option P.support → ArtinGaloisStruct462, aeval (fun o : Option σ => o.elim (aeval a P) a) (∑ o, c o • (o.elim (X none)
      fun m => rename some (monomial m.1 1) : MvPolynomial (Option σ) ArtinGaloisStruct462)) = c none • aeval a P + aeval a (∑ m : P.support, monomial m.1 (c (some m))) :=
    fun c => by
      rw [Fintype.sum_option, map_add, map_sum, map_sum, map_smul]
      refine congrArg₂ (· + ·) (congrArg _ (aeval_X _ _)) (Finset.sum_congr rfl fun m _ => ?_)
      rw [show monomial m.1 (c (some m)) = c (some m) • monomial m.1 (1 : ArtinGaloisStruct462) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul]
      exact congrArg _ (aeval_rename _ _ _)
  have f := polynomial_rings_prop_lem_664 (M := fun o : Option P.support => o.elim (X none) fun m => rename some (monomial m.1 1)) matrixMatrixDef_114 (s.2.mono (core_arithmetic_le_lem_1462 1 g))
    (Option.forall.2 ⟨⟨_, rfl⟩, fun m => ⟨_, rename_monomial _ _ _⟩⟩) (Option.forall.2 ⟨(totalDegree_X _).trans_lt (by omega), fun m =>
      ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans d))).trans_lt (by omega)⟩)
    (by rw [Fintype.card_option, Fintype.card_option]; omega)
  obtain ⟨c, c1, c2⟩ := (matrixMatrixDef_114 ArtinGaloisStruct462 (Option P.support) κ (U 9 (U 1 g)) (by rw [Fintype.card_option]; omega) inferInstance).2.1
    fun o => o.elim (-1) fun m => P.coeff m.1
  have matrix_linear_eq_lem_12938 := (c2 _ (mvpoly_poly_eq_lem_2254 (by omega) none)).1 (by simp)
  have combinatoricsGraphDef_634 := (e c).symm.trans (f _ c c2 ((e _).trans (by
    exact (congrArg₂ (· + ·) (neg_one_smul ArtinGaloisStruct462 (aeval a P)) (congrArg (aeval a)
      ((Finset.sum_coe_sort P.support fun m => monomial m (P.coeff m)).trans P.support_sum_monomial_coeff))).trans (neg_add_cancel _))))
  rw [map_add, aeval_X, map_one, add_eq_zero_iff_eq_neg] at matrix_linear_eq_lem_12938
  rw [matrix_linear_eq_lem_12938, neg_one_smul, neg_add_eq_zero] at combinatoricsGraphDef_634
  have cf : ∀ n, (∑ m : P.support, monomial m.1 (c (some m))).coeff n = if h : n ∈ P.support then c (some ⟨n, h⟩) else 0 := fun n => by
    simp only [coeff_sum, coeff_monomial]
    split_ifs with h
    exacts [Eq.trans (Fintype.sum_eq_single (⟨n, h⟩ : P.support) fun m u => if_neg fun v => u (Subtype.ext v)) (if_pos rfl),
      Finset.sum_eq_zero fun m _ => if_neg fun v : m.1 = n => h (v ▸ m.2)]
  have artin_galois_le_lem_2234 : (∑ m : P.support, monomial m.1 (c (some m))).support ⊆ P.support := fun n m =>
    by_contra fun h => mem_support_iff.1 m ((cf n).trans (dif_neg h))
  refine ⟨_, ⟨(totalDegree_le_of_support_subset artin_galois_le_lem_2234).trans (d.trans (core_arithmetic_le_lem_1462 _ _)), fun n => ?_⟩, artin_galois_le_lem_2234, combinatoricsGraphDef_634.symm⟩
  rw [cf]
  split_ifs
  exacts [(c1 _).mono (MatrixLinearNs192 (MatrixLinearNs192 (c := 10) le_rfl)), artin_galois_eq_zero_lem_864 (le_trans (by omega) (core_arithmetic_le_lem_4548 69 g))]
end MatrixLinearNs2212.K
