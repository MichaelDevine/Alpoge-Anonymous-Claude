import Proofs.PolynomialRings.UMatrixLinearMvpoly
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.PolynomialRingsNs1370.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 PolynomialRingsNs1702)
open scoped Classical
open Projectivization (mk)
theorem split {G : MatrixLinearNs2040 ArtinGaloisStruct462 1} {d : ℕ} (h : G.IsHomogeneous (1 + d)) :
    ∃ t ≠ 0, ∃ G' : MatrixLinearNs2040 ArtinGaloisStruct462 1, G'.IsHomogeneous d ∧ G = matrix_linear_prop_of_mvpoly_poly_lem_16 t * G' := by
  have e := Polynomial.homogenize_eq_of_isHomogeneous h rfl
  have l := aeval_natDegree_le G h.totalDegree_le ![Polynomial.X, 1] (n := 1) fun i => by fin_cases i <;> simp
  generalize aeval (![Polynomial.X, 1] : Fin 2 → Polynomial ArtinGaloisStruct462) G = p at e l
  by_cases k : p.natDegree ≤ d
  · refine ⟨![-1, 0], by simp, _, p.isHomogeneous_homogenize, ?_⟩
    rw [← e, ← one_mul p, Polynomial.homogenize_mul _ _ (by simp) k, one_mul]; simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hr
    have q0 : q ≠ 0 := by rintro rfl; simp at k
    rw [(Polynomial.monic_X_sub_C r).natDegree_mul' q0, Polynomial.natDegree_X_sub_C] at l
    refine ⟨![r, 1], by simp, _, q.isHomogeneous_homogenize, ?_⟩
    rw [← e, Polynomial.homogenize_mul _ _ (by simp) (by omega)]; simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
theorem card_iff_lem_18 (d : ℕ) : ∀ {G : MatrixLinearNs2040 ArtinGaloisStruct462 1}, G.IsHomogeneous d → G ≠ 0 → ∃ T : Finset PolynomialRingsNs244, (∀ a, a ∈ T ↔ eval a.rep G = 0) ∧
    T.card ≤ d ∧ (0 < d → T.Nonempty) ∧ ((∀ a ∈ T, ¬ IsDerivEqZeroPred10 G a.rep) → T.card = d) := by
  induction d with
  | zero =>
    intro G h n
    obtain ⟨c, rfl⟩ : ∃ c, G = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (h.totalDegree n)⟩
    exact ⟨∅, fun a => by simpa using n, le_rfl, fun h => h.false.elim, fun _ => rfl⟩
  | succ d ih =>
    intro G h n
    obtain ⟨t, t0, G', h', rfl⟩ := split (add_comm d 1 ▸ h)
    obtain ⟨T, a, b, -, c⟩ := ih h' (right_ne_zero_of_mul n)
    have e : ∀ x : PolynomialRingsNs244, eval x.rep (matrix_linear_prop_of_mvpoly_poly_lem_16 t) = 0 ↔ x = mk ArtinGaloisStruct462 t t0 := fun x => by rw [polynomial_rings_iff_lem_148 t0 x.rep_nonzero, x.mk_rep]
    refine ⟨insert (mk ArtinGaloisStruct462 t t0) T, fun x => by rw [Finset.mem_insert, map_mul, mul_eq_zero, a, e],
      (Finset.card_insert_le _ _).trans (by omega), fun _ => Finset.insert_nonempty _ _, fun k => ?_⟩
    rw [Finset.card_insert_of_notMem fun m => k _ (Finset.mem_insert_self _ _) (sum_eq_lem_888.2 (.inr (.inr ⟨(e _).2 rfl, (a _).1 m⟩))),
      c fun x m y => k x (Finset.mem_insert_of_mem m) (sum_eq_lem_888.2 (.inr (.inl y)))]
variable {e : ℕ} (Ψ : ArtinGaloisNs2890.ArtinGaloisNs82 ArtinGaloisStruct462 1 e)
def witt_subspace_eq_lem_6 (a : PolynomialRingsNs244) : PolynomialRingsNs244 := mk ArtinGaloisStruct462 _ (Ψ.polynomial_rings_ne_zero_lem_482 a.rep_nonzero)
theorem polynomial_rings_ne_zero_lem_220 (a : PolynomialRingsNs244) : ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧ (witt_subspace_eq_lem_6 Ψ a).rep = c • Ψ.arithmeticAction a.rep :=
  let ⟨c, h⟩ := Projectivization.exists_smul_eq_mk_rep ArtinGaloisStruct462 _ (Ψ.polynomial_rings_ne_zero_lem_482 a.rep_nonzero)
  ⟨c, c.ne_zero, h.symm⟩
structure CoreArithmeticNs1946 (g : PolynomialRingsNs244 → PolynomialRingsNs244) (e : ℕ) (ArtinGaloisNs842 : Finset PolynomialRingsNs244) (CoreArithmeticNs2796 : PolynomialRingsNs244 → Finset PolynomialRingsNs244) : Prop where
  cr : ArtinGaloisNs842.card ≤ 2 * e
  mem : ∀ a b, a ∈ CoreArithmeticNs2796 b ↔ g a = b
  le : ∀ b, (CoreArithmeticNs2796 b).card ≤ e
  ne : ∀ b, (CoreArithmeticNs2796 b).Nonempty
  eq : ∀ b ∉ ArtinGaloisNs842.image g, (CoreArithmeticNs2796 b).card = e
theorem poly_eq_lem_2 (e0 : 0 < e) : ∃ ArtinGaloisNs842 CoreArithmeticNs2796, CoreArithmeticNs1946 (witt_subspace_eq_lem_6 Ψ) e ArtinGaloisNs842 CoreArithmeticNs2796 ∧ ∀ (G : MatrixLinearNs2040 ArtinGaloisStruct462 1) d, G.IsHomogeneous d → ∀ a,
    (IsDerivEqZeroPred10 G (witt_subspace_eq_lem_6 Ψ a).rep → IsDerivEqZeroPred10 (bind₁ Ψ.F G) a.rep) ∧ (a ∉ ArtinGaloisNs842 → IsDerivEqZeroPred10 (bind₁ Ψ.F G) a.rep → IsDerivEqZeroPred10 G (witt_subspace_eq_lem_6 Ψ a).rep) := by
  obtain ⟨ArtinGaloisNs842, c1, c2, -⟩ := card_iff_lem_18 _ (toD Ψ e0).matrix_det_deriv_eq_lem_26 (toD Ψ e0).matrix_linear_ne_zero_lem_274
  have k : ∀ (G : MatrixLinearNs2040 ArtinGaloisStruct462 1) d, G.IsHomogeneous d → ∀ a,
      (IsDerivEqZeroPred10 G (witt_subspace_eq_lem_6 Ψ a).rep → IsDerivEqZeroPred10 (bind₁ Ψ.F G) a.rep) ∧ (a ∉ ArtinGaloisNs842 → IsDerivEqZeroPred10 (bind₁ Ψ.F G) a.rep → IsDerivEqZeroPred10 G (witt_subspace_eq_lem_6 Ψ a).rep) := by
    intro G d h a
    obtain ⟨c, c0, e⟩ := polynomial_rings_ne_zero_lem_220 Ψ a
    have p : ∀ j, eval a.rep (pderiv j (bind₁ Ψ.F G)) =
        ∑ i, eval (Ψ.arithmeticAction a.rep) (pderiv i G) * eval a.rep (pderiv j (Ψ.F i)) := fun j => by
      refine (congrArg _ ((toD Ψ e0).deriv_sum_eq_lem_40 G j)).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans (congrArg (· * _) (Ψ.matrix_linear_ne_zero_lem_320 _ _))
    rw [e, deriv_iff_lem_6 h c0]
    simp only [IsDerivEqZeroPred10, p, Ψ.matrix_linear_ne_zero_lem_320]
    refine ⟨fun x => ⟨x.1, fun j => by simp [x.2]⟩, fun n x => ⟨x.1, congrFun (eq_zero_of_vecMul_eq_zero
      (M := of fun i j => eval a.rep (pderiv j (Ψ.F i))) (fun z => n ((c1 a).2 (.trans ?_ z))) (funext x.2))⟩⟩
    exact RingHom.map_det _ _
  choose CoreArithmeticNs2796 f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 using fun b : PolynomialRingsNs244 => card_iff_lem_18 _ ((polynomial_rings_iff_lem_338 b.rep).aeval _ Ψ.hom) (Ψ.matrix_linear_ne_zero_lem_328 e0 fun z =>
    polynomial_rings_eq_lem_668 (u := 0) b.rep_nonzero (by simp [z, IsDerivEqZeroPred10]))
  have m : ∀ a b, a ∈ CoreArithmeticNs2796 b ↔ witt_subspace_eq_lem_6 Ψ a = b := fun a b => (f1 b a).trans (by
    rw [show eval a.rep (aeval Ψ.F (matrix_linear_prop_of_mvpoly_poly_lem_16 b.rep)) = _ from Ψ.matrix_linear_ne_zero_lem_320 _ _, polynomial_rings_iff_lem_148 b.rep_nonzero (Ψ.polynomial_rings_ne_zero_lem_482 a.rep_nonzero), b.mk_rep]; rfl)
  exact ⟨ArtinGaloisNs842, CoreArithmeticNs2796, ⟨c2.trans (by simp [toD]), m, fun b => (f2 b).trans_eq (mul_one e), fun b => linear_recurrence_eq_lem_228 b (by omega),
    fun b n => (linear_recurrence_eq_lem_836 b fun a x y => polynomial_rings_eq_lem_668 b.rep_nonzero ((k _ _ (polynomial_rings_iff_lem_338 _) a).2
      (fun z => n (Finset.mem_image.2 ⟨a, z, (m a b).1 x⟩)) y)).trans (mul_one e)⟩, k⟩
theorem CoreArithmeticNs1946.card_le_lem_296 {g e ArtinGaloisNs842 CoreArithmeticNs2796} (h : CoreArithmeticNs1946 g e ArtinGaloisNs842 CoreArithmeticNs2796) (T : Finset PolynomialRingsNs244) : ∃ T' : Finset PolynomialRingsNs244, e * T'.card ≤ T.card + e * (2 * e) ∧
    ∀ b, (∀ a, g a = b → a ∈ T) → b ∈ T' := by
  refine ⟨(T.image g).filter (fun b => b ∉ ArtinGaloisNs842.image g ∧ CoreArithmeticNs2796 b ⊆ T) ∪ ArtinGaloisNs842.image g, (Nat.mul_le_mul_left _
    (Finset.card_union_le _ _)).trans ((mul_add _ _ _).trans_le (add_le_add ?_
      (Nat.mul_le_mul_left _ (Finset.card_image_le.trans h.cr)))), fun b k => ?_⟩
  · refine le_trans ?_ (Finset.card_le_card (s := ((T.image g).filter fun b => b ∉ ArtinGaloisNs842.image g ∧ CoreArithmeticNs2796 b ⊆ T).biUnion CoreArithmeticNs2796)
      (Finset.biUnion_subset.2 fun b m => (Finset.mem_filter.1 m).2.2))
    rw [Finset.card_biUnion fun a _ b _ n => Finset.disjoint_left.2 fun x y z => n (((h.mem _ _).1 y).symm.trans ((h.mem _ _).1 z)),
      Finset.sum_const_nat fun b m => h.eq b (Finset.mem_filter.1 m).2.1, mul_comm]
  · obtain ⟨a, m⟩ := h.ne b
    rw [h.mem] at m
    exact Finset.mem_union.2 (or_iff_not_imp_right.2 fun n => Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨a, k a m, m⟩, n, fun x y => k x ((h.mem _ _).1 y)⟩)

end ArtinGaloisNs2890.PolynomialRingsNs1370.U
