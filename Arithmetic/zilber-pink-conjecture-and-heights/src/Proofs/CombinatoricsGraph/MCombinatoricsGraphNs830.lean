import Proofs.MatrixLinear.TensorLiouvilleNs172MatrixLinearEq
import Proofs.MatrixLinear.MCardStruct150
import Proofs.CoreArithmetic.JMatrixLinearNs718
import Proofs.ArtinGalois.MatrixLinearNs1644ArtinGaloisMem
import Proofs.ArtinGalois.SchemesCurvesNsEqPrime44

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 MvPolynomial Set PureShimuraBounds.K
open scoped Classical
def CombinatoricsGraphNs830 (F : ℕ → ℕ) : Prop := MatrixLinearStruct70 fun T m R => ∀ (E : Set T.G) x, m.WittSubspaceNs42 AlgebraicNumbers x → 1 ∈ E → (∀ g ∈ E, g⁻¹ ∈ E ∧ PolynomialRingsNs1066 m R m g) →
  m.Γ ≤ .closure (E ∩ m.Γ) → ∀ j ≤ R, ∀ f ∈ T.polynomial_rings_exists_lem m.Γ, T.PolynomialRingsNs64 j f →
    (∀ w : List T.G, w.length ≤ F R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → ∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0
theorem CombinatoricsGraphNs830.mono : J.CoreArithmeticNs206 CombinatoricsGraphNs830 := fun _ _ l h T m R a E x b c d e j u f v t z =>
  h T m R a E x b c d e j u f v t fun w s => z w (s.trans (l R))
namespace TensorLiouvilleNs172
theorem matrix_linear_exists_lem_10 {G α : Type} [Group G] {E : Set G} (IsMatrixSumEqPred2 : ∀ g ∈ E, g⁻¹ ∈ E) (φ : G → α) (h : ∀ a b s, φ a = φ b → φ (a * s) = φ (b * s))
    (Z : Finset α) (z : ∀ g ∈ Subgroup.closure E, φ g ∈ Z) {g} (u : g ∈ Subgroup.closure E) :
    ∃ t : List G, t.length ≤ Z.card ∧ (∀ s ∈ t, s ∈ E) ∧ φ g = φ t.prod := by
  obtain ⟨i, l, e⟩ := artin_galois_exists_of_submodule_lem (f := fun i => {a ∈ (Z : Set α) | ¬ ∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ a = φ t.prod}) (c := Z.card)
    (fun i a u => ⟨u.1, fun ⟨t, p, q⟩ => u.2 ⟨t, p.trans i.le_succ, q⟩⟩) (Z.finite_toSet.subset (sep_subset _ _))
    ((ncard_le_ncard (sep_subset _ _) Z.finite_toSet).trans (ncard_coe_finset Z).le)
  have k : ∀ a ∈ Subgroup.closure E, ∀ s ∈ E, (∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ φ a = φ t.prod) →
      ∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ φ (a * s) = φ t.prod := fun a m s n ⟨t, p, q, r⟩ => by_contra fun o =>
    (e ⟨z _ (mul_mem m (Subgroup.subset_closure n)), o⟩).2 ⟨t ++ [s], by simpa using p, List.forall_mem_append.2 ⟨q, by simpa using n⟩,
      by simpa using h _ _ s r⟩
  refine Exists.imp (fun t => And.imp_left (le_trans · l)) ?_
  induction u using Subgroup.closure_induction_right with
  | one => exact ⟨[], i.zero_le, by simp, rfl⟩
  | mul_right a m s n p => exact k a m s n p
  | mul_inv_cancel a m s n p => exact k a m _ (IsMatrixSumEqPred2 s n) p
variable {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644) {E : Set T.G} {g : T.G} {R : ℕ}
theorem sum_exists_of_mvpoly_poly_lem_4 (x : T.X) (P : MvPolynomial m.κ AlgebraicNumbers) : aeval (polynomial_rings_eq_lem_4492 m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply _ _ P).symm
theorem mvpoly_poly_exists_lem_170 (P : MvPolynomial m.κ AlgebraicNumbers) : aeval m.z P ∈ T.polynomial_rings_exists_lem m.Γ := (m.full _).2 ((Algebra.adjoin_range_eq_range_aeval AlgebraicNumbers m.z).ge ⟨P, rfl⟩)
theorem mvpoly_poly_coeff_exists_lem_64 {f} (h : f ∈ T.polynomial_rings_exists_lem m.Γ) : ∃ P : MvPolynomial m.κ AlgebraicNumbers, aeval m.z P = f :=
  (Algebra.adjoin_range_eq_range_aeval AlgebraicNumbers m.z).le ((m.full f).1 h)
theorem combinatorics_graph_eq_lem_3514 (h : g ∈ m.Γ) (x : T.X) : polynomial_rings_eq_lem_4492 m (g • x) = polynomial_rings_eq_lem_4492 m x := funext fun i =>
  (congrArg (T.ev (g • x)) (m.core_arithmetic_mem_lem_118 i g h)).symm.trans (T.matrix_linear_eq_lem_3452 g _ x)
theorem combinatorics_graph_mem_lem_82 (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [artin_galois_eq_lem_146, inv_inv]
theorem mvpoly_poly_exists_of_ideal_prime_lem (x : T.X) (f : T.R) : IsAlgebraic (Algebra.adjoin AlgebraicNumbers (range (polynomial_rings_eq_lem_4492 m x))) (T.ev x f) :=
  ((m.artin_galois_mem_lem_254 f).map_of_comp_eq (T := Algebra.adjoin AlgebraicNumbers (range (polynomial_rings_eq_lem_4492 m x))) (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict
    (Algebra.adjoin AlgebraicNumbers (range (polynomial_rings_eq_lem_4492 m x))) fun a => m.core_arithmetic_le_lem_2526 (S := (Algebra.adjoin AlgebraicNumbers (range (polynomial_rings_eq_lem_4492 m x))).toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ Algebra.adjoin AlgebraicNumbers _ by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c)
      (fun i => Algebra.subset_adjoin (R := AlgebraicNumbers) ⟨i, rfl⟩) a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic
variable (E) in
def ArtinGaloisNs842 (w y : m.κ → ℂ) : Prop := ∃ g ∈ E, ∃ a : T.X, w = polynomial_rings_eq_lem_4492 m a ∧ y = polynomial_rings_eq_lem_4492 m (g • a)
theorem combinatorics_graph_mem_lem_380 (o : 1 ∈ E) (a : T.X) : ArtinGaloisNs842 m E (polynomial_rings_eq_lem_4492 m a) (polynomial_rings_eq_lem_4492 m a) := ⟨1, o, a, rfl, by rw [one_smul]⟩
theorem artin_galois_exists_lem_268 (o : 1 ∈ E) : MatrixLinearNs510 AlgebraicNumbers (ArtinGaloisNs842 m E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨g, -, a, rfl, rfl⟩
    exact combinatorics_graph_mem_lem_380 m o _
  · rintro _ _ ⟨g, -, a, rfl, rfl⟩
    exact polynomial_rings_le_lem_1342 fun i => (T.matrix_linear_eq_lem_3452 g (m.z i) a).subst (mvpoly_poly_exists_of_ideal_prime_lem m (g • a) _)
  · rintro w _ ⟨g, -, a, rfl, -⟩ s z
    obtain ⟨c, u, n⟩ := ((m.matrix_linear_nonempty_lem_12 _).1 ⟨a, rfl⟩).1
    obtain ⟨b, rfl⟩ := (m.matrix_linear_nonempty_lem_12 w).2 ⟨⟨c, u, fun i t e => n i t ((aeval_X _ i).symm.trans (s _ ((aeval_X _ i).trans e)))⟩, fun P e => z P (by
      rintro _ ⟨-, -, b, rfl, -⟩
      rw [sum_exists_of_mvpoly_poly_lem_4, e, map_zero])⟩
    exact combinatorics_graph_mem_lem_380 m o b
  rintro S _ _ h c u ⟨g, e, a, rfl, rfl⟩ z
  obtain ⟨ι, _, γ, ⟨i, q⟩, fx⟩ := m.norm (.X - .C (T.ρ g⁻¹ (aeval m.z h)))
  choose Q hQ using fun n => mvpoly_poly_coeff_exists_lem_64 m (fx n)
  have k : (∏ i, (Polynomial.X - Polynomial.C (T.ρ g⁻¹ (aeval m.z h))).map (T.ρ (γ i) : T.R →+* T.R)).map (T.ev a : T.R →+* ℂ) =
      Polynomial.X ^ Fintype.card ι := Polynomial.ext fun n => by
    have ce : ∀ w : m.κ → ℂ, aeval w (if n = Fintype.card ι then 1 else 0 : MvPolynomial m.κ AlgebraicNumbers) = (Polynomial.X ^ Fintype.card ι).coeff n :=
      fun w => by rw [Polynomial.coeff_X_pow]; split_ifs; exacts [map_one _, map_zero _]
    have := c.2 (Q n - if n = Fintype.card ι then 1 else 0) fun w t => by
      obtain ⟨-, -, b, rfl, -⟩ := u w t
      have v : ∀ i, T.ev b (T.ρ (γ i) (T.ρ g⁻¹ (aeval m.z h))) = 0 := fun i => by
        rw [artin_galois_eq_lem_146, combinatorics_graph_mem_lem_82, ← sum_exists_of_mvpoly_poly_lem_4]
        exact z _ t _ ⟨g, e, _, (combinatorics_graph_eq_lem_3514 m (inv_mem (γ i).2) b).symm, rfl⟩
      rw [map_sub, ce, sum_exists_of_mvpoly_poly_lem_4, hQ, sub_eq_zero]
      refine (Polynomial.coeff_map (T.ev b : T.R →+* ℂ) n).symm.trans (congrArg (Polynomial.coeff · n) ?_)
      rw [Polynomial.map_prod, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i _ => by simpa using v i
    rw [map_sub, ce, sum_exists_of_mvpoly_poly_lem_4, hQ, sub_eq_zero] at this
    exact (Polynomial.coeff_map _ n).trans this
  replace k := congrArg (Polynomial.eval (T.ev a (T.ρ g⁻¹ (aeval m.z h)))) k
  rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [q]; simp), Polynomial.eval_pow,
    Polynomial.eval_X, combinatorics_graph_mem_lem_82, ← sum_exists_of_mvpoly_poly_lem_4] at k
  exact by_contra fun n => pow_ne_zero _ n k.symm
theorem matrix_linear_eq_lem_192 (b : 0 < R) (c : Fintype.card m.κ ≤ R) (IsMatrixSumEqPred2 : ∀ g ∈ E, g⁻¹ ∈ E) (l : m.Γ ≤ .closure (E ∩ m.Γ)) (s : PolynomialRingsNs1066 m R m g) {a a' : T.X}
    (e : polynomial_rings_eq_lem_4492 m a = polynomial_rings_eq_lem_4492 m a') : ∃ t : List T.G, t.length ≤ R ^ R ∧ (∀ s ∈ t, s ∈ E) ∧ polynomial_rings_eq_lem_4492 m (g • a') = polynomial_rings_eq_lem_4492 m (g • t.prod • a) := by
  obtain ⟨γ, u, rfl⟩ := m.sep _ m.op.1 le_rfl a a' fun f h => by
    obtain ⟨P, rfl⟩ := mvpoly_poly_coeff_exists_lem_64 m h
    exact (sum_exists_of_mvpoly_poly_lem_4 m a' P).symm.trans (e ▸ sum_exists_of_mvpoly_poly_lem_4 m a P)
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 using s
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := matrix_linear_exists_lem_10 (E := E ∩ m.Γ) (fun g h => ⟨IsMatrixSumEqPred2 g h.1, inv_mem h.2⟩) (fun γ j => T.ρ γ⁻¹ (T.ρ g⁻¹ (m.z j)))
    (fun a b s h => funext fun j => by rw [mul_inv_rev, mul_inv_rev, artin_galois_exists_lem_764 s⁻¹, artin_galois_exists_lem_764 s⁻¹]; exact congrArg _ (congrFun h j))
    (Fintype.piFinset fun j => (Q j).roots.toFinset) (fun γ h => Fintype.mem_piFinset.2 fun j => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (witt_subspace_eq_lem_336 j).ne_zero).2 (by
        have : (Q j).map (T.ρ γ⁻¹ : T.R →+* T.R) = Q j := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (by
          obtain ⟨P, -, p⟩ := matrix_linear_ne_zero_lem_334 j i
          rw [p]
          exact mvpoly_poly_exists_lem_170 m P _ (inv_mem ((Subgroup.closure_le _).2 inter_subset_right h)))
        rw [← this]
        exact (Polynomial.eval_map ..).trans ((Polynomial.eval₂_hom _ _).trans (by rw [core_arithmetic_exists_lem_1208, map_zero]))))) (l u)
  refine ⟨t, t1.trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ R fun j _ => (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (core_arithmetic_exists_lem_182 j))).trans (Nat.pow_le_pow_right b c))), fun s h => (t2 s h).1, funext fun j => ?_⟩
  have := congrArg (T.ev a) (congrFun matrix_linear_le_lem_2088 j)
  rwa [combinatorics_graph_mem_lem_82, combinatorics_graph_mem_lem_82, combinatorics_graph_mem_lem_82, combinatorics_graph_mem_lem_82] at this
theorem log_card_sum_le_lem (polyIdealPrimeDef : CardStruct106) (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) {F : ℕ → ℕ} (G : PolynomialRingsNs712 F) (matrixLinearDef_1292 : IsMatrixExistsPred116 F) : CombinatoricsGraphNs830 (IsCombinatoricsGraphLePred60 (artinGaloisDef (IsCombinatoricsGraphLePred60 F))) := by
  intro T m R a E x r o s l j matrix_linear_eq_lem_12936 f fx dg z g u
  have : Countable AlgebraicNumbers := ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ AlgebraicNumbers) => mem_algebraicClosure_iff.1 a).to_subtype
  have b := a.1
  have PolynomialRingsNs1974 := J.core_arithmetic_le_lem_8 G R
  have G' := J.mono_eq_lem_72 (J.core_arithmetic_eq_lem_8354 G)
  obtain ⟨P, rfl⟩ := mvpoly_poly_coeff_exists_lem_64 m fx
  rw [SchemesCurvesNs.artin_galois_eq_of_mvpoly_poly_lem_68 m j P dg] at z ⊢
  have n1 : CoreArithmeticNs1070 (coreArithmeticDef_1832 G' b) (F R) 1 := ⟨(J.combinatorics_graph_le_lem_2134 G R).trans (J.core_arithmetic_le_lem_1662 (J.core_arithmetic_eq_lem_8354 G) R)⟩
  have polynomial_rings_not_lem_24 : CoreArithmeticNs1070 (coreArithmeticDef_1832 G' b) ((A 70)^[F R + 1] (F R + 1)) 3 := ⟨(((J.core_arithmetic_eq_lem_8354 G).mono.le_iterate_of_le (fun R => core_arithmetic_le_lem_2526 G (by decide) R) _ _).trans
    (J.abs_le_of_mono_lem_12 (J.core_arithmetic_eq_lem_8354 G) (J.core_arithmetic_le_lem_8 (J.core_arithmetic_eq_lem_8354 G) _) _)).trans ((G'.mono (absDef (coreArithmeticDef_1832 G' b) _ 2)).trans ((coreArithmeticDef_1832 G' b).computable_eq_lem_30 2).ge)⟩
  refine (sum_exists_of_mvpoly_poly_lem_4 m _ _).symm.trans ((core_arithmetic_eq_lem_9302 polyIdealPrimeDef matrixMatrixDef_114 (artin_galois_exists_lem_268 m o) (B := fun ρ => {w | ∃ t : List T.G, t.length ≤ ρ * (R ^ R + 1) ∧ (∀ s ∈ t, s ∈ E) ∧
    w = polynomial_rings_eq_lem_4492 m (t.prod • x)}) (O := {polynomial_rings_eq_lem_4492 m (g • x)}) ?_ ?_ ⟨_, [], Nat.zero_le _, by simp, rfl⟩ (R := F R + 1) (b.trans (by omega))
    (a.2.1.trans_lt (by omega)) (K.P.matrix_linear_eq_lem_5486 (R := F R) ?_ (Nat.le_succ _)) le_rfl rfl).2 _
      ((homogeneousComponent_isHomogeneous j P).totalDegree_le.trans (by omega)) ?_)
  · rintro ρ _ ⟨t, t1, t2, rfl⟩
    refine ⟨combinatorics_graph_mem_lem_380 m o _, ⟨fun i => ⟨_, mem_algebraicClosure_iff.2 ((combinatorics_graph_mem_lem_82 _ x _).subst (MatrixLinearNs1644.artin_galois_eq_lem_9266 r _))⟩, rfl⟩, ?_⟩
    rintro _ ⟨g, h, a', e, rfl⟩
    obtain ⟨t', p1, p2, core_arithmetic_ne_zero_lem_70⟩ := matrix_linear_eq_lem_192 m (K.P.IsCoreArithmeticEqPred2 b) a.2.1 (fun g h => (s g h).1) l (s g h).2 e
    refine ⟨g :: (t' ++ t), by rw [List.length_cons, List.length_append, add_one_mul]; omega,
      List.forall_mem_cons.2 ⟨h, List.forall_mem_append.2 ⟨p2, t2⟩⟩, by rw [core_arithmetic_ne_zero_lem_70, List.prod_cons, List.prod_append, mul_smul, mul_smul]⟩
  · rintro Y st ρ _ ⟨t, -, t2, rfl⟩ y _ rfl
    have : ∀ g ∈ Subgroup.closure E, polynomial_rings_eq_lem_4492 m (g • t.prod • x) ∈ Y := fun g u => by
      induction u using Subgroup.closure_induction_left with
      | one => rwa [one_smul]
      | mul_left g h g' _ p => exact st _ p _ ⟨g, h, _, rfl, by rw [mul_smul]⟩
      | inv_mul_cancel g h g' _ p => exact st _ p _ ⟨_, (s g h).1, _, rfl, by rw [mul_smul]⟩
    simpa [mul_smul] using this _ (mul_mem u (inv_mem (list_prod_mem fun s h => Subgroup.subset_closure (t2 s h))))
  · rintro _ ⟨_, _⟩ _ p e ⟨g, h, y, rfl, rfl⟩
    obtain ⟨y', rfl⟩ := matrixLinearDef_1292 T m R a m.κ _ a.2.1 (s g h).2 _ _ _ p e ⟨y, Prod.ext rfl (funext fun i => combinatorics_graph_mem_lem_82 g y _)⟩
    exact ⟨g, h, y', rfl, funext fun i => combinatorics_graph_mem_lem_82 g y' _⟩
  rintro _ ⟨t, t1, t2, rfl⟩
  exact (sum_exists_of_mvpoly_poly_lem_4 m _ _).trans (z t (t1.trans (absDef (coreArithmeticDef_1832 G' b) _ 99)) t2)

end TensorLiouvilleNs172
end PureShimuraBounds.M
