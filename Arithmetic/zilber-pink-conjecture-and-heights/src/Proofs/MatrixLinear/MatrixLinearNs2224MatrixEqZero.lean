import Proofs.MatrixLinear.MatrixLinearNs2224Inj100
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.MatrixLinearNs2224
open Matrix Finset PureShimura.TensorLiouvilleNs180 PureShimura.L PureShimura.BinaryPolynomial.A Complex
open MatrixLinearNs806 (PolynomialRingsNs756 matrixLinearDef_486 card_abs_prod_le_lem)
section
variable {n m : ℕ} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m}
theorem matrix_eq_zero_lem_182 {a b : IsPolynomialRingsEqPred490 n R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ a = φ ∘ b) : a = b :=
  sub_eq_zero.1 (matrix_exists_lem_184 fun φ => _root_.funext fun i => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun (h φ) i)))
theorem core_arithmetic_eq_lem_3960 (φ : R →ₗ[ℚ] ℚ) : φ ∘ (0 : IsPolynomialRingsEqPred490 n R) = 0 := _root_.funext fun _ => map_zero φ
theorem matrix_linear_eq_lem_116 (τ : R →+* R') {α : Matrix (Fin m) (Fin n) ℚ} {t t'} (h : ad L' R t' * injDef_100 R α = injDef_100 R α * ad L R t) :
    ad L' R' (τ ∘ t') * injDef_100 R' α = injDef_100 R' α * ad L R' (τ ∘ t) := by
  rw [← val_eq_lem_8, ← val_eq_lem_8, ← show (injDef_100 R α).map τ = injDef_100 R' α from Matrix.ext fun _ _ => map_ratCast τ _, ← Matrix.map_mul, h, Matrix.map_mul]
end
def IsPolynomialRingsEqPred850 : Prop := ∀ (D D' : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (C' : D'.LinearRecurrenceNs6) σ U α y y' (l : ℕ) [Fact l.Prime] (g : CoreArithmeticNs1920 D.n ℚ_[l]) (g' : CoreArithmeticNs1920 D'.n ℚ_[l]),
  PolynomialRingsNs756 D D' U α y y' → MatrixLinearNs1858 C y σ g → MatrixLinearNs1858 C' y' σ g' → ∀ a ∈ coreArithmeticDef_62 l U, g *ᵥ a ∈ coreArithmeticDef_62 l U ∧ g' *ᵥ injDef_100 _ α *ᵥ a = injDef_100 _ α *ᵥ g *ᵥ a
theorem artin_galois_eq_lem_8370 (linear_recurrence_eq_lem_228 : MatrixLinearNs806.PolynomialRingsNs2176) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (m0 : MatrixLinearNs806.MatrixLinearNs14) (k : MatrixLinearNs806.K) (matrix_linear_le_lem_368 : MatrixLinearNs806.IsMatrixLinearEqPred1664) (complex_analytic_eq_lem_166 : MatrixLinearNs806.IsMatrixLinearExistsPred392) (pc : MatrixLinearNs806.TensorLiouvilleNs122) : IsPolynomialRingsEqPred850 := by
  rintro D D' C C' σ U α y y' l _ g g' matrix_linear_iff_lem_120 ⟨u, m, t⟩ ⟨u', m', t'⟩ a h
  obtain ⟨E, e, P, combinatorics_graph_eq_lem_5482, tensorLiouvilleDef_126, co⟩ := pc D D' C C'
  obtain ⟨G, matrixLinearDef_1292⟩ := (complex_analytic_eq_lem_166 D D' E e combinatorics_graph_eq_lem_5482).1 U α
  have c := MatrixLinearNs806.ArtinGaloisNs1886.matrix_linear_prop_lem_760 linear_recurrence_eq_lem_228 core_arithmetic_le_lem_6338 m0 k matrix_linear_le_lem_368 co ((tensorLiouvilleDef_126 σ _ _ fun N => matrixLinearDef_486 e (u N) (u' N)).2 ⟨_, _, _, _, _, _, m, m', rfl, rfl,
    fun _ _ _ _ => by simp⟩) ((((complex_analytic_eq_lem_166 D D' E e combinatorics_graph_eq_lem_5482).2.2 _ _ G matrixLinearDef_1292).2.2 _ _).2 matrix_linear_iff_lem_120)
  have T : MatrixLinearNs2504 (fun N => matrixLinearDef_486 e (u N) (u' N)) (matrixLinearDef_486 e g g') := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
    · simpa [matrixLinearDef_486] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j
    · simp [matrixLinearDef_486]
    · simp [matrixLinearDef_486]
    · simpa [matrixLinearDef_486] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t' i) j
  have pp : ∀ (φ : ℚ_[l] →ₗ[ℚ] ℚ) a a', φ ∘ card_abs_prod_le_lem e a a' = card_abs_prod_le_lem e (φ ∘ a) (φ ∘ a') := fun φ a a' => _root_.funext fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [card_abs_prod_le_lem]
  have bp : ∀ a a', matrixLinearDef_486 e g g' *ᵥ card_abs_prod_le_lem e a a' = card_abs_prod_le_lem e (g *ᵥ a) (g' *ᵥ a') := fun a a' => _root_.funext fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [matrixLinearDef_486, card_abs_prod_le_lem, mulVec, dotProduct, ← e.sum_comp]
  have q : ∀ φ : ℚ_[l] →ₗ[ℚ] ℚ, φ ∘ (g *ᵥ a) ∈ U ∧ φ ∘ (g' *ᵥ injDef_100 _ α *ᵥ a) = α *ᵥ (φ ∘ (g *ᵥ a)) := fun φ => by
    obtain ⟨x, hx, z⟩ := (matrixLinearDef_1292 _).1 (matrix_linear_mem_of_submodule_lem_112.1 (T.matrix_linear_le_lem_378 c (card_abs_prod_le_lem e a (injDef_100 _ α *ᵥ a)) (matrix_linear_mem_of_submodule_lem_112.2 fun φ =>
      (matrixLinearDef_1292 _).2 ⟨_, matrix_linear_mem_of_submodule_lem_112.1 h φ, by rw [pp, matrix_linear_eq_zero_lem_1356]⟩)) φ)
    rw [bp, pp] at z
    obtain ⟨rfl, z⟩ := Sum.elim_eq_iff.1 (e.symm.surjective.injective_comp_right z)
    exact ⟨hx, z⟩
  exact ⟨matrix_linear_mem_of_submodule_lem_112.2 fun φ => (q φ).1, matrix_eq_zero_lem_182 fun φ => (q φ).2.trans (matrix_linear_eq_zero_lem_1356 φ α _).symm⟩
def IsConvexMeasureEventuallyPred32 (S : WittSubspaceNs1120) : Prop := IsMatrixLinearPropPred30 S fun D x k _ _ P => D.CombinatoricsGraphNs366 x → MatrixLinearNs4 x (tensorLiouvilleDef_12 (S.C D) k x P)
theorem core_arithmetic_eq_lem_6820 (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (t1 : IsMatrixLinearEqPred1402) (matrix_linear_lt_lem_352 : MatrixLinearNs806.PolynomialRingsNs736) (fin : IsMvpolyPolyMatrixEventuallyPred) (tac_step_4 : TensorLiouvilleNs180.IsAbelianHeightsLtPred4) (prod_mem_of_submodule_lem_12 : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (en : Top.IsArtinGaloisExistsPred26) (ln : IsPolynomialRingsEqPred850) {S : WittSubspaceNs1120}
    (rc : IsMatrixLinearEqPred140 S) : IsConvexMeasureEventuallyPred32 S := by
  intro D x k l _ P h c
  classical
  obtain ⟨D', α, z, U₀, mvpoly_poly_le_of_submodule_lem, ⟨-, E, p, pa, -⟩, -⟩ := en D
  obtain ⟨⟨U, matrix_linear_eq_of_matrix_lem_1332, matrix_linear_eq_lem_2250, hU⟩, s1⟩ := prod_mem_of_submodule_lem_12 D
  have X := c.1
  have X' := mvpoly_poly_le_of_submodule_lem.mem x X
  have e0 : ad D'.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ x + z) * injDef_100 ℝ α = injDef_100 ℝ α * ad D.L ℝ x := by
    rw [matrix_linear_eq_lem_7480, Matrix.add_mul, show ad D'.L ℝ z * injDef_100 ℝ α = 0 from mvpoly_poly_le_of_submodule_lem.cen.1, add_zero, matrix_linear_eq_of_matrix_lem_742 mvpoly_poly_le_of_submodule_lem.lie]; rfl
  have lie : ∀ a b, α *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (α *ᵥ a) *ᵥ α *ᵥ b := fun a b => by
    rw [mulVec_mulVec, mvpoly_poly_le_of_submodule_lem.lie, ← mulVec_mulVec]
  obtain ⟨𝔱, mt, -⟩ := artin_galois_exists_lem_1018 X (matrix_linear_eq_lem_13516 X).2.2 (polynomial_rings_exists_lem_736 c.2)
  obtain ⟨val_fld_846, mt', -⟩ := artin_galois_exists_lem_1018 X' (U := D'.submoduleDef_14 z ⊔ (D.submoduleDef_14 x).map α.mulVecLin) (by
    rw [matrix_linear_eq_lem_5590, submodule_mem_lem_98, add_comm]
    exact Submodule.add_mem_sup (submodule_iff_lem_170.2 fun _ h => h.2) ⟨x, (matrix_linear_eq_lem_13516 X).2.2, rfl⟩) (matrix_linear_le_lem_1764 (polynomial_rings_exists_lem_736 mvpoly_poly_le_of_submodule_lem.cen.2) (by
      rintro _ ⟨a, p, rfl⟩
      refine matrix_linear_iff_lem_1120.2 ?_
      rintro _ ⟨b, q, rfl⟩
      exact (lie b a).symm.trans (by rw [matrix_linear_iff_lem_1120.1 (polynomial_rings_exists_lem_736 c.2 p) b q, mulVec_zero])) (sInf_le ⟨matrix_linear_eq_zero_lem_1252, matrix_linear_iff_lem_1258.2 fun φ => matrix_linear_iff_lem_1120.2 (by
        rintro _ ⟨a, -, rfl⟩
        rw [matrix_eq_lem_1910, ← submodule_mem_lem_92, mulVecLin_apply, ← matrix_eq_lem_1592, mulVec_mulVec, mvpoly_poly_le_of_submodule_lem.cen.1, zero_mulVec, core_arithmetic_eq_lem_3960, neg_zero])⟩))
  generalize submoduleMatrixMatrixDef_2 α *ᵥ x + z = x' at X' e0 mt'
  have e1 : ∀ a, ad D'.L ℝ x' *ᵥ matrix_linear_prop_of_prime_lem_26 (α *ᵥ a) = submoduleMatrixMatrixDef_2 α *ᵥ ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 a := fun a => by
    rw [← matrix_eq_lem_1592, mulVec_mulVec, mulVec_mulVec]; exact congrArg (· *ᵥ _) e0
  obtain ⟨k', h', -⟩ := (tac_step_4 D' (S.C D')).2 _ (matrix_linear_iff_lem_452 mt')
  obtain ⟨H1, H2⟩ := matrix_linear_eq_lem_5202 (matrix_linear_iff_lem_452 mt') (rc D' _ k' l P h' ⟨E, p, pa⟩ (matrix_linear_iff_lem_452 mt'))
  have cm : D.cen U ≤ D.cen (D.submoduleDef_14 x) := fun a p => ((s1 x X).1 a).2 ((matrix_linear_eq_lem_2250 a).1 p x X)
  have supp_coeff_eq_lem_16 : ∀ a, ∃ u ∈ U, ∃ c ∈ D.cen U, u + c = a := fun a => Submodule.mem_sup.1 (matrix_linear_eq_of_matrix_lem_1332.sup_eq_top.ge trivial)
  have abelianHeightsDef_526 : ∀ σ : LinearRecurrenceNs94, ad D'.L ℂ (σ ∘ (I • mvpoly_poly_eq_lem_10 x')) * injDef_100 ℂ α = injDef_100 ℂ α * ad D.L ℂ (σ ∘ (I • mvpoly_poly_eq_lem_10 x)) := fun σ => matrix_linear_eq_lem_116 (σ : ℂ →+* ℂ) (by
    rw [matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, Matrix.smul_mul, Matrix.mul_smul]; exact congrArg _ (matrix_linear_eq_lem_116 ofRealHom e0))
  have up : ∀ t' ∈ core_arithmetic_le_lem (D'.submoduleDef_14 x'), ∃ t ∈ core_arithmetic_le_lem (D.submoduleDef_14 x), ad D'.L ℂ t' * injDef_100 ℂ α = injDef_100 ℂ α * ad D.L ℂ t := fun t' q => by
    rw [card_le_lem_176 mt'] at q
    induction q using Submodule.span_induction with
    | mem _ h => obtain ⟨σ, rfl⟩ := h; exact ⟨_, card_le_lem_176 mt ▸ Submodule.subset_span ⟨σ, rfl⟩, abelianHeightsDef_526 σ⟩
    | zero => exact ⟨0, zero_mem _, by simp [sum_eq_zero_lem_176]⟩
    | add _ _ _ _ p q =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := q
      exact ⟨a + b, add_mem a1 mvpoly_poly_eq_lem_1986, by rw [matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, Matrix.add_mul, Matrix.mul_add, a2, polynomial_rings_eq_lem_4406]⟩
    | smul r _ _ p =>
      obtain ⟨a, a1, a2⟩ := p
      exact ⟨r • a, Submodule.smul_mem _ r a1, by rw [matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, Matrix.smul_mul, Matrix.mul_smul, a2]⟩
  have tensorKronecker : ∀ w, injDef_100 ℂ α *ᵥ w = 0 → w ∈ core_arithmetic_le_lem (D.cen U) := fun w q => convex_measure_iff_lem_52.2 fun φ => (matrix_linear_eq_lem_2250 _).2 (mvpoly_poly_le_of_submodule_lem.ker _ (by rw [← matrix_linear_eq_zero_lem_1356, q, core_arithmetic_eq_lem_3960]))
  have r1 : ∀ {σ g Y g' Y'}, CoreArithmeticNs3620 (S.C D) x σ g Y → CoreArithmeticNs3620 (S.C D') x' σ g' Y' → ad D'.L ℂ (P.j ∘ Y') * injDef_100 ℂ α = injDef_100 ℂ α * ad D.L ℂ (P.j ∘ Y) ∧
      P.j ∘ Y ∈ core_arithmetic_le_lem (D.cen (D.cen U)) := fun {σ g Y g' Y'} r r' => by
    have linear_recurrence_eq_lem_486 : ∀ a ∈ D.cen U, ad D.L _ Y *ᵥ polynomial_rings_eq_lem_1228 _ a = 0 := fun a p => (matrix_linear_le_lem_12 matrixLinearDef_900 P r.2).matrix_linear_eq_zero_of_det_lem (r.1.polynomial_rings_exists_lem t1 a (cm p))
    refine ⟨matrix_linear_eq_lem_116 P.j (matrix_linear_eq_lem_1272 fun a => ?_), submodule_abs_mem_lem_14 _ (matrix_linear_mem_of_submodule_lem_112.2 fun φ => matrix_linear_iff_lem_1120.2 fun a p => by
      rw [matrix_eq_lem_1910, ← matrix_eq_lem_2626, linear_recurrence_eq_lem_486 a p, core_arithmetic_eq_lem_3960, neg_zero])⟩
    obtain ⟨u, p, c, q, rfl⟩ := supp_coeff_eq_lem_16 a
    rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_2168, mulVec_add, mulVec_add, mulVec_add, linear_recurrence_eq_lem_486 c q, add_zero, matrix_eq_lem_126 α c,
      (matrix_linear_le_lem_12 matrixLinearDef_900 P r'.2).matrix_linear_eq_zero_of_det_lem (r'.1.polynomial_rings_exists_lem t1 _ ((((prod_mem_of_submodule_lem_12 D').2 x' X').1 _).2 ((e1 c).trans (by rw [(matrix_linear_eq_lem_2250 c).1 q x X, mulVec_zero])))), add_zero]
    exact ((matrix_linear_le_lem_12 matrixLinearDef_900 P r.2).int (matrix_linear_le_lem_12 matrixLinearDef_900 P r'.2) (ln D D' _ _ σ U α x x' l g g' ⟨(hU x X).1, X', fun a _ => ⟨fun b _ => lie a b, e1 a⟩⟩ r.1 r'.1)
      (Submodule.subset_span ⟨u, p, rfl⟩)).2
  have CoreArithmeticNs3954 : tensorLiouvilleDef_12 (S.C D) k x P ≤ core_arithmetic_le_lem (D.submoduleDef_14 x) := both matrixLinearDef_900 P matrix_linear_lt_lem_352 fin h h' fun σ g Y g' Y' r r' q => by
    obtain ⟨t, a, b⟩ := up _ (H1 q)
    obtain ⟨b', d⟩ := r1 r r'
    refine sub_eq_zero.1 (matrix_exists_lem_184 (v := P.j ∘ Y - t) fun φ => matrix_linear_eq_zero_lem_210 (L := D.L) D.mem (Matrix.ext_iff_mulVec.2 fun w => ?_)) ▸ a
    obtain ⟨u, p, c, q, rfl⟩ := supp_coeff_eq_lem_16 w
    have n := convex_measure_iff_lem_52.1 (tensorKronecker (ad D.L ℂ (P.j ∘ Y - t) *ᵥ polynomial_rings_eq_lem_1228 ℂ u) (by
      rw [mulVec_mulVec, matrix_linear_eq_lem_7996, Matrix.mul_sub, ← b, b', sub_self, zero_mulVec])) φ
    rw [matrix_eq_lem_2626] at n
    rw [mulVec_add, matrix_eq_lem_1910 _ c, matrix_linear_iff_lem_1120.1 (convex_measure_iff_lem_52.1 (sub_mem d (linear_recurrence_iff_lem_90 (matrix_eq_lem_2616 cm) a)) φ) c q, neg_zero, add_zero, zero_mulVec]
    refine Submodule.disjoint_def.1 matrix_linear_eq_of_matrix_lem_1332.disjoint _ ?_ n
    obtain ⟨u', p', c', q', e⟩ := supp_coeff_eq_lem_16 (φ ∘ (P.j ∘ Y - t))
    rw [← e, matrix_linear_eq_lem_7480, add_mulVec, matrix_eq_lem_1910 c', matrix_linear_iff_lem_1120.1 q' u p, neg_zero, add_zero]
    exact (hU x X).1.1.2.1 _ p' _ p
  refine ⟨CoreArithmeticNs3954, fun ι _ m w ω a b => ?_⟩
  choose ω' hω using fun i => matrix_linear_ne_zero_lem_358 (L := D'.L) (injDef_100 ℂ α *ᵥ w i)
  have v1 : ∀ i, m i ≠ 0 → ∀ t ∈ core_arithmetic_le_lem (D.submoduleDef_14 x), ∀ t', ad D'.L ℂ t' * injDef_100 ℂ α = injDef_100 ℂ α * ad D.L ℂ t →
      ad D'.L ℂ t' *ᵥ injDef_100 ℂ α *ᵥ w i = ω i t • injDef_100 ℂ α *ᵥ w i := fun i n t p t' e => by
    rw [mulVec_mulVec, e, ← mulVec_mulVec, (a i n).2 t p, mulVec_smul]
  have key : ∀ t ∈ core_arithmetic_le_lem (D.submoduleDef_14 x), ∀ t', ad D'.L ℂ t' * injDef_100 ℂ α = injDef_100 ℂ α * ad D.L ℂ t →
      (∑ i, ((if injDef_100 ℂ α *ᵥ w i = 0 then 0 else m i : ℚ) : ℂ) • ω' i) t' = (∑ i, (m i : ℂ) • ω i) t := fun t p t' e => by
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases n : m i = 0
    · simp [n]
    split_ifs with s
    · simp [(smul_eq_zero.1 (((a i n).2 t p).symm.trans (matrix_linear_eq_zero_lem_676 cm p (tensorKronecker _ s)))).resolve_right (a i n).1]
    · simp [hω i s t' _ (v1 i n t p t' e)]
  have := H2 ι _ _ ω' (fun i n => by
    have n := ite_ne_left_iff.1 n
    refine ⟨n.1, fun t' q => ?_⟩
    obtain ⟨t, p, e⟩ := up t' q
    rw [hω i n.1 t' _ (v1 i n.2.symm t p t' e), v1 i n.2.symm t p t' e])
    (both matrixLinearDef_900 P matrix_linear_lt_lem_352 fin h' h fun σ g' Y' g Y r' r q => (key _ (CoreArithmeticNs3954 q) _ (r1 r r').1).trans (b q))
  refine (card_le_lem_176 mt).trans_le (Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => ?_))
  exact (key _ (card_le_lem_176 mt ▸ Submodule.subset_span ⟨σ, rfl⟩) _ (abelianHeightsDef_526 σ)).symm.trans (this (card_le_lem_176 mt' ▸ Submodule.subset_span ⟨σ, rfl⟩))

end PureShimura.BinaryPolynomial.MatrixLinearNs2224
