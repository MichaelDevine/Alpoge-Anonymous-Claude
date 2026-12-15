import Proofs.MatrixLinear.MixedShimuraMatrixLinearMem

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura PureShimura.L CoreArithmeticNs3622 MatrixLinearNs2372.F TensorLiouvilleNs24 MvPolynomial Module
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open OptimalSubvarieties (ConvexMeasureNs412.mono ConvexMeasureNs412.core_arithmetic_eq_lem_264)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem deriv_val_exists_of_mvpoly_poly_lem {t : Set ℂ} (ht : t.Finite) (h : t ⊆ AlgebraicNumbers) : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ a ∈ t, σ a = a := by
  obtain ⟨E, e1, e2, matrix_linear_eq_lem_9940⟩ := OptimalSubvarieties.artin_galois_le_lem_1054 ht h
  obtain ⟨ζ, z⟩ := Field.exists_primitive_element ℚ E
  refine ⟨ζ, OptimalSubvarieties.artin_galois_iff_lem_484.1 (matrix_linear_eq_lem_9940 ζ.2), fun σ s a u => ?_⟩
  have : ∀ b ∈ IntermediateField.adjoin ℚ {ζ}, σ (b : E) = b := fun b hb => by
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact s
    | algebraMap q => simp
    | add _ _ _ _ a b => simp [a, b]
    | inv _ _ a => simp [a]
    | mul _ _ _ _ a b => simp [a, b]
  exact this ⟨a, e2 u⟩ (z.ge trivial)
theorem artin_galois_mem_of_mvpoly_poly_lem_82 {S S' : TensorLiouvilleNs24} {R : S.A → S'.A → Prop} (cl : ∃ 𝓡 : Set (MvPolynomial (S.κ ⊕ S'.κ) ℂ), (∀ f ∈ 𝓡, OptimalSubvarieties.Over AlgebraicNumbers f) ∧
    ∀ p ∈ S.X, ∀ p' ∈ S'.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → ((∀ f ∈ 𝓡, eval (Sum.elim (a • S.θ p) (b • S'.θ p')) f = 0) ↔ R p p')) :
    ∃ t : Set ℂ, t.Finite ∧ t ⊆ AlgebraicNumbers ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ t, σ a = a) →
    ∀ p p' p₁ p₁', R p p' → ArtinGaloisNs4 S.X S.θ σ p p₁ → ArtinGaloisNs4 S'.X S'.θ σ p' p₁' → R p₁ p₁' := by
  obtain ⟨𝓡, r1, r2⟩ := cl
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝓡).1 (IsNoetherian.noetherian (Ideal.span 𝓡))
  refine ⟨⋃ f ∈ s, (fun m => f.coeff m) '' f.support, s.finite_toSet.biUnion fun f _ => f.support.finite_toSet.image _, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun f u => Set.image_subset_iff.2 fun m _ => r1 f (s1 u) m
  rintro σ hσ p p' p₁ p₁' h ⟨a1, a2, c, c0, e⟩ ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, c', h_ne_zero_hyp_170, e'⟩
  refine (r2 p₁ a2 p₁' polynomial_rings_eq_lem_4406 _ _ (inv_ne_zero c0) (inv_ne_zero h_ne_zero_hyp_170)).1 fun f hf => ?_
  rw [e, e', inv_smul_smul₀ c0, inv_smul_smul₀ h_ne_zero_hyp_170]
  refine (show Submodule.span _ (s : Set _) ≤ RingHom.ker (eval _) from Submodule.span_le.2 fun f u => ?_) (s2.le (Submodule.subset_span hf))
  have := congrArg σ ((r2 p a1 p' mvpoly_poly_eq_lem_1986 1 1 one_ne_zero one_ne_zero).2 h f (s1 u))
  rw [eval_eq, map_sum, map_zero] at this
  refine (eval_eq _ _).trans (Eq.trans (Finset.sum_congr rfl fun m v => ?_) this)
  rw [map_mul, hσ _ (Set.mem_biUnion u ⟨m, v, rfl⟩), map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rcases i with i | i <;> simp
theorem abelian_heights_eq_lem_8 {G : Type} [Group G] {H K G₁ : Subgroup G} (h : K ≤ G₁) (f : (H.subgroupOf G₁).FiniteIndex) :
    ∃ T : Set G, T.Finite ∧ ∀ δ ∈ K, ∃ δ' ∈ T, δ' ∈ K ∧ δ'⁻¹ * δ ∈ H := by
  let φ : K → G₁ ⧸ H.subgroupOf G₁ := fun δ => (⟨δ.1, h δ.2⟩ : G₁)
  refine ⟨_, Set.finite_range fun q => (Function.invFun φ q).1, fun δ u => ⟨_, ⟨φ ⟨δ, u⟩, rfl⟩, Subtype.prop _, ?_⟩⟩
  exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (Function.invFun_eq (f := φ) ⟨⟨δ, u⟩, rfl⟩))
theorem artin_galois_prop_lem_1230 {κ κ' : Type} {u u' : κ → ℂ} {v v' : κ' → ℂ} (h : ConvexMeasureNs1122 (fun i : κ × κ' => u i.1 * v i.2) fun i => u' i.1 * v' i.2)
    (a : u' ≠ 0) (b : v' ≠ 0) : ConvexMeasureNs1122 u u' ∧ ConvexMeasureNs1122 v v' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 a
  obtain ⟨j, hj⟩ := Function.ne_iff.1 b
  have e : ∀ i j, u' i * v' j = s * (u i * v j) := fun i j => congrFun e (i, j)
  have z := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((e i j).symm.trans_ne (mul_ne_zero hi hj)))
  exact ⟨⟨s * v j / v' j, div_ne_zero (mul_ne_zero s0 z.2) hj, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, e]; ring⟩,
    ⟨s * u i / u' i, div_ne_zero (mul_ne_zero s0 z.1) hi, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, e]; ring⟩⟩

variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}
def ArtinGaloisNs636 (𝔲 : OptimalSubvarieties.Sub r) (n : ℕ) (l : B.L r) (x : B.P r) : Prop := ArtinGaloisNs1668 l x ∧ OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1 ∧ OptimalSubvarieties.submoduleAbsDef l.1 x.1 ⊆ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 x.1) x.1 ∧
  B.E.submoduleAbsDef l.2 (B.IsMatrixLinearLePred x) ⊆ B.E.submoduleAbsDef (B.E.submoduleDef_14 (B.IsMatrixLinearLePred x)) (B.IsMatrixLinearLePred x) ∧ OptimalSubvarieties.finrankDef_12 l.1 x.1 + B.E.finrankDef_12 l.2 (B.IsMatrixLinearLePred x) = n
variable (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34)
include a x₀ poly_exists_lem_24
theorem mvpoly_poly_eq_lem_1896 {γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)} (i : OptimalSubvarieties.MatrixLinearNs1276 γ) {δ : matrixLinearDef_768 B.D.n} (d : δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3) :
    (∀ x ∈ B.X r, matrix_linear_eq_lem_120 γ δ x ∈ B.X r ∧ B.E.sd (B.IsMatrixLinearLePred (matrix_linear_eq_lem_120 γ δ x)) = B.E.sd (B.IsMatrixLinearLePred x)) ∧
    ∀ l : B.L r, ∃ l' : B.L r, (∀ N, MatrixLinearNs466 l N → MatrixLinearNs466 l' N) ∧ ∀ n, ∀ x ∈ B.X r, ArtinGaloisNs636 𝔲 n l x → ArtinGaloisNs636 𝔲 n l' (matrix_linear_eq_lem_120 γ δ x) := by
  obtain ⟨η, e, -, t1, t2⟩ := (poly_exists_lem_24 g r B).1 γ i δ d
  refine ⟨fun x h => ⟨(t1 x h).1, by rw [(t1 x h).2]; exact polynomial_rings_eq_lem_3068 x₀ e ((B.card_prod_le_lem_40.2.1 _ _).2 ⟨B.sum_prod_eq_lem_184.2.2.2.2.1.1 h.1.2, h.2⟩)⟩, fun l => ?_⟩
  obtain ⟨l', c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := t2 l
  refine ⟨l', matrix_linear_eq_lem_12938, fun n x h ⟨g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ => ?_⟩
  obtain ⟨-, u1, core_arithmetic_eq_lem_20322⟩ := OptimalSubvarieties.matrix_linear_dvd_lem_14 a.G a.l i c1
  obtain ⟨-, -, wittMvpolyPolyDef_84, u4⟩ := core_arithmetic_eq_lem_20322 _ h.1
  have h_lt_hyp_1872 := ((OptimalSubvarieties.matrix_linear_dvd_lem_14 a.G a.l i (OptimalSubvarieties.tensor_liouville_prop_lem_220 a.G a.l i 𝔲 h.1)).2.2 _ h.1).2.2.1
  obtain ⟨-, v1, v2, v3, -⟩ := matrix_linear_eq_lem_3450 x₀ e g1.2
  have matrix_linear_le_lem_1238 := (matrix_linear_eq_lem_3450 x₀ e (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 g1.2.1))).2.1
  refine ⟨(combinatoricsGraphDef_634 x g1).1, u1 _ g2, wittMvpolyPolyDef_84.ge.trans ((Set.image_mono coreArithmeticDef_2204).trans h_lt_hyp_1872.le), ?_, ?_⟩
  · rw [(t1 x h).2, c2, v3, ← v1, ← matrix_linear_le_lem_1238]; exact Set.image_mono artin_galois_eq_lem_10278
  · rw [(t1 x h).2, c2, v2, ← artin_galois_eq_lem_1364]; exact congrArg (· + _) u4
theorem complex_analytic_mem_lem_48 (matrix_linear_exists_lem_470 : IsComplexAnalyticExistsPred22) (artin_galois_mem_lem_526 : IsComplexAnalyticExistsPred72) {𝒯} (coreArithmeticDef_2492 : OptimalSubvarieties.DetStruct g r M 𝒯) (M0 : 0 < M) (N : ℕ) : ∃ 𝒩 : Set (B.L r), 𝒩.Finite ∧
    ∀ n l, ∀ x ∈ B.X r, ArtinGaloisNs636 𝔲 n l x → MatrixLinearNs466 l N → ∃ l' ∈ 𝒩, ∃ z ∈ abelian_heights_le_lem_94 M {x}, ArtinGaloisNs636 𝔲 n l' z := by
  obtain ⟨c, F, c0, f, hr⟩ := matrix_linear_exists_lem_470 g r B
  choose 𝒩 n1 polynomial_rings_not_lem_24 using fun p : matrixLinearDef_768 B.E.n × B.D.MatrixLinearNs1498 => (artin_galois_mem_lem_526 g r B).2 p.1 p.2 c N c0
  obtain ⟨G, hG⟩ := coreArithmeticDef_2492.fin
  obtain ⟨T, t1, t2⟩ := abelian_heights_eq_lem_8 (core_arithmetic_le_lem_6248 x₀.lv B.D (one_dvd 3)) ((x₀.idx B.D).1 M M0).2
  choose! τ _ hτ using fun (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)) (i : OptimalSubvarieties.MatrixLinearNs1276 γ) δ d => (mvpoly_poly_eq_lem_1896 (𝔲 := 𝔲) (B := B) (δ := δ) a x₀ poly_exists_lem_24 i d).2
  refine ⟨_, ((G.finite_toSet.prod t1).prod (f.biUnion fun p _ => n1 p)).image fun q => τ q.1.1⁻¹ q.1.2⁻¹ q.2, fun n l x h tac_step_4 sz => ?_⟩
  obtain ⟨γ, i, δ, d, p, m, re⟩ := hr x h
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := mvpoly_poly_eq_lem_1896 (𝔲 := 𝔲) a x₀ poly_exists_lem_24 i d
  obtain ⟨l₁, s1, s2⟩ := core_arithmetic_eq_lem_20322 l
  obtain ⟨g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := s2 n x h tac_step_4
  obtain ⟨l₂, log_sum_prod_exists_lem, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := (polynomial_rings_not_lem_24 p _ _ re (s1 N sz)).2 g1
  obtain ⟨γ', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := (hG γ i).2
  obtain ⟨δ', core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩ := t2 δ d
  have i' := OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l core_arithmetic_exists_lem_182
  refine ⟨_, ⟨((γ', δ'), l₂), ⟨⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_1208⟩, Set.mem_biUnion m log_sum_prod_exists_lem⟩, rfl⟩, _, ⟨_, matrix_linear_ne_zero_lem_334, _, core_arithmetic_eq_lem_8902, x, rfl, (submodule_eq_lem_418 a i i' _ _ h).symm⟩,
    hτ _ i' _ (inv_mem polynomial_rings_eq_lem_2634) l₂ n _ (u1 x h).1 ⟨polynomial_rings_eq_lem_3516, core_arithmetic_le_lem_4402 _ g2, polynomial_rings_exists_lem_690.le.trans coreArithmeticDef_2204, by rw [polynomial_rings_eq_lem_4406]; exact artin_galois_eq_lem_10278, ?_⟩⟩
  rw [polynomial_rings_eq_lem_4406, ← artin_galois_eq_lem_1364, le_antisymm (OptimalSubvarieties.finrank_submodule_le_lem_6 mvpoly_poly_eq_lem_1986 _) ((OptimalSubvarieties.tensor_liouville_le_lem_246 a.l g1.1 polynomial_rings_eq_lem_3516.1 polynomial_rings_exists_lem_690.ge).trans (OptimalSubvarieties.finrank_submodule_le_lem_6 inf_le_right _))]

omit poly_exists_lem_24 in
set_option maxHeartbeats 800000 in
theorem artin_galois_eq_of_card_lem_6 (prod_mem_of_submodule_lem_12 : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (matrix_linear_iff_of_submodule_lem_24 : MatrixLinearNs1216.MatrixStruct20) : IsComplexAnalyticEqPred284 := by
  classical
  intro val_lt_lem_128 poly_exists_lem_24 matrix_linear_exists_lem_470 l1 artin_galois_mem_lem_526 mvpolyPolySumDef_62 al mk sl S g
  refine ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (al g) (mk S g)) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (sl S g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 g) (a.b.val_fld_5582 g)))) ?_
  rintro M M0 ⟨⟨al, mk⟩, sl, ⟨c₀, 𝒯, hg⟩, am⟩ h3 f b
  have bs := fun D => (S.C D).base M M0 h3
  have L := (l1 g b.r b.B).2
  have ad := fun (b : MatrixLinearNs1568 g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_step_hyp_41640 : ∀ (b : MatrixLinearNs1568 g M), ∀ x ∈ b.B.X b.r, (f b).coreArithmeticDef_62.sd x + finrank ℚ b.𝔲 = finrankDef_12 (tensorLiouvilleDef_70 b.𝔲 x) x := fun b x hx =>
    (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1 _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  have inv : ∀ (b : MatrixLinearNs1568 g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ abelian_heights_le_lem_94 M {p}, x ∈ b.B.X b.r ∧ finrankDef_12 (tensorLiouvilleDef_70 b.𝔲 x) x = finrankDef_12 (tensorLiouvilleDef_70 b.𝔲 p) p ∧
      OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 b.𝔲 x.1) x.1 = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 b.𝔲 p.1) p.1 ∧ b.B.E.sd (b.B.IsMatrixLinearLePred x) = b.B.E.sd (b.B.IsMatrixLinearLePred p) ∧
      b.B.D.sd x.2 = b.B.D.sd p.2 ∧ ∀ c, b.CoreArithmeticNs90 c p → b.CoreArithmeticNs90 c x := by
    rintro b p hp _ ⟨γ, u, δ, v, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    have i := OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u
    have d := core_arithmetic_le_lem_6248 x₀.lv _ h3 v
    have t := (mvpoly_poly_eq_lem_1896 (𝔲 := b.𝔲) a x₀ poly_exists_lem_24 i d).1 p hp
    exact ⟨t.1, (artin_galois_mem_lem_78 poly_exists_lem_24 l1 b.𝒟.symm i d hp).2.2, ((OptimalSubvarieties.matrix_linear_dvd_lem_14 a.G a.l i (OptimalSubvarieties.tensor_liouville_prop_lem_220 a.G a.l i _ hp.1)).2.2 _ hp.1).2.2.2, t.2,
      polynomial_rings_eq_lem_3068 x₀ (((x₀.lv _ 3).1 δ).1 d).1 hp.2, fun c => Or.imp (matrix_linear_eq_lem_2528 a b.𝒟.symm i) (matrix_linear_eq_lem_12118 x₀ matrix_linear_iff_of_submodule_lem_24 d)⟩
  have IsNormLePred22 : ∀ (b : MatrixLinearNs1568 g M) (σ : ℂ ≃+* ℂ) p p₁, σ (MatrixLinearNs2372.ex (1 / (2 * M ^ 2))) = MatrixLinearNs2372.ex (1 / (2 * M ^ 2)) → σ ((S.C b.B.D).ζ M) = (S.C b.B.D).ζ M →
      ArtinGaloisNs4 (b.B.X b.r) (b.θ S) σ p p₁ → OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 b.𝔲 p₁.1) p₁.1 = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 b.𝔲 p.1) p.1 ∧ b.B.D.sd p₁.2 = b.B.D.sd p.2 := by
    rintro b σ p p₁ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 ⟨h1, h2, h⟩
    obtain ⟨u, v⟩ := artin_galois_prop_lem_1230 (u := fun i => σ (b.𝒟.θ p.1 i)) (v := fun i => σ ((S.C b.B.D).θ M p.2 i))
      (by simp only [artin_galois_exists_lem_240, map_mul] at h; exact h) (b.𝒟.matrix_linear_ne_zero_of_matrix_lem_2 h2.1) ((bs _).1.model.ne _ h2.2)
    have e1 := (((a.G.f.val_fld_6206 _ _ _ _ _ _ _ _ _ b.𝒟.model (am _ _ b.𝒟).1).2.2 σ matrix_linear_mem_lem_1776).2 _ _ ⟨h1.1, h2.1, u⟩).1
    have e2 := OptimalSubvarieties.TensorLiouvilleNs16.finrank_eq_lem_24 a.l (D := b.𝒟) (am _ _ _) h1.1
    have matrix_linear_eq_lem_9940 := OptimalSubvarieties.TensorLiouvilleNs16.finrank_eq_lem_24 a.l (D := b.𝒟) (am _ _ _) h2.1
    obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := (S.C b.B.D).ex M σ M0 h3 matrix_linear_ne_zero_lem_38
    obtain ⟨y, w, m1, log_sum_prod_exists_lem⟩ := x1 _ h1.2
    obtain ⟨-, core_arithmetic_le_lem_1694, s, s0, y2⟩ := core_arithmetic_le_lem_5742 _ _ _ m1 log_sum_prod_exists_lem
    obtain ⟨s', h_step_hyp_57694, h_val_hyp_172⟩ := v
    obtain ⟨δ, d, e⟩ := ((bs _).1.sep y core_arithmetic_le_lem_1694 _ h2.2).1 ⟨s' * s⁻¹, mul_ne_zero h_step_hyp_57694 (inv_ne_zero s0), by
      rw [y2, h_val_hyp_172, mul_smul, inv_smul_smul₀ s0]⟩
    exact ⟨matrix_linear_eq_lem_9940.symm.trans ((congrArg (· + _) e1).trans e2), by rw [e, polynomial_rings_eq_lem_3068 x₀ (((x₀.lv _ M).1 δ).1 d).1 core_arithmetic_le_lem_1694, (val_lt_lem_128 S _ σ _ _ _ m1).1]⟩
  let J := {l : b.B.L b.r × ℕ // ∃ x, ArtinGaloisNs636 b.𝔲 l.2 l.1 x}
  choose x₁ hx₁ using fun j : J => j.2
  choose 𝔮 val_fld_1926 val_fld_1400 val_fld_376 t E' e' h s1 s2 R witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 using fun j : J => sl h3 f b _ _ (hx₁ j).1 (hx₁ j).2.1
  let G := fun (j : J) (p : b.B.P b.r) (p' : (b.B.up (h j)).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up (h j)).X b.r ∧
    ∃ x ∈ abelian_heights_le_lem_94 M {p}, ∃ x' ∈ abelian_heights_le_lem_94 (B := b.B.up (h j)) M {p'}, PolynomialRingsNs1906 j.1.1 (val_fld_1926 j) (t j) x x' ∧ ArtinGaloisNs636 b.𝔲 j.1.2 j.1.1 x
  have LinearRecurrenceStruct12 : ∀ (j : J), ∀ p ∈ b.B.X b.r, ∀ x ∈ abelian_heights_le_lem_94 M {p}, ArtinGaloisNs636 b.𝔲 j.1.2 j.1.1 x → ∃ p', G j p p' := fun j p hp x u v =>
    let ⟨x', w⟩ := (s2 j x v.1).2.2
    ⟨x', hp, ⟨w.2.1.1, w.2.2.2.1.1⟩, x, u, x', artin_galois_mem_lem_1248 rfl, w, v⟩
  have matrixLinearDef_936 : ∀ p ∈ b.B.X b.r, ArtinGaloisNs636 b.𝔲 (finrank ℚ b.𝔲) (OptimalSubvarieties.subsetEqualIndicator g b.𝔲, ⊥) p := fun p hp => by
    have n := ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1
    have e := finrank_eq_lem_152 n.2
    have z : finrank ℝ ↥(matrixLinearDef_666 (⊥ : MatrixLinearNs1520 b.B.E.n) ⊓ b.B.E.pp (b.B.IsMatrixLinearLePred p)) ≤ 0 :=
      (Submodule.finrank_mono inf_le_left).trans (finrank_eq_lem_338.trans (finrank_bot _ _)).le
    have m := (((a.l.val_fld_3830 g b.r).2.2 _ hp.1).2.2.2.2.2 _ b.𝒟.symm).2.2.1
    exact ⟨n, le_rfl, OptimalSubvarieties.submodule_exists_lem_20 le_sup_right _, matrix_linear_le_lem_2412 bot_le, by dsimp only at e ⊢; omega⟩
  obtain ⟨p₀, hp₀⟩ := ((f b).spec.sub _ (f b).spec.top).1.2.1
  refine ⟨J, _, R, G, fun j => j.1.2, finrank ℂ (MatrixLinearNs2372.ArtinGaloisNs1088 (g + b.r)) + finrank ℝ (IsPolynomialRingsEqPred490 b.B.E.n ℝ),
    ⟨⟨(_, _), p₀, matrixLinearDef_936 p₀ hp₀⟩, fun p hp => LinearRecurrenceStruct12 _ p hp p (artin_galois_mem_lem_1248 rfl) (matrixLinearDef_936 p hp)⟩, fun j => ⟨?_, ?_, ?_, fun c => ?_⟩⟩
  · exact (hx₁ j).2.2.2.2.ge.trans (add_le_add (Submodule.finrank_le _) ((Nat.div_le_self _ _).trans (Submodule.finrank_le _)))
  · rintro p p' ⟨hp, hp', x, u, x', v, w, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, -⟩
    refine ⟨(witt_subspace_eq_lem_3180 j p hp p' hp').2 ⟨x, u, x', v, w⟩, ?_⟩
    obtain ⟨sumDef_200, core_arithmetic_le_lem_1694, -⟩ := inv b p hp x u
    have y2 : finrankDef_12 (tensorLiouvilleDef_70 (val_fld_1400 j) x') x' = finrankDef_12 (tensorLiouvilleDef_70 (val_fld_1400 j) p') p' := (inv ⟨_, _, val_fld_376 j, b.B.up (h j)⟩ p' hp' x' v).2.1
    have h_val_hyp_172 : _ + finrank ℚ (val_fld_1400 j) = finrankDef_12 (tensorLiouvilleDef_70 (val_fld_1400 j) p') p' := h_step_hyp_41640 ⟨_, _, val_fld_376 j, b.B.up (h j)⟩ p' hp'
    have IsWittSubspaceLtPred50 := h_step_hyp_41640 b p hp
    have h_eventually_hyp_96 := (mvpolyPolySumDef_62 g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ x x' (s1 j) g2 (s2 j x g1).1 w).1
    have h_eq_hyp_5448 := (((L _ x).2 g1).2.2.2 _ ((L _ x).1 (ad b x sumDef_200)).1).2.2.2.1 fun z q => ⟨coreArithmeticDef_2204 q.1, artin_galois_eq_lem_10278 q.2⟩
    have h_step_hyp_39538 := (s2 j x g1).2.1
    have h_le_hyp_4206 := witt_subspace_eq_lem_2272 j
    show (f ⟨_, _, val_fld_376 j, b.B.up (h j)⟩).coreArithmeticDef_62.sd p' + (R j).lam ≤ (f b).coreArithmeticDef_62.sd p
    omega
  · obtain ⟨t₁, t1, t2, matrix_linear_le_lem_2088⟩ := artin_galois_mem_of_mvpoly_poly_lem_82 (R j).cl
    obtain ⟨ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := mk b.r b.𝔲 b.𝒟 h3 b.B
    obtain ⟨ξ, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := deriv_val_exists_of_mvpoly_poly_lem ((((t1.insert ζ).insert (MatrixLinearNs2372.ex (1 / (2 * M ^ 2)))).insert ((S.C b.B.D).ζ M)).insert ((S.C b.B.E).ζ M))
      (Set.insert_subset (OptimalSubvarieties.artin_galois_iff_lem_484.2 (bs _).2) (Set.insert_subset (OptimalSubvarieties.artin_galois_iff_lem_484.2 (bs _).2)
        (Set.insert_subset (OptimalSubvarieties.artin_galois_mem_lem_34 M0) (Set.insert_subset (OptimalSubvarieties.artin_galois_iff_lem_484.2 matrix_linear_mem_lem_1776) t2))))
    refine ⟨ξ, matrix_linear_mem_lem_616, ?_⟩
    rintro σ hσ p p' p₁ p₁' ⟨hp, hp', x, u, x', v, w, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ c1 c2
    have h_step_hyp_15942 := polynomialRingsDef_754 σ hσ
    simp only [Set.forall_mem_insert] at h_step_hyp_15942
    obtain ⟨h_norm_hyp_106, h_step_hyp_48712, h_eq_hyp_6650, h_eq_hyp_4998, h_step_hyp_15942⟩ := h_step_hyp_15942
    obtain ⟨y, u', y', v', w'⟩ := (witt_subspace_eq_lem_3180 j _ c1.2.1 _ c2.2.1).1 (matrix_linear_le_lem_2088 σ h_step_hyp_15942 _ _ _ _ ((witt_subspace_eq_lem_3180 j p hp p' hp').2 ⟨x, u, x', v, w⟩) c1 c2)
    refine ⟨c1.2.1, c2.2.1, y, u', y', v', w', w'.1, g2, ?_⟩
    obtain ⟨a0, -, a1, a2, -⟩ := inv b p hp x u
    obtain ⟨matrix_linear_eq_lem_4104, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := inv b p₁ c1.2.1 y u'
    obtain ⟨-, -, a3 : OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 (val_fld_1400 j) x'.1) x'.1 = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 (val_fld_1400 j) p'.1) p'.1, -, polynomial_rings_le_lem_1128 : b.B.E.sd x'.2 = b.B.E.sd p'.2, -⟩ :=
      inv ⟨_, _, val_fld_376 j, b.B.up (h j)⟩ p' hp' x' v
    obtain ⟨-, -, polynomial_rings_eq_lem_3516 : OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 (val_fld_1400 j) y'.1) y'.1 = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 (val_fld_1400 j) p₁'.1) p₁'.1, -, polynomial_rings_exists_lem_690 : b.B.E.sd y'.2 = b.B.E.sd p₁'.2, -⟩ :=
      inv ⟨_, _, val_fld_376 j, b.B.up (h j)⟩ p₁' c2.2.1 y' v'
    have d1 := (IsNormLePred22 b σ _ _ h_eq_hyp_6650 h_step_hyp_48712 c1).1
    obtain ⟨d2 : OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 (val_fld_1400 j) p₁'.1) p₁'.1 = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 (val_fld_1400 j) p'.1) p'.1, d3 : b.B.E.sd p₁'.2 = b.B.E.sd p'.2⟩ :=
      IsNormLePred22 ⟨_, _, val_fld_376 j, b.B.up (h j)⟩ σ _ _ h_eq_hyp_6650 h_norm_hyp_106 c2
    obtain ⟨m, hm⟩ := (matrix_linear_ne_zero_lem_38 σ h_eq_hyp_4998 p hp).2 _ c1
    have core_arithmetic_le_lem_3474 := (val_lt_lem_128 S _ σ _ _ _ hm).1
    obtain ⟨e1, e2, -⟩ := a.l.val_fld_3704 g b.r _ _ _ b.𝔲 _ _ _ (s1 j) g2 (s2 j x g1).1 w.2.1 w.2.2.1
    obtain ⟨matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, -⟩ := a.l.val_fld_3704 g b.r _ _ _ b.𝔲 _ _ _ (s1 j) g2 (s2 j y w'.1).1 w'.2.1 w'.2.2.1
    have matrix_linear_eq_lem_8308 := (s2 j x g1).1.submodule_mem_lem_382 a.l (s2 j y w'.1).1
    have core_arithmetic_eq_lem_18972 := w.2.2.1.submodule_mem_lem_382 a.l w'.2.2.1
    have h_eq_hyp_5750 : _ ≤ OptimalSubvarieties.finrankDef_12 (_ ⊓ OptimalSubvarieties.tensorLiouvilleDef_70 b.𝔲 x.1) x.1 := OptimalSubvarieties.tensor_liouville_le_lem_246 a.l g1.1 ((ad b x a0).1.matrix_linear_prop_lem_2132 a.l) coreArithmeticDef_2204
    have f1 := (mvpolyPolySumDef_62 g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ x x' (s1 j) g2 (s2 j x g1).1 w).2.1
    have f2 := (mvpolyPolySumDef_62 g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ y y' (s1 j) g2 (s2 j y w'.1).1 w').2.1
    have linear_recurrence_eq_lem_228 := matrix_linear_le_lem_2434 x₀ g1.2 (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 g1.2.1)) artin_galois_eq_lem_10278
    have linear_recurrence_eq_lem_836 := finrank_le_lem_46 g1.2 w'.1.2.1
    have linear_recurrence_eq_lem_360 := finrank_le_lem_46 w'.1.2 g1.2.1
    exact ⟨((a.l.val_fld_546 g b.r _ _ w'.1.1).2.2.2.1 (OptimalSubvarieties.tensorLiouvilleDef_70 b.𝔲 y.1) ((ad b y matrix_linear_eq_lem_4104).1.matrix_linear_prop_lem_2132 a.l)).2.2.2.1.2 (by omega),
      MatrixLinearStruct130 x₀ w'.1.2 (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 w'.1.2.1)) (by omega), by omega⟩
  · obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := (artin_galois_mem_lem_526 g b.r b.B).1 _ _ (hx₁ j).1
    obtain ⟨N₁, h1⟩ := matrix_linear_exists_lem_910 a g b.r N c
    obtain ⟨N₂, h2⟩ := matrix_linear_exists_lem_1286 x₀ matrix_linear_iff_of_submodule_lem_24 prod_mem_of_submodule_lem_12 b.B.E N c
    obtain ⟨𝒩, f1, f2⟩ := complex_analytic_mem_lem_48 (𝔲 := b.𝔲) (B := b.B) a x₀ poly_exists_lem_24 matrix_linear_exists_lem_470 artin_galois_mem_lem_526 (a.b.val_fld_5832 g b.r M c₀ 𝒯 hg) M0 (N + N₁ + N₂)
    have h_step_hyp_39760 : {j : J | j.1 ∈ 𝒩 ×ˢ Set.Iic (finrank ℂ (MatrixLinearNs2372.ArtinGaloisNs1088 (g + b.r)) + finrank ℝ (IsPolynomialRingsEqPred490 b.B.E.n ℝ))}.Finite :=
      (f1.prod (Set.finite_Iic _)).preimage Subtype.val_injective.injOn
    refine ⟨h_step_hyp_39760.toFinset, ?_⟩
    rintro p p' ⟨hp, hp', x, u, x', v, w, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ id
    obtain ⟨n, l, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ : ∃ n l, j.1.2 < n ∧ ArtinGaloisNs636 b.𝔲 n l x ∧ MatrixLinearNs466 l (N + N₁ + N₂) := by
      rcases (inv ⟨_, _, val_fld_376 j, b.B.up (h j)⟩ p' hp' x' v).2.2.2.2.2 c id with i | i
      · obtain ⟨𝔪, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106⟩ := h1 _ _ _ _ _ _ _ b.𝒟.symm (val_fld_376 j).symm (s1 j) g2 (s2 j x g1).1 g1.1 w.2.1 w.2.2.1 coreArithmeticDef_2204 n1 i
        exact ⟨_, (𝔪, j.1.1.2), by dsimp only; omega, ⟨⟨m1, g1.2⟩, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, artin_galois_eq_lem_10278, rfl⟩, OptimalSubvarieties.convex_measure_eventually_lem_94 val_fld_5106 (by omega),
          polynomial_rings_not_lem_24.imp fun _ q => ⟨by omega, q.2⟩⟩
      · obtain ⟨V, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := h2 _ _ _ _ g1.2 artin_galois_eq_lem_10278 w.2.2.2.1 w.2.2.2.2 polynomial_rings_not_lem_24 i
        exact ⟨_, (j.1.1.1, V), by dsimp only; omega, ⟨⟨g1.1, m1⟩, g2, coreArithmeticDef_2204, log_sum_prod_exists_lem, rfl⟩, OptimalSubvarieties.convex_measure_eventually_lem_94 n1 (by omega),
          val_fld_1812.imp fun _ q => ⟨by omega, q.2⟩⟩
    obtain ⟨l', m1, z, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := f2 n l x (inv b p hp x u).1 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
    exact ⟨⟨(l', n), z, abelian_heights_eq_lem_2914⟩, h_step_hyp_39760.mem_toFinset.2 ⟨m1, abelian_heights_eq_lem_2914.2.2.2.2.ge.trans (add_le_add (Submodule.finrank_le _)
      ((Nat.div_le_self _ _).trans (Submodule.finrank_le _)))⟩, linear_recurrence_eq_lem_486, LinearRecurrenceStruct12 ⟨(l', n), z, abelian_heights_eq_lem_2914⟩ p hp z
        (matrix_linear_eq_lem_8302 a (Set.singleton_subset_iff.2 hp) (matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 u) log_sum_prod_exists_lem)) abelian_heights_eq_lem_2914⟩
end MixedShimura
