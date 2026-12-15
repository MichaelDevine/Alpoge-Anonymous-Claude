import Proofs.MatrixLinear.MixedShimuraMatrixLinearMem
import Proofs.CoreArithmetic.MixedShimuraAbs2
import Proofs.MatrixLinear.LMatrixLinearEq
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearMatrix

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura PureShimura.L MixedShimura.L CoreArithmeticNs3622 MatrixLinearNs2372.F Module Matrix Metric Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open OptimalSubvarieties (ConvexMeasureNs412.mono ConvexMeasureNs412.core_arithmetic_eq_lem_264)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}

theorem abs_exists_lem_138 (a : CoreArithmeticStruct268) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) x ↔ z.1 ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  have nu := (((a.l.val_fld_3830 g r).2.2 _ h.1).2.2.2.2.2 𝔲 IsMatrixSumEqPred2).2.1
  have matrix_linear_eq_lem_4104 : matrix_det_eq_lem B (OptimalSubvarieties.subsetEqualIndicator g 𝔲) ≤ ⊥ := fun c hc => B.sum_prod_eq_lem_184.1 (((LieSubalgebra.mem_bot _).1
    (matrix_linear_le_lem_1710 a (matrix_linear_le_lem_2196 ((matrix_linear_le_lem_330 a nu.2.1).1.trans schemes_curves_eq_lem_1568.le) hc))).trans (map_zero _).symm)
  have matrix_linear_eq_lem_9940 := sub_eq_zero.1 (submodule_eq_zero_lem_6.le (matrix_linear_iff_lem_238.2 matrix_linear_eq_lem_4104 ((matrix_linear_mem_lem_70 (B := B) a convex_measure_eq_lem_2560 nu).2.2 _ w).2))
  refine ⟨fun u => funext fun i => ?_, fun e => ?_⟩
  · exact (matrix_linear_exists_lem_1056 i).symm.trans ((congrFun (sub_eq_zero.1 (submodule_eq_zero_lem_6.le u.2)) _).trans (matrix_linear_exists_lem_1056 i))
  · rw [show B.IsMatrixLinearLePred z = B.IsMatrixLinearLePred x from congrArg₂ (MatrixLinearNs806.card_abs_prod_le_lem B.e) matrix_linear_eq_lem_9940 e]; exact ⟨matrix_linear_mem_lem_328 h, by simp⟩
theorem submodule_le_lem_46 (a : CoreArithmeticStruct268) (𝔩 : MatrixLinearNs2372.Lie (g + r)) : OptimalSubvarieties.subsetEqualIndicator g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, u, rfl⟩
  rw [show S = 0 from u]; simp)
theorem polynomial_rings_mem_lem_68 (a : CoreArithmeticStruct268) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12) (al : IsMatrixLinearEqPred1630) : IsWittSubspaceDvdPred fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, ArtinGaloisNs1668 l x →
    Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) ∧ dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) = finrankDef_12 l x := fun g =>
  ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_23704 g) (al g)) (a.b.val_fld_5882 g)) fun M _ ⟨⟨core_arithmetic_eq_lem_23704, al⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b l x n => by
    obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
    have e : Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) = Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) := funext fun W => propext
      ((((core_arithmetic_eq_lem_23704 r _ 𝒟 h3 B κ θ 𝒯 b).2.1 ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => by
        have hp := OptimalSubvarieties.N.artin_galois_subset_lem_16 c u
        obtain ⟨v1, v2⟩ := (abs_exists_lem_138 a convex_measure_eq_lem_2560 𝒟.symm hp).1 v
        obtain ⟨S, s1, s2⟩ := (((a.l.val_fld_3830 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
        have : S = 0 := by simpa [OptimalSubvarieties.submoduleMatrixSubmoduleDef] using s1
        rwa [show z = p from Prod.ext (by rw [s2, this]; simp [OptimalSubvarieties.IsMatrixCoeffMatrixEqZeroPred]) v2]))
    have e1 : Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) = Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) := by unfold MatrixLinearNs2372.F.Subvariety; rw [e]
    have e2 : dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) = dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) := by unfold MatrixLinearNs2372.F.dim MatrixLinearNs2372.F.chains_2; rw [e1]
    simpa only [e1, e2, finrank_bot, add_zero] using al r _ 𝒟 h3 B κ θ 𝒯 b l x n (submodule_le_lem_46 a _)
open MvPolynomial in
theorem mvpoly_poly_coeff_eq_zero_lem_46 (G : OptimalSubvarieties.PolynomialRingsStruct232) (k : OptimalSubvarieties.CoreArithmeticStruct312) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯} (m : ArtinGaloisNs80 X θ 𝒯) :
    ∃ t : Finset ℂ, ∀ K : Subfield ℂ, IsAlgClosed K → ↑t ⊆ (K : Set ℂ) → ∀ p ∈ X, Subvariety X (polynomial_rings_iff_lem_218 θ) (core_arithmetic_eq_lem_236 X θ K p) ∧
      dim X (polynomial_rings_iff_lem_218 θ) (core_arithmetic_eq_lem_236 X θ K p) = OptimalSubvarieties.artinGaloisDef_56 K (θ p) := by
  classical
  choose s hs using fun c => IsNoetherian.noetherian (mvpolyPolyIdealDef_66 θ c X)
  refine ⟨Finset.univ.biUnion fun c => (s c).biUnion fun P => P.support.image fun j => P.coeff j, fun K hK ht p hp => ?_⟩
  have n := m.ne p hp
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := G.f.val_fld_530 κ K (linear_recurrence_le_lem θ c p)
  have ev : ∀ j (F : MvPolynomial κ ℂ), F.IsHomogeneous j → (eval (linear_recurrence_le_lem θ c p) F = 0 ↔ eval (θ p) F = 0) := fun j F h => by
    rw [OptimalSubvarieties.convex_measure_prop_of_zmod_lem_308, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 h, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc))]
  have e : IsAbsMvpolyPolyEqZeroPred X θ (IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c p)) = core_arithmetic_eq_lem_236 X θ K p := Set.ext fun τ => and_congr_right fun _ =>
    ⟨fun h => by rintro _ ⟨j, F, a, b, rfl⟩ z; exact h F (Ideal.subset_span ⟨b, (ev j F a).2 z⟩) j a, fun h Q a j b =>
      Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) (fun F u => h _ ⟨j, F, u.1, u.2.1, rfl⟩ ((ev j F u.1).1 u.2.2)) (map_zero _)
        (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [smul_eval, a, mul_zero]) (p2 Q a j b)⟩
  obtain ⟨T, t1, t2⟩ := m.polynomial_rings_prop_of_mvpoly_poly_lem_412 p hp
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (((G.f.val_fld_1576 _ _ X θ 𝒯 m).2 c).2 (IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c p)) ((hs c).ge.trans (Submodule.span_mono fun P u =>
    ⟨fun j => (em (P.coeff j = 0)).elim (fun z => z ▸ K.zero_mem) fun z => ht (by
        simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image]
        exact ⟨c, by simp, P, u, j, mem_support_iff.2 z, rfl⟩),
      (hs c).le (Submodule.subset_span u) _ ⟨p, ⟨hp, hc⟩, rfl⟩⟩))).2 (p1 hK) ⟨T, t1, fun u => by
    have : eval (linear_recurrence_le_lem θ c p) (∏ i ∈ T, MvPolynomial.X i) = 0 :=
      (show IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c p) ≤ RingHom.ker (eval _) from Ideal.span_le.2 fun P h => h.2) u
    simp only [map_prod, eval_X, linear_recurrence_le_lem] at this
    exact Finset.prod_ne_zero_iff.2 (fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 t2 i hi) hc) this⟩
  rw [e] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  refine ⟨witt_subspace_eq_lem_336, eq_of_forall_le_iff fun j => ?_⟩
  rw [(G.f.val_fld_4112 _ _ X θ 𝒯 m).2 _ c witt_subspace_eq_lem_336 ⟨p, OptimalSubvarieties.artin_galois_mem_lem_1320 _ _ hp, hc⟩, core_arithmetic_exists_lem_182, (G.f.val_fld_2068 _ _ (p1 hK)).1, (k.hRK _ _ K _ _ n n).1 c hc]
  exact exists_congr fun i => core_arithmetic_ne_zero_lem_70 j i

theorem core_arithmetic_prop_lem_1042 (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (mvpolyPolyDef_182 : IsArtinGaloisIffPred40) : IsPolynomialRingsEqPred1378 := by
  classical
  intro poly_exists_lem_24 l1 core_arithmetic_le_lem_1308 core_arithmetic_eq_lem_23704 al polynomial_rings_lt_lem_158 ge g
  refine ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_23704 g) (al g)) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (polynomial_rings_lt_lem_158 g) (ge g))) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (mvpolyPolyDef_182 g) (polynomial_rings_mem_lem_68 a convex_measure_eq_lem_2560 core_arithmetic_eq_lem_23704 al g))) ?_
  rintro M M0 ⟨⟨⟨core_arithmetic_eq_lem_23704, al⟩, polynomial_rings_lt_lem_158, ge⟩, mvpolyPolyDef_182, a0⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV
  obtain ⟨⟨h_step_hyp_48706, m₀⟩, core_arithmetic_eq_lem_23704, -⟩ := core_arithmetic_eq_lem_23704 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  obtain ⟨⟨h_step_hyp_5426, m₁⟩, sep⟩ := mvpolyPolyDef_182 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have n₀ := (a.G.f.val_fld_4112 _ _ _ _ _ m₀).1
  have n₁ := (a.G.f.val_fld_4112 _ _ _ _ _ m₁).1
  obtain ⟨-, cp, h_step_hyp_26228, h_step_hyp_21646, -⟩ := a.G.f.val_fld_2810 _ _ _ n₀
  obtain ⟨int, -, -, h_step_hyp_46912, st⟩ := a.G.f.val_fld_2810 _ _ _ n₁
  obtain ⟨t₀, g₀⟩ := mvpoly_poly_coeff_eq_zero_lem_46 a.G a.k m₀
  obtain ⟨t₁, g₁⟩ := mvpoly_poly_coeff_eq_zero_lem_46 a.G a.k m₁
  have fd : ∀ Y, Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) Y → ∃ K : Subfield ℂ, (K : Set ℂ).Countable ∧ Closed2 (B.X r) (IsMvpolyPolyCoeffExistsPred32 (artin_galois_exists_lem_240 𝒟.θ θ) K) Y ∧
      IsAlgClosed K ∧ ↑t₀ ⊆ (K : Set ℂ) ∧ ↑t₁ ⊆ (K : Set ℂ) := fun Y h => by
    obtain ⟨s, c⟩ := ((a.G.f.val_fld_1230 _ _ _ _).1 Y h).1
    obtain ⟨_, _, K, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -, -, core_arithmetic_le_of_matrix_zmod_lem⟩ := OptimalSubvarieties.tensor_liouville_exists_lem_94 (s ∪ (t₀ ∪ t₁))
    simp only [Finset.coe_union, Set.union_subset_iff] at core_arithmetic_le_of_matrix_zmod_lem
    exact ⟨K, Set.countable_coe_iff.1 linear_recurrence_eq_lem_320, OptimalSubvarieties.polynomial_rings_prop_lem_1004 (Subfield.closure_le.2 core_arithmetic_le_of_matrix_zmod_lem.1) c, linear_recurrence_eq_lem_500, core_arithmetic_le_of_matrix_zmod_lem.2⟩
  have du : ∀ W Y, Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) W → Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) Y → W ⊆ Y → ∃ W',
      Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) W' ∧ W ⊆ W' ∧ W' ⊆ Y ∧
        dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) W ≤ dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) W' + finrank ℚ 𝔲 := fun W Y w y s => by
    obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := fd Y y
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (a.G.f.val_fld_3504 _ _ _ _ _ m₀).1 W K w linear_recurrence_eq_lem_486
    have hq := (core_arithmetic_exists_lem_182 witt_subspace_eq_lem_336).1
    refine ⟨_, (g₁ K linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_372 q hq).1, core_arithmetic_exists_lem_182.trans (OptimalSubvarieties.abs_eq_lem_836 (((core_arithmetic_eq_lem_23704 K).1 _).1 (OptimalSubvarieties.core_arithmetic_mem_lem_608 _ _ _ q)).1 (OptimalSubvarieties.artin_galois_mem_lem_1320 _ _ hq)), OptimalSubvarieties.abs_eq_lem_836 linear_recurrence_eq_lem_500 (s witt_subspace_eq_lem_336), ?_⟩
    rw [(g₁ K linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_372 q hq).2]
    exact ((h_step_hyp_21646 _ _ core_arithmetic_exists_lem_182).trans (g₀ K linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 q hq).2.le).trans ((core_arithmetic_eq_lem_23704 K).2 q hq).2.1
  have eq₁ : ∀ W W', Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) W → Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) W' → W ⊆ W' →
      dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) W' ≤ dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) W → W = W' := fun W W' u v s d =>
    by_contra fun ne => absurd ((st W u).2 W' v (s.ssubset_of_ne ne)) (not_lt.2 d)
  obtain ⟨c1, c2⟩ := cp V (((core_arithmetic_eq_lem_23704 ⊤).1 V).1 hV.1).1
  choose! 𝒰 u1 core_arithmetic_eq_lem_20322 using ge r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine ⟨_, c1.biUnion fun Y y => u1 Y y.1.1, fun W w => ?_⟩
  obtain ⟨Z₀, z₀⟩ := (polynomial_rings_lt_lem_158 r 𝔲 𝒟 h3 B κ θ 𝒯 b).1.2 W w.1
  have d₀ := artin_galois_eq_of_abs_lem_16 a.G.f.val_fld_2810 n₁ z₀
  obtain ⟨⟨l₀, y₀, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, rfl⟩, matrix_linear_mem_lem_616⟩ := z₀.1
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := fd W w.1.1
  obtain ⟨p, p1, p2⟩ := (a.G.f.val_fld_3504 _ _ _ _ _ m₁).1 W K w.1 linear_recurrence_eq_lem_486
  have hp := (p2 p1).1
  have nu := fun x h => ((l1 g r B).1 𝔲 𝒟.symm x h).2.1
  obtain ⟨p', matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := (a.G.f.val_fld_3504 _ _ _ _ _ m₀).1 _ K (a0 _ p (nu p hp)).1 linear_recurrence_eq_lem_486
  have hp' := (polynomial_rings_le_lem_1078 matrix_linear_le_lem_2040).1
  have par := (sep p hp p' hp').2 matrix_linear_le_lem_2040
  have core_arithmetic_le_lem_1400 : submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) p' ⊆ core_arithmetic_eq_lem_236 (B.X r) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) K p' := fun z u => polynomial_rings_le_lem_1078 (by
    have hz := (((l1 g r B).2 _ _).2 (nu p' hp')).2.1 u
    obtain ⟨s, s0, e⟩ := par
    obtain ⟨s', h_step_hyp_57694, e'⟩ := (sep p' hp' z hz).2 (artin_galois_mem_lem_1248 u)
    exact (sep p hp z hz).1 ⟨s' * s, mul_ne_zero h_step_hyp_57694 s0, by rw [e', e, mul_smul]⟩)
  obtain ⟨s₀, e₀⟩ := g₀ K linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 p' hp'
  have e₁ := ((core_arithmetic_eq_lem_23704 K).2 p' hp').2.2 core_arithmetic_le_lem_1400
  have e₂ := (h_step_hyp_46912 _ _ (p2.trans (OptimalSubvarieties.artin_galois_eq_lem_7520 K par).ge)).trans (g₁ K linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_372 p' hp').2.le
  have IsPolynomialRingsLtPred158 := OptimalSubvarieties.abs_eq_lem_836 (((core_arithmetic_eq_lem_23704 K).1 W).1 linear_recurrence_eq_lem_500).1 (OptimalSubvarieties.N.witt_subspace_mem_lem_272 linear_recurrence_eq_lem_500 p1 hp' par)
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2⟩ := (h_step_hyp_26228 _ c1 fun Y y => y.1.1.1).2 _ s₀ ((IsPolynomialRingsLtPred158.trans w.2.1).trans c2.le)
  obtain ⟨W₁, v1, v2, v3⟩ := matrix_linear_exists_lem_1428 a.G.f.val_fld_2810 n₀ (CoreArithmeticNs3754 M ⊥) s₀ y2
  obtain ⟨l, m, x, n, le⟩ := core_arithmetic_eq_lem_20322 Y core_arithmetic_le_lem_1694.1.1 W₁ v2
  have d₁ := artin_galois_eq_of_abs_lem_16 a.G.f.val_fld_2810 n₀ le
  have d₂ := artin_galois_le_lem_576 (X := B.X r) (𝓕 := polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (PolynomialRingsNs272 := CoreArithmeticNs3754 M ⊥) ⟨l₀, y₀, matrix_linear_mem_lem_1776, submodule_le_lem_46 a _, rfl⟩ (IsPolynomialRingsLtPred158.trans matrix_linear_mem_lem_616)
  have ul : OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1 := by
    obtain ⟨⟨Ω, Φ, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, -⟩, -⟩ := sqrtNormIntegralDef g r B _ p' (nu p' hp')
    obtain ⟨_, ⟨⟨γ, δ⟩, ⟨i, d⟩, rfl⟩, h⟩ := core_arithmetic_le_lem_1308 g r B _ Ω Φ ((fun q : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n => matrix_linear_eq_lem_120 q.1 q.2 '' submoduleAbsDef l x) ''
      {q | OptimalSubvarieties.MatrixLinearNs1276 q.1 ∧ q.2 ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3}) f1 (f2.isConnected ⟨0, linear_recurrence_eq_lem_228⟩) linear_recurrence_iff_lem_14 (linear_recurrence_eq_lem_360.le.trans (((l1 g r B).2 _ _).2 (nu p' hp')).2.1)
      ((Set.to_countable _).image _) (by
        rintro _ ⟨⟨γ, δ⟩, ⟨i, d⟩, rfl⟩
        obtain ⟨η, -, -, -, t⟩ := (poly_exists_lem_24 g r B).1 γ i δ d
        obtain ⟨l', -, -, -, t⟩ := t l
        exact ⟨l', _, (t x n).1, (t x n).2.2.1⟩)
      ⟨0, linear_recurrence_eq_lem_228, (f1.eventually_mem linear_recurrence_eq_lem_228).mono fun w hw => by
        obtain ⟨γ, i, δ, d, z, q, e⟩ := le.1.2 (v1 (core_arithmetic_le_lem_1400 (linear_recurrence_eq_lem_360.le ⟨w, hw, rfl⟩)))
        exact ⟨_, ⟨(γ, δ), ⟨OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l i, core_arithmetic_le_lem_6248 x₀.lv _ h3 d⟩, rfl⟩, z, q, e.symm⟩⟩
    obtain ⟨η, -, -, -, t⟩ := (poly_exists_lem_24 g r B).1 γ i δ d
    obtain ⟨l', c, -, -, t⟩ := t l
    have h' := (linear_recurrence_eq_lem_360.ge.trans h).trans (t x n).2.2.1.le
    obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := (a.l.val_fld_546 g r _ _ (t x n).1.1).2.1 p'.1 (h' (((l1 g r B).2 _ _).2 (nu p' hp')).1).1
    have ev := (matrix_linear_iff_lem_1116 a (nu p' hp').1 mvpolyPolyDef_950).1 fun T u => core_arithmetic_eq_lem_9840.ge (h' (a := (T, p'.2)) ((abs_exists_lem_138 a convex_measure_eq_lem_2560 𝒟.symm hp').2 ⟨u, rfl⟩)).1
    refine (OptimalSubvarieties.matrix_linear_dvd_lem_14 a.G a.l (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l i) (OptimalSubvarieties.artin_galois_eq_lem_822 γ c)).2.1 𝔲 fun A hA => ?_
    obtain ⟨S, s1, rfl⟩ := ((a.l.val_fld_388 g r).2.2.1 𝔲 A).1 hA
    exact (a.l.val_fld_546 g r _ _ mvpolyPolyDef_950).2.2.2.2 S (ev (OptimalSubvarieties.N.matrix_linear_le_lem_464 a.l 𝒟.symm hp'.1
      ⟨OptimalSubvarieties.matrixMatrixDef_14 (OptimalSubvarieties.submoduleMatrixMatrixDef_2 S), Submodule.subset_span ⟨S, s1, by ext; simp [OptimalSubvarieties.matrixMatrixDef_14, OptimalSubvarieties.submoduleMatrixMatrixDef_2]⟩, rfl⟩))
  obtain ⟨W', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := du W₁ _ v2.1 (int _ _ hV.1 (al l x n ul).1.1) (Set.subset_inter (v2.2.1.trans core_arithmetic_le_lem_1694.1.2) le.1.2)
  obtain ⟨W'', core_arithmetic_le_lem_4402, -, val_fld_2500, val_fld_2352⟩ := du _ _ s₀ (int _ _ w.1.1 mvpoly_poly_eq_lem_1986.1) (Set.subset_inter IsPolynomialRingsLtPred158 (v1.trans polynomial_rings_eq_lem_4406))
  have h_eq_hyp_6982 : W ⊆ W' := (eq₁ _ _ core_arithmetic_le_lem_4402 w.1 (val_fld_2500.trans Set.inter_subset_left) (by omega)).ge.trans (val_fld_2500.trans Set.inter_subset_right)
  have d₃ := artin_galois_le_lem_576 (X := B.X r) (𝓕 := polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) (PolynomialRingsNs272 := CoreArithmeticNs3754 M 𝔲) ⟨l, x, n, ul, rfl⟩ (polynomial_rings_eq_lem_3516.trans Set.inter_subset_right)
  have f1 := (al l x n ul).2
  have f2 := (al l₀ y₀ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38).2
  have linear_recurrence_eq_lem_228 := (a0 l x n).2
  have linear_recurrence_eq_lem_836 := (a0 l₀ y₀ matrix_linear_mem_lem_1776).2
  have linear_recurrence_eq_lem_360 := (d₁.ge.trans v3).trans d₂
  obtain rfl : W = W' := by_contra fun ne => by
    have := (d₀.ge.trans_lt (w.2.2 W' mvpoly_poly_eq_lem_1986 (h_eq_hyp_6982.ssubset_of_ne ne) (polynomial_rings_eq_lem_3516.trans Set.inter_subset_left))).trans_le d₃
    omega
  refine ⟨l, Set.mem_biUnion core_arithmetic_le_lem_1694 m, x, n, ul, ?_⟩
  rw [← eq₁ _ _ (al l₀ y₀ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38).1 (al l x n ul).1 (z₀.2 ⟨⟨l, x, n, ul, rfl⟩, polynomial_rings_eq_lem_3516.trans Set.inter_subset_right⟩) (by omega)]
  exact z₀
end MixedShimura
