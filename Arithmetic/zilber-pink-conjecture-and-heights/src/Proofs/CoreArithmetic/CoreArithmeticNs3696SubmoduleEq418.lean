import Proofs.ArtinGalois.CoreArithmeticNs3696MvpolyPolyIff
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002

set_option autoImplicit false
noncomputable section
namespace MixedShimura.CoreArithmeticNs3696
open PureShimura CoreArithmeticNs3622 Matrix
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {V W : Set (B.P r)} {l l' : B.L r} {p q : B.P r}

theorem submodule_eq_lem_418 (a : CoreArithmeticStruct268) {γ γ' : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)} (h : OptimalSubvarieties.MatrixLinearNs1276 γ) (h' : OptimalSubvarieties.MatrixLinearNs1276 γ') (δ δ' : matrixLinearDef_768 B.D.n) (hp : p ∈ B.X r) :
    matrix_linear_eq_lem_120 γ' δ' (matrix_linear_eq_lem_120 γ δ p) = matrix_linear_eq_lem_120 (γ' * γ) (δ' * δ) p := Prod.ext (OptimalSubvarieties.core_arithmetic_eq_lem_24950 a.G a.l h h' hp.1).symm (WittSubspaceNs26.core_arithmetic_eq_lem_24950 _ _ _).symm
theorem artin_galois_mem_lem_1248 (h : p ∈ W) : p ∈ CoreArithmeticNs3622.abelian_heights_le_lem_94 M W :=
  ⟨1, one_mem _, 1, one_mem _, p, h, Prod.ext (OptimalSubvarieties.core_arithmetic_eq_lem_248 _).symm (WittSubspaceNs26.core_arithmetic_eq_lem_248 _).symm⟩
theorem matrix_linear_eq_lem_8302 (a : CoreArithmeticStruct268) (h : W ⊆ B.X r) (s : V ⊆ CoreArithmeticNs3622.abelian_heights_le_lem_94 M W) : CoreArithmeticNs3622.abelian_heights_le_lem_94 M V ⊆ CoreArithmeticNs3622.abelian_heights_le_lem_94 M W := by
  rintro _ ⟨γ, u, δ, v, z, c, rfl⟩
  obtain ⟨γ', u', δ', v', z, d, rfl⟩ := s c
  exact ⟨γ * γ', mul_mem u u', δ * δ', mul_mem v v', z, d, submodule_eq_lem_418 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u') (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u) _ _ (h d)⟩
theorem polynomial_rings_eq_lem_3604 (a : CoreArithmeticStruct268) (h : W ⊆ B.X r) {γ δ} (u : γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (v : δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M) :
    CoreArithmeticNs3622.abelian_heights_le_lem_94 M (matrix_linear_eq_lem_120 γ δ '' W) = CoreArithmeticNs3622.abelian_heights_le_lem_94 M W := by
  refine (matrix_linear_eq_lem_8302 a h ?_).antisymm ?_
  · rintro _ ⟨z, c, rfl⟩
    exact ⟨γ, u, δ, v, z, c, rfl⟩
  · rintro _ ⟨γ', u', δ', v', z, c, rfl⟩
    have w := mul_mem u' (inv_mem u)
    refine ⟨_, w, _, mul_mem v' (inv_mem v), _, ⟨z, c, rfl⟩,
      .symm ((submodule_eq_lem_418 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u) (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l w) _ _ (h c)).trans ?_)⟩
    rw [inv_mul_cancel_right, inv_mul_cancel_right]; rfl
theorem submodule_exists_lem_20 (h : l ≤ l') (p : B.P r) : submoduleAbsDef l p ⊆ submoduleAbsDef l' p := fun _ u => ⟨OptimalSubvarieties.submodule_exists_lem_20 h.1 _ u.1, u.2.1, WittSubspaceNs26.submodule_iff_lem_134 h.2 u.2.2⟩
theorem core_arithmetic_exists_lem_986 (a : CoreArithmeticStruct268) (t : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (abelian_heights_eq_lem_2914 : 3 ∣ M) (h : ConvexMeasureNs1540 l q) (u : p ∈ CoreArithmeticNs3622.abelian_heights_le_lem_94 M (submoduleAbsDef l q)) :
    ∃ l', (ConvexMeasureNs1540 l' p ∧ submoduleAbsDef l' p ⊆ CoreArithmeticNs3622.abelian_heights_le_lem_94 M (submoduleAbsDef l q)) ∧ ∀ 𝔲, OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1 → OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l'.1 := by
  obtain ⟨γ, g1, δ, g2, z, hz, rfl⟩ := u
  obtain ⟨η, -, -, -, t2⟩ := (t g r B).1 γ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l g1) δ (MatrixLinearNs806.core_arithmetic_le_lem_6248 abelian_heights_eq_lem_2914 g2)
  obtain ⟨l', val_lt_lem_128, -, -, matrix_linear_le_lem_2088⟩ := t2 l
  obtain ⟨n, k⟩ := ((l1 g r B).2 l q).1 h
  obtain ⟨n', e, -⟩ := (((l1 g r B).2 l q).2 n).2.2.1 z hz
  obtain ⟨-, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, -⟩ := matrix_linear_le_lem_2088 z n'
  refine ⟨l', ⟨matrix_linear_lt_lem_352 ((k z).1 hz), matrix_linear_eq_lem_12402.ge.trans ?_⟩, (OptimalSubvarieties.matrix_linear_dvd_lem_14 a.G a.l (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l g1) val_lt_lem_128).2.1⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨γ, g1, δ, g2, w, e.le hw, rfl⟩

theorem core_arithmetic_eq_lem_15400 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) : IsMatrixLinearEqPred2018 := by
  intro val_lt_lem_128 t matrix_linear_exists_lem_470 l1 _ _ fx _ _ al matrixLinearDef_1608 cm S mk g
  refine OptimalSubvarieties.ConvexMeasureNs412.mono (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 g) (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (al g) (mk g))) ?_
  rintro M M0 ⟨⟨c, 𝒯, hg⟩, al, mk⟩ r 𝔲 𝒟 abelian_heights_eq_lem_2914 B
  obtain ⟨poly_prop_of_coeff_lem_4, az⟩ := (S.C B.D).base M M0 abelian_heights_eq_lem_2914
  replace al := al r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ poly_prop_of_coeff_lem_4
  obtain ⟨ζ₁, matrix_linear_mem_lem_1776, mk⟩ := mk r 𝔲 𝒟 abelian_heights_eq_lem_2914 B
  obtain ⟨h_step_hyp_11688, z0, linear_recurrence_eq_lem_96⟩ := deriv_val_exists_of_mvpoly_poly_lem (OptimalSubvarieties.artin_galois_iff_lem_484.1 (OptimalSubvarieties.artin_galois_mem_lem_34 M0)) az
  obtain ⟨ζ, z, f⟩ := deriv_val_exists_of_mvpoly_poly_lem z0 matrix_linear_mem_lem_1776
  have b := a.b.val_fld_5832 g r M c 𝒯 hg
  obtain ⟨L1, L2⟩ := l1 g r B
  replace L1 := L1 𝔲 𝒟.symm
  have no : ∀ {l : B.L r} {p}, ConvexMeasureNs1540 l p → ArtinGaloisNs1668 l p := fun h => ((L2 _ _).1 h).1
  have h_eq_hyp_9278 : ∀ {l : B.L r} {p}, ConvexMeasureNs1540 l p → submoduleAbsDef l p ⊆ B.X r := fun h => ((L2 _ _).2 (no h)).2.1
  have h_card_subset_hyp_2 : ∀ {l : B.L r} {p}, ConvexMeasureNs1540 l p → CoreArithmeticNs3622.abelian_heights_le_lem_94 M (submoduleAbsDef l p) ⊆ B.X r := fun h _ u =>
    let ⟨_, k, _⟩ := core_arithmetic_exists_lem_986 a t l1 abelian_heights_eq_lem_2914 h u
    h_eq_hyp_9278 k.1 ((L2 _ _).2 (no k.1)).1
  refine ⟨ζ, z, ?_, ?_, fun p hp => ⟨⟨⟨_, p, (L1 p hp).1, le_sup_right, rfl⟩, artin_galois_mem_lem_1248 ((L2 _ _).2 (no (L1 p hp).1)).1⟩, ?_⟩,
    fun σ s p hp => ?_, fun N => ?_⟩
  · obtain ⟨𝔭, hp, h⟩ := (a.l.val_fld_3830 g r).2.1
    obtain ⟨τ, hτ⟩ := (a.G.f.val_fld_574 g).2.2.2
    have m : (_, B.D.y₀) ∈ B.X r := ⟨((a.l.val_fld_1226 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
    have A : ∀ p ∈ B.X r, ConvexMeasureNs1540 (𝔭, ⊤) p := fun p u => ⟨(h p.1 u.1).1, matrix_linear_mem_lem_328 u, fun _ _ _ _ => trivial, L.matrix_linear_mem_lem_2534⟩
    exact ⟨_, _, A _ m, fun Y u => (hp Y).2 ((L1 _ m).2.1.1.2.1 Y u),
      Set.Subset.antisymm (fun p u => artin_galois_mem_lem_1248 ((((L2 _ _).1 (A _ m)).2 p).2 (A p u))) (h_card_subset_hyp_2 (A _ m))⟩
  · rintro _ ⟨l, q, h, u, rfl⟩
    obtain ⟨N, hN⟩ := deg_abs_exists_lem 𝒟
    have cc : ∀ k, ContinuousOn (fun T => OptimalSubvarieties.co M T k) (OptimalSubvarieties.absDef_574 g r) := fun k T v =>
      (((a.b.hB1 g r).1 T v).2.2.1 _).continuousAt.continuousWithinAt
    refine ⟨(al l q (no h) u).1, tensor_liouville_prop_of_cont_abs_lem a.G.f.val_fld_1230 (fun i => ContinuousOn.mul (continuousOn_finset_prod _ fun k _ =>
      ((cc k).comp continuousOn_fst fun p v => (h_card_subset_hyp_2 h v).1).pow _)
      (((x.matrix_linear_eq_lem_3836 B.D).2.1 _ (poly_prop_of_coeff_lem_4.artin_galois_prop_lem_1672 i.2).1).1.comp continuousOn_snd fun p v => (h_card_subset_hyp_2 h v).2))
      (fun p v => core_arithmetic_ne_zero_lem_66 (𝒟.matrix_linear_ne_zero_of_matrix_lem_2 (h_card_subset_hyp_2 h v).1) (poly_prop_of_coeff_lem_4.model.ne _ (h_card_subset_hyp_2 h v).2)) fun p v => ?_⟩
    obtain ⟨l', k, -⟩ := core_arithmetic_exists_lem_986 a t l1 abelian_heights_eq_lem_2914 h v
    refine closure_mono (fun w m => ?_) (matrixLinearDef_1608 g r B M c 𝒯 hg l' p k.1)
    refine ⟨k.2 m.1, fun i j => ?_⟩
    obtain ⟨o, ho⟩ := (b.off w.1 m.1.1.1).2 none
    exact (artin_galois_eq_lem_1594 (x := 𝒟.θ w.1) (x' := (S.C B.D).θ M w.2) j i).symm ▸
      mul_mem (artin_galois_mem_of_deg_lem hN (Function.ne_iff.2 ⟨_, ho⟩) m.2.1 _ _) (cm _ _ M _ M0 abelian_heights_eq_lem_2914 m.2.2 _ _)
  · rintro _ ⟨⟨l, q, h, u, rfl⟩, m⟩
    obtain ⟨l', k, k'⟩ := core_arithmetic_exists_lem_986 a t l1 abelian_heights_eq_lem_2914 h m
    exact matrix_linear_eq_lem_8302 a (h_eq_hyp_9278 h) ((submodule_exists_lem_20 (l := tensorLiouvilleDef_70 𝔲 p) ⟨sup_le (k.1.1.matrix_linear_le_lem_1848 a.l) (k' 𝔲 u), sInf_le k.1.2.2⟩ p).trans k.2)
  · obtain ⟨s1, s2⟩ := linear_recurrence_eq_lem_96 σ (f σ s).1
    obtain ⟨T, u, m, c1⟩ := a.b.val_fld_656 g r M M0 hg.galois_mem_lem_4 σ s1 p.1 hp.1
    obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 abelian_heights_eq_lem_2914 s2
    obtain ⟨q, v, m', c2⟩ := e1 p.2 hp.2
    have c0 := artin_galois_prop_lem_1574 𝒟 (p := p) (p' := (T, q)) c1 (e2 _ _ _ m' c2)
    obtain ⟨w, n⟩ := (mk σ (f σ s).2 p hp).2 _ c0
    have linear_recurrence_eq_lem_486 := (L1 p hp).2.2.2
    have linear_recurrence_eq_lem_500 := (L1 _ c0.2.1).2.2.2
    rw [(a.b.val_fld_5970 g r σ _ _ u 𝔲 m 𝒟.symm).1, (a.G.conj g σ _ _ _ m.pure).1, (val_lt_lem_128 S B.E σ _ _ w n).1, ← linear_recurrence_eq_lem_486] at linear_recurrence_eq_lem_500
    exact ⟨_, c0, Nat.add_right_cancel ((al _ _ (no (L1 _ c0.2.1).1) le_sup_right).2.trans ((Nat.add_right_cancel linear_recurrence_eq_lem_500).trans
      (al _ p (no (L1 p hp).1) le_sup_right).2.symm))⟩
  · obtain ⟨c', F, c0, IsArtinGaloisExistsPred252, matrix_linear_exists_lem_470⟩ := matrix_linear_exists_lem_470 g r B
    choose 𝒩 h_step_hyp_2374 h_mem_hyp_2676 using fun p : matrixLinearDef_768 B.E.n × B.D.MatrixLinearNs1498 => (fx g r B).2 p.1 p.2 c' N c0
    obtain ⟨s, hs⟩ := b.fin
    have artin_galois_mem_lem_526 := ((x.idx B.D).1 M M0).2
    refine ((s.finite_toSet.prod ((Set.finite_range fun k : _ ⧸ (B.D.core_arithmetic_eq_of_matrix_lem_476 M).subgroupOf (B.D.core_arithmetic_eq_of_matrix_lem_476 1) => k.out.1).prod
      (IsArtinGaloisExistsPred252.biUnion fun p _ => h_step_hyp_2374 p))).image fun k => CoreArithmeticNs3622.abelian_heights_le_lem_94 M (matrix_linear_eq_lem_120 k.1⁻¹ k.2.1⁻¹ '' {z | ConvexMeasureNs1540 k.2.2 z})).subset ?_
    rintro _ ⟨-, l, q, h, sz, rfl⟩
    obtain ⟨γ, g1, δ, g2, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_exists_lem_470 q (h_eq_hyp_9278 h ((L2 _ _).2 (no h)).1)
    obtain ⟨η, -, -, -, t2⟩ := (t g r B).1 γ g1 δ g2
    obtain ⟨l', -, -, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := t2 l
    obtain ⟨-, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706, -⟩ := matrix_linear_lt_lem_352 q (no h)
    obtain ⟨γ', coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := (hs γ g1).2
    have artin_galois_eq_lem_4184 := QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := (B.D.core_arithmetic_eq_of_matrix_lem_476 M).subgroupOf (B.D.core_arithmetic_eq_of_matrix_lem_476 1))
      (QuotientGroup.mk ⟨δ, MatrixLinearNs806.core_arithmetic_le_lem_6248 (one_dvd 3) g2⟩))
    refine ⟨(γ', _, l'), ⟨coreArithmeticDef_2204, ⟨QuotientGroup.mk ⟨δ, MatrixLinearNs806.core_arithmetic_le_lem_6248 (one_dvd 3) g2⟩, rfl⟩, Set.mem_biUnion linear_recurrence_eq_lem_486 ((h_mem_hyp_2676 k l' _ linear_recurrence_eq_lem_500 (matrix_linear_le_lem_2088 N sz)).1 (matrix_linear_eq_lem_12402 h))⟩,
      .trans (congrArg _ ?_) (polynomial_rings_eq_lem_3604 a (h_eq_hyp_9278 h) artin_galois_eq_lem_1364 artin_galois_eq_lem_4184)⟩
    rw [show {z | ConvexMeasureNs1540 l' z} = matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef l q from matrix_linear_prop_lem_1706 ▸ Set.ext fun z => (((L2 _ _).1 (matrix_linear_eq_lem_12402 h)).2 z).symm, Set.image_image]
    exact Set.image_congr fun z u => submodule_eq_lem_418 a g1 (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l artin_galois_eq_lem_10278) _ _ (h_eq_hyp_9278 h u)
end MixedShimura.CoreArithmeticNs3696
