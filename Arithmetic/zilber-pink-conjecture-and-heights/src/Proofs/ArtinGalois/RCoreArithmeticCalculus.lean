import Proofs.CombinatoricsGraph.RCombinatoricsGraphNs460
import Proofs.MatrixLinear.RDerivNormEventually

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.R
open Matrix Module PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.E PureShimura.LT MatrixLinearNs2372.CurveReduction
open Top (ArtinGaloisNs1640)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 ArtinGaloisNs72)
variable {S : WittSubspaceNs1120} {D D' D'' : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ}

variable (S U y) in
def CoreArithmeticCalculusNs (𝒰 : Set (MatrixLinearNs1520 D'.n)) (α : MatrixLinearNs898 D D') (B : ℕ) : Prop := (∀ a ∈ U, α *ᵥ a = 0 → a = 0) ∧ ∃ W ∈ 𝒰, ∃ x ∈ matrixLinearDef_666 W, ∃ k t,
  (S.C D').ArtinGaloisNs846 k x ∧ (S.C D').PolynomialRingsNs56 k x B ∧ finrank ℚ k ≤ B ∧ CoreArithmeticNs4008 D' x (U.map α.mulVecLin) t B ∧ CoreArithmeticNs1732 D D' U α y x
theorem sum_exists_of_lin_indep_lem (X : Ext S) (ty : IsLinearRecurrenceLePred2) (mvpolyPolyDef_720 : IsAbsExistsPred96 S) (r1 : ArtinGaloisNs1956 S) (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504) (artin_galois_le_lem_820 : IsAbsExistsPred70) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912)
    (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (fd : F.IsAbsExistsPred124) (matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred296) (p0 : IsNormExistsPred54) (t1 : PolynomialRingsNs120) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) {α : MatrixLinearNs898 D D'} {U₀} (h : D.Hom D' α) (s : ArtinGaloisNs1640 D' U₀)
    (cr : ArtinGaloisNs72 D') (l : ∀ a, α *ᵥ a ∈ U₀) : ∃ (𝒰 : Set (MatrixLinearNs1520 D'.n)) (c : ℕ), 𝒰.Finite ∧ (∀ W ∈ 𝒰, ArtinGaloisNs1640 D' W) ∧
      ∀ y k η U (Z B : ℕ), (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → MatrixLinearNs2246 D U y → finrank ℚ k + η + 2 ≤ Z → Z ^ c ≤ B →
        ∃ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 3, (∀ a ∈ U, α *ᵥ a = 0 → a = 0) → CoreArithmeticCalculusNs S U y 𝒰 (submoduleDef_162 γ * α) B := by
  have a0 : ∀ y ∈ D.X, D'.ConvexMeasureNs1540 U₀ (submoduleMatrixMatrixDef_2 α *ᵥ y) := fun y u => ⟨h.2 y u, s.1.1, matrix_linear_iff_lem_1258.2 fun φ => matrix_iff_lem_134 φ α y ▸ l _⟩
  obtain ⟨N₀, n0⟩ := (core_arithmetic_le_lem_6338 _ _ _ (abelian_heights_eq_lem_404 (a0 _ (mem_connectedComponentIn D.mem)))).1
  obtain ⟨c₀, PP, c0, matrix_linear_exists_lem_470⟩ := matrix_linear_exists_lem_470 D'
  have fin : {W | ArtinGaloisNs1640 D' W ∧ W ∈ ⋃ P ∈ PP, {U | D'.SchemesCurvesNs30 U N₀ ∧ ∃ y, D'.PolynomialRingsNs6 P c₀ y ∧ D'.ArtinGaloisNs1668 U y}}.Finite :=
    (PP.finite_toSet.biUnion fun P _ => fd D' P c₀ N₀ c0).subset fun _ => And.right
  obtain ⟨c₁, hm⟩ := X.IsCoreArithmeticExistsPred526.2.1 D D' α h
  obtain ⟨c₂, r1⟩ := deriv_norm_eventually_lem fin fun W u => r1 D' W u.1
  obtain ⟨c₃, suppCoeffSumDef_2⟩ := deriv_norm_eventually_lem PP.finite_toSet fun P _ => abs_exists_lem_244 artin_galois_le_lem_820 core_arithmetic_le_lem_6338 val_fld_3346 matrix_linear_le_lem_2338 p0 t1 D' P c0
  obtain ⟨c₄, mvpolyPolyDef_720⟩ := mvpolyPolyDef_720 D' cr
  obtain ⟨e₁, mvpoly_poly_eq_lem_1986⟩ : PolynomialRingsNs1260 fun Z => (c₁ * Z + Z ^ c₁ + 2) ^ c₂ + N₀ + 2 := by pb
  obtain ⟨c, polynomial_rings_eq_lem_4406⟩ : PolynomialRingsNs1260 fun Z => (c₁ * Z + Z ^ c₁ + (Z ^ e₁) ^ c₃ * Z ^ e₁ + 2) ^ c₄ + (Z ^ e₁) ^ c₃ := by pb
  refine ⟨_, c, fin, fun _ => And.left, fun y k η U Z B core_arithmetic_le_lem_4728 h1 ex z b => ?_⟩
  have val_fld_3528 := h1.1
  have matrix_linear_mem_lem_1776 : finrank ℚ k + 2 ≤ Z := Nat.cast_le.1 (show ((_ + 2 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  replace mvpoly_poly_eq_lem_1986 := mvpoly_poly_eq_lem_1986 Z (by omega)
  replace polynomial_rings_eq_lem_4406 := (polynomial_rings_eq_lem_4406 Z (by omega)).trans b
  beta_reduce at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  obtain ⟨k₁, -, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := hm y k η core_arithmetic_le_lem_4728 h1
  replace linear_recurrence_eq_lem_486 := linear_recurrence_eq_lem_486.trans (Nat.mul_le_mul_left c₁ (le_self_add.trans matrix_linear_mem_lem_1776))
  obtain ⟨γ, g1, P, g2, coreArithmeticDef_2204⟩ := matrix_linear_exists_lem_470 _ linear_recurrence_eq_lem_500.1
  refine ⟨γ, g1, fun i => ?_⟩
  have artinGaloisDef_260 := (((lv D' 3).1 γ).1 g1).1
  have h' := sum_mem_lem_286 h ((lv D' 3).2 γ artinGaloisDef_260).2.2
  have i' : ∀ a ∈ U, (submoduleDef_162 γ * α) *ᵥ a = 0 → a = 0 := fun a u v => i a u (by rw [← core_arithmetic_eq_lem_376 γ (α *ᵥ a), mulVec_mulVec a, v, mulVec_zero])
  have w := matrix_linear_eq_lem_2702 (U := U) h' core_arithmetic_le_lem_4728.1
  have e' := w.IsSumPrimeExistsPred2 ex i' ((Submodule.map_mono ex.2.1).trans (matrix_linear_le_lem_2342 h' core_arithmetic_le_lem_4728.1))
  rw [show submoduleMatrixMatrixDef_2 (submoduleDef_162 γ * α) *ᵥ y = arithmeticAction γ (W.coreArithmeticDef_224 α y) by rw [matrix_eq_lem_2850, ← mulVec_mulVec, WittSubspaceNs26.matrix_linear_eq_lem_8040]; rfl] at w e'
  have o := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 artinGaloisDef_260 (abelian_heights_eq_lem_404 (a0 y core_arithmetic_le_lem_4728.1))).1
  have m := WittSubspaceNs26.matrix_linear_mem_lem_124 (γ := γ) (a0 y core_arithmetic_le_lem_4728.1).2.2
  have u := And.intro (submodule_iff_lem_204 artinGaloisDef_260 s o.2.1) (Set.mem_biUnion (t := fun P => {U | D'.SchemesCurvesNs30 U N₀ ∧ ∃ y, D'.PolynomialRingsNs6 P c₀ y ∧ D'.ArtinGaloisNs1668 U y}) g2
    ⟨WittSubspaceNs26.matrix_linear_eq_lem_7278 artinGaloisDef_260 n0, _, coreArithmeticDef_2204, o⟩)
  replace linear_recurrence_eq_lem_320 := matrix_linear_prop_lem_2378 g1 linear_recurrence_eq_lem_500.1 coreArithmeticDef_2204.1 (inf_place_exp_le_lem_6 (η' := (Z ^ c₁ : ℕ)) linear_recurrence_eq_lem_320 le_rfl ((pow_le_pow_left₀ (by positivity) z c₁).trans_eq
    (Nat.cast_pow _ _).symm))
  replace linear_recurrence_eq_lem_500 := (matrix_linear_lt_lem_352 D' _ k₁ _ linear_recurrence_eq_lem_500).1 γ g1
  obtain ⟨c', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := r1 _ u
  obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := core_arithmetic_exists_lem_182 _ m k₁ _ _ linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 e'
  replace polynomial_rings_not_lem_24 : N ≤ Z ^ e₁ := (show N ≤ (finrank ℚ k₁ + Z ^ c₁ + 2) ^ c' by exact_mod_cast polynomial_rings_not_lem_24).trans
    ((pow_le_pow (by omega) (by omega) witt_subspace_eq_lem_336).trans ((le_self_add.trans le_self_add).trans mvpoly_poly_eq_lem_1986))
  obtain ⟨c'', matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := suppCoeffSumDef_2 P g2
  obtain ⟨t, x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ := core_arithmetic_exists_lem_1208 _ (U.map (submoduleDef_162 γ * α).mulVecLin) _ (Z ^ e₁) (by omega) coreArithmeticDef_2204 m u.1.1 (convex_measure_prop_lem_1186 fun a _ =>
    ⟨_, l a, mulVec_mulVec a (submoduleDef_162 γ) α⟩) e' ⟨N, polynomial_rings_not_lem_24, n1⟩ ⟨N₀, by omega, WittSubspaceNs26.matrix_linear_eq_lem_7278 artinGaloisDef_260 n0⟩
  have polynomial_rings_eq_lem_2634 := Nat.pow_le_pow_right (show 0 < Z ^ e₁ by omega) matrix_linear_ne_zero_lem_334
  obtain ⟨k', -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, -⟩ := mvpolyPolyDef_720 _ k₁ _ _ t x _ linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 (submodule_eq_lem_126 e'.1) (combinatorics_graph_eq_lem_24 n1 (pow_pos (show 0 < Z ^ e₁ by omega) c₃))
    (ty _ _ _ e').1 (matrix_linear_eq_lem_2186.symm ▸ x1) (matrix_linear_eq_lem_2186.symm ▸ core_arithmetic_le_lem_5916.core_arithmetic_eq_lem_13896.1) (core_arithmetic_le_lem_306.trans (Int.ofNat_le.2 (polynomial_rings_eq_lem_2634.trans (Nat.le_mul_of_pos_right _ n1.1))))
  have core_arithmetic_eq_lem_8902 : ((finrank ℚ k₁ : ℝ) + (Z ^ c₁ : ℕ) + ((Z ^ e₁) ^ c₃ * N : ℕ) + 2) ^ c₄ ≤ B := by
    have := Nat.mul_le_mul_left ((Z ^ e₁) ^ c₃) polynomial_rings_not_lem_24
    exact_mod_cast (Nat.pow_le_pow_left (by omega) c₄).trans (le_self_add.trans polynomial_rings_eq_lem_4406)
  have h_le_hyp_9824 := polynomial_rings_eq_lem_2634.trans (le_add_self.trans polynomial_rings_eq_lem_4406)
  exact ⟨i', _, u, x, core_arithmetic_le_lem_5742, k', t, core_arithmetic_eq_lem_9840, inf_place_exp_le_lem_6 prop_fld_68 le_rfl core_arithmetic_eq_lem_8902, Nat.cast_le.1 (mvpolyPolyDef_950.trans core_arithmetic_eq_lem_8902), ⟨⟨core_arithmetic_le_lem_5916.IsSumPrimeExistsPred2.1, core_arithmetic_le_lem_5916.IsSumPrimeExistsPred2.2.imp fun _ v =>
    ⟨v.1.trans h_le_hyp_9824, v.2⟩⟩, core_arithmetic_le_lem_5916.core_arithmetic_eq_lem_13896.1, fun j => (core_arithmetic_le_lem_5916.core_arithmetic_eq_lem_13896.2.1 j).trans (Int.ofNat_le.2 h_le_hyp_9824), core_arithmetic_le_lem_5916.core_arithmetic_eq_lem_13896.2.2⟩,
    Matrix.one_mul (submoduleDef_162 γ * α) ▸ w.comp (matrix_linear_eq_lem_6022 x1) fun a v => ⟨a, v, rfl⟩⟩
theorem IsCoreArithmeticEqPred2 (pa : MatrixLinearNs922 S) (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (m0 : MatrixLinearNs14) (k : K) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) (pc : TensorLiouvilleNs122) {𝒰 𝒰'} (cr : ArtinGaloisNs72 D')
    (f : 𝒰.Finite) (f' : 𝒰'.Finite) (s : ∀ W ∈ 𝒰, ArtinGaloisNs1640 D' W) (s' : ∀ W ∈ 𝒰', ArtinGaloisNs1640 D'' W) : ∃ c : ℕ, ∀ U y (α : MatrixLinearNs898 D D')
      (α' : MatrixLinearNs898 D D'') B e e' (ψ : CombinatoricsGraphNs978 D''.n D'.n ℂ), 2 ≤ B → D.ArtinGaloisNs1668 U y → CoreArithmeticCalculusNs S U y 𝒰 α B → CoreArithmeticCalculusNs S U y 𝒰' α' B →
      MatrixLinearNs1762 D'.L (core_arithmetic_le_lem (coreArithmeticDef_62 D' (U.map α.mulVecLin))) e → MatrixLinearNs1762 D''.L (core_arithmetic_le_lem (coreArithmeticDef_62 D'' (U.map α'.mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ core_arithmetic_le_lem U, ψ *ᵥ polynomial_rings_eq_of_matrix_lem_166 α *ᵥ a = (e' * polynomial_rings_eq_of_matrix_lem_166 α') *ᵥ a) → CombinatoricsGraphNs460 (B ^ c) ψ := by
  obtain ⟨c, pa⟩ := deriv_norm_eventually_lem (f.prod f') fun p u => pa D' p.1 D'' p.2 (s _ u.1) cr (s' _ u.2)
  refine ⟨4 * c, fun U y α α' B e e' ψ b o ⟨i, W, w, x, m, k₁, t, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩
    ⟨i', W', w', x', m', k₂, _, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ h h' p1 p2 => ?_⟩
  obtain ⟨c', c1, pa⟩ := pa (W, W') ⟨w, w'⟩
  obtain ⟨β, d1, d2⟩ := polynomial_rings_le_lem_1056.symm o i
  have d3 : ∀ a ∈ U, (α' * β) *ᵥ α.mulVecLin a = α' *ᵥ a := fun a u => by rw [← mulVec_mulVec, mulVecLin_apply, d1 a u]
  have core_arithmetic_le_lem_3474 := d2.comp core_arithmetic_le_lem_4402 (convex_measure_prop_lem_1186 fun a u => (d1 a u).symm ▸ u)
  haveI := a1.2.1
  haveI := mvpoly_poly_eq_lem_1986.2.1
  obtain ⟨N, ⟨n1, j, polynomial_rings_not_lem_24⟩, convexMeasureDef_106⟩ := pa x m x' m' (k₁ ⊔ k₂) B _ _ t B (α' * β) e e' ψ (val_le_lem_136 a1 le_sup_left inferInstance)
    (inf_place_exp_le_lem_6 a2 le_sup_left le_rfl) (val_le_lem_136 mvpoly_poly_eq_lem_1986 le_sup_right inferInstance) (inf_place_exp_le_lem_6 polynomial_rings_eq_lem_4406 le_sup_right le_rfl) polynomial_rings_le_lem_1128 polynomial_rings_exists_lem_690.IsSumPrimeExistsPred2.1 polynomial_rings_exists_lem_690.IsSumPrimeExistsPred2.2
    ⟨⟨submodule_iff_lem_190.2 h, submodule_iff_lem_190.2 h'⟩, ⟨le_antisymm (convex_measure_prop_lem_1186 (convex_measure_prop_lem_1186 fun a u => ⟨a, u, (d3 a u).symm⟩)) (convex_measure_prop_lem_1186 fun a u =>
      ⟨_, ⟨a, u, rfl⟩, d3 a u⟩), fun a u => ⟨convex_measure_prop_lem_1186 (P := fun a => (α' * β) *ᵥ a = 0 → a = 0) (fun a u z => by
        rw [i' a u ((d3 a u).symm.trans z), map_zero]) a u, (core_arithmetic_le_lem_3474.2 a u).1⟩⟩, p1, fun a u => (combinatorics_graph_mem_lem_312 (B := e' * polynomial_rings_eq_of_matrix_lem_166 (α' * β))
          (convex_measure_prop_lem_1186 fun a u => by rw [← mulVec_mulVec, submodule_matrix_mem_lem_24, d3 a u, mulVecLin_apply, ← submodule_matrix_mem_lem_24, ← submodule_matrix_mem_lem_24, p2 _ (submodule_le_lem_132 u), mulVec_mulVec])
            a u).trans (mulVec_mulVec _ _ _).symm⟩ fun σ u u' _ => matrix_linear_prop_lem_1822 linear_recurrence_eq_lem_228 core_arithmetic_le_lem_6338 m0 k matrix_linear_le_lem_368 complex_analytic_eq_lem_166 pc ⟨polynomial_rings_le_lem_1128.IsSumPrimeExistsPred2.1.1, core_arithmetic_le_lem_3474⟩
  have := (IntermediateField.finrank_sup_le k₁ k₂).trans (Nat.mul_le_mul a3 polynomial_rings_eq_lem_3516)
  refine ⟨N, n1, (show N ≤ (finrank ℚ ↥(k₁ ⊔ k₂) + B + B + 2) ^ c' by exact_mod_cast convexMeasureDef_106).trans ((pow_le_pow (b := B ^ 4) ?_
    (Nat.one_le_pow _ _ (by omega)) c1).trans_eq (pow_mul _ _ _).symm), fun i l => by simpa using polynomial_rings_not_lem_24 i l⟩
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' b
  ring_nf at this ⊢
  omega
theorem polynomial_rings_ne_of_card_lem (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (sp : IsMvpolyPolyExistsPred266) {α : MatrixLinearNs898 D D'} (h : D.Hom D' α) (m : MatrixLinearNs2886 D y U) :
    (∀ a ∈ U, α *ᵥ a = 0 → a = 0) ∨ ∀ a ∈ U, α *ᵥ a = 0 :=
  (Top.MatrixLinearNs2288.mvpolyPolyIdealDef_2 core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 sp m (V := U ⊓ LinearMap.ker α.mulVecLin) inf_le_left fun a u b v => ⟨m.1.1.1.2.1 a u b v.1,
    (((matrix_linear_eq_lem_2702 h m.1.1.1.1).2 a u).1 b v.1).trans ((congrArg _ v.2).trans (mulVec_zero _))⟩).imp (fun e _ u v => e.le ⟨u, v⟩)
      fun e _ u => (e.ge u).2
theorem IsCoreArithmeticEqPred10 (X : Ext S) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (sp : IsMvpolyPolyExistsPred266) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) (D : PolynomialRingsNs280) : ∃ (ι : Type) (_ : Fintype ι)
    (E : ι → PolynomialRingsNs280) (α : ∀ j, MatrixLinearNs898 D (E j)) (β : ∀ j, MatrixLinearNs898 (E j) D), (∀ j, D.Hom (E j) (α j) ∧ ArtinGaloisNs72 (E j) ∧ ∃ U₀, ArtinGaloisNs1640 (E j) U₀ ∧
      ∀ a, α j *ᵥ a ∈ U₀) ∧ ∀ U y, MatrixLinearNs2246 D U y → MatrixLinearNs2886 D y U → ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a := by
  classical
  obtain ⟨m, F, π, d1, d2⟩ := X.IsCoreArithmeticExistsPred526.2.2.2 D
  let p := fun j => ∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 (F j).L (F j).y₀ g m)
  choose E ι _ e1 e2 matrix_linear_eq_lem_9940 using fun j : {j // ¬ p j} => X.IsCoreArithmeticExistsPred526.1 (F j) ⟨(d1 j).2.1, (d1 j).1.2⟩ j.2
  obtain ⟨⟨V, v1, v2, v3⟩, -⟩ := sp D
  obtain ⟨g, hg⟩ := ((LinearMap.pi fun j => (ι j * π j).mulVecLin).comp (V ⊓ ⨅ j : {j // p j},
    LinearMap.ker (π j).mulVecLin).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a u => Subtype.ext
      (v1.disjoint.le_bot ⟨a.2.1, (v2 _).2 (d2 a fun j => (em (p j)).elim (fun c => (Submodule.mem_iInf _).1 a.2.2 ⟨j, c⟩) fun c =>
        (Submodule.finrank_eq_zero.1 (Nat.add_eq_left.1 ((ι ⟨j, c⟩).mulVecLin.finrank_range_add_finrank_ker.trans
          ((finrank_fin_fun ℚ).trans (matrix_linear_eq_lem_9940 ⟨j, c⟩).2.1.symm)))).le ((mulVec_mulVec a.1 (ι ⟨j, c⟩) (π j)).trans (congrFun u ⟨j, c⟩)))⟩))
  refine ⟨_, inferInstance, E, fun j => ι j * π j, fun j => LinearMap.toMatrix' (((Submodule.subtype _).comp g).comp
    (LinearMap.single ℚ (fun j => IsPolynomialRingsEqPred490 (E j).n ℚ) j)), fun j => ⟨sum_mem_lem_286 (d1 j).2.2.1 ⟨(matrix_linear_eq_lem_9940 j).2.2.1, (matrix_linear_eq_lem_9940 j).2.2.2.1⟩, e2 j, _, e1 j,
      fun a => ⟨_, mulVec_mulVec a (ι j) (π j)⟩⟩, fun U y ex mvpolyPolySumDef_62 a u => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply _ (LinearMap.single ℚ _ _), LinearMap.single_apply, ← map_sum]
  rw [Finset.univ_sum_single fun j => (ι j * π j) *ᵥ a]
  refine congrArg Subtype.val (LinearMap.congr_fun hg ⟨a, (v3 y ex.1.1.1).2.2 U ex.1 u, (Submodule.mem_iInf _).2 fun j =>
    (polynomial_rings_ne_of_card_lem core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 sp (d1 j).2.2.1 mvpolyPolySumDef_62).resolve_left (fun i => ?_) a u⟩)
  obtain ⟨_, _, ⟨c⟩⟩ := j.2
  have w := matrix_linear_eq_lem_2702 (U := U) (d1 j).2.2.1 ex.1.1.1
  exact (polynomial_rings_iff_of_ideal_lem.1 ex).2.2 U le_rfl mvpolyPolySumDef_62.1.2 ex.1 (w.IsConvexMeasureIffPred (U' := ⊤) i (fun _ _ => trivial) (matrix_linear_eq_lem_13694 on c w.1))

end PureShimura.PolynomialRingsNs606.R
