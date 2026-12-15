module
public import Proofs.ComplexAnalytic.AIff8

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Filter Topology Polynomial Asymptotics
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.A
noncomputable section

theorem core_arithmetic_eq_lem_140 {p : ℕ} [Fact p.Prime] (M : matrixZmodDef_32 p) (h : ∀ a, a ≠ 0 → M *ᵥ a = a ∨ M *ᵥ a = -a) : M = 1 ∨ M = -1 := by
  have a := h ![1, 0] (by simp)
  have b := h ![0, 1] (by simp)
  have c := h ![1, 1] (by simp)
  simp only [← Matrix.ext_iff, funext_iff, Fin.forall_fin_two, mulVec, dotProduct, Fin.sum_univ_two] at a b c ⊢
  simp at a b c ⊢
  grind

theorem core_arithmetic_eq_lem_236 : Loc := by
  intro O p A _ f _ core_arithmetic_eq_lem_23628 hf P s m δ μ ρ CoreArithmeticNs1156 Ps cm inj hs lim
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  obtain ⟨core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, -⟩ := combinatorics_graph_mem_lem_18 core_arithmetic_eq_lem_23628
  have norm_sum_eq_lem_28 : ∀ Q ∈ insert P s, MatrixLinearExpansionNs O p Q P := Finset.forall_mem_insert .. |>.2
    ⟨⟨by simp, by simp, by simp⟩, fun Q q => (hs Q q).1⟩
  have matrix_linear_le_lem_1238 : ∀ Q ∈ insert P s, Q.c₄ ∈ O := fun Q q => polynomial_rings_eq_of_matrix_lem_166 CoreArithmeticNs1156 (norm_sum_eq_lem_28 Q q).1
  have v6 : ∀ Q ∈ insert P s, Q.c₆ ∈ O := fun Q q => abs_mem_lem_330 (θ := 0) combinatorics_graph_mem_lem_318 (matrix_linear_le_lem_1238 Q q) (zero_mem _)
  have PT := Finset.mem_insert_self P s
  obtain ⟨u, u0, hu⟩ := generic (O := O) (κ := {a : Fin 2 → ZMod p // a ≠ 0})
    (ι := {e : (Fin 2 → ZMod p) → Fin 2 → ZMod p // (∀ a, a ≠ 0 → e a ≠ 0) ∧ ∃ a, a ≠ 0 ∧ e a ≠ a ∧ e a ≠ -a})
    (fun e a => P.x p (e.1 a) - P.x p a) (fun e a => sub_mem (mvpolyPolyDef_596 core_arithmetic_eq_lem_23628 CoreArithmeticNs1156 (e.2.1 a a.2)) (mvpolyPolyDef_596 core_arithmetic_eq_lem_23628 CoreArithmeticNs1156 a.2))
    fun e => let ⟨a, h, k⟩ := e.2.2; ⟨⟨a, h⟩, combinatorics_graph_prop_of_zmod_lem_38 core_arithmetic_eq_lem_23628 CoreArithmeticNs1156 (e.2.1 a h) h k.1 k.2⟩
  let Φ : SL(2, ℤ) → (MatrixLinearNs718 → ℂ) × (MatrixLinearNs718 → ℂ) := fun g => (fun R => ∑ a, u a * R.x p (zmodZmodDef_94 g a.1), fun R => f (g • R.τ))
  have hΦ : ∀ g g', zmodZmodDef_94 (N := p) g = zmodZmodDef_94 g' → Φ g = Φ g' := fun g g' e => by
    refine Prod.ext (by simp only [Φ, e]) (funext fun R => ?_)
    have := (hf (g' * g⁻¹)⁻¹).1 (Matrix.ext_iff_mulVec.2 fun a => by
      rw [one_mulVec]
      exact (inj_eq_of_zmod_lem g' g⁻¹ a).trans (by rw [← e, ← inj_eq_of_zmod_lem, mul_inv_cancel, zmod_eq_lem_222])) (g' • R.τ)
    simpa [smul_smul, Φ] using this
  have ac : ∀ g k, (Φ g).map (· ∘ arithmeticAction k) (· ∘ arithmeticAction k) = Φ (g * k) := fun g k =>
    Prod.ext (funext fun R => by simp only [Φ, Prod.map, Function.comp, core_arithmetic_eq_of_zmod_lem_172, inj_eq_of_zmod_lem])
      (funext fun R => congrArg f (smul_smul g k R.τ))
  obtain ⟨S, s1, s2⟩ := zmodZmodDef_10 Φ hΦ (fun k x => x.map (· ∘ arithmeticAction k) (· ∘ arithmeticAction k)) ac
  have neg : Φ (-1) = Φ 1 := by
    have : arithmeticAction (-1) = id := funext fun R => by
      cases R
      simp only [arithmeticAction, ModularGroup.SL_neg_smul, one_smul]
      simp [CoreArithmeticNs172.abelianHeightsDef_82]
    simpa [this] using (ac 1 (-1)).symm
  have hom : ∀ g, Hom O p 1 (Φ g).1 := fun g => by
    convert Hom.core_arithmetic_prop_lem_8 (s := Finset.univ) fun a _ =>
      Hom.mul (k := 0) ⟨_, core_arithmetic_mem_lem_174 (u0 a), (mul_one _).symm⟩ (combinatorics_graph_eq_of_zmod_lem_64 core_arithmetic_eq_lem_23628 (zmod_ne_zero_lem_14 g a.2)) using 1
    funext R; simp [Φ]
  obtain ⟨⟨n, R, r1, r2⟩, pr⟩ := IsCoreArithmeticIffPred (O := O) (N := p) s2 Prod.fst
    (fun x h => let ⟨g, e⟩ := (s1 x).1 h; e ▸ hom g) (fun _ _ _ => rfl) ((s1 _).2 ⟨1, rfl⟩)
  obtain ⟨F, f1, f2⟩ := pr Prod.snd (fun x h => by
    obtain ⟨g, rfl⟩ := (s1 x).1 h
    obtain ⟨β, a, b⟩ := (hf g).2
    exact core_arithmetic_mem_lem_982 b a) fun _ _ _ => rfl
  obtain ⟨D, d1, d2⟩ := pr (fun _ => 1) (fun _ _ => one_mem _) fun _ _ _ => rfl
  have valDef_38 : ∀ Q ∈ insert P s, ∀ g, (Φ g).1 Q ∈ O := fun Q q g =>
    sum_mem fun a _ => mul_mem (u0 a) (mvpolyPolyDef_596 core_arithmetic_eq_lem_23628 (matrix_linear_le_lem_1238 Q q) (zmod_ne_zero_lem_14 g a.2))
  have un : ∀ Q ∈ insert P s, ∏ x ∈ S.erase (Φ 1), (-(Φ 1).1 P + x.1 Q) ∉ O.nonunits := fun Q q => by
    refine Finset.prod_induction _ (· ∉ O.nonunits) (fun _ _ => matrix_linear_le_lem_562) core_arithmetic_eq_lem_18 fun x h => ?_
    obtain ⟨ne, h⟩ := Finset.mem_erase.1 h
    obtain ⟨g, rfl⟩ := (s1 x).1 h
    refine IsSubmoduleAbsExistsPred82 (hu ⟨zmodZmodDef_94 g, fun a => zmod_ne_zero_lem_14 g, not_not.1 fun k => ne ?_⟩) ?_
    · rcases core_arithmetic_eq_lem_140 (zmodZmodDef p (g⁻¹).1) fun a h => not_not.1 fun e => k ⟨a, h, not_or.1 e⟩ with e | e
      · exact hΦ _ _ (funext fun a => by rw [zmod_eq_lem_222, zmodZmodDef_94, e, one_mulVec])
      · refine (hΦ _ _ (funext fun a => ?_)).trans neg
        rw [zmodZmodDef_94, zmodZmodDef_94, e]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [zmodZmodDef]
    · convert sum_mem fun a (_ : a ∈ Finset.univ) => val_iff_lem_8 (u0 a) ((norm_sum_eq_lem_28 Q q).2.2 _ (zmod_ne_zero_lem_14 g a.2)) using 1
      simp only [Φ, zmod_eq_lem_222, mul_sub, Finset.sum_sub_distrib]; ring
  have matrix_linear_le_lem_368 := fun F h Q => tendsto_ne_lem_2 (F := F) (hom 1) h Q
  have witt_subspace_prop_lem_328 := fun Q q => valDef_38 Q q 1
  have mvpolyPolyDerivDef_68 : ∀ R, ArtinGaloisNs636 R → F R = f R.τ * D R := fun R r => by rw [f2 R r, d2 R r]; simp [Φ]
  have tac_step_4 := fun Q q => abs_eq_lem_1508 (cm Q q)
  have LinearRecurrenceNs14 : D P ∉ O.nonunits := by rw [d2 P (tac_step_4 P PT), Pi.one_apply, one_mul]; exact un P PT
  set θ := (Φ 1).1
  let linear_recurrence_eq_lem_844 : MatrixLinearNs718 → MatrixLinearNs718 → ℂ := fun Q => MatrixLinearNs718.c₄ ^ 2 + MatrixLinearNs718.c₄ * (fun _ => Q.c₄) + fun _ => Q.c₄ ^ 2
  let core_arithmetic_le_of_matrix_zmod_lem : MatrixLinearNs718 → MatrixLinearNs718 → ℂ := fun Q => MatrixLinearNs718.c₆ + fun _ => Q.c₆
  have val_fld_1812 : ∀ Q ∈ insert P s, linear_recurrence_eq_lem_844 Q ∈ PolynomialRingsNs1660 O θ := fun Q q =>
    add_mem (add_mem (pow_mem combinatorics_graph_mem_lem_122 2) (mul_mem combinatorics_graph_mem_lem_122 (combinatorics_graph_mem_lem_314 (matrix_linear_le_lem_1238 Q q)))) (combinatorics_graph_mem_lem_314 (pow_mem (matrix_linear_le_lem_1238 Q q) 2))
  have val_fld_2816 : ∀ Q ∈ insert P s, core_arithmetic_le_of_matrix_zmod_lem Q ∈ PolynomialRingsNs1660 O θ := fun Q q => add_mem combinatorics_graph_mem_lem_318 (combinatorics_graph_mem_lem_314 (v6 Q q))
  have matrix_linear_eq_lem_662 : ∀ Q R : MatrixLinearNs718, discrMatrixDef R.τ - discrMatrixDef Q.τ = (R.c₄ - Q.c₄) * linear_recurrence_eq_lem_844 Q R := fun Q R => by simp [core_arithmetic_eq_lem_8390, linear_recurrence_eq_lem_844]; ring
  have core_arithmetic_eq_lem_18972 : ∀ Q R : MatrixLinearNs718, discrMatrixDef R.τ - discrMatrixDef Q.τ = (R.c₆ - Q.c₆) * core_arithmetic_le_of_matrix_zmod_lem Q R := fun Q R => by
    simp only [core_arithmetic_le_of_matrix_zmod_lem, Pi.add_apply]; linear_combination core_arithmetic_eq_lem_692 R - core_arithmetic_eq_lem_692 Q
  have core_arithmetic_eq_lem_20322 : (2 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff_or, core_arithmetic_le_lem_2850]
  have wittMvpolyPolyDef_84 : (3 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff_or, core_arithmetic_le_lem_3670]
  obtain ⟨c, κ, ν, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164, matrix_linear_prop_lem_1382, matrix_linear_prop_lem_1058⟩ : ∃ (c : MatrixLinearNs718 → ℂ) (κ : MatrixLinearNs718 → MatrixLinearNs718 → ℂ) (ν : ℂ), c ∈ PolynomialRingsNs1660 O θ ∧
      (∀ Q ∈ insert P s, κ Q ∈ PolynomialRingsNs1660 O θ) ∧ (∀ Q R : MatrixLinearNs718, discrMatrixDef R.τ - discrMatrixDef Q.τ = (c R - c Q) * κ Q R) ∧
      (∀ Q ∈ insert P s, (CoreArithmeticNs1746 O θ c P Q fun R => R.c₄ - Q.c₄) ∧ CoreArithmeticNs1746 O θ c P Q fun R => R.c₆ - Q.c₆) ∧
      Set.InjOn c (insert P s : Finset MatrixLinearNs718) ∧ ν ∈ O ∧ discrMatrixDef P.τ * (discrMatrixDef P.τ - 1728) = κ P P * ν ∧
      ∀ Q ∈ s, (c Q - c P) / δ Q ∈ O := by
    by_cases h : P.c₄ ∈ O.nonunits
    · have b : P.c₆ ∉ O.nonunits := fun b => matrix_linear_le_lem_562 (matrix_linear_le_lem_562 (matrix_linear_le_lem_562 core_arithmetic_eq_lem_20322 core_arithmetic_eq_lem_20322) wittMvpolyPolyDef_84) (matrix_linear_le_lem_562 (matrix_linear_le_lem_562 (matrix_linear_le_lem_562 core_arithmetic_eq_lem_20322 core_arithmetic_eq_lem_20322) wittMvpolyPolyDef_84) (matrix_linear_le_lem_562 (matrix_linear_le_lem_562 core_arithmetic_eq_lem_20322 core_arithmetic_eq_lem_20322) wittMvpolyPolyDef_84)) (by
        convert sub_mem (val_iff_lem_8 (pow_mem CoreArithmeticNs1156 2) h) (val_iff_lem_8 (v6 P PT) b) using 1
        linear_combination core_arithmetic_eq_lem_8390 P - core_arithmetic_eq_lem_692 P)
      have k : ∀ Q ∈ insert P s, ∀ R ∈ insert P s, core_arithmetic_le_of_matrix_zmod_lem Q R ∉ O.nonunits := fun Q q R r => IsSubmoduleAbsExistsPred82 (matrix_linear_le_lem_562 core_arithmetic_eq_lem_20322 b) (by
        convert add_mem (norm_sum_eq_lem_28 Q q).2.1 (norm_sum_eq_lem_28 R r).2.1 using 1; simp only [core_arithmetic_le_of_matrix_zmod_lem, Pi.add_apply]; ring)
      refine ⟨_, linear_recurrence_eq_lem_844, P.c₄ * P.c₆ ^ 2 * 3⁻¹, combinatorics_graph_mem_lem_122, val_fld_1812, matrix_linear_eq_lem_662, fun Q q => ⟨⟨1, one_mem _, 1, one_mem _, core_arithmetic_eq_lem_18, by simp⟩,
        _, val_fld_2816 Q q, _, val_fld_1812 Q q, k Q q P PT, fun R _ => by rw [← matrix_linear_eq_lem_662, core_arithmetic_eq_lem_18972, mul_comm]⟩, fun Q q R r e => inj q r (Prod.ext e ?_),
        mul_mem (mul_mem CoreArithmeticNs1156 (pow_mem (v6 P PT) 2)) core_arithmetic_le_lem_3670, by rw [core_arithmetic_eq_lem_692, core_arithmetic_eq_lem_8390]; simp [linear_recurrence_eq_lem_844]; ring, fun Q q => (hs Q q).2.2.2.1⟩
      have := (core_arithmetic_eq_lem_18972 R Q).symm.trans (matrix_linear_eq_lem_662 R Q)
      rw [e, sub_self, zero_mul] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (tensor_liouville_eq_lem_620 (k R r Q q)).1)
    · have k : ∀ Q ∈ insert P s, ∀ R ∈ insert P s, linear_recurrence_eq_lem_844 Q R ∉ O.nonunits := fun Q q R r => IsSubmoduleAbsExistsPred82 (matrix_linear_le_lem_562 wittMvpolyPolyDef_84 (matrix_linear_le_lem_562 h h)) (by
        convert add_mem (val_iff_lem_8 (add_mem (add_mem (matrix_linear_le_lem_1238 Q q) (matrix_linear_le_lem_1238 R r)) CoreArithmeticNs1156) (norm_sum_eq_lem_28 Q q).1)
          (val_iff_lem_8 (add_mem (add_mem (matrix_linear_le_lem_1238 R r) CoreArithmeticNs1156) CoreArithmeticNs1156) (norm_sum_eq_lem_28 R r).1) using 1
        simp only [linear_recurrence_eq_lem_844, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)
      refine ⟨_, core_arithmetic_le_of_matrix_zmod_lem, P.c₄ ^ 3 * P.c₆ * 2⁻¹, combinatorics_graph_mem_lem_318, val_fld_2816, core_arithmetic_eq_lem_18972, fun Q q => ⟨⟨_, val_fld_1812 Q q, _, val_fld_2816 Q q, k Q q P PT,
        fun R _ => by rw [← core_arithmetic_eq_lem_18972, matrix_linear_eq_lem_662, mul_comm]⟩, 1, one_mem _, 1, one_mem _, core_arithmetic_eq_lem_18, by simp⟩,
        fun Q q R r e => inj q r (Prod.ext ?_ e), mul_mem (mul_mem (pow_mem CoreArithmeticNs1156 3) (v6 P PT)) core_arithmetic_le_lem_2850,
        by rw [core_arithmetic_eq_lem_692, core_arithmetic_eq_lem_8390]; simp [core_arithmetic_le_of_matrix_zmod_lem]; ring, fun Q q => (hs Q q).2.2.2.2⟩
      have := (matrix_linear_eq_lem_662 R Q).symm.trans (core_arithmetic_eq_lem_18972 R Q)
      rw [e, sub_self, zero_mul] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (tensor_liouville_eq_lem_620 (k R r Q q)).1)
  have polynomial_rings_iff_lem_218 := (hf 1).2.choose_spec.2.1
  simp only [one_smul] at polynomial_rings_iff_lem_218
  have ev : ∀ Q ∈ insert P s, ∀ᶠ R in map (artin_galois_eq_lem_7100 Q) (𝓝[≠] Q.τ), ArtinGaloisNs636 R ∧ discrMatrixDef R.τ ≠ discrMatrixDef Q.τ := fun Q q =>
    (((matrix_linear_le_lem_368 _ combinatorics_graph_mem_lem_122 Q).eventually_ne (tac_step_4 Q q).1).and ((matrix_linear_le_lem_368 _ combinatorics_graph_mem_lem_318 Q).eventually_ne (tac_step_4 Q q).2)).and (complex_analytic_ne_of_diff_lem polynomial_rings_iff_lem_218 (tac_step_4 Q q)).1
  have nb : ∀ Q : MatrixLinearNs718, (map (artin_galois_eq_lem_7100 Q) (𝓝[≠] Q.τ)).NeBot := fun Q => inferInstance
  replace lim : Tendsto (fun R : MatrixLinearNs718 => f R.τ / (discrMatrixDef R.τ - discrMatrixDef P.τ) ^ μ) (map (artin_galois_eq_lem_7100 P) (𝓝[≠] P.τ)) (𝓝 ρ) := lim
  obtain ⟨G, g1, H, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := WittSubspaceNs356 (P := P) (insert P s) _ nb c1 matrix_linear_le_lem_368
    (fun Q q => (ev Q q).mono fun R r => ⟨r.1, fun e => r.2 (sub_eq_zero.1 (by rw [matrix_linear_eq_lem_12938, e, sub_self, zero_mul]))⟩) combinatoricsGraphDef_290
    (fun Q q F => complex_analytic_eq_lem_700 le_rfl (matrix_linear_le_lem_1238 Q q) (witt_subspace_prop_lem_328 Q q) (combinatoricsGraphDef_634 Q q).1 (combinatoricsGraphDef_634 Q q).2 (by
      have a : ∀ n, CoreArithmeticNs1746 O θ c P Q fun Z => ∑ i ∈ Finset.range n, (R i Z - R i Q) * (-θ Z) ^ i := fun n => by
        induction n with
        | zero => exact ideal_submodule_eq_zero_lem_2 (by simp)
        | succ n ih =>
          exact ih.polynomial_rings_mem_lem_2 (complex_analytic_eq_lem_700 val_le_lem_220 (matrix_linear_le_lem_1238 Q q) (witt_subspace_prop_lem_328 Q q) (combinatoricsGraphDef_634 Q q).1 (combinatoricsGraphDef_634 Q q).2 (ideal_submodule_eq_zero_lem_2 (by simp)) (r1 n))
            (one_mem _) (pow_mem (neg_mem combinatorics_graph_le_lem_444) n) (one_mem _) core_arithmetic_eq_lem_18 fun Z _ => by simp [Finset.sum_range_succ, mul_comm]
      refine (a n).polynomial_rings_mem_lem_2 (a n) (one_mem _) (zero_mem _) (G := ∏ x ∈ S.erase (Φ 1), (-θ + fun _ => x.1 Q))
        (prod_mem fun x h => add_mem (neg_mem combinatorics_graph_le_lem_444) (combinatorics_graph_mem_lem_314 (by
          obtain ⟨g, rfl⟩ := (s1 x).1 (Finset.mem_of_mem_erase h); exact valDef_38 Q q g)))
        (by simpa using un Q q) fun Z z => ?_
      have mvpoly_poly_eq_lem_1986 := r2 Z z (-θ Z)
      have polynomial_rings_eq_lem_4406 := r2 Q (tac_step_4 Q q) (-θ Z)
      rw [← Finset.mul_prod_erase _ _ ((s1 _).2 ⟨1, rfl⟩)] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
      simp only [sub_mul, Finset.sum_sub_distrib, ← mvpoly_poly_eq_lem_1986, ← polynomial_rings_eq_lem_4406, Finset.prod_apply, Pi.add_apply, Pi.neg_apply,
        Pi.one_apply, Pi.zero_apply]
      ring)) _ (fun Q => if Q = P then μ else m Q) rfl F f1 fun Q q => by
      have a : (fun R : MatrixLinearNs718 => f R.τ) =O[map (artin_galois_eq_lem_7100 Q) (𝓝[≠] Q.τ)]
          fun R => (discrMatrixDef R.τ - discrMatrixDef Q.τ) ^ (if Q = P then μ else m Q) := by
        split_ifs with e
        · subst e
          refine ((lim.isBigO_one ℂ).mul (isBigO_refl (fun R : MatrixLinearNs718 => (discrMatrixDef R.τ - discrMatrixDef Q.τ) ^ μ) _)).congr'
            ((ev Q q).mono fun R r => div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 r.2))) (by simp)
        · exact isBigO_map.2 ((complex_analytic_ne_of_diff_lem polynomial_rings_iff_lem_218 (tac_step_4 Q q)).2 _ (hs Q ((Finset.mem_insert.1 q).resolve_left e)).2.1)
      simp only [matrix_linear_eq_lem_12938 Q] at a
      refine ((a.trans (((isBigO_refl _ _).mul ((matrix_linear_le_lem_368 _ (c2 Q q) Q).isBigO_one ℂ)).pow _)).mul
        ((matrix_linear_le_lem_368 _ d1 Q).isBigO_one ℂ)).congr' ((ev Q q).mono fun R r => (mvpolyPolyDerivDef_68 R r.1).symm) (by simp)
  have matrix_linear_le_lem_2338 : ∀ Q ∈ s, (if Q = P then μ else m Q) = m Q := fun Q q => if_neg fun e : Q = P => Ps (e ▸ q)
  have fin : G P * D P * κ P P ^ μ * ρ = (∏ Q ∈ s, (c P - c Q) ^ m Q) * H P := by
    refine tendsto_nhds_unique ((((matrix_linear_le_lem_368 _ g1 P).mul (matrix_linear_le_lem_368 _ d1 P)).mul ((matrix_linear_le_lem_368 _ (c2 P PT) P).pow μ)).mul lim)
      (((tendsto_finsetProd s fun Q _ => ((matrix_linear_le_lem_368 _ c1 P).sub_const (c Q)).pow (m Q)).mul (matrix_linear_le_lem_368 _ g2 P)).congr' ?_)
    filter_upwards [ev P PT] with R r
    have a := artin_galois_eq_lem_10278 R r.1
    rw [Finset.prod_insert Ps, if_pos rfl, Finset.prod_congr rfl fun Q q => by rw [matrix_linear_le_lem_2338 Q q], mvpolyPolyDerivDef_68 R r.1] at a
    rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 r.2)), matrix_linear_eq_lem_12938, mul_pow]
    linear_combination -κ P R ^ μ * a
  obtain ⟨n0, i0⟩ := tensor_liouville_eq_lem_620 (matrix_linear_le_lem_562 coreArithmeticDef_2204 LinearRecurrenceNs14)
  convert mul_mem (mul_mem (mul_mem (pow_mem polynomial_rings_prop_lem_1164 μ) (abs_mem_lem_330 g2 CoreArithmeticNs1156 (witt_subspace_prop_lem_328 P PT))) i0)
    (prod_mem fun Q q => pow_mem (neg_mem (matrix_linear_prop_lem_1058 Q q)) (m Q)) using 1
  simp only [← neg_div, neg_sub, div_pow, Finset.prod_div_distrib, matrix_linear_prop_lem_1382, mul_pow, ← mul_div_assoc]
  congr 1
  refine mul_left_cancel₀ n0 ?_
  linear_combination ν ^ μ * fin - ν ^ μ * H P * (∏ Q ∈ s, (c P - c Q) ^ m Q) * mul_inv_cancel₀ n0
end
end AbelianHeightsNs304.A
