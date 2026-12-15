import Proofs.PolynomialRings.UniformBoundsCombinatoricsGraphNs888
import Proofs.MatrixLinear.CoreArithmeticNs24ConvexMeasureNs1340
import Proofs.CoreArithmetic.MatrixLinearNs2412CoreArithmeticEq
set_option autoImplicit false

namespace UniformBounds.MatrixLinearNs176.CoreArithmeticNs24
open IntermediateField Set MatrixLinearNs2160.MatrixLinearNs718.J ArtinGaloisNs3042 Submodule Filter
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_128)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open DynamicalSetting (ArtinGaloisStruct462)
theorem polynomial_rings_eq_lem_3886 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (h : ArtinGaloisNs ArtinGaloisStruct462 K) : PolynomialRingsNs1660 ArtinGaloisStruct462 K :=
  { charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 K).injective with
    fg := h
    reg := fun _ p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
noncomputable def matrixLinearDef_284 {K : Type} [Field K] (V : ValuationSubring K) : V →+* PolynomialRingsNs1156 V := IsLocalRing.residue V
theorem matrixDef_4 {K : Type} [Field K] {V : ValuationSubring K} {a : K} (h : a ∈ V) : ConvexMeasureNs1340 (matrixLinearDef_284 V) a (matrixLinearDef_666 V a) := ⟨h, (dif_pos h : matrixLinearDef_666 V a = matrixLinearDef_284 V ⟨a, h⟩).symm⟩
theorem matrix_linear_eq_lem_20 {K : Type} [Field K] {V : ValuationSubring K} {a : K} {b : PolynomialRingsNs1156 V} (h : ConvexMeasureNs1340 (matrixLinearDef_284 V) a b) : matrixLinearDef_666 V a = b := (matrixDef_4 h.1).2.symm.trans h.2

theorem matrix_linear_prop_of_submodule_lem_4 {W : CoreArithmeticNs2910 ArtinGaloisStruct462} (red : PolynomialRingsNs6 W) {S σ : Type} [Field S] [Algebra ArtinGaloisStruct462 S] [PolynomialRingsNs1660 ArtinGaloisStruct462 S] [Fintype σ] [DecidableEq σ] {w h : σ → S} {Δ : σ → Derivation ArtinGaloisStruct462 S S}
    (f : ArtinGaloisNs1316 w Δ) {A : S} {r : ℕ} {G H N : Submodule ArtinGaloisStruct462 S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (tac_step_4 : MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 W w 1 G {r + 1} (fun _ => H) U)
    (a : A * ∏ j, h j ∈ G) (b : A ^ (r + 1) * (∏ j, h j) ^ r * IsDerivExistsPred14 Δ h ∈ H) : A * IsDerivExistsPred14 Δ h ∈ N := by
  by_cases z : IsDerivExistsPred14 Δ h = 0
  · rw [z, mul_zero]
    exact zero_mem N
  have : PolynomialRingsNs1660 ArtinGaloisStruct462 ArtinGaloisStruct462 := polynomial_rings_eq_lem_3886 (fg_top_iff.2 inferInstance)
  have : CombinatoricsGraphNs812.NeBot := frequently_iff_neBot.1 (frequently_atTop.2 Nat.exists_infinite_primes)
  obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_7804 W red ArtinGaloisStruct462 S
  have e1 : ∀ᶠ p in CombinatoricsGraphNs812, p.Prime ∧ r + 1 ≤ p := Eventually.and (mem_inf_of_right (mem_principal_self _)) (mem_inf_of_left (eventually_ge_atTop _))
  obtain ⟨p, ⟨⟨pp, l⟩, ⟨o⟩, _, _⟩, ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, ⟨matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := ((e1.and linear_recurrence_eq_lem_486).and (((linear_recurrence_eq_lem_500 {A * IsDerivExistsPred14 Δ h} (finite_singleton _)).and
    (linear_recurrence_eq_lem_320 _ N (fg_span_singleton (A * IsDerivExistsPred14 Δ h)) fN).1).and ((((MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_8648 W red S S).2 σ w Δ ⟨f.dual, f.tb.1, (norm_ne_zero_of_deriv_inj_lem f).1, (norm_ne_zero_of_deriv_inj_lem f).2⟩).and tac_step_4).and
      ((red.mem S A).and ((eventually_all.2 fun j => red.mem S (h j)).and (red.mem S (IsDerivExistsPred14 Δ h)⁻¹)))))).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨D, fr, d⟩ := matrix_linear_ne_zero_lem_334
  obtain ⟨C, c⟩ := MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 _ _ _ σ _ D pp fr
  have J : ConvexMeasureNs1340 (matrixLinearDef_284 _) (IsDerivExistsPred14 Δ h) (matrix_linear_eq_lem_128 D (matrixLinearDef_666 (W S (j + (r + 1))) ∘ h)) := ConvexMeasureNs1340.det fun a b => (matrixDef_4 (d a _ (log_sum_prod_exists_lem b)).1).imp fun _ q => q.trans (d a _ (log_sum_prod_exists_lem b)).2.symm
  have T : ConvexMeasureNs1340 (matrixLinearDef_284 _) (∏ i, h i) (∏ i, (matrixLinearDef_666 (W S (j + (r + 1))) ∘ h) i) := ConvexMeasureNs1340.sum_prod_mem_of_mvpoly_poly_lem fun i => matrixDef_4 (log_sum_prod_exists_lem i)
  have ConvexMeasureNs1344 := J.mul (matrixDef_4 abelian_heights_eq_lem_2914)
  rw [mul_inv_cancel₀ z] at ConvexMeasureNs1344
  obtain ⟨C', c', e⟩ := MatrixLinearNs2160.MatrixLinearNs718.polynomial_rings_prop_of_matrix_det_lem_6 _ _ _ σ _ D pp fr C _ c (left_ne_zero_of_mul_eq_one (ConvexMeasureNs1344.2.symm.trans (map_one _)))
  have mvpoly_poly_le_lem_86 : ∀ (X : Submodule ArtinGaloisStruct462 S) a b, a ∈ X → ConvexMeasureNs1340 (matrixLinearDef_284 _) a b → b ∈ IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 (j + (r + 1))) (W S (j + (r + 1))) X := fun X a b m q =>
    subset_span ⟨a, m, matrix_linear_eq_lem_20 q⟩
  have x := core_arithmetic_exists_lem_1208 C c j _ (Finset.mem_singleton_self _) (by rw [one_mul]) _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (mvpoly_poly_le_lem_86 _ _ _ a ((matrixDef_4 m1).mul T)) j)
    (mvpoly_poly_le_lem_86 _ _ _ b ((((matrixDef_4 m1).pow (r + 1)).mul (T.pow r)).mul J)))
  have y : C' ((∏ i, (matrixLinearDef_666 (W S (j + (r + 1))) ∘ h) i) ^ (j + r)) = 1 := (congrArg C' (Finset.prod_pow _ _ _).symm).trans
    ((c'.mon fun _ => ⟨j + r, (j + r).lt_succ_self⟩).trans (ite_eq_left fun _ => rfl))
  rw [show ∀ a T J : PolynomialRingsNs1156 (W S (j + (r + 1))), (a * T) ^ j * (a ^ (r + 1) * T ^ r * J) = a ^ (j + (r + 1)) * T ^ (j + r) * J from fun _ _ _ => by ring,
    e, c'.lin, y, mul_one, ← matrix_linear_eq_lem_20 ((matrixDef_4 m1).mul J)] at x
  exact core_arithmetic_exists_lem_182.2.2 (witt_subspace_eq_lem_336.1.trans_le (span_mono (image_singleton.trans_subset (singleton_subset_iff.2 (image_mono u x))))) (mem_span_singleton_self _)

theorem artin_galois_prop_of_surj_lem_2 (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (val_exists_lem_172 : IsCardValIffPred) (lim : CombinatoricsGraphNs804) (res : CoreArithmeticNs1856) {L S σ : Type} [Field L] [Field S] [Algebra ArtinGaloisStruct462 L] [Algebra ArtinGaloisStruct462 S] [Fintype σ] [DecidableEq σ]
    {O : ValuationSubring L} {φ : O →+* S} (mvpoly_poly_ideal_mem_lem_34 : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : ArtinGaloisStruct462, ConvexMeasureNs1340 φ (algebraMap ArtinGaloisStruct462 L c) (algebraMap ArtinGaloisStruct462 S c))
    (i : σ) : IsValProdExistsPred4 ArtinGaloisStruct462 φ i := by
  intro u E w Δ f val_iff_lem_160 un hw f' g η A h r hg hη
  obtain ⟨W, red⟩ := MatrixLinearNs2160.MatrixLinearNs2412.computable_eq_lem_4 (k := ArtinGaloisStruct462)
  have := polynomial_rings_eq_lem_3886 f.fg
  have := polynomial_rings_eq_lem_3886 f'.fg
  obtain ⟨M, combinatoricsGraphDef_404, tac_step_4, -, l⟩ := lim W red L σ u 1 (r + 1) _ _ one_pos (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, artinGaloisDef_1218, -⟩ := val_abs_ne_zero_lem_4 ArtinGaloisStruct462 L f.fg σ O u i val_iff_lem_160
  have schemesCurvesDef_228 : ∀ a b, a * b ∈ O → ∀ b' ∈ span ArtinGaloisStruct462 {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have h_mem_hyp_4180 : ∀ m ∈ M, u i * m ∈ O := fun m q => artin_galois_exists_lem_16 val_exists_lem_172 f d val_iff_lem_160 un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [pow_one, map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1, artin_galois_le_of_submodule_sum_lem ⟨u, artinGaloisDef_1218, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      ((one_mul _).trans (pow_zero _)).symm⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := IsAbsExistsPred156 cs combinatoricsGraphDef_404 h_mem_hyp_4180
  obtain ⟨m, q, e⟩ := (hN _).1 (matrix_linear_prop_of_submodule_lem_4 (A := A) (h := h) (U := IsSubmoduleAbsExistsPred2 φ ((u i * ·) '' M)) red f' fN (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_mem_hyp_4180 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (res W red L σ u 1 (r + 1) _ _ one_pos (fg_span_singleton g) (fg_span_singleton η) S O i φ w M val_iff_lem_160 un mvpoly_poly_ideal_mem_lem_34 lo cs hw combinatoricsGraphDef_404
      (fun b q => one_mul b ▸ schemesCurvesDef_228 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (schemesCurvesDef_228 _ _ hη.1 a p) (h_mem_hyp_4180 a' p')) tac_step_4) (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  refine ⟨m, e, fun U matrix_linear_eq_lem_1834 a β h_ne_zero_hyp_1158 x y => l U matrix_linear_eq_lem_1834 a β h_ne_zero_hyp_1158 (.inr ⟨artin_galois_le_of_submodule_sum_lem ?_ matrix_linear_eq_lem_1834.2, artin_galois_le_of_submodule_sum_lem y matrix_linear_eq_lem_1834.2⟩) m q⟩
  rwa [one_mul, pow_one]

end UniformBounds.MatrixLinearNs176.CoreArithmeticNs24

theorem UniformBounds.MatrixLinearNs176.artin_galois_eq_lem_7550 : UniformBounds.IsPolynomialRingsEqPred16 := by
  intro matrixLinearDef_1116 val_abs_ne_zero_lem_4 _ val_exists_lem_172 rel log lim res Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s y' D Δ fg _ val_iff_lem_160 mvpoly_poly_ideal_mem_lem_34 lo cs hs hy f f' M x x' ρ a w c h
  exact UniformBounds.MatrixLinearNs176.CoreArithmeticNs24.matrix_linear_prop_of_surj_lem_4 matrixLinearDef_1116 val_abs_ne_zero_lem_4 val_exists_lem_172 rel log (UniformBounds.MatrixLinearNs176.CoreArithmeticNs24.artin_galois_prop_of_surj_lem_2 val_abs_ne_zero_lem_4 val_exists_lem_172 lim res mvpoly_poly_ideal_mem_lem_34 lo cs _) fg val_iff_lem_160 mvpoly_poly_ideal_mem_lem_34 lo cs hs hy f f'
    (fun U => pow_ne_zero a (one_pos.trans_le (le_max_left _ _)).ne') h
