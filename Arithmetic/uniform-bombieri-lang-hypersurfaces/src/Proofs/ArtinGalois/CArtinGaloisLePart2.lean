import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.MatrixLinear.CTensorPowerPart3
import Proofs.MatrixLinear.MatrixLinearNs786PolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs24PolynomialRingsEq
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs1104.C
open IntermediateField Set Submodule Filter UniformBounds
open UniformBounds.MatrixLinearNs176.CoreArithmeticNs24 (ConvexMeasureNs1340 artin_galois_exists_lem_16 IsAbsExistsPred156 artin_galois_le_of_submodule_sum_lem)
open UniformBounds.MatrixLinearNs786 (polynomial_rings_eq_lem_3886 matrix_linear_exists_lem nz coreArithmeticDef_2492 submodule_le_lem_54)
open MatrixLinearNs2160.MatrixLinearNs718 (CombinatoricsGraphNs812 matrixLinearDef_666 IsPolynomialRingsExistsPred102 ArtinGaloisNs2824)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 matrix_linear_eq_lem_7804 matrix_linear_eq_lem_8648)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844 (matrix_linear_eq_zero_lem_1604 matrix_linear_eq_zero_lem_638 matrix_linear_mem_lem_1402 matrix_linear_mem_lem_1366 matrix_linear_mem_lem_964 abs_iff_lem_128)
open Fintype (card)
open DynamicalSetting (ArtinGaloisStruct462)

theorem artin_galois_le_of_submodule_lem_2 {K K' : Type} [Field K] [Field K'] [Algebra K K'] (W : ValuationSubring K) (W' : ValuationSubring K') [ArtinGaloisNs2824 W W'] (U U' : Submodule K K') :
    IsPolynomialRingsExistsPred102 W W' U * IsPolynomialRingsExistsPred102 W W' U' ≤ IsPolynomialRingsExistsPred102 W W' (U * U') := mul_le.2 fun _ a _ b => by
  obtain ⟨g, m, w, rfl⟩ := abs_iff_lem_128.1 a
  obtain ⟨g', m', w', rfl⟩ := abs_iff_lem_128.1 b
  rw [← matrix_linear_mem_lem_1366 w w']
  exact coreArithmeticDef_2492 (Submodule.mul_mem_mul m m')
theorem artin_galois_le_of_submodule_lem_4 {K K' : Type} [Field K] [Field K'] [Algebra K K'] (W : ValuationSubring K) (W' : ValuationSubring K') [ArtinGaloisNs2824 W W'] (U : Submodule K K') (n : ℕ) :
    IsPolynomialRingsExistsPred102 W W' U ^ n ≤ IsPolynomialRingsExistsPred102 W W' (U ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_le, ← matrix_linear_mem_lem_1402 (W := W')]
    exact coreArithmeticDef_2492 (Submodule.one_le.1 le_rfl)
  | succ n q =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul' q le_rfl).trans (artin_galois_le_of_submodule_lem_2 W W' _ _)
theorem artin_galois_eventually_of_submodule_lem_6 {W : CoreArithmeticNs2910 ArtinGaloisStruct462} (red : PolynomialRingsNs6 W) {S : Type} [Field S] [Algebra ArtinGaloisStruct462 S] [PolynomialRingsNs1660 ArtinGaloisStruct462 S] {N : Submodule ArtinGaloisStruct462 S} (fN : N.FG) (T : Finset S) :
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ c ≠ 0, c ∈ matrixLinearDef_666 (W S p) '' N → (∀ y ∈ T, matrixLinearDef_666 (W S p) y * c ∈ matrixLinearDef_666 (W S p) '' N) → ∃ h ∈ N, (∀ y ∈ T, y * h ∈ N) ∧ matrixLinearDef_666 (W S p) h = c := by
  classical
  have : PolynomialRingsNs1660 ArtinGaloisStruct462 ArtinGaloisStruct462 := polynomial_rings_eq_lem_3886 (fg_top_iff.2 inferInstance)
  obtain ⟨P, hP⟩ := matrix_linear_iff_of_submodule_lem_24 N
  induction T using Finset.induction_on with
  | empty => exact .of_forall fun p c _ ⟨h, m, e⟩ _ => ⟨h, m, fun _ n => (Finset.notMem_empty _ n).elim, e⟩
  | insert y T _ ih =>
    obtain ⟨U, fU, hU⟩ := core_arithmetic_prop_lem_12 fN T
    filter_upwards [ih, MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844.matrix_linear_prop_of_mvpoly_poly_lem_16 red fU (P ∘ₗ LinearMap.mulLeft ArtinGaloisStruct462 y), MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844.matrix_linear_prop_of_mvpoly_poly_lem_16 red ((fN.map (LinearMap.mulLeft ArtinGaloisStruct462 y)).sup fN) P, red.mem S y] with p a b d my c c0 m k
    obtain ⟨h, h1, h2, rfl⟩ := a c c0 m fun y' q => k y' (Finset.mem_insert_of_mem q)
    have w : h ∈ W S p := by_contra fun n => c0 (matrix_linear_eq_zero_lem_1604 n)
    obtain ⟨n, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ : ∃ n ∈ N, n ∈ W S p ∧ matrixLinearDef_666 (W S p) n = matrixLinearDef_666 (W S p) y * matrixLinearDef_666 (W S p) h := by
      obtain ⟨n, n1, convexMeasureDef_106⟩ := k y (Finset.mem_insert_self _ _)
      by_cases o : n ∈ W S p
      · exact ⟨n, n1, o, convexMeasureDef_106⟩
      · exact ⟨0, zero_mem _, zero_mem _, matrix_linear_eq_zero_lem_638.trans ((matrix_linear_eq_zero_lem_1604 o).symm.trans convexMeasureDef_106)⟩
    have z := (d (y * h - n) (sub_mem (mem_sup_left ⟨h, h1, rfl⟩) (mem_sup_right n1)) (sub_mem (mul_mem my w) polynomial_rings_not_lem_24)).2 (by rw [matrix_linear_mem_lem_964 (mul_mem my w) polynomial_rings_not_lem_24, matrix_linear_mem_lem_1366 my w, convexMeasureDef_106, sub_self])
    rw [map_sub, (hP n).2 n1, sub_zero] at z
    obtain ⟨h', u, z', e⟩ := (b h ((hU h).2 ⟨h1, h2⟩) w).1.2 z
    exact ⟨h', ((hU _).1 u).1, (Finset.forall_mem_insert _ _ _).2 ⟨(hP _).1 z', ((hU _).1 u).2⟩, e⟩

theorem artin_galois_prop_of_submodule_lem_18 {W : CoreArithmeticNs2910 ArtinGaloisStruct462} (red : PolynomialRingsNs6 W) {S σ ι τ : Type} [Field S] [Algebra ArtinGaloisStruct462 S] [PolynomialRingsNs1660 ArtinGaloisStruct462 S] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {w : σ → S} {Δ : σ → Derivation ArtinGaloisStruct462 S S} (f : ArtinGaloisNs1316 w Δ) {t : ι → S} {z : τ → S} {Δ' : ι ⊕ τ → Derivation ArtinGaloisStruct462 S S} (f' : ArtinGaloisNs1316 (Sum.elim t z) Δ') {s : ℕ} (s0 : 0 < s)
    {G H N : Submodule ArtinGaloisStruct462 S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (tac_step_4 : MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 W w s G {s + 1} (fun _ => H) U) {q y : S} (q0 : q ≠ 0) (sumDef_200 : y ≠ 0) (my : y ∈ H)
    (le : span ArtinGaloisStruct462 {q} * (span ArtinGaloisStruct462 (insert 1 (range t)) ^ (card ι * (2 * s)) * span ArtinGaloisStruct462 (insert 1 (range z)) ^ ((card τ + 2) * s)) ≤ G) : ∃ h ≠ 0, h ∈ N ∧ ∀ j, z j * h ∈ N := by
  classical
  have : PolynomialRingsNs1660 ArtinGaloisStruct462 ArtinGaloisStruct462 := polynomial_rings_eq_lem_3886 (fg_top_iff.2 inferInstance)
  have e0 : ∃ᶠ p in CombinatoricsGraphNs812, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  have e1 : ∀ᶠ p in CombinatoricsGraphNs812, (card τ + 2) * (s + 1) ≤ p := mem_inf_of_left (eventually_ge_atTop _)
  obtain ⟨p, ⟨pp, p1⟩, l, ⟨⟨o⟩, _, _⟩, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, n1, polynomial_rings_not_lem_24, core_arithmetic_exists_lem_1208⟩ := (e0.and_eventually (e1.and ((matrix_linear_eq_lem_7804 W red ArtinGaloisStruct462 S).1.and (((matrix_linear_eq_lem_8648 W red S S).2 σ w Δ (matrix_linear_exists_lem f)).and
    (((matrix_linear_eq_lem_8648 W red S S).2 _ _ Δ' (matrix_linear_exists_lem f')).and (Eventually.and tac_step_4 ((nz red q0).and ((nz red sumDef_200).and (artin_galois_eventually_of_submodule_lem_6 red fN (Finset.univ.image z)))))))))).exists
  have l' : s + 1 ≤ p := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans l
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' l').1 (Nat.ModEq.trans (Nat.add_mod_left s 1) p1.symm)
  replace hj : p = s * j + (s + 1) := by omega
  obtain ⟨D, r, -⟩ := witt_subspace_eq_lem_336
  obtain ⟨D', r', -⟩ := core_arithmetic_exists_lem_182
  obtain ⟨C, c⟩ := MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 _ _ _ σ _ D pp r
  obtain ⟨C', c'⟩ := MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 _ _ _ _ _ D' pp r'
  have matrix_linear_le_lem_2040 : ∀ A : Set S, 1 ∈ IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W S p) (span ArtinGaloisStruct462 (insert 1 A)) := fun A => by
    rw [← matrix_linear_mem_lem_1402 (W := W S p)]
    exact coreArithmeticDef_2492 (subset_span (mem_insert _ _))
  obtain ⟨a, a0, a1, a2⟩ := matrix_linear_le_lem_378 C (matrixLinearDef_666 (W S p) ∘ Sum.elim t z) c'.gen c.lin ((c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le))
    (matrix_linear_le_lem_2040 (range t)) (fun i => coreArithmeticDef_2492 (subset_span (.inr ⟨i, rfl⟩))) (matrix_linear_le_lem_2040 (range z)) (fun i => coreArithmeticDef_2492 (subset_span (.inr ⟨i, rfl⟩))) n1 polynomial_rings_not_lem_24 (coreArithmeticDef_2492 (mem_span_singleton_self q)) (coreArithmeticDef_2492 my)
    (((mul_le_mul' le_rfl ((mul_le_mul' (artin_galois_le_of_submodule_lem_4 _ _ _ _) (artin_galois_le_of_submodule_lem_4 _ _ _ _)).trans (artin_galois_le_of_submodule_lem_2 _ _ _ _))).trans (artin_galois_le_of_submodule_lem_2 _ _ _ _)).trans (submodule_le_lem_54 _ _ le)) hj l (matrix_linear_ne_zero_lem_334 C c j _ (Finset.mem_singleton_self _) hj)
  obtain ⟨h, h1, h2, rfl⟩ := core_arithmetic_exists_lem_1208 a a0 (image_mono u a1) fun y m => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 m
    exact image_mono u (a2 i)
  exact ⟨h, fun e => a0 (e ▸ matrix_linear_eq_zero_lem_638), h1, fun j => h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

theorem artin_galois_prop_of_surj_lem_2 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (lim : UniformBounds.CombinatoricsGraphNs804) (hres : UniformBounds.CoreArithmeticNs1856) : IsValProdExistsPred4 := by
  intro L S σ ι τ _ _ _ _ _ _ _ _ O φ i u E w t z s G η q y mvpoly_poly_ideal_mem_lem_34 lo cs f val_iff_lem_160 un hw combinatoricsGraphDef_40 s0 mvpolyPolyAbsDef_50 core_arithmetic_eq_lem_11810 q0 sumDef_200 hη hG
  classical
  obtain ⟨W, red⟩ := MatrixLinearNs2160.MatrixLinearNs2412.computable_eq_lem_4 (k := ArtinGaloisStruct462)
  obtain ⟨d, artinGaloisDef_1218, -, -, -, k⟩ := val_abs_ne_zero_lem_4 ArtinGaloisStruct462 L f.fg σ O u i val_iff_lem_160
  obtain ⟨IsCoreArithmeticEqPred1338, logFinPlaceDef⟩ := k S φ w mvpoly_poly_ideal_mem_lem_34 lo cs hw
  have := polynomial_rings_eq_lem_3886 f.fg
  have := polynomial_rings_eq_lem_3886 IsCoreArithmeticEqPred1338
  obtain ⟨Δ, f₁, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 S IsCoreArithmeticEqPred1338 _ w logFinPlaceDef).1
  obtain ⟨Δ', f₂, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 S IsCoreArithmeticEqPred1338 _ _ combinatoricsGraphDef_40).1
  obtain ⟨M, combinatoricsGraphDef_404, tac_step_4, -, l⟩ := lim W red L σ u s (s + 1) _ _ s0 mvpolyPolyAbsDef_50 (fg_span_singleton η) E f
  have h_mem_hyp_4180 : ∀ m ∈ M, u i * m ∈ O := fun m q => artin_galois_exists_lem_16 val_exists_lem_172 f d val_iff_lem_160 un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) s0.ne', fun g a => core_arithmetic_eq_zero_lem_680.2 ((O.valuation_le_one_iff g).2 (core_arithmetic_eq_lem_11810 g a))⟩) m q)
  obtain ⟨N, fN, hN⟩ := IsAbsExistsPred156 cs combinatoricsGraphDef_404 h_mem_hyp_4180
  have matrix_linear_prop_of_submodule_val_lem := hres W red L σ u s (s + 1) _ _ s0 mvpolyPolyAbsDef_50 (fg_span_singleton η) S O i φ w M val_iff_lem_160 un mvpoly_poly_ideal_mem_lem_34 lo cs hw combinatoricsGraphDef_404 core_arithmetic_eq_lem_11810 (fun b q => by
    obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 p
    rw [mul_add, mul_smul_comm, Algebra.smul_def]
    exact add_mem (mul_mem (d.2 c) hη.1) (h_mem_hyp_4180 a' p')) tac_step_4
  obtain ⟨h, h0, h1, h2⟩ := artin_galois_prop_of_submodule_lem_18 red f₁ f₂ s0 fN (U := IsSubmoduleAbsExistsPred2 φ ((u i * ·) '' M)) (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_mem_hyp_4180 m q, (congrArg φ (Subtype.ext e)).trans e'⟩) matrix_linear_prop_of_submodule_val_lem q0 sumDef_200
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩) (mul_le.2 fun a p x m => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 p
      obtain ⟨g, b, e⟩ := hG x m
      rw [smul_mul_assoc]
      exact smul_mem _ c (subset_span ⟨⟨g, e.1⟩, b, e.2⟩))
  refine ⟨h, h0, fun p mp => ?_⟩
  obtain ⟨m, a, e⟩ := (hN (h * p)).1 (by
    rcases mp with rfl | ⟨j, rfl⟩
    · rwa [mul_one]
    · rw [mul_comm]
      exact h2 j)
  exact ⟨m, e, fun U matrix_linear_eq_lem_1834 n β h_ne_zero_hyp_1158 x y => l U matrix_linear_eq_lem_1834 n β h_ne_zero_hyp_1158 (.inr ⟨x, artin_galois_le_of_submodule_sum_lem y matrix_linear_eq_lem_1834.2⟩) m a⟩

theorem artin_galois_eq_lem_6632 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (rel : UniformBounds.MvpolyPolyStruct108) (matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4) (lim : UniformBounds.CombinatoricsGraphNs804) (hres : UniformBounds.CoreArithmeticNs1856) (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) : UniformPoints2.C.CoreArithmeticNs2176 := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε v Δ mvpoly_poly_ideal_mem_lem_34 lo cs f val_iff_lem_160 un core_arithmetic_eq_lem_15176 f' μ z g c a w m m0 matrix_linear_le_lem_842 core_arithmetic_ne_zero_lem_264 μ1 combinatoricsGraphDef_40 matrixLinearDef_936 c0 hw hc
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 k).injective
  have e : ∀ x b, b ∈ UniformPoints2.C.matrixLinearDef_666 φ (u i) E μ x ↔ WittSubspaceNs282 φ (u i) E μ x b := fun x b =>
    ⟨fun ⟨a, ⟨g, p, q⟩, r⟩ => ⟨g, (((matrix_linear_iff_lem_1256 k L f.fg σ u E f).1 μ x).1 g).1 p, (show u i ^ x * g = a from q).symm ▸ a.2, (congrArg φ (Subtype.ext q)).trans r⟩,
      fun ⟨g, p, q⟩ => ⟨⟨_, q.1⟩, ⟨g, (((matrix_linear_iff_lem_1256 k L f.fg σ u E f).1 μ x).1 g).2 p, rfl⟩, q.2⟩⟩
  simp only [e] at hw hc ⊢
  exact matrix_linear_prop_of_surj_lem matrixLinearDef_1116 rel matrix_linear_eq_lem_10120 (artin_galois_prop_of_surj_lem_2 matrixLinearDef_1116 val_abs_ne_zero_lem_4 val_exists_lem_172 lim hres) ε mvpoly_poly_ideal_mem_lem_34 lo cs f un core_arithmetic_eq_lem_15176 f'.tb m0 matrix_linear_le_lem_842 core_arithmetic_ne_zero_lem_264 μ1 combinatoricsGraphDef_40 matrixLinearDef_936 c0 hw hc
end UniformPoints2.ArtinGaloisNs1104.C
