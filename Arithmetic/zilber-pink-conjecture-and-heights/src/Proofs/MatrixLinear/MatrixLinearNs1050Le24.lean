import Proofs.ArtinGalois.AbelianHeightsNs516MatrixLinearNs1204
import Proofs.CombinatoricsGraph.MatrixLinearNs1568CardStruct92
import Proofs.PolynomialRings.MatrixLinearNs972ConvexMeasureExists
import Proofs.ArtinGalois.MatrixLinearNs1644MvpolyPolySupp
import Proofs.CombinatoricsGraph.ArtinGaloisNs2082MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs1876CoreArithmeticLt

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AbelianHeightsNs516.MatrixLinearNs1050
open PureShimura PureShimura.AbelianHeightsNs16 Matrix MvPolynomial Set PureShimuraBounds.B.ArtinGaloisNs2082 MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs1136
variable {D : PolynomialRingsNs280} {Γ Γ' : Subgroup (matrixLinearDef_768 D.n)} {M k n r δ a b s : ℕ} {Θ : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ} {γ t : matrixLinearDef_768 D.n} {y y' : IsPolynomialRingsEqPred490 D.n ℝ}
  {V W : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {K : Set ℂ} {ω ω' : ℝ}

theorem val_le_lem_24 {f} (l : Γ' ≤ Γ) (z : IsForm D.L D.y₀ Γ k f) : IsForm D.L D.y₀ Γ' k f := ⟨z.holo, z.wt, fun γ g => z.inv γ (l g), z.bdd⟩
theorem polynomial_rings_eq_of_mvpoly_poly_lem_298 (h : ∀ i, IsForm D.L D.y₀ Γ k (Θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous n) :
    IsForm D.L D.y₀ Γ (k * n) fun B => eval (Θ · B) P := by
  rw [show (fun B => eval (Θ · B) P) = ∑ d ∈ P.support, (fun _ => P.coeff d) * ∏ i, Θ i ^ d i from funext fun B => by simp [eval_eq']]
  refine Finset.sum_induction _ _ (fun _ _ => combinatorics_graph_eq_lem_4378) core_arithmetic_eq_zero_lem_604 fun d m => ?_
  have e : ∑ i, d i = n := by rw [← p (mem_support_iff.1 m)]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  have := combinatorics_graph_eq_lem_1122 (k := 0) (f := fun _ => P.coeff d) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖P.coeff d‖ ^ 2,
    fun _ _ _ => by simp⟩ (sum_prod_mem_lem_116 Finset.univ fun i => abs_sum_prod_mem_lem_16 (h i) (d i))
  rwa [zero_add, ← Finset.mul_sum, e] at this
theorem matrix_linear_iff_lem_112 (h : ∀ i, IsForm D.L D.y₀ Γ k (Θ i)) (c : IsMvpolyPolyCoeffExistsPred22 D.L D.y₀ Θ K δ V) : CutOutInWeight D.L D.y₀ Γ (k * δ) V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (Θ · B) (homogeneousComponent n P)}, ?_,
    Set.ext fun y => and_congr_right fun _ => ⟨fun w => ?_, fun w P m => ?_⟩⟩
  · rintro _ ⟨P, m, n, o, rfl⟩
    exact ⟨_, Nat.mul_le_mul_left _ (o.trans (Nat.cast_le.1 (g P m).1)), polynomial_rings_eq_of_mvpoly_poly_lem_298 h (homogeneousComponent_isHomogeneous n P)⟩
  · rintro _ ⟨P, m, n, o, rfl⟩ B u
    exact (MatrixLinearNs1644.poly_eq_lem_2 P _).1 (fun s z => w P m _ ⟨y, rfl, B, u, s, z, rfl⟩) n o
  · rintro _ ⟨_, rfl, B, u, s, z, rfl⟩
    exact (MatrixLinearNs1644.poly_eq_lem_2 P (Θ · B)).2 (fun n o => w _ ⟨P, m, n, o, rfl⟩ B u) s z
theorem card_mem_lem_42 (fr : IsMatrixLinearExistsPred404) {ι : Type} (S : Finset ι) {f : ι → Set (IsPolynomialRingsEqPred490 D.n ℝ)} (h : ∀ i ∈ S, CutOutInWeight D.L D.y₀ Γ δ (f i)) :
    CutOutInWeight D.L D.y₀ Γ (S.card * δ) (⋃ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨{1}, fun f m => m ▸ ⟨0, Nat.zero_le _, combinatorics_graph_eq_lem_3320⟩, Set.ext fun y => ⟨by simp, fun ⟨u, w⟩ =>
      (tor fr u).elim fun B z => absurd (w 1 rfl B z.1) one_ne_zero⟩⟩
  | insert a S n i =>
    obtain ⟨T', t', e'⟩ := i fun i m => h i (Finset.mem_insert_of_mem m)
    obtain ⟨T, t, e⟩ := h a (Finset.mem_insert_self _ _)
    rw [Finset.set_biUnion_insert, e', e, Finset.card_insert_of_notMem n, add_one_mul, add_comm]
    refine ⟨image2 (· * ·) T T', forall_mem_image2.2 fun f m g m' => ?_, Set.ext fun y => ⟨?_, fun ⟨u, w⟩ => ?_⟩⟩
    · obtain ⟨k, l, z⟩ := t f m
      obtain ⟨k', l', z'⟩ := t' g m'
      exact ⟨_, add_le_add l l', combinatorics_graph_eq_lem_1122 z z'⟩
    · rintro (⟨u, w⟩ | ⟨u, w⟩) <;> refine ⟨u, forall_mem_image2.2 fun f m g m' B z => ?_⟩
      exacts [mul_eq_zero_of_left (w f m B z) _, mul_eq_zero_of_right _ (w g m' B z)]
    obtain ⟨B, z, o⟩ := tor fr u
    refine or_iff_not_imp_left.2 fun x => ⟨u, fun g m' => (t' g m').elim fun _ v => o _ _ _ v.2 (by_contra fun c => x ⟨u, fun f m =>
      (t f m).elim fun _ v => o _ _ _ v.2 ((mul_eq_zero.1 (w _ (mem_image2_of_mem m m') B z)).resolve_right c)⟩)⟩
theorem matrix_linear_mem_lem_2322 (c : IsMvpolyPolyCoeffExistsPred22 D.L D.y₀ Θ K ω V) {σ : ℂ ≃+* ℂ} (f : ∀ z ∈ K, σ z = z) (m : y ∈ V) (u : y' ∈ D.X)
    (e : (σ ∘ ·) '' cone_2 D.L D.y₀ Θ {y} = cone_2 D.L D.y₀ Θ {y'}) : y' ∈ V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨u, fun P p => e ▸ forall_mem_image.2 fun x w => ?_⟩
  have : MvPolynomial.map σ.toRingHom P = P := MvPolynomial.ext _ _ fun d => (coeff_map _ _ _).trans (f _ ((g P p).2 d))
  rw [← this, eval_map]
  exact (eval₂_comp σ.toRingHom x P).symm.trans (by rw [m.2 P p x w, map_zero])
variable (lv : PureShimura.F.CanonicalHeights)
include lv
theorem matrix_linear_eq_lem_3758 (h : ∀ i, IsForm D.L D.y₀ Γ k (Θ i)) (l : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 M) (g : γ ∈ Γ) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    cone_2 D.L D.y₀ Θ {arithmeticAction γ y} = cone_2 D.L D.y₀ Θ {y} := by
  have c : ∀ γ ∈ Γ, ∀ y, cone_2 D.L D.y₀ Θ {y} ⊆ cone_2 D.L D.y₀ Θ {arithmeticAction γ y} := by
    rintro γ g y _ ⟨_, rfl, B, u, s, z, rfl⟩
    exact ⟨_, rfl, matrix_linear_eq_lem_120 γ B, matrix_linear_prop_lem_1724 (polynomial_rings_eq_lem_90 lv (l g)) u, s, z, funext fun i => congrArg (s * ·) ((h i).inv γ g _ B u).symm⟩
  exact ((c _ (inv_mem g) _).trans_eq (by rw [matrix_linear_eq_lem_4446])).antisymm (c γ g y)
theorem norm_integral_eq_of_measurable_lem : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, γ * β * γ⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := fun γ g β u =>
  ((lv D M).1 _).2 ⟨polynomial_rings_eq_lem_90 lv (mul_mem (mul_mem g (matrix_linear_iff_lem_886 lv (polynomial_rings_eq_lem_90 lv u))) (inv_mem g)), fun i j => by
    rw [show (γ * β * γ⁻¹).1 - 1 = γ.1 * (β.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl, mul_apply]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (by
      rw [mul_apply]; exact Finset.dvd_sum fun l' _ => ((((lv D M).1 β).1 u).2 l' l).mul_left _) _⟩
theorem abs_exists_lem_140 (hg : IsAbsExistsPred132 D 1 b) (primeDef_258 : WittSubspaceNs16 D.L D.y₀ Γ s) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1) :
    ∃ t ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, (∀ i j, |t.1 i j| ≤ ((D.n * b + 1) ^ s : ℕ)) ∧ γ * t⁻¹ ∈ Γ := by
  obtain ⟨T, t1, t2⟩ := primeDef_258.2
  obtain ⟨Q, _, o, matrix_linear_le_lem_2040, artin_galois_eq_lem_252, -, core_arithmetic_le_lem_1400, -⟩ := B.MatrixLinearNs1568.CardStruct92 (Λ := D.core_arithmetic_eq_of_matrix_lem_476 1) fun γ g => t2 γ (polynomial_rings_eq_lem_90 lv g)
  have : Nonempty Q := ⟨(core_arithmetic_le_lem_1400 1 (one_mem _)).choose⟩
  obtain ⟨l, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := MatrixLinearNs1876.core_arithmetic_lt_lem_492 (Γ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 1)) (artin_galois_eq_lem_252.trans_ne Fintype.card_ne_zero) {g | MatrixLinearNs1282 b (g : matrixLinearDef_768 D.n)} (fun ⟨x, hx⟩ => by
    have h1 : x ∈ (Subgroup.closure {γ | γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1 ∧ MatrixLinearNs1282 b γ}).toSubmonoid := hg.1 hx
    rw [Subgroup.closure_toSubmonoid] at h1
    refine Exists.snd (p := fun hy : x ∈ D.core_arithmetic_eq_of_matrix_lem_476 1 => (⟨x, hy⟩ : D.core_arithmetic_eq_of_matrix_lem_476 1) ∈ Submonoid.closure {g : D.core_arithmetic_eq_of_matrix_lem_476 1 | MatrixLinearNs1282 b (g : matrixLinearDef_768 D.n)}) ?_
    clear hx
    induction h1 using Submonoid.closure_induction with
    | mem y h => exact h.elim (fun h => ⟨h.1, Submonoid.subset_closure h.2⟩) fun h =>
        ⟨inv_mem_iff.1 h.1, Submonoid.subset_closure fun i j => (h.2 i j).symm⟩
    | one => exact ⟨one_mem _, one_mem _⟩
    | mul x y _ _ a c => exact ⟨mul_mem a.fst c.fst, mul_mem a.snd c.snd⟩) (⟨γ, g⟩ : D.core_arithmetic_eq_of_matrix_lem_476 1)⁻¹
  refine ⟨(l.prod.1)⁻¹, inv_mem l.prod.2, fun i j => (MatrixLinearNs1876.abs_le_lem_894 l l1 i j).2.trans ?_, core_arithmetic_le_lem_1308⟩
  exact_mod_cast Nat.pow_le_pow_right (Nat.succ_pos _) (sqrtNormIntegralDef.le.trans (artin_galois_eq_lem_252.trans_le (matrix_linear_le_lem_2040.trans t1)))
theorem submodule_prop_of_abs_lem (g : t ∈ D.core_arithmetic_eq_of_matrix_lem_476 1) (z : ∀ i j, |t.1 i j| ≤ (a : ℕ)) {A : Set (IsPolynomialRingsEqPred490 D.n ℤ)} (a1 : ∀ x ∈ A, ∀ i, (|x i| : ℝ) ≤ ω)
    (h : D.Sub (Submodule.span ℚ (submoduleDef_248 '' A))) (o : D.n * (a * ω) ≤ ω') :
    IsSubmoduleAbsExistsPred56 D.L D.y₀ Γ ω' (abelian_heights_le_lem_94 Γ (arithmeticAction t '' IsAbsExistsPred6 D.L D.y₀ (Submodule.span ℚ (submoduleDef_248 '' A)))) := by
  refine ⟨(t.1 *ᵥ ·) '' A, forall_mem_image.2 fun x m i => le_trans ?_ o, ?_⟩
  · rw [mulVec, dotProduct, Int.cast_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * ω) fun j _ => by
      rw [Int.cast_mul, abs_mul]
      exact mul_le_mul (by exact_mod_cast z i j) (a1 x m j) (abs_nonneg _) a.cast_nonneg).trans_eq (by simp))
  change D.Sub (Submodule.span ℚ (submoduleDef_248 '' _)) ∧ _ = abelian_heights_le_lem_94 Γ (IsAbsExistsPred6 D.L D.y₀ (Submodule.span ℚ (submoduleDef_248 '' _)))
  rw [show submoduleDef_248 '' ((t.1 *ᵥ ·) '' A) = (artinGaloisDef_1108 ℚ t).mulVecLin '' (submoduleDef_248 '' A) by
    rw [image_image, image_image]; exact congrArg (· '' A) (funext fun x => funext fun i => (Int.castRingHom ℚ).map_mulVec _ _ i),
    ← Submodule.map_span]
  generalize Submodule.span ℚ (submoduleDef_248 '' A) = U at h
  have e : submoduleMatrixMatrixDef_2 (artinGaloisDef_1108 ℚ t) = artinGaloisDef_1108 ℝ t := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, x ∈ matrixLinearDef_666 (U.map (artinGaloisDef_1108 ℚ t).mulVecLin) ↔ ∃ y ∈ matrixLinearDef_666 U, arithmeticAction t y = x := fun x => by
    rw [L.submodule_mem_lem_98, e]
    rfl
  refine ⟨?_, congrArg _ (Subset.antisymm (forall_mem_image.2 fun y u => ⟨polynomial_rings_mem_lem_578 lv g u.1, (k _).2 ⟨y, u.2, rfl⟩⟩) fun x u => ?_)⟩
  · rintro _ ⟨x, u, rfl⟩ _ ⟨x', v, rfl⟩
    exact ⟨_, h x u x' v, by simp only [mulVecLin_apply, mulVec_mulVec, matrix_linear_eq_lem_11240 (polynomial_rings_eq_lem_90 lv g)]⟩
  · obtain ⟨y, v, rfl⟩ := (k x).1 u.2
    exact ⟨y, ⟨(congrArg (· ∈ D.X) (matrix_linear_eq_lem_4446 t y)).mp (polynomial_rings_mem_lem_578 lv (inv_mem g) u.1), v⟩, rfl⟩
end PureShimuraBounds.AbelianHeightsNs516.MatrixLinearNs1050
