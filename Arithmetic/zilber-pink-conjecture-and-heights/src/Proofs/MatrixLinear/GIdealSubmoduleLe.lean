import Proofs.MatrixLinear.GMatrix628
import Proofs.MatrixLinear.MatrixLinearNs1698CoreArithmeticNs3878
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem ideal_submodule_le_lem {𝔥 : Lie (g + r)} (hp : ∀ A ∈ 𝔥, IsTensorLiouvilleExistsPred10 A) {w : AbelianHeightsNs14 (g + r) ℚ} (hw : w ∈ 𝔥) (abelianHeightsDef_260 : MatrixLinearSpanNs2 (-1) w)
    (complexAnalyticDef_38 : artin_galois_mem_lem_1100 w = 0) {y : AbelianHeightsNs14 (g + r) ℂ} (core_arithmetic_le_lem_1694 : MatrixLinearSpanNs2 0 y) (y2 : artin_galois_mem_lem_1100 y ∈ submoduleMatrixSubmoduleDef ℂ (𝔥.toSubmodule.map (matrixLinearDef_526 ℚ)))
    (k : y * coreArithmeticDef_926 ℂ w - coreArithmeticDef_926 ℂ w * y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔥) : y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔥 := by
  obtain ⟨A', a1, a2⟩ : _ ∈ (OptimalSubvarieties.core_arithmetic_le_lem 𝔥).map (matrixLinearDef_526 ℂ) :=
    matrix_linear_mem_of_submodule_matrix_lem_44 LinearMap.id _ (by rintro _ ⟨B, hB, rfl⟩; exact ⟨_, submodule_le_lem_112 hB, rfl⟩) _ y2
  obtain ⟨e, he⟩ := submodule_abs_exists_lem_10 hp a1
  have a3 := add_mem a1 (Submodule.smul_mem _ e (submodule_le_lem_112 hw))
  have := core_arithmetic_mem_of_matrix_lem_40 hw abelianHeightsDef_260 complexAnalyticDef_38 (y := y - (A' + e • coreArithmeticDef_926 ℂ w)) (by simpa using core_arithmetic_le_lem_1694.core_arithmetic_prop_lem_12 (he.add ((abelianHeightsDef_260.coreArithmeticDef_926 (K := ℂ)).smul e)))
    (by rw [matrix_linear_eq_lem_5698, matrix_linear_eq_lem_8096, matrix_linear_eq_lem_3496, show artin_galois_mem_lem_1100 A' = artin_galois_mem_lem_1100 y from a2, show artin_galois_mem_lem_1100 (coreArithmeticDef_926 ℂ w) = coreArithmeticDef_926 ℂ (artin_galois_mem_lem_1100 w) from rfl, complexAnalyticDef_38,
      matrix_eq_zero_lem_274, smul_zero, add_zero, sub_self]) (by
      convert sub_mem k (linear_recurrence_eq_zero_lem_28 (fun _ a _ b => matrix_linear_mem_of_submodule_lem_232 a b) _ a3 _ (submodule_le_lem_112 hw)) using 1
      generalize A' + e • coreArithmeticDef_926 ℂ w = B
      noncomm_ring)
  simpa using add_mem this a3
def MatrixLinearNs718.matrixLinearDef_1478 (F : MatrixLinearNs718) (g r : ℕ) : AbelianHeightsNs14 g ℚ × OptimalSubvarieties.MatrixLinearNs2262 g r ℚ × MatrixLinearNs1734 r ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ :=
  ⟨⟨fun p => linearRecurrenceDef 0 p.1 p.2.1 p.2.2, fun p q => by simpa using (F.matrix_linear_eq_lem_3628 1 p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2).symm⟩,
    fun t p => by
      have z0 : linearRecurrenceDef 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) 0 = 0 := by simpa using (F.matrix_linear_eq_lem_3628 (-1) 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) 0 0 0).symm
      simpa [z0] using (F.matrix_linear_eq_lem_3628 t 0 p.1 0 p.2.1 0 p.2.2).symm⟩
theorem MatrixLinearNs718.mk_iff (F : MatrixLinearNs718) {𝔨 : Lie g} {B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)} {L} (det_eq_lem_342 : CoreArithmeticNs1322 𝔨 B L) (A) :
    A ∈ OptimalSubvarieties.mk false 𝔨 B L ↔ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = linearRecurrenceDef 0 a v S :=
  (((F.m1 g r).2.2.2 false _ _ _ det_eq_lem_342).1 A).trans ⟨fun ⟨_, h, k⟩ => h rfl ▸ k, fun k => ⟨0, fun _ => rfl, k⟩⟩

theorem artin_galois_eq_lem_4548 (F : MatrixLinearNs718) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) : MatrixLinearNs1698.IsSubmoduleAbsExistsPred76 := fun g r T 𝔨 B L det_eq_lem_342 matrix_linear_prop_lem_2132 hL hB hw T' hT' => by
  have h := matrix_linear_prop_lem_2132.1
  have pm := (F.matrix_linear_eq_lem_13516 h).2.1
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38, v, e⟩ := F.matrix_linear_mem_lem_1798 h
  have normSumDef_16 : ∀ A ∈ OptimalSubvarieties.mk false 𝔨 B L, A * w - w * A ∈ OptimalSubvarieties.mk false 𝔨 B L := fun A hA => by
    simpa using neg_mem (matrix_linear_iff_lem_1230.1 ((F.matrix_linear_iff_lem_1104 h matrix_linear_prop_lem_2132.2.1).1 matrix_linear_prop_lem_2132 polynomial_rings_lt_lem_158) A hA)
  let K := (OptimalSubvarieties.submoduleDef_14 T).toSubmodule.comap (F.matrixLinearDef_1478 g r)
  have linear_recurrence_eq_lem_486 : ∀ b ∈ B, ∃ S, (0, b, S) ∈ K := fun b hb => by
    let D : Lie (g + r) := matrixLinearDef_438 (fun A => A ∈ matrix_linear_eq_of_matrix_lem_4 g r ∧ ∃ m ∈ OptimalSubvarieties.submoduleDef_14 T, A - m ∈ subsetEqualIndicator g (submoduleAbsDef_24 r))
      ⟨zero_mem _, 0, zero_mem _, by simp⟩
      (fun _ _ ⟨a, m, b, c⟩ ⟨a', m', b', c'⟩ => ⟨add_mem a a', _, add_mem b b', add_sub_add_comm _ _ m m' ▸ add_mem c c'⟩)
      (fun t _ ⟨a, m, b, c⟩ => ⟨LieSubalgebra.smul_mem _ t a, _, LieSubalgebra.smul_mem _ t b,
        smul_sub t _ m ▸ LieSubalgebra.smul_mem _ t c⟩)
      fun _ _ ⟨a, m, b, c⟩ ⟨a', m', b', c'⟩ => ⟨matrix_linear_mem_of_submodule_lem_232 a a', _, matrix_linear_mem_of_submodule_lem_232 b b', by
        convert sub_mem (F.matrix_linear_mem_lem_2518 (polynomial_rings_ne_zero_lem_164.2 a) c') (F.matrix_linear_mem_lem_2518 (pm m' b') c) using 1
        noncomm_ring⟩
    have : tensorLiouvilleDef_70 (submoduleAbsDef_24 r) T ≤ D := sup_le (fun A hA => ⟨polynomial_rings_ne_zero_lem_164.1 (pm A hA), A, hA, by simp⟩) fun A hA =>
      ⟨polynomial_rings_ne_zero_lem_164.1 ((F.matrix_linear_eq_lem_9732 h submodule_abs_mem_lem_10).2.1 A ((le_sup_right : subsetEqualIndicator g _ ≤ tensorLiouvilleDef_70 _ T) hA)), 0, zero_mem _, by simpa using hA⟩
    obtain ⟨-, m, m1, log_sum_prod_exists_lem⟩ := this (hB b hb)
    obtain ⟨S, -, abelian_heights_eq_lem_2914⟩ := ((F.m1 g r).2.2.1 _ _).1 log_sum_prod_exists_lem
    refine ⟨-S, ?_⟩
    rw [show ((0, b, -S) : AbelianHeightsNs14 g ℚ × OptimalSubvarieties.MatrixLinearNs2262 g r ℚ × MatrixLinearNs1734 r ℚ) = (0, b, 0) - (0, 0, S) by simp, Submodule.mem_comap, map_sub]
    change linearRecurrenceDef 0 0 b 0 - linearRecurrenceDef 0 0 0 S ∈ _
    rwa [← abelian_heights_eq_lem_2914, sub_sub_cancel]
  have linear_recurrence_eq_lem_500 : ∀ S ∈ L, (0, 0, S) ∈ K := fun S hS =>
    (Submodule.span_le (p := K.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _))).2 (by
      rintro _ ⟨b, hb, b', hb', rfl⟩
      obtain ⟨S, s⟩ := linear_recurrence_eq_lem_486 b hb
      obtain ⟨S', s'⟩ := linear_recurrence_eq_lem_486 b' hb'
      have : linearRecurrenceDef 0 0 b S * linearRecurrenceDef 0 0 b' S' - linearRecurrenceDef 0 0 b' S' * linearRecurrenceDef 0 0 b S ∈ OptimalSubvarieties.submoduleDef_14 T := matrix_linear_mem_of_submodule_lem_232 s s'
      rw [F.matrix_linear_eq_lem_6970 _ _ _ _ _ _ tendsto_sum_mem_lem_12 tendsto_sum_mem_lem_12] at this
      change linearRecurrenceDef 0 0 0 (matrixLinearDef_962 b b') ∈ OptimalSubvarieties.submoduleDef_14 T
      simpa using this) (hL hS)
  have linear_recurrence_eq_lem_320 : ∀ b ∈ B, (0, b, 0) ∈ K := fun b hb => by
    obtain ⟨S, s⟩ := linear_recurrence_eq_lem_486 b hb
    have s2 : (0, b, matrixLinearDef_962 b v + (2 : ℚ) • S) ∈ K := (congrArg (· ∈ OptimalSubvarieties.submoduleDef_14 T) (e b S)).mp (matrix_linear_mem_of_submodule_lem_232 s polynomial_rings_lt_lem_158)
    obtain ⟨_, -, _, -, S', witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := (F.mk_iff det_eq_lem_342 _).1 (normSumDef_16 _ ((F.mk_iff det_eq_lem_342 _).2
      ⟨0, zero_mem _, b, hb, 0, zero_mem _, rfl⟩))
    rw [e] at witt_subspace_eq_lem_3180
    convert add_mem (sub_mem (add_mem s s) s2) (linear_recurrence_eq_lem_500 _ witt_subspace_eq_lem_2272) using 1
    rw [← (F.core_arithmetic_eq_lem_3184 witt_subspace_eq_lem_3180).2.2]; simp [two_smul]
  have core_arithmetic_le_lem_5742 : artin_galois_mem_lem_1100 (matrixLinearDef_1292 T' - matrixLinearDef_1292 T) = matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T') - artinGaloisDef_132 (tau_2 T)) := by rw [matrix_linear_eq_lem_5698, matrix_eq_lem_682, F.matrix_linear_eq_lem_10328 h, F.matrix_linear_eq_lem_10328 hT'.1]
  refine ⟨hT'.1, ideal_submodule_le_lem pm polynomial_rings_lt_lem_158 abelianHeightsDef_260 complexAnalyticDef_38 (by simpa using (F.matrix_linear_mem_lem_2684 hT'.1).core_arithmetic_prop_lem_12 (F.matrix_linear_mem_lem_2684 h)) ?_
    (matrix_linear_mem_of_submodule_matrix_lem_44 (U := (OptimalSubvarieties.mk false 𝔨 B L).toSubmodule) (LinearMap.mulRight ℂ (coreArithmeticDef_926 ℂ w) - LinearMap.mulLeft ℂ (coreArithmeticDef_926 ℂ w)) _
      (fun A hA => ?_) _ hT'.2)⟩
  · let I : Lie g := matrixLinearDef_438 (· ∈ (OptimalSubvarieties.submoduleDef_14 T).toSubmodule.map (matrixLinearDef_526 ℚ)) (zero_mem _) (fun _ _ => add_mem)
      (fun c _ => Submodule.smul_mem _ c) (by
        rintro _ _ ⟨A, a, rfl⟩ ⟨A', a', rfl⟩
        obtain ⟨_, p⟩ := polynomial_rings_ne_zero_lem_164.1 (pm A a)
        obtain ⟨_, p'⟩ := polynomial_rings_ne_zero_lem_164.1 (pm A' a')
        exact ⟨_, matrix_linear_mem_of_submodule_lem_232 a a', (matrix_linear_eq_lem_5698 _ _).trans (by rw [matrix_linear_eq_lem_13980 p p', matrix_linear_eq_lem_13980 p' p]; rfl)⟩)
    have : MatrixLinearNs2372.submoduleDef_14 (tau_2 T) ≤ I := ((core_arithmetic_le_lem_2090 g).2.2.2.2 _ h.2).2 I ((matrix_linear_iff_of_submodule_matrix_lem (U := I.toSubmodule)).1
      (F.matrix_linear_eq_lem_10328 h ▸ matrix_linear_mem_of_submodule_matrix_lem_38.2 fun l => ⟨_, mvpoly_poly_iff_lem_178.1 (F.matrix_linear_eq_lem_13516 h).2.2 l, rfl⟩))
    rw [core_arithmetic_le_lem_5742]
    refine (matrix_linear_iff_of_submodule_matrix_lem (U := I.toSubmodule)).2 (submodule_iff_lem_134 this (hw ⟨hT'.1.2, matrix_linear_mem_lem_2760 (submodule_le_lem_38 (h_step_hyp_27536 := contDef_4 r 𝔨) (fun A hA =>
      ⟨polynomial_rings_ne_zero_lem_164.1 (matrix_linear_prop_lem_2132.2.1 A hA), ?_⟩) hT'.2) core_arithmetic_le_lem_5742⟩).2)
    obtain ⟨a, ha, _, -, _, -, rfl⟩ := (F.mk_iff det_eq_lem_342 _).1 hA
    rwa [F.matrix_linear_eq_lem_12902]
  · change coreArithmeticDef_926 ℂ A * coreArithmeticDef_926 ℂ w - coreArithmeticDef_926 ℂ w * coreArithmeticDef_926 ℂ A ∈ _
    rw [← matrix_eq_lem_2582, ← matrix_eq_lem_2582, ← matrix_eq_lem_770]
    obtain ⟨_, p⟩ := polynomial_rings_ne_zero_lem_164.1 (matrix_linear_prop_lem_2132.2.1 A hA)
    obtain ⟨a, -, b, hb, S, hS, s⟩ := (F.mk_iff det_eq_lem_342 _).1 (normSumDef_16 A hA)
    have := congrArg artin_galois_mem_lem_1100 s
    rw [F.matrix_linear_eq_lem_12902, matrix_linear_eq_lem_5698, matrix_linear_eq_lem_13980 p abelianHeightsDef_260, matrix_linear_eq_lem_13980 abelianHeightsDef_260 p, complexAnalyticDef_38, mul_zero, zero_mul, sub_self] at this
    rw [s, ← this]
    have k := add_mem (linear_recurrence_eq_lem_320 b hb) (linear_recurrence_eq_lem_500 S hS)
    simp only [Prod.mk_add_mk, add_zero, zero_add] at k
    exact submodule_le_lem_112 k

def IsMatrixLinearSubsetPred2 (𝔲 : Sub r) (𝔫 : Lie (g + r)) (T : ArtinGaloisNs1088 (g + r)) : Prop := OptimalSubvarieties.ArtinGaloisNs1668 𝔫 T ∧ OptimalSubvarieties.submoduleAbsDef 𝔫 T ⊆ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T ∧
  ¬ OptimalSubvarieties.submoduleAbsDef 𝔫 T ⊆ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T
theorem MatrixLinearNs718.matrix_linear_prop_lem_2406 (F : MatrixLinearNs718) {𝔲 : Sub r} {α : AbelianHeightsNs14 (g + r) ℚ} (p : IsMatrixLinearMemPred2 α) {𝔫 h_step_hyp_35684 : Lie (g + r)} (c : MatrixLinearNs2372.CoreArithmeticNs3204 α 𝔫 h_step_hyp_35684) {T}
    (h : IsMatrixLinearSubsetPred2 𝔲 𝔫 T) : IsMatrixLinearSubsetPred2 𝔲 h_step_hyp_35684 (artinGaloisDef_1512 α T) := by
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := F.val_fld_2816 g r α p
  have m := h.1.1
  refine ⟨((polynomial_rings_le_lem_1128 _ _ c).2.2 T m).1 h.1, ?_, fun k => h.2.2 fun x hx => ?_⟩
  · rw [← ((polynomial_rings_le_lem_1128 _ _ c).2.2 T m).2.2.1, ← ((polynomial_rings_le_lem_1128 _ _ (a3 𝔲 T m)).2.2 T m).2.2.1]; exact Set.image_mono h.2.1
  · rw [← ((polynomial_rings_le_lem_1128 _ _ c).2.2 T m).2.2.1, ← ((polynomial_rings_le_lem_1128 _ _ (a2 𝔲)).2.2 T m).2.2.1] at k
    obtain ⟨y, hy, e⟩ := k ⟨x, hx, rfl⟩
    have i : ∀ z ∈ absDef_574 g r, artinGaloisDef_1512 α⁻¹ (artinGaloisDef_1512 α z) = z := fun z hz => by
      rw [← ((F.val_fld_1812 g r z hz).2.2.2 α p).2.2 _ a1, nonsing_inv_mul _ (SymplecticGroup.symplectic_det p.1),
        ((F.sqrtNormIntegralDef _).2.2.1 z).1]
    rwa [← i x hx.1, ← e, i y hy.1]
theorem matrix_linear_exists_of_det_lem_2 {G : ℕ} {α : AbelianHeightsNs14 G ℚ} (d : IsUnit α.det) (a : Lie G) : ∃ b, MatrixLinearNs2372.CoreArithmeticNs3204 α a b :=
  ⟨matrixLinearDef_438 (fun A => α⁻¹ * A * α ∈ a) (by simp) (fun _ _ h k => by simpa [mul_add, add_mul] using add_mem h k)
    (fun c _ h => by simpa using a.smul_mem c h) fun x y h k => by
      convert matrix_linear_mem_of_submodule_lem_232 h k using 1
      linear_combination (norm := noncomm_ring) α⁻¹ * y * mul_nonsing_inv _ d * x * α - α⁻¹ * x * mul_nonsing_inv _ d * y * α,
    fun A => by
      change _ ↔ α⁻¹ * (α * A * α⁻¹) * α ∈ a
      rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul _ d, one_mul, mul_assoc, nonsing_inv_mul _ d, mul_one]⟩
section
variable {m n k : Type} {P a b : ℕ}
def MatrixLinearNs1146 (K : ℕ) (A : Matrix m n ℚ) : Prop := ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ K) ∧ B.map (Int.cast : ℤ → ℚ) = A
theorem MatrixLinearNs1146.up {A : Matrix m n ℚ} (h : MatrixLinearNs1146 a A) (k : a ≤ b) : MatrixLinearNs1146 b A :=
  h.imp fun _ x => ⟨fun i j => (x.1 i j).trans (by exact_mod_cast k), x.2⟩
theorem MatrixLinearNs1146.mul [Fintype n] {A : Matrix m n ℚ} {B : Matrix n k ℚ} (hn : Fintype.card n ≤ P) (h : MatrixLinearNs1146 (P ^ a) A)
    (k : MatrixLinearNs1146 (P ^ b) B) : MatrixLinearNs1146 (P ^ (a + b + 1)) (A * B) := by
  obtain ⟨A, a1, rfl⟩ := h
  obtain ⟨B, mvpoly_poly_eq_lem_1986, rfl⟩ := k
  refine ⟨A * B, val_abs_le_lem_4.1 (artin_galois_le_lem_50 (norm_le_lem_362 (val_abs_le_lem_4.2 a1) (val_abs_le_lem_4.2 mvpoly_poly_eq_lem_1986)) ?_), Matrix.map_mul (f := Int.castRingHom ℚ)⟩
  rw [pow_succ', pow_add]; exact_mod_cast Nat.mul_le_mul_right _ hn
theorem MatrixLinearNs1146.core_arithmetic_prop_lem_12 {A B : Matrix m n ℚ} (hP : 2 ≤ P) (h : MatrixLinearNs1146 (P ^ a) A) (k : MatrixLinearNs1146 (P ^ a) B) : MatrixLinearNs1146 (P ^ (a + 1)) (A - B) := by
  obtain ⟨A, a1, rfl⟩ := h
  obtain ⟨B, mvpoly_poly_eq_lem_1986, rfl⟩ := k
  refine ⟨A - B, val_abs_le_lem_4.1 (artin_galois_le_lem_50 (matrix_eq_lem_338 (val_abs_le_lem_4.2 a1) (val_abs_le_lem_4.2 mvpoly_poly_eq_lem_1986)) ?_), by ext; simp⟩
  rw [pow_succ', ← two_mul]; exact_mod_cast Nat.mul_le_mul_right _ hP
theorem MatrixLinearNs1146.mvpoly_poly_eq_lem_14 {A : Matrix m n ℚ} (h : MatrixLinearNs1146 a A) : MatrixLinearNs1146 a (-A) := by
  obtain ⟨A, a1, rfl⟩ := h
  exact ⟨-A, by simpa using a1, by ext; simp⟩
theorem MatrixLinearNs1146.mvpoly_poly_eq_lem_4 {A : Matrix m n ℚ} (h : MatrixLinearNs1146 a A) : MatrixLinearNs1146 a Aᵀ := by
  obtain ⟨A, a1, rfl⟩ := h
  exact ⟨Aᵀ, fun i j => a1 j i, rfl⟩
theorem MatrixLinearNs1146.smul {A : Matrix m n ℚ} {c : ℕ} (hc : c ≤ P) (h : MatrixLinearNs1146 (P ^ a) A) : MatrixLinearNs1146 (P ^ (a + 1)) ((c : ℚ) • A) := by
  obtain ⟨A, a1, rfl⟩ := h
  refine ⟨(c : ℤ) • A, fun i j => ?_, by ext; simp⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, pow_succ', Nat.cast_mul]
  exact mul_le_mul (by exact_mod_cast hc) (a1 i j) (abs_nonneg _) (by positivity)
theorem matrix_eq_lem_1320 : MatrixLinearNs1146 a (0 : Matrix m n ℚ) := ⟨0, by simp, Matrix.map_zero _ Int.cast_zero⟩
theorem matrix_abs_lt_lem_74 : MatrixLinearNs1146 (P ^ 0) (J (Fin g) ℚ) := ⟨J (Fin g) ℤ, by
  rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp, by
  ext (i | i) (j | j) <;> simp [J, one_apply]⟩
theorem MatrixLinearNs1146.matrixLinearDef_962 {p q : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} (hP : 2 ≤ P) (hn : Fintype.card (artinGaloisDef_1040 g) ≤ P) (h : MatrixLinearNs1146 (P ^ a) p) (k : MatrixLinearNs1146 (P ^ a) q) :
    MatrixLinearNs1146 (P ^ (a + 0 + 1 + a + 1 + 1)) (matrixLinearDef_962 p q) := ((k.mvpoly_poly_eq_lem_4.mul hn matrix_abs_lt_lem_74).mul hn h).core_arithmetic_prop_lem_12 hP ((h.mvpoly_poly_eq_lem_4.mul hn matrix_abs_lt_lem_74).mul hn k)
theorem MatrixLinearNs1146.linearRecurrenceDef {x : AbelianHeightsNs14 g ℚ} {v : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} {S : MatrixLinearNs1734 r ℚ} (hP : 2 ≤ P) (hn : Fintype.card (artinGaloisDef_1040 g) ≤ P) (h1 : MatrixLinearNs1146 (P ^ a) x)
    (h2 : MatrixLinearNs1146 (P ^ a) v) (h3 : MatrixLinearNs1146 (P ^ a) S) : MatrixLinearNs1146 (P ^ (a + 0 + 1)) (linearRecurrenceDef 0 x v S) := by
  have u : P ^ a ≤ P ^ (a + 0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (h2.mvpoly_poly_eq_lem_4.mul hn matrix_abs_lt_lem_74).mvpoly_poly_eq_lem_14
  obtain ⟨x, x1, rfl⟩ := h1.up u
  obtain ⟨S, s1, rfl⟩ := h3.up u
  obtain ⟨V, v1, v2⟩ := h2.up u
  rw [OptimalSubvarieties.linearRecurrenceDef, ← matrix_linear_ne_zero_lem_38, ← v2]
  generalize P ^ (a + 0 + 1) = K at *
  refine ⟨reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (fromBlocks x (fromCols 0 V) (fromRows Z 0) (fromBlocks 0 S 0 0)), fun i j => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
    obtain ⟨j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [x1, s1, v1, matrix_linear_mem_lem_1776]
  · ext i j
    obtain ⟨i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
    obtain ⟨j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [core_arithmetic_eq_lem_17920]
end

end OptimalSubvarieties.MatrixLinearNs1842.G
