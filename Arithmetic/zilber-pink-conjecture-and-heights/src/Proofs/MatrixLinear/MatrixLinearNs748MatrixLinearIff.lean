import Proofs.MatrixLinear.MatrixLinearNs748FinrankLePred22
import Proofs.CoreArithmetic.MatrixLinearNs1854CoreArithmetic3652

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854
open MatrixLinearNs790 (artinGaloisDef_26 matrixNormSumDef artinGaloisDef_98 MatrixLinearNs2040 Std InjTypeclass)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_linear_iff_lem_368 (𝔩 : Lie g) {a b} (ha : a ∈ 𝔩) (hb : b ∈ 𝔩) : a * b - b * a ∈ 𝔩 := 𝔩.lie_mem ha hb
theorem submodule_iff_lem_76 (𝔩 : Lie g) (a) : a ∈ 𝔩.normalizer ↔ ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔩 := 𝔩.mem_normalizer_iff a

theorem polynomial_rings_ne_zero_lem_164 (m1 : IsMatrixLinearIffPred110) (val_fld_5106 : IsMatrixLinearIffPred6) (A : AbelianHeightsNs14 (g + r) ℚ) : A ∈ LieSubalgebra.lieSpan ℚ _ {A : AbelianHeightsNs14 (g + r) ℚ | IsTensorLiouvilleExistsPred10 A} ↔
    ∃ c a v S, PolynomialRingsNs660 a ∧ S.IsSymm ∧ A = linearRecurrenceDef c a v S := by
  obtain ⟨𝔭, h, -⟩ := (val_fld_5106 g r).2.1
  rw [show {A : AbelianHeightsNs14 (g + r) ℚ | IsTensorLiouvilleExistsPred10 A} = 𝔭 from Set.ext fun A => (h A).symm, LieSubalgebra.lieSpan_eq, h]
  exact ⟨fun ⟨a, c, h⟩ => ⟨-c, ((m1 g r).2.1 ℚ A _).1 ⟨a, by simpa using h⟩⟩,
    fun ⟨c, h⟩ => (((m1 g r).2.1 ℚ A c).2 h).imp_right fun h => ⟨_, h⟩⟩

theorem matrix_linear_iff_lem_1004 (f : Frame) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (a : AbelianHeightsNs14 g ℚ) : a ∈ InjTypeclass (-artinGaloisDef_132 τ) ↔ ∀ m ∈ MatrixLinearNs2372.submoduleDef_14 τ, m * a = a * m := by
  obtain ⟨am, le⟩ := (f.val_fld_1586 g).2.2.2.2 τ hτ
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (f.val_fld_1586 g).2.2.2.1 {a}
  simp only [Set.mem_singleton_iff, forall_eq] at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  simp only [InjTypeclass, Set.mem_setOf, neg_mul, mul_neg, neg_inj, ← matrix_linear_mem_lem_1776]
  exact ⟨fun h => le 𝔷 ((matrix_linear_ne_zero_lem_38 _).2 h), fun h => (matrix_linear_ne_zero_lem_38 _).1 (Submodule.span_mono (Set.image_mono h) am.2.2)⟩

theorem linear_recurrence_le_lem_22 (f : Frame) {τ : ArtinGaloisNs1088 g} {𝔩} (h : WittSubspaceNs20 𝔩 τ) (a : AbelianHeightsNs14 g ℚ) :
    (∀ m ∈ MatrixLinearNs2372.submoduleDef_14 τ, a * m - m * a ∈ MatrixLinearNs2372.submoduleDef_14 τ) ↔ ∃ b ∈ 𝔩, a - b ∈ InjTypeclass (-artinGaloisDef_132 τ) := by
  have hτ := h.1.1.1
  obtain ⟨am, le⟩ := (f.val_fld_1586 g).2.2.2.2 τ hτ
  have en := matrix_linear_iff_lem_1004 f hτ
  refine ⟨fun H => ?_, fun ⟨b, hb, e⟩ m hm => ?_⟩
  · have no := ((f.val_fld_4274 g τ).2.1 _ am).1
    obtain ⟨N, MatrixLinearNs996, D⟩ := (f.val_fld_2330 g _ τ no).2.2.1
    obtain ⟨e, z, e0, hz⟩ := MatrixLinearNs790.core_arithmetic_exists_lem_770 a
    obtain ⟨B, hB, o⟩ := D z
    have hc := (MatrixLinearNs2372.submoduleDef_14 τ).smul_mem ((N : ℚ) * e)⁻¹ hB
    replace o : ∀ Y ∈ MatrixLinearNs2372.submoduleDef_14 τ, ((a - ((N : ℚ) * e)⁻¹ • combinatoricsGraphDef_32 B) * Y).trace = 0 := fun Y hY => by
      have := congrArg (((N : ℚ) * e)⁻¹ • ·) (o Y hY)
      rwa [show combinatoricsGraphDef_32 z = _ from hz.symm, smul_smul, smul_zero, ← trace_smul, ← Matrix.smul_mul, smul_sub,
        inv_smul_smul₀ (by positivity)] at this
    generalize ((N : ℚ) * e)⁻¹ • combinatoricsGraphDef_32 B = c at hc o
    obtain ⟨b, hb, e⟩ := (T.matrix_linear_eq_lem_266 f.val_fld_5668 f.val_fld_4420 f.val_fld_1586 f.val_fld_2330 f.val_fld_5750 f.val_fld_4048 f.val_fld_4274 g τ hτ).2.2.2.1 𝔩 h c hc
    refine ⟨b, hb, (en _).2 fun m hm => ?_⟩
    have e1 := (en (c - b)).1 ((neg_mul _ _).trans ((congrArg _ e).trans (mul_neg _ _).symm)) m hm
    have e2 := matrix_linear_eq_zero_lem_812 f.val_fld_2330 no ((a - c) * m - m * (a - c)) (by
      rw [show (a - c) * m - m * (a - c) = a * m - m * a - (c * m - m * c) by noncomm_ring]
      exact sub_mem (H m hm) (matrix_linear_iff_lem_368 _ hc hm)) fun y hy => (T.matrix_linear_eq_lem_5754 _ _ _).trans (o _ (matrix_linear_iff_lem_368 _ hm hy))
    clear * - e1 e2
    linear_combination (norm := noncomm_ring) e1 - e2
  · convert matrix_linear_iff_lem_368 _ (h.2.1 hb) hm using 1
    linear_combination (norm := noncomm_ring) -(en _).1 e m hm

theorem matrix_linear_eq_lem_1078 (x : Ext) : IsSubmoduleAbsIffPred6 := by
  obtain ⟨f, -, -, ⟨m1, -, -, -, val_fld_5106, -⟩, -⟩ := x
  intro g r τ 𝔩 U L hl det_eq_lem_342 A
  have mem := ((m1 g r).2.2.2 true _ _ _ det_eq_lem_342).1
  have matrix_linear_le_of_matrix_lem_2 := fun c c' a a' v v' S S' => ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2
  rw [LieSubalgebra.mem_inf, polynomial_rings_ne_zero_lem_164 m1 val_fld_5106, submodule_iff_lem_76]
  refine ⟨fun ⟨H, c, a, v, S, sp, _, e⟩ => ?_, fun ⟨c, a, v, core_arithmetic_eq_lem_15176, S, hS, e, sp, no, st⟩ =>
    ⟨fun B hB => ?_, c, a, v, S, sp, det_eq_lem_342.2.1 S hS, e⟩⟩
  · replace H : ∀ c' : ℚ, ∀ m ∈ MatrixLinearNs2372.submoduleDef_14 τ, ∀ w ∈ U, a * m - m * a ∈ MatrixLinearNs2372.submoduleDef_14 τ ∧ a * w - m * v + c' • v - c • w ∈ U ∧
        matrixLinearDef_962 v w + (2 * c') • S - (2 * c) • 0 ∈ L := fun c' m hm w hw => by
      have := H _ ((mem _).2 ⟨c', by simp, m, hm, w, hw, 0, zero_mem _, rfl⟩)
      rw [e, matrix_linear_le_of_matrix_lem_2 _ _ _ _ _ _ _ _ sp (det_eq_lem_342.1 m hm)] at this
      obtain ⟨_, -, _, h1, _, h2, _, h3, e⟩ := (mem _).1 this
      obtain ⟨-, rfl, rfl, rfl⟩ := ((m1 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 e
      exact ⟨h1, h2, h3⟩
    obtain ⟨-, h1, h2⟩ := H 1 0 (zero_mem _) 0 (zero_mem _)
    refine ⟨c, a, v, by simpa using h1, S, (L.smul_mem_iff (two_ne_zero' ℚ)).1 (by simpa [matrixLinearDef_962] using h2), e, sp,
      (linear_recurrence_le_lem_22 f hl a).1 fun m hm => (H 0 m hm 0 (zero_mem _)).1, fun w hw => ?_⟩
    simpa using add_mem (H 0 0 (zero_mem _) w hw).2.1 (U.smul_mem c hw)
  · obtain ⟨c', -, m, hm, w, hw, S', hS', rfl⟩ := (mem B).1 hB
    rw [e, matrix_linear_le_of_matrix_lem_2 _ _ _ _ _ _ _ _ sp (det_eq_lem_342.1 m hm)]
    exact (mem _).2 ⟨0, by simp, _, (linear_recurrence_le_lem_22 f hl a).2 no m hm, _, sub_mem (add_mem (sub_mem (st w hw)
      (det_eq_lem_342.2.2.1 m hm v core_arithmetic_eq_lem_15176)) (U.smul_mem _ core_arithmetic_eq_lem_15176)) (U.smul_mem _ hw), _, sub_mem (add_mem (det_eq_lem_342.2.2.2 v core_arithmetic_eq_lem_15176 w hw)
        (L.smul_mem _ hS)) (L.smul_mem _ hS'), rfl⟩

end OptimalSubvarieties.MatrixLinearNs748
