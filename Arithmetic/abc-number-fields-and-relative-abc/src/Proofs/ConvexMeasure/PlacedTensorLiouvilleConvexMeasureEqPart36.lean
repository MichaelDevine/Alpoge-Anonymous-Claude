module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart42
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleHomConvexMeasureEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs2024
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

theorem convex_measure_eq_lem_4962 {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) :
    ConvexMeasureNs1758.hom φ hφ (ConvexMeasureNs1758.gen Λ f 𝔟 h) = ConvexMeasureNs1758.gen Λ f (𝔟.hom φ) ((𝔟.convex_measure_iff_lem_358 φ hφ).2.1.2 h) :=
  ConvexMeasureNs1758.ext fun _ => (𝔟.matrix_eq_lem_2718 φ hφ _).symm

section h_step_hyp_48266
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem convex_measure_eq_lem_1356 (f : ℕ) : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.matrix_linear_exists_of_poly_lem f (γ • s) = γ' • Λ.matrix_linear_exists_of_poly_lem f s := by
  let ψ : K →+* K := (Λ.φ.symm : K →+* K) ^ f
  have e : Λ.matrix_linear_exists_of_poly_lem f = OnePoint.map ψ := by rw [ConvexMeasureNs412.matrix_linear_exists_of_poly_lem, RingHom.coe_pow]; rfl
  exact ⟨_, fun s => by rw [e, OnePoint.map_smul]⟩

theorem convex_measure_eq_lem_2106 {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.matrix_linear_exists_of_poly_lem f (γ • s) = γ' • Λ.matrix_linear_exists_of_poly_lem f s) (𝔟 : MatrixLinearNs1896 M)
    (h : 𝔟.ConvexMeasureNs128) : ConvexMeasureNs1758.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ (ConvexMeasureNs1758.gen Λ f 𝔟 h) = ConvexMeasureNs1758.gen Λ f (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ') ((𝔟.convex_measure_iff_lem_18 γ').2.1.2 h) := ConvexMeasureNs1758.ext fun s => by
  change 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (Λ.matrix_linear_exists_of_poly_lem f (γ • s))) = (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ').convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (Λ.matrix_linear_exists_of_poly_lem f s))
  obtain ⟨u, hu, e⟩ := convex_measure_eq_lem_1706 γ' (Λ.matrix_linear_exists_of_poly_lem f s)
  rw [𝔟.convex_measure_eq_lem_1338, e, 𝔟.convex_measure_le_lem_1786 _ hu, hγ]
end h_step_hyp_48266

omit [Infinite K] in
theorem tendsto_prime_ne_zero_lem (i : ℕ) : Λ.q ^ i ≠ 0 := (pow_pos Λ.q_pos i).ne'

namespace ConvexMeasureNs1700
variable {j : ℕ} {s : OnePoint K} {c c' : ConvexMeasureNs20 M} {F F' : ConvexMeasureNs1758 Λ M →o M.Sub Unit} (hF : ConvexMeasureNs1700 j s c F)
include hF

theorem polynomial_rings_prop_lem_2038 (x : ConvexMeasureNs1758 Λ M) : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' (F x) := by
  refine c.matrix_linear_eq_lem_3368.abs_subset_lem_22.2.2.2.2 fun ε hε => ?_
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, sum_ne_zero_of_abs_lem⟩ := convex_measure_mem_lem_114 j x ε hε
  refine ⟨_, ?_, (hF.cont_le_lem_22 _ _).trans_lt sum_ne_zero_of_abs_lem⟩
  have abs_le_lem_984 := 𝔟.convex_measure_eq_zero_lem_156 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem (j + i) s)) (c.smul (Λ.q ^ i))
  rw [FilteredRingGrading.ConvexMeasureShiftNs2, matrix_linear_eq_lem_13718, matrix_linear_ne_zero_lem_238, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, ← mul_add, mul_eq_zero] at abs_le_lem_984
  rw [hF.gen]
  exact abs_le_lem_984.resolve_left (by exact_mod_cast tendsto_prime_ne_zero_lem i)

theorem mvpoly_poly_eq_lem_20 (hz : c.z = 0) (x : ConvexMeasureNs1758 Λ M) : F x = x.1 s := by
  refine convex_measure_eq_of_mono_lem_12 j F.mono (ConvexMeasureNs1758.ev s).mono hF.val (ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 s) (fun i 𝔟 h => ?_) x
  rw [hF.gen, convexMeasureDef_212, 𝔟.convex_measure_eq_lem_6418 (lin_indep_det_exists_of_matrix_lem _) _ (by rw [matrix_linear_eq_lem_13718, hz, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2])]
  change _ = 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (Λ.matrix_linear_exists_of_poly_lem (j + i) s))
  rcases matrix_linear_iff_lem_802 (Λ.matrix_linear_exists_of_poly_lem (j + i) s) with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, 𝔟.convex_measure_le_lem_1786 _ (neg_ne_zero.2 one_ne_zero)]

theorem computable_eq_lem_30 : ConvexMeasureNs1700 (j + 1) s (c.smul Λ.q) F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [Nat.add_assoc, hF.gen]
  exact convex_measure_eq_lem_2452 _ (by rw [convex_measure_eq_lem_6022, pow_add, pow_one, mul_comm]) (by rw [convex_measure_eq_lem_1818, pow_add, pow_one, mul_comm])

theorem congr (m : ℤ) (hz : c'.z = c.z.convex_measure_eq_lem_126 m) (hz' : c'.z' = c.z'.convex_measure_eq_lem_126 (-m)) : ConvexMeasureNs1700 j s c' F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [hF.gen]
  refine (𝔟.convex_measure_eq_lem_4138 (lin_indep_det_exists_of_matrix_lem _) _ (lin_indep_det_exists_of_matrix_lem _) (one_smul K _).symm _ ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
  · rw [matrix_linear_eq_lem_13718, matrix_linear_eq_lem_13718, hz, convex_measure_eq_lem_212 (tendsto_prime_ne_zero_lem i), Int.cast_mul, Int.cast_natCast]
  · rw [matrix_linear_ne_zero_lem_238, matrix_linear_ne_zero_lem_238, hz', convex_measure_eq_lem_212 (tendsto_prime_ne_zero_lem i), Int.cast_mul, Int.cast_natCast, mul_neg]

theorem convex_measure_mem_lem_14 (hF' : ConvexMeasureNs1700 j s c F') (x : ConvexMeasureNs1758 Λ M) : F x = F' x :=
  convex_measure_eq_of_mono_lem_12 j F.mono F'.mono hF.val hF'.val (fun i 𝔟 h => (hF.gen i 𝔟 h).trans (hF'.gen i 𝔟 h).symm) x

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_20 [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : ConvexMeasureNs1700 j t c F') (e : s = γ • t) (x : ConvexMeasureNs1758 Λ M) :
    F' (ConvexMeasureNs1758.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ x) = F x := by
  refine convex_measure_eq_of_mono_lem_12 j (F := fun x => F' (ConvexMeasureNs1758.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ x)) (F'.mono.comp (ConvexMeasureNs1758.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).monotone) F.mono
    (fun x => (hF'.val _).trans (ConvexMeasureNs1758.convex_measure_eq_lem_2806 γ x)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := convex_measure_eq_lem_1356 (Λ := Λ) γ (j + i)
  rw [convex_measure_eq_lem_2106 γ hγ, hF'.gen, hF.gen, e, convexMeasureDef_212, convexMeasureDef_212, convex_measure_eq_lem_4794, hγ]

theorem hom {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) {d : ConvexMeasureNs20 N} {G : ConvexMeasureNs1758 Λ N →o N.Sub Unit}
    (hG : ConvexMeasureNs1700 j s d G) (hz : d.z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z) (hz' : d.z' = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z') (x : ConvexMeasureNs1758 Λ M) :
    G (ConvexMeasureNs1758.hom φ hφ x) = φ.app Unit (F x) := by
  refine convex_measure_eq_of_mono_lem_12 j (L := N.Sub Unit) (F := fun x => G (ConvexMeasureNs1758.hom φ hφ x)) (G := fun x => φ.app Unit (F x))
    (G.mono.comp (ConvexMeasureNs1758.hom φ hφ).mono) (fun _ _ h => φ.mono (F.mono h))
    (fun x => (hG.val _).trans (ConvexMeasureNs1758.convex_measure_eq_lem_6240 φ hφ x)) (fun x => (hφ _).trans (hF.val x)) (fun i 𝔟 h => ?_) x
  rw [convex_measure_eq_lem_4962, hG.gen, hF.gen]
  refine 𝔟.convex_measure_prop_lem_840 (lin_indep_det_exists_of_matrix_lem _) _ φ hφ _ ?_ ?_
  · rw [matrix_linear_eq_lem_13718, matrix_linear_eq_lem_13718, hz, ConvexMeasureNs826.matrix_linear_prop_lem_2170, ConvexMeasureNs826.matrix_linear_prop_lem_2170, FilteredRingGrading.convex_measure_eq_zero_lem_1044]
  · rw [matrix_linear_ne_zero_lem_238, matrix_linear_ne_zero_lem_238, hz', ConvexMeasureNs826.matrix_linear_prop_lem_2170, ConvexMeasureNs826.matrix_linear_prop_lem_2170, FilteredRingGrading.convex_measure_eq_zero_lem_1044]

theorem convex_measure_le_lem_2732 (hF' : ConvexMeasureNs1700 j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, CombinatoricsGraphNs2 A B (c.z.step a) ∧ CombinatoricsGraphNs2 A B (c.z'.step a) ∧ CombinatoricsGraphNs2 A B (c'.z.step a) ∧
      CombinatoricsGraphNs2 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : ConvexMeasureNs1758 Λ M) :
    ConvexMeasureNs2062.convexMeasureDef_34 (F x) (F' x) ≤ 4 * ConvexMeasureNs826.matrixLinearDef_900 B := by
  refine ConvexMeasureNs2062.core_arithmetic_le_lem_3214 (convex_measure_mem_lem_114 j) (f := fun x => ConvexMeasureNs2062.convexMeasureDef_34 (F x) (F' x))
    (fun x ε hε => ⟨ε / 2, half_pos hε, fun y sum_ne_zero_of_abs_lem => ?_⟩) ?_ x
  · linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (F x) (F y) (F' x), ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (F y) (F' y) (F' x), hF.cont_le_lem_22 x y,
      hF'.cont_le_lem_22 y x, ConvexMeasureNs2062.convex_measure_le_lem_2826 y x]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    have hq : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (tendsto_prime_ne_zero_lem i)
    rw [hF.gen, hF'.gen]
    refine 𝔟.convex_measure_le_lem_3666 (lin_indep_det_exists_of_matrix_lem _) _ _ hAB (fun a => ?_) fun a => ?_
    all_goals simp only [matrix_linear_eq_lem_13718, matrix_linear_ne_zero_lem_238, FilteredRingGrading.convex_measure_eq_lem_7182 hq]
    exacts [hs _, he _]

end ConvexMeasureNs1700

end ConvexMeasureNs2026.ConvexMeasureNs2024
end PlacedTensorLiouville
