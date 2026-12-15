import Proofs.PolynomialRings.YArtinGaloisNs2734
import Proofs.ArtinGalois.ArtinGaloisNs3108MvpolyPolyLe
import Proofs.MatrixLinear.YMatrixLinearExists
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs762.Y
open MvPolynomial IntermediateField DynamicalSetting Set UniformBounds.ArtinGaloisNs3108
open UniformBounds.GeneralPosition (CutOutInWeight points_2)
open UniformPoints2.W (SchemesCurvesNs264 AbelianHeightsNs314 core_arithmetic_le_lem_1754)

theorem core_arithmetic_exists_lem_36 {k : Type} [Field k] [CharZero k] {N δ c : ℕ} (t : Set k)
    (H : ∀ X : Set (Fin N → k), (∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ ∧ ∀ α, A.coeff α ∈ (adjoin ℚ t : Set k)) ∧ X = {x | ∀ A ∈ T, eval x A = 0}) →
      (∃ e, UniformBounds.GeneralPosition.Dominates e X) → UniformPoints2.CoreArithmeticNs198 c (adjoin ℚ t : Set k) X) (Z : Set (Fin N → k)) (matrixLinearDef_836 : CutOutInWeight δ Z) (dom : ∃ e, UniformBounds.GeneralPosition.Dominates e Z) :
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ max δ c ∧ (∃ x ∈ Z, eval x P ≠ 0) ∧ ∀ x ∈ points_2 (adjoin ℚ t : Set k) Z, eval x P = 0 := by
  obtain ⟨T, hT, IsConvexMeasureExistsPred82⟩ := matrixLinearDef_836
  obtain ⟨h_step_hyp_45980, h_step_hyp_61992⟩ : ∃ h_step_hyp_45980 : Set (MvPolynomial (Fin N) k), h_step_hyp_45980 = {B | (B.totalDegree ≤ δ ∧ ∀ α, B.coeff α ∈ (adjoin ℚ t : Set k)) ∧ ∀ x ∈ points_2 (adjoin ℚ t : Set k) Z, eval x B = 0} := ⟨_, rfl⟩
  by_cases h : ∀ B ∈ h_step_hyp_45980, ∀ x ∈ Z, eval x B = 0
  · have e : Z = {x | ∀ A ∈ h_step_hyp_45980, eval x A = 0} := Subset.antisymm (fun x hx B hB => h B hB x hx) fun y hy => by
      rw [IsConvexMeasureExistsPred82]
      intro A hA
      obtain ⟨n, u, B, li, dg, eA⟩ := matrix_linear_exists_lem_22 (Ω := adjoin ℚ t) A
      have coreArithmeticDef_2210 : ∀ i, map (algebraMap (adjoin ℚ t) k) (B i) ∈ h_step_hyp_45980 := fun i => by
        rw [h_step_hyp_61992]
        refine ⟨⟨(Finset.sup_mono (support_map_subset _ _)).trans ((dg i).trans (hT A hA)), fun α => by rw [coeff_map]; exact Subtype.mem _⟩, fun x hx => ?_⟩
        have ex : x = algebraMap (adjoin ℚ t) k ∘ fun j => (⟨x j, hx.2 j⟩ : adjoin ℚ t) := rfl
        have z : eval x A = 0 := (IsConvexMeasureExistsPred82 ▸ hx.1 : x ∈ {x | ∀ A ∈ T, eval x A = 0}) A hA
        rw [eA, ex] at z
        rw [ex, ← map_eval, (sum_iff_of_mvpoly_poly_lem_2 li B _).1 z i, map_zero]
      rw [eA, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hy _ (coreArithmeticDef_2210 i), mul_zero]
    obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := H Z ⟨h_step_hyp_45980, fun A hA => (h_step_hyp_61992 ▸ hA : A ∈ {B | _}).1, e⟩ dom
    exact ⟨P, p1.trans (le_max_right _ _), p2, core_arithmetic_ne_zero_lem_70⟩
  · push_neg at h
    obtain ⟨B, hB, x, hx, n⟩ := h
    rw [h_step_hyp_61992] at hB
    exact ⟨B, hB.1.1.trans (le_max_left _ _), ⟨x, hx, n⟩, hB.2⟩

def ArtinGaloisNs2372 (c₁ c₂ : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, δ => c₁ δ
  | n + 1, δ => max δ (c₁ δ) * (ArtinGaloisNs2372 c₁ c₂ n (max (max δ (c₁ δ)) (c₂ (max δ (c₁ δ)))) + 1) + (max δ (c₁ δ) + ArtinGaloisNs2372 c₁ c₂ n (max (max δ (c₁ δ)) (c₂ (max δ (c₁ δ)))))

theorem matrix_linear_ne_zero_lem_490 {k : Type} [Field k] {N : ℕ} (Ω : Set k) (c₁ c₂ : ℕ → ℕ)
    (comp : ∀ δ, N ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ c₁ δ ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight (c₁ δ) Z)
    (threeSiteGhzOrWittVar : ∀ δ, N ≤ δ → ∀ Z : Set (Fin N → k), CutOutInWeight δ Z → (∃ e, UniformBounds.GeneralPosition.Dominates e Z) → ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ max δ (c₂ δ) ∧ (∃ x ∈ Z, eval x P ≠ 0) ∧
      ∀ x ∈ points_2 Ω Z, eval x P = 0) (n : ℕ) : ∀ δ, N ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight δ X → (∀ Z, Irred X Z → (N : ℕ∞) < (IsMvpolyPolyIdealIffPred26 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ ArtinGaloisNs2372 c₁ c₂ n δ ∧ points_2 Ω X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight (ArtinGaloisNs2372 c₁ c₂ n δ) Z ∧ ∀ e, ¬ UniformBounds.GeneralPosition.Dominates e Z := by
  induction n with
  | zero =>
    intro δ hN X c h
    obtain ⟨𝒵, h1, h2, h3⟩ := comp δ hN X c
    refine ⟨𝒵, h1, fun x hx => h2.ge hx.1, fun Z IsConvexMeasureExistsPred82 => ((h Z (h3 Z IsConvexMeasureExistsPred82).1).not_ge ?_).elim⟩
    simpa using artin_galois_le_lem_734 (h3 Z IsConvexMeasureExistsPred82).1
  | succ n ih =>
    intro δ hN X c h
    obtain ⟨B₁, e₁⟩ : ∃ B₁, B₁ = max δ (c₁ δ) := ⟨_, rfl⟩
    obtain ⟨B₂, e₂⟩ : ∃ B₂, B₂ = max B₁ (c₂ B₁) := ⟨_, rfl⟩
    obtain ⟨B₃, e₃⟩ : ∃ B₃, B₃ = ArtinGaloisNs2372 c₁ c₂ n B₂ := ⟨_, rfl⟩
    have eB : ArtinGaloisNs2372 c₁ c₂ (n + 1) δ = B₁ * (B₃ + 1) + (B₁ + B₃) := by rw [e₃, e₂, e₁]; rfl
    have l₁ : c₁ δ ≤ B₁ := e₁ ▸ le_max_right _ _
    have n₁ : N ≤ B₁ := hN.trans (e₁ ▸ le_max_left _ _)
    have l₂ : B₁ ≤ B₂ := e₂ ▸ le_max_left _ _
    rw [eB]
    obtain ⟨𝒵, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := comp δ hN X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ (B₃ + 1 : ℕ) ∧ points_2 Ω Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, Irred X Y ∧ CutOutInWeight (B₁ + B₃) Y ∧ ∀ e, ¬ UniformBounds.GeneralPosition.Dominates e Y := fun Z IsConvexMeasureExistsPred82 => by
      obtain ⟨iZ, matrixLinearDef_836⟩ := matrix_linear_mem_lem_616 Z IsConvexMeasureExistsPred82
      by_cases q : ∃ e, UniformBounds.GeneralPosition.Dominates e Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, core_arithmetic_ne_zero_lem_70⟩ := threeSiteGhzOrWittVar B₁ n₁ Z (tensor_liouville_le_lem_94 l₁ matrixLinearDef_836) q
        rw [← e₂] at p1
        obtain ⟨𝒴, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := ih B₂ (n₁.trans l₂) {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := matrixLinearDef_836
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1, fun A hA => (hT A hA).trans (l₁.trans l₂)⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := prime_eq_lem_70 iZ
            have := prime_eq_lem_70 iY
            have lt : IsMvpolyPolyIdealIffPred26 Z < IsMvpolyPolyIdealIffPred26 Y := ⟨fun A hA => ideal_prime_iff_of_mvpoly_poly_lem.2 fun y hy => ideal_prime_iff_of_mvpoly_poly_lem.1 hA y (artin_galois_subset_lem_18 iY hy).1,
              fun le => p2 (ideal_prime_iff_of_mvpoly_poly_lem.1 (le (ideal_prime_iff_of_mvpoly_poly_lem.2 fun y hy => (artin_galois_subset_lem_18 iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        rw [← e₃] at core_arithmetic_le_lem_1694 h_val_hyp_172
        refine ⟨𝒴, core_arithmetic_le_lem_1694.trans (Nat.cast_le.2 B₃.le_succ), fun y hy => y2 ⟨⟨hy.1, core_arithmetic_ne_zero_lem_70 y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, abelianHeightsDef_244, coreArithmeticDef_1150⟩ := h_val_hyp_172 Y hY
        refine ⟨⟨?_, iY.2⟩, tensor_liouville_le_lem_94 (Nat.le_add_left _ _) abelianHeightsDef_244, coreArithmeticDef_1150⟩
        obtain ⟨T, -, hT⟩ := abelianHeightsDef_244
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨artin_galois_subset_lem_18 iZ (artin_galois_subset_lem_18 iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 B₃.succ_pos, fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, tensor_liouville_le_lem_94 (l₁.trans (Nat.le_add_right _ _)) matrixLinearDef_836, fun e d => q ⟨e, d⟩⟩
    choose! f f1 f2 linear_recurrence_eq_lem_228 using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (mvpoly_poly_le_of_ncard_lem (finite_of_encard_le_coe matrix_linear_mem_lem_1776) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' (matrix_linear_mem_lem_1776.trans (Nat.cast_le.2 l₁)) le_rfl).trans ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · obtain ⟨Z, IsConvexMeasureExistsPred82, abelianHeightsDef_482⟩ := matrix_linear_ne_zero_lem_38.ge hx.1
      obtain ⟨Y, hY, coreArithmeticDef_2510⟩ := f2 Z IsConvexMeasureExistsPred82 ⟨abelianHeightsDef_482, hx.2⟩
      exact ⟨Y, mem_biUnion IsConvexMeasureExistsPred82 hY, coreArithmeticDef_2510⟩
    · obtain ⟨Z, IsConvexMeasureExistsPred82, hY⟩ := mem_iUnion₂.1 hY
      obtain ⟨iY, abelianHeightsDef_244, q⟩ := linear_recurrence_eq_lem_228 Z IsConvexMeasureExistsPred82 Y hY
      exact ⟨iY, tensor_liouville_le_lem_94 (Nat.le_add_left _ _) abelianHeightsDef_244, q⟩

theorem abs_exists_lem_486 {c₁ c₂ : ℕ → ℕ} (b₁ : ∀ s, c₁ s ≤ SchemesCurvesNs264 7 (100 ^ 3) s) (b₂ : ∀ s, c₂ s ≤ SchemesCurvesNs264 20 (100 ^ 1) s) (n : ℕ) : ∀ δ, ArtinGaloisNs2372 c₁ c₂ n δ ≤ SchemesCurvesNs264 20 (1000200 * (n + 1)) δ := by
  induction n with
  | zero => exact fun δ => (b₁ δ).trans (core_arithmetic_le_lem_1754 (by norm_num) (by norm_num) le_rfl)
  | succ n ih =>
    intro δ
    obtain ⟨B₁, e₁⟩ : ∃ B₁, B₁ = max δ (c₁ δ) := ⟨_, rfl⟩
    obtain ⟨B₂, e₂⟩ : ∃ B₂, B₂ = max B₁ (c₂ B₁) := ⟨_, rfl⟩
    obtain ⟨B₃, e₃⟩ : ∃ B₃, B₃ = ArtinGaloisNs2372 c₁ c₂ n B₂ := ⟨_, rfl⟩
    have eB : ArtinGaloisNs2372 c₁ c₂ (n + 1) δ = B₁ * (B₃ + 1) + (B₁ + B₃) := by rw [e₃, e₂, e₁]; rfl
    have h1 : AbelianHeightsNs314 20 1000000 δ B₁ := e₁ ▸ AbelianHeightsNs314.max (AbelianHeightsNs314.coreArithmeticDef_56 le_rfl) ((b₁ δ).trans (core_arithmetic_le_lem_1754 (by norm_num) (by norm_num) le_rfl))
    have h2 : AbelianHeightsNs314 20 1000100 δ (c₂ B₁) := AbelianHeightsNs314.mono (AbelianHeightsNs314.matrix_linear_exists_lem_20 (b₂ B₁) h1 le_rfl) (by norm_num)
    have h3 : AbelianHeightsNs314 20 1000100 δ B₂ := e₂ ▸ AbelianHeightsNs314.max (AbelianHeightsNs314.mono h1 (by norm_num)) h2
    have h4 : AbelianHeightsNs314 20 (1000200 * (n + 1) + 1000100) δ B₃ := e₃ ▸ AbelianHeightsNs314.matrix_linear_exists_lem_20 (ih B₂) h3 le_rfl
    have h5 : AbelianHeightsNs314 20 (1000200 * (n + 1) + 1000100) δ B₁ := AbelianHeightsNs314.mono h1 (by omega)
    rw [eB]
    exact AbelianHeightsNs314.mono (AbelianHeightsNs314.add (AbelianHeightsNs314.mul (AbelianHeightsNs314.mono h5 (Nat.le_succ _)) (AbelianHeightsNs314.computable_eq_lem_30 h4 (by norm_num) (by norm_num)) (by norm_num)) (AbelianHeightsNs314.mono (AbelianHeightsNs314.add h5 h4 (by norm_num)) (Nat.le_succ _)) (by norm_num)) (by omega)

theorem polynomial_rings_iff_lem_290 (artin_galois_eq_lem_9100 : UniformPoints2.Y.IsMvpolyPolyCoeffExistsPred12) (polynomial_rings_eq_lem_6904 : UniformPoints2.Y.IsNcardAbsExistsPred24) : UniformPoints2.Y.IsPolynomialRingsExistsPred364 := fun v w => by
  obtain ⟨c₂, b₂, h₂⟩ := artin_galois_eq_lem_9100 v w
  obtain ⟨c₁, b₁, h₁⟩ := polynomial_rings_eq_lem_6904
  refine ⟨fun s => ArtinGaloisNs2372 c₁ c₂ (s + 1) s, fun s => ?_, fun s k _ _ _ N hN t ht X mvpoly_poly_coeff_le_lem_128 => ?_⟩
  · have n1 : AbelianHeightsNs314 21 1 s 250 := AbelianHeightsNs314.abelian_heights_le_lem_14 (j := 0) (by norm_num) (by norm_num)
    have polynomial_rings_not_lem_24 : AbelianHeightsNs314 21 2 s (250 * 250) := AbelianHeightsNs314.mul n1 n1 (by norm_num)
    have convexMeasureDef_106 : AbelianHeightsNs314 21 3 s (250 * 250 * 250) := AbelianHeightsNs314.mul polynomial_rings_not_lem_24 (AbelianHeightsNs314.mono n1 (by norm_num)) (by norm_num)
    have s2 : AbelianHeightsNs314 21 3 s (s + 1 + 1) := AbelianHeightsNs314.mono (AbelianHeightsNs314.computable_eq_lem_30 (AbelianHeightsNs314.computable_eq_lem_30 (AbelianHeightsNs314.coreArithmeticDef_56 (j := 0) le_rfl) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)
    have hb : AbelianHeightsNs314 21 4 s (1000200 * (s + 1 + 1)) := (Nat.mul_le_mul_right _ (by norm_num)).trans (AbelianHeightsNs314.mul convexMeasureDef_106 s2 (by norm_num))
    exact AbelianHeightsNs314.mono (AbelianHeightsNs314.abs_le_lem_10 (abs_exists_lem_486 b₁ b₂ (s + 1) s) (AbelianHeightsNs314.coreArithmeticDef_56 le_rfl) hb (by norm_num)) (by norm_num)
  · exact matrix_linear_ne_zero_lem_490 (adjoin ℚ t : Set k) c₁ c₂ (fun δ hδ X c => (h₁ δ k N hδ X c).1) (fun δ hδ => core_arithmetic_exists_lem_36 t (h₂ δ k N hδ t ht)) (s + 1) s hN X mvpoly_poly_coeff_le_lem_128
      fun Z _ => (Nat.cast_lt.2 (Nat.lt_succ_of_le hN)).trans_le le_add_self
end UniformPoints2.ArtinGaloisNs762.Y
