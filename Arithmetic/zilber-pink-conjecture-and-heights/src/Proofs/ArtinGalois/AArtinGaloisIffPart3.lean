import Proofs.ArtinGalois.ACoreArithmeticLt
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs2564Rel
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.A
open Matrix Finset Polynomial PureShimura.L Module NumberField H IntermediateField
variable {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℝ}
theorem artin_galois_iff_of_card_lem (k : ℕ) : PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 k) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (K : ℕ) => ∀ S : Finset ℂ, S.card ≤ k → ∃ w : ℂ → ℤ, (∀ b, w b ∈ I K) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b = c ↔ w a + w b = w c :=
  ⟨8 ^ 4 ^ k, PureShimuraBounds.CoreArithmeticNs2564.core_arithmetic_iff_of_card_lem k⟩
theorem artin_galois_exists_lem_126 (wr : IsFinrankNatDegExistsPred4) (D : PolynomialRingsNs280) : PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 D) (PureShimuraBounds.Y.convex_measure_le_lem_54 2) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => ∀ 𝔱 x π, LinearRecurrenceNs158 D 𝔱 x → MatrixLinearNs342 𝔱 π → ∃ h E, CoreArithmeticNs1612 D.L c h E ∧ E 0 = core_arithmetic_eq_lem_20068 ℂ π := by
  classical
  refine (artin_galois_iff_of_card_lem (D.n + 1)).core_arithmetic_eq_lem_240 fun c hc 𝔱 x π mt ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ => ?_
  obtain ⟨t, m, l⟩ := (wr D 𝔱 x mt).2
  have matrixLinearDef_184 : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a u b v => (mt.2 b).1 v a u
  have s := separable_eq_lem_6 (connectedComponentIn_subset _ _ mt.1.1) (matrix_linear_eq_lem_8956 mt.1.2.2 fun a u => matrixLinearDef_184 a u _ m)
  have pc := congrArg (core_arithmetic_eq_lem_20068 ℂ) (core_arithmetic_ne_zero_lem_70 _ m)
  have abelian_heights_le_lem_112 := matrix_eq_lem_356 (L := D.L) ℂ (submoduleDef_248 t)
  have hU := matrixLinearDef_184 _ m
  generalize ad D.L ℚ (submoduleDef_248 t) = A at s l pc abelian_heights_le_lem_112 hU
  have h := (linear_recurrence_eq_of_separable_lem_2 s).mono (insert_erase_subset 0 _)
  have abelianHeightsDef_526 : ∀ b ∈ (combinatorics_graph_eq_zero_of_mvpoly_poly_lem A).erase 0, ∃ v ≠ 0, core_arithmetic_eq_lem_20068 ℂ A *ᵥ v = b • v := fun b u => linear_recurrence_exists_lem_80 (mem_of_mem_erase u)
  have c1 := pred_card_le_card_erase (s := combinatorics_graph_eq_zero_of_mvpoly_poly_lem A) (a := 0)
  have c0 := (card_erase_le (a := 0)).trans (separable_card_nat_deg_le_lem (A := A))
  have n0 := notMem_erase 0 (combinatorics_graph_eq_zero_of_mvpoly_poly_lem A)
  rw [← separable_card_nat_deg_eq_lem s] at l
  generalize (combinatorics_graph_eq_zero_of_mvpoly_poly_lem A).erase 0 = T at h abelianHeightsDef_526 c1 c0 n0
  obtain ⟨w, IsArtinGaloisLtPred72, hw⟩ := hc (insert 0 T) ((card_insert_le _ _).trans (by omega))
  have z0 := mem_insert_self 0 T
  have polynomial_rings_lt_lem_158 : w 0 = 0 := by simpa using (hw 0 z0 0 z0 0 z0).1 (add_zero _)
  have wi : ∀ a ∈ insert 0 T, ∀ b ∈ insert 0 T, w a = w b → a = b := fun a u b v e => by
    simpa using (hw a u 0 z0 b v).2 (by rw [polynomial_rings_lt_lem_158, add_zero, e])
  have le : ∀ b, core_arithmetic_eq_lem_20068 ℂ A * card_abs_prod_le_lem (insert 0 T) A b = b • card_abs_prod_le_lem _ A b := fun b => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, h.norm_le_of_matrix_abs_lem_2, smul_mulVec])
  have R : PolynomialRingsNs1156 (core_arithmetic_eq_lem_20068 ℂ A) (insert 0 T) id (card_abs_prod_le_lem (insert 0 T) A) := ⟨fun _ _ => id, h.mvpoly_poly_eq_lem, le, fun b => by
    have := ((commute_X (Lagrange.basis (insert 0 T) id b)).map (aeval (core_arithmetic_eq_lem_20068 ℂ A))).eq
    rw [aeval_X] at this
    exact this.symm.trans (le b)⟩
  let V : M D.n ℚ → ℂ → Submodule ℂ (Fin D.n → ℂ) := fun g b => LinearMap.eqLocus (toLin' (core_arithmetic_eq_lem_20068 ℂ g)) (b • LinearMap.id)
  have matrix_linear_iff_lem_784 : ∀ g b v, v ∈ V g b ↔ core_arithmetic_eq_lem_20068 ℂ g *ᵥ v = b • v := fun _ _ _ => Iff.rfl
  have tt : ∑ b ∈ insert 0 T, finrank ℂ (V A b) = D.n := Nat.cast_injective (R := ℂ) (by
    have := congrArg trace h.mvpoly_poly_eq_lem
    rw [trace_sum, trace_one, Fintype.card_fin] at this
    rw [← this, Nat.cast_sum]
    exact sum_congr rfl fun b m => (LinearMap.IsProj.trace ⟨h.norm_le_of_matrix_abs_lem_2 b, fun v => linear_recurrence_subset_lem m⟩).symm.trans (trace_toLin'_eq _))
  have r1 : ∀ b ∈ T, 1 ≤ finrank ℂ (V A b) := fun b m =>
    let ⟨v, v0, e⟩ := abelianHeightsDef_526 b m; finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, e⟩, fun z => v0 (congrArg Subtype.val z)⟩
  have s1 := sum_le_sum r1
  have u1 : finrank ℚ 𝔱 ≤ finrank ℂ ↥(V A 0 ⊓ V π 1) := finrank_le_lem_280 fun a m => ⟨(matrix_linear_iff_lem_784 _ _ _).2 (by
    rw [finrank_submodule_separable_exists_lem, hU a m, zero_smul]; exact funext fun _ => map_zero _), (matrix_linear_iff_lem_784 _ _ _).2 (by rw [finrank_submodule_separable_exists_lem, p2 a m, one_smul])⟩
  have core_arithmetic_eq_lem_20322 := Submodule.finrank_mono (inf_le_left (a := V A 0) (b := V π 1))
  have c2 := card_eq_sum_ones T
  rw [sum_insert n0] at tt
  have e0 : card_abs_prod_le_lem (insert 0 T) A 0 = core_arithmetic_eq_lem_20068 ℂ π := by
    have := Submodule.eq_of_le_of_finrank_le (inf_le_left (a := V A 0) (b := V π 1)) (by omega)
    rw [map_mul, map_mul] at pc
    refine Eq.trans (mulVec_injective (funext fun v => ?_)) ((R.matrix_linear_mem_lem_14 pc 0).trans (mulVec_injective (funext fun v => ?_)))
    · rw [← mulVec_mulVec, (matrix_linear_iff_lem_784 _ _ _).1 (this.ge (h.norm_le_of_matrix_abs_lem_2 0 v)).2, one_smul]
    · rw [← mulVec_mulVec, linear_recurrence_subset_lem z0 (by rw [mulVec_mulVec, ← map_mul, show A * π = 0 from mulVec_injective (funext fun z => by
                             rw [← mulVec_mulVec, hU _ (p1 z),  zero_mulVec]), map_zero, zero_mulVec, zero_smul])]
  obtain ⟨δ, d1⟩ : ∃ δ, ∀ b ∈ insert 0 T, δ * card_abs_prod_le_lem (insert 0 T) A b = (w b : ℂ) • card_abs_prod_le_lem (insert 0 T) A b :=
    ⟨∑ b ∈ insert 0 T, (w b : ℂ) • card_abs_prod_le_lem _ A b, fun b u => by
      rw [sum_mul, sum_eq_single_of_mem b u fun a _ z => by rw [smul_mul_assoc, R.combinatorics_graph_ne_zero_of_sum_lem z, smul_zero], smul_mul_assoc, R.finrank_submodule_matrix_exists_lem]⟩
  have d2 := R.matrix_linear_mem_lem_14 (κ := δ) (R.ext fun b u => by rw [mul_assoc, mul_assoc, le, d1 b u, mul_smul_comm, mul_smul_comm, le, d1 b u, smul_comm])
  have d3 : ∀ b ∈ insert 0 T, ∀ v, core_arithmetic_eq_lem_20068 ℂ A *ᵥ v = b • v → δ *ᵥ v = (w b : ℂ) • v := fun b u v e => by
    rw [← linear_recurrence_subset_lem u e, mulVec_mulVec, d1 b u, smul_mulVec]
  obtain ⟨y, rfl⟩ := matrix_linear_exists_of_matrix_lem_38 D.mem (δ := δ) (h.ext (f := matrixDef_478 D.L ℂ ∘ₗ toLin' δ)
    (f' := (LinearMap.mulLeft ℂ δ - LinearMap.mulRight ℂ δ) ∘ₗ matrixDef_478 D.L ℂ) fun a matrix_eq_lem_2602 u norm_sum_le_lem_4 => mulVec_injective (funext (h.ext
      (f := toLin' (ad D.L ℂ (δ *ᵥ u))) (f' := toLin' (δ * ad D.L ℂ u - ad D.L ℂ u * δ)) fun b coreArithmeticDef_2492 v ev => by
        have e : core_arithmetic_eq_lem_20068 ℂ A *ᵥ ad D.L ℂ u *ᵥ v = (a + b) • ad D.L ℂ u *ᵥ v := by
          rw [abelian_heights_le_lem_112] at norm_sum_le_lem_4 ev ⊢
          rw [matrix_linear_eq_lem_128, norm_sum_le_lem_4, ev, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, add_smul]
        rw [toLin'_apply, toLin'_apply, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, d3 a matrix_eq_lem_2602 u norm_sum_le_lem_4, d3 b coreArithmeticDef_2492 v ev, matrix_linear_eq_zero_lem_1314, smul_mulVec,
          mulVec_smul]
        by_cases z : ad D.L ℂ u *ᵥ v = 0
        · simp [z]
        · rw [d3 _ (h.convex_measure_mem_lem_12 e z) _ e, ← (hw a matrix_eq_lem_2602 b coreArithmeticDef_2492 _ (h.convex_measure_mem_lem_12 e z)).1 rfl, Int.cast_add, add_smul, add_sub_cancel_right])))
  have fb : ∀ b ∈ insert 0 T, ∑ a ∈ insert 0 T with w a = w b, card_abs_prod_le_lem (insert 0 T) A a = card_abs_prod_le_lem _ A b := fun b u =>
    sum_eq_single_of_mem b (mem_filter.2 ⟨u, rfl⟩) fun a v z => absurd (wi a (mem_filter.1 v).1 b u (mem_filter.1 v).2) z
  have linear_recurrence_eq_lem_96 := (fb 0 z0).trans e0
  rw [polynomial_rings_lt_lem_158] at linear_recurrence_eq_lem_96
  refine ⟨y, fun i => ∑ a ∈ insert 0 T with w a = i, card_abs_prod_le_lem (insert 0 T) A a, ⟨⟨Int.cast_injective,
    (sum_fiberwise_of_maps_to (fun b _ => IsArtinGaloisLtPred72 b) _).trans h.mvpoly_poly_eq_lem, fun i => ?_, fun i => ?_⟩, fun i z => ?_, fun a => ?_⟩, linear_recurrence_eq_lem_96⟩
  · rw [mul_sum, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ d1 a (mem_filter.1 v).1
  · rw [sum_mul, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ (d2 a).symm.trans (d1 a (mem_filter.1 v).1)
  · by_cases o : ∃ b ∈ insert 0 T, w b = i
    swap
    · rw [filter_false_of_mem fun b u e => o ⟨b, u, e⟩]
      simp
    obtain ⟨b, u, rfl⟩ := o
    have m := (mem_insert.1 u).resolve_left fun e => z (e ▸ polynomial_rings_lt_lem_158)
    obtain ⟨v, -, k⟩ := finrank_eq_one_iff'.1 ((sum_eq_sum_iff_of_le r1).1 (by omega) b m).symm
    choose r hr using fun a => k ⟨_, h.norm_le_of_matrix_abs_lem_2 b (Pi.single a 1)⟩
    have : ∀ a a', card_abs_prod_le_lem (insert 0 T) A b a a' = r a' * v.1 a := fun a a' => by simpa using (congrFun (congrArg Subtype.val (hr a')) a).symm
    intro a a' b b'
    rw [fb _ u, this, this, this, this]
    ring
  · rw [linear_recurrence_eq_lem_96, show (core_arithmetic_eq_lem_20068 ℂ π)ᵀ a = algebraMap ℚ ℂ ∘ (π *ᵥ Pi.single a 1) by rw [mulVec_single_one]; rfl, ← matrix_eq_lem_356, ← map_mul,
      show _ * π = 0 from mulVec_injective (funext fun z => by rw [← mulVec_mulVec, matrixLinearDef_184 _ (p1 _) _ (p1 z), zero_mulVec]), map_zero]
end PureShimura.CoreArithmeticNs1734.A
