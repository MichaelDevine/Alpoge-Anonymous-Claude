import Proofs.ArtinGalois.OptimalSubvarietiesMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N

theorem sum_lt_lem_180 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) : IsComplexAnalyticEqPred252 := fun g => ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_284 g) (b.val_fld_5582 g))
    fun M _ ⟨⟨c, 𝒯, hg⟩, ha⟩ r 𝔲 D V hV p hp => by
  have hs := (ha r 𝔲 D).1
  have cl := fun p hp => (hs.sub _ (hs.least p hp).1.1).1.1
  have s1 : ∀ p ∈ absDef_574 g r, ∀ p' ∈ absDef_574 g r, ConvexMeasureNs1122 (D.θ p) (D.θ p') → D.coreArithmeticDef_62 p' ⊆ D.coreArithmeticDef_62 p := fun p hp p' hp' e =>
    (hs.least p' hp').2 ⟨(hs.least p hp).1.1, witt_subspace_mem_lem_272 (cl p hp) (hs.least p hp).1.2 hp' e⟩
  obtain ⟨_, nm⟩ := (b.val_fld_5832 g r M c 𝒯 hg).fin
  have sp : ∀ γ, MatrixLinearNs1276 γ → ∀ p ∈ absDef_574 g r, D.coreArithmeticDef_62 (arithmeticAction γ.1 p) = arithmeticAction γ.1 '' D.coreArithmeticDef_62 p := fun γ hγ p hp => by
    rw [TensorLiouvilleNs16.coreArithmeticDef_62, ← ((matrix_linear_dvd_lem_14 G l hγ (tensor_liouville_prop_lem_220 G l hγ 𝔲 hp)).2.2 p hp).2.2.1]
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨δ, h1, _, ⟨T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ (matrix_linear_eq_lem_3084 l hγ)).1 δ h1
      refine ⟨_, ⟨_, h3, T, h2, rfl⟩, ?_⟩
      rw [← core_arithmetic_eq_lem_24950 G l (tensor_liouville_eq_lem_816 l h3) hγ h2.1, ← core_arithmetic_eq_lem_24950 G l hγ (tensor_liouville_eq_lem_816 l h1) h2.1]
      congr 2
      group
    · rintro ⟨_, ⟨δ, h1, T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ hγ).1 δ h1
      refine ⟨_, h3, _, ⟨T, h2, rfl⟩, ?_⟩
      rw [← core_arithmetic_eq_lem_24950 G l (tensor_liouville_eq_lem_816 l h1) hγ h2.1, ← core_arithmetic_eq_lem_24950 G l hγ (tensor_liouville_eq_lem_816 l h3) h2.1, inv_mul_cancel_right]
  refine ⟨fun p' hp' e => (and_iff_left_of_imp fun e' ⟨W, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ => ⟨W, a1, witt_subspace_mem_lem_272 a1.1 a2 hp (matrix_linear_eq_lem_3008 e),
    a3, polynomial_rings_le_lem_1128, e' ▸ polynomial_rings_le_lem_1056⟩).2 ((s1 p hp p' hp' e).antisymm (s1 p' hp' p hp (matrix_linear_eq_lem_3008 e))), fun γ hγ =>
      ⟨(artin_galois_eq_lem_6510 G b hg D hγ hV).1, sp γ hγ p hp, fun ⟨W, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ => ?_⟩⟩
  have hi := matrix_linear_eq_lem_3084 l hγ
  obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artin_galois_eq_lem_6510 G b hg D hi a1.1
  refine ⟨_, mvpoly_poly_eq_lem_1986 a1, ⟨_, a2, matrix_linear_eq_lem_4446 G l hγ hp⟩, Set.image_subset_iff.2 fun T hT => (a3 hT).elim fun T' h => ?_,
    polynomial_rings_le_lem_1128.trans polynomial_rings_eq_lem_4406.ge, Set.forall_mem_image.2 fun T hT => ?_⟩
  · rw [Set.mem_preimage, ← h.2, matrix_linear_eq_lem_4446 G l hγ (artin_galois_subset_lem_16 hV h.1)]
    exact h.1
  · have h := artin_galois_subset_lem_16 a1.1 hT
    have := polynomial_rings_le_lem_1056 T hT
    rw [sp γ hγ p hp] at this
    rw [sp _ hi T h]
    exact ((artin_galois_eq_lem_6510 G b hg D hi (cl T h)).2.2.trans_le this).trans_eq
      (congrArg₂ _ (artin_galois_eq_lem_6510 G b hg D hγ (cl p hp)).2.2 polynomial_rings_eq_lem_4406.symm)

theorem matrix_linear_prop_lem_862 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (nb : IsCardExistsPred34) : IsAbsExistsPred366 := fun g => ConvexMeasureNs412.mono (nb g) fun M _ nb r 𝔲 D V hV ε hε => by
  have key : ∀ g' r' (hg : g = g') (hr : r = r') (β : ArtinGaloisNs1088 (g + r) → ArtinGaloisNs1088 (g' + r')), (∀ T i j,
      β T (i.cast (by rw [hg, hr])) (j.cast (by rw [hg, hr])) = T i j) → ∀ 𝔥 : Lie (g + r), ∃ h_step_hyp_41076 : Lie (g' + r'),
        (∀ T, ConvexMeasureNs1540 h_step_hyp_41076 (β T) ↔ ConvexMeasureNs1540 𝔥 T) ∧ ∀ N, MatrixLinearNs466 𝔥 N → MatrixLinearNs466 h_step_hyp_41076 N := by
    rintro _ _ rfl rfl β h 𝔥
    exact ⟨𝔥, fun T => by rw [show β T = T from Matrix.ext (h T)], fun _ => id⟩
  have e : ∀ i : Fin (g + r), i.cast (by simp) = convex_measure_eq_lem_4402 0 0 g r (.inr i) := fun i => by
    induction i using Fin.addCases <;> ext <;> simp [convex_measure_eq_lem_4402]
  refine (nb r 𝔲 D 0 0 V ε hV hε).imp fun C h k N S h1 h2 => h 0 ⟨isSymm_zero, Subsingleton.elim (α := ArtinGaloisNs1088 0) _ _,
    (congrArg PosDef (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ 1)).mpr PosDef.one⟩ k N S h1 fun p hp => ?_
  obtain ⟨a1, a2, n, a3, 𝔥, T₀, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := h2 p hp
  obtain ⟨γ, mvpoly_poly_eq_lem_1986, T, polynomial_rings_eq_lem_4406, rfl⟩ := polynomial_rings_exists_lem_148.le (artin_galois_mem_lem_1248 _ (matrix_linear_mem_lem_1500 _ (artin_galois_subset_lem_16 hV a1)))
  obtain ⟨𝔨, polynomial_rings_eq_lem_3516⟩ := matrix_linear_exists_lem_996 G γ 𝔥
  obtain ⟨polynomial_rings_exists_lem_690, -, core_arithmetic_le_lem_4402⟩ := matrix_linear_dvd_lem_14 G l (tensor_liouville_eq_lem_816 l mvpoly_poly_eq_lem_1986) polynomial_rings_eq_lem_3516
  obtain ⟨-, val_fld_2500, val_fld_2352, -⟩ := core_arithmetic_le_lem_4402 T polynomial_rings_eq_lem_4406.1
  obtain ⟨h_step_hyp_41076, c1, c2⟩ := key _ _ (zero_add g).symm (zero_add r).symm (zmodDef_96 0) (fun T i j => by simp [e, zmodDef_96]) 𝔨
  replace val_fld_2500 := val_fld_2500 (polynomial_rings_le_lem_1128.artin_galois_iff_lem_678.1 polynomial_rings_eq_lem_4406)
  refine ⟨a1, a2, h_step_hyp_41076, (c1 _).2 val_fld_2500, c2 _ (convex_measure_eventually_lem_94 (polynomial_rings_exists_lem_690 _ polynomial_rings_le_lem_1056) a3), fun T' _ h => ?_⟩
  obtain ⟨T', matrix_linear_eq_lem_12938, rfl⟩ := val_fld_2352.ge (val_fld_2500.artin_galois_iff_lem_678.2 ((c1 _).1 h))
  exact polynomial_rings_exists_lem_148.ge ⟨γ, mvpoly_poly_eq_lem_1986, T', polynomial_rings_le_lem_1128.closed_eq_lem_28 (polynomial_rings_le_lem_1128.artin_galois_iff_lem_678.1 polynomial_rings_eq_lem_4406) ▸ matrix_linear_eq_lem_12938, rfl⟩
end OptimalSubvarieties
