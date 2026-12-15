import Proofs.MatrixLinear.MatrixLinearNs192MatrixLinearMem
import Proofs.MatrixLinear.MatrixLinearNs192MatrixLinearMatrix

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs192
open MatrixLinearNs2372 Matrix OptimalSubvarieties.ArtinGaloisNs2432 OptimalSubvarieties.LT.CoreArithmeticNs2556 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g₁ r₁ g r : ℕ}

theorem finrank_submodule_le_lem_26 (𝔩 : Lie G) (T : ArtinGaloisNs1088 G) : finrankDef_12 𝔩 T ≤ G ^ 2 := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix, sq])
theorem finrank_submodule_le_lem_6 {𝔩 𝔨 : Lie G} (h : 𝔩 ≤ 𝔨) (T : ArtinGaloisNs1088 G) : finrankDef_12 𝔩 T ≤ finrankDef_12 𝔨 T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

theorem convex_measure_prop_of_zmod_lem_178 (l : coreArithmeticDef_1042) {s : ArtinGaloisNs1088 (g₁ + r₁)} {T₀ T : ArtinGaloisNs1088 (g + r)} {𝔩 : Lie (g + r)} (hs : s ∈ absDef_574 g₁ r₁) (n0 : ArtinGaloisNs1668 𝔩 T₀)
    (w : T ∈ submoduleAbsDef 𝔩 T₀) : sd (zmodDef_96 (zmodDef_96 s T₀) T) ≤ sd (zmodDef_96 s T₀) + finrankDef_12 (𝔩 ⊓ submoduleDef_14 T) T := by
  have h0 := (matrix_linear_iff_lem_672 s T₀).2 ⟨hs, n0.1⟩
  have h := (matrix_linear_iff_lem_672 _ T).2 ⟨h0, w.1⟩
  have n1 := ((l.val_fld_546 _ _ _ _ n0).2.1 T w).1
  obtain ⟨a1, -, a2, a3, -⟩ := (l.val_fld_3830 g r).2.2 T w.1
  obtain ⟨mvpoly_poly_eq_lem_1986, -, -, polynomial_rings_eq_lem_3516, -⟩ := (l.val_fld_3830 g r).2.2 T₀ n0.1
  have WittSubspaceWeightNs10 := (a3 𝔩 n0.2.1).1 n1
  have key := matrix_linear_exists_lem_1470 l.val_fld_5166 h (fun A B => B ∈ submoduleDef_14 T ∧ ∃ A' B₀, A = matrixLinearDef_806 A' B₀ ∧ B₀ ∈ 𝔩.normalizer ∧ B - B₀ ∈ 𝔩)
    ⟨zero_mem _, 0, 0, matrix_linear_eq_zero_lem_1142.symm, zero_mem _, by simp⟩ (by
      rintro _ B _ B' ⟨x1, A, C, rfl, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ ⟨core_arithmetic_le_lem_1694, A', C', rfl, y2, h_val_hyp_172⟩
      refine ⟨⟨add_mem x1 core_arithmetic_le_lem_1694, _, _, matrix_abs_lt_lem_58 .., add_mem core_arithmetic_le_lem_5742 y2, add_sub_add_comm B B' C C' ▸ add_mem core_arithmetic_le_lem_5916 h_val_hyp_172⟩,
        LieSubalgebra.lie_mem _ x1 core_arithmetic_le_lem_1694, _, _, matrix_linear_mem_lem_116 .., LieSubalgebra.lie_mem _ core_arithmetic_le_lem_5742 y2, ?_⟩
      have := sub_mem ((𝔩.mem_normalizer_iff _).1 core_arithmetic_le_lem_5742 _ h_val_hyp_172) ((𝔩.mem_normalizer_iff _).1 (WittSubspaceWeightNs10 core_arithmetic_le_lem_1694) _ core_arithmetic_le_lem_5916)
      convert this using 1
      simp only [Ring.lie_def]
      noncomm_ring) (by
      rintro c _ B ⟨x1, A, C, rfl, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩
      exact ⟨LieSubalgebra.smul_mem _ c x1, _, _, matrix_abs_eq_zero_lem_8 .., LieSubalgebra.smul_mem _ c core_arithmetic_le_lem_5742, smul_sub c B C ▸ 𝔩.smul_mem c core_arithmetic_le_lem_5916⟩)
    fun f => ⟨convex_measure_iff_lem_52.1 a1.2.2 f, _, _, by rw [core_arithmetic_eq_lem_20520 l.val_fld_5166 s T₀ h0, core_arithmetic_eq_lem_9640 _ f.map_zero],
      (polynomial_rings_eq_lem_3516 𝔩 n0.2.1).1 n0 (convex_measure_iff_lem_52.1 mvpoly_poly_eq_lem_1986.2.2 f), Matrix.map_sub f f.map_sub (matrixLinearDef_1292 T) (matrixLinearDef_1292 T₀) ▸ convex_measure_iff_lem_52.1 w.2 f⟩
  obtain ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := matrix_linear_eq_lem_12450 l _ _ _ _ _ h0 T w.1
  refine linear_recurrence_eq_lem_320.le.trans (Nat.add_le_add_left ((((l.val_fld_546 _ _ _ _ linear_recurrence_eq_lem_486).2.2.2.1 _ ((l.val_fld_546 _ _ _ _ n1).2.2.2.1 _
    (a2 _ a1).1).1).2.2.2.1.1 fun T' h' => ⟨h'.1, convex_measure_iff_lem_52.2 fun f => ?_⟩).trans (finrank_submodule_le_lem_6 inf_le_right T)) _)
  have c := linear_recurrence_eq_lem_500.le h'
  have d := convex_measure_iff_lem_52.1 (sub_mem c.2.2 ((l.val_fld_3830 _ _).2.2 _ h).1.2.2) f
  rw [core_arithmetic_eq_lem_20520 l.val_fld_5166 _ T' c.1, core_arithmetic_eq_lem_20520 l.val_fld_5166 _ T h, matrix_abs_lt_lem_12, sub_self, core_arithmetic_eq_lem_9640 _ f.map_zero,
    Matrix.map_zero _ f.map_zero] at d
  obtain ⟨_, B, ⟨x1, A, C, rfl, -, core_arithmetic_le_lem_5916⟩, e⟩ := key _ d
  obtain ⟨e1, rfl⟩ := matrix_linear_eq_lem_8598 e
  obtain ⟨-, rfl⟩ := matrix_linear_eq_lem_8598 (matrix_linear_eq_zero_lem_1142.trans e1)
  rw [sub_zero] at core_arithmetic_le_lem_5916
  exact ⟨core_arithmetic_le_lem_5916, x1⟩

theorem matrix_linear_iff_lem_274 (l : coreArithmeticDef_1042) : TensorLiouvilleNs96 := by
  intro g r j 𝔩 τ₀ p n h
  induction j with
  | zero => exact (finrank_submodule_le_lem_26 _ _).trans (by simp)
  | succ j ih =>
    rcases j with _ | j
    · exact (finrank_submodule_le_lem_26 _ _).trans (by simp)
    have a := (l.val_fld_546 _ _ _ _ n).2.1 _ (h (Fin.last j).castSucc)
    have := convex_measure_prop_of_zmod_lem_178 l (matrix_linear_prop_of_matrix_abs_lem_6 j (Fin.init (Fin.init p)) fun _ => (h _).1) a.1 (a.2.1.ge (h (Fin.last (j + 1))))
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    exact this.trans (Nat.add_le_add_right (ih (Fin.init p) fun _ => h _) _)

end OptimalSubvarieties.MatrixLinearNs192
