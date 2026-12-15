import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.CoreArithmetic.CoreArithmeticNs3470CoreArithmeticNe

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

namespace CoreArithmeticNs442.MatrixLinearNs1502

open CoreArithmeticNs442.CoreArithmeticNs3470

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place k F)

private theorem artin_galois_mem_lem_26 {c : k} {x : F} (hx : x ∈ P.R) : c • x ∈ P.R := by
  rw [Algebra.smul_def]
  exact mul_mem (P.prop_fld_770 c) hx

private noncomputable def matrixLinearDef_1180 (φ : F →ₐ[k] LaurentSeries k) (i : ℤ) : F →ₗ[k] k where
  toFun x := (φ x).coeff i
  map_add' x y := by rw [map_add, HahnSeries.coeff_add]
  map_smul' c x := by rw [coeff_eq_lem_772, RingHom.id_apply, smul_eq_mul]

private theorem sum_eq_lem_1888 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (Ψ : F →ₗ[k] F) (M : ℕ) (det_exists_lem_30 : ∀ r ∈ P.R, Ψ (z ^ M * r) = 0) {w : F} (hw : w ∈ P.R) :
    Ψ w = ∑ j ∈ Finset.range M, (φ w).coeff j • Ψ (z ^ j) := by
  obtain ⟨r, hr, he⟩ := coeff_sum_exists_lem_6 P φ hz hR hw M
  conv_lhs => rw [he]
  rw [map_add, det_exists_lem_30 r hr, add_zero, map_sum]
  simp only [map_smul]

theorem coeff_sum_mem_lem_28 (hT : SubmoduleStruct26) (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (Ψ : F →ₗ[k] F) (M : ℕ) (h_step_hyp_6472 : ∀ v, Ψ v ∈ P.R) (det_exists_lem_30 : ∀ r ∈ P.R, Ψ (z ^ M * r) = 0) :
    IsArtinGaloisExistsPred216 Ψ ∧ artinGaloisDef_1542 Ψ = ∑ i ∈ Finset.range M, (φ (Ψ (z ^ i))).coeff i := by
  let v : Fin M → F := fun i => Ψ (z ^ (i : ℕ))
  let W : Submodule k F := Submodule.span k (Set.range v)
  have val_fld_4384 : ∀ w ∈ W, w ∈ P.R := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h_step_hyp_6472 _
    | zero => exact P.R.zero_mem
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact artin_galois_mem_lem_26 P hx
  have h_iff_hyp_44 : ∀ w ∈ P.R, Ψ w ∈ W := by
    intro w hw
    rw [sum_eq_lem_1888 P φ hz hR Ψ M det_exists_lem_30 hw, Finset.sum_range]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hinv : ∀ w ∈ W, Ψ w ∈ W := fun w hw => h_iff_hyp_44 w (val_fld_4384 w hw)
  have hfin : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range v)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ u, (Ψ ^ 2) u ∈ W := by
    intro u
    rw [pow_two, Module.End.mul_apply]
    exact h_iff_hyp_44 _ (h_step_hyp_6472 u)
  obtain ⟨hfp, matrix_linear_mem_lem_1702⟩ := hT k F Ψ W 2 hinv hfin deriv_coeff_nat_deg_le_lem_6
  refine ⟨hfp, ?_⟩
  rw [matrix_linear_mem_lem_1702]
  let ρ : W →ₗ[k] (Fin M → k) := LinearMap.pi fun i => (matrixLinearDef_1180 φ (i : ℕ)).comp W.subtype
  let τ : (Fin M → k) →ₗ[k] W :=
    Fintype.linearCombination k (fun i : Fin M => (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : W))
  have hfac : Ψ.restrict hinv = τ ∘ₗ ρ := by
    ext w
    simp only [LinearMap.coe_restrict_apply, LinearMap.comp_apply, τ, ρ,
      Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul, LinearMap.pi_apply,
      Submodule.coe_subtype]
    rw [sum_eq_lem_1888 P φ hz hR Ψ M det_exists_lem_30 (val_fld_4384 w w.2), Finset.sum_range]
    rfl
  rw [hfac, LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin M)),
    Matrix.trace, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  simp only [LinearMap.comp_apply, τ, ρ, Fintype.linearCombination_apply_single,
    LinearMap.pi_apply, Submodule.coe_subtype, one_smul]
  rfl

theorem coeff_sum_mem_lem_38 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (X Y : F →ₗ[k] F) (c M : ℕ) (hcM : c ≤ M)
    (hX : ∀ j : ℕ, X (z ^ j) ∈ P.R) (hY : ∀ j : ℕ, Y (z ^ j) ∈ P.R)
    (h_mem_hyp_2608 : ∀ r ∈ P.R, Y (z ^ c * r) = 0)
    (h_step_hyp_61424 : ∀ r ∈ P.R, ∀ i : ℕ, i < c → (φ (X (z ^ M * r))).coeff i = 0) :
    ∑ i ∈ Finset.range M, (φ (X (Y (z ^ i)))).coeff i =
      ∑ i ∈ Finset.range M, (φ (Y (X (z ^ i)))).coeff i := by
  have h_step_hyp_11266 : ∀ m : ℕ, z ^ m ∈ P.R := fun m =>
    (hR _).2 fun i hi => by rw [coeff_eq_lem_172 φ hz, ite_eq_right_iff.2 fun h => by omega]
  have hright : ∀ i : ℕ, (φ (Y (X (z ^ i)))).coeff i =
      ∑ j ∈ Finset.range c, (φ (X (z ^ i))).coeff j * (φ (Y (z ^ j))).coeff i := by
    intro i
    obtain ⟨r, hr, he⟩ := coeff_sum_exists_lem_6 P φ hz hR (hX i) c
    conv_lhs => rw [he]
    rw [map_add, h_mem_hyp_2608 r hr, add_zero, map_sum, map_sum, HahnSeries.coeff_sum]
    simp only [map_smul, coeff_eq_lem_772]
  have hleft : ∀ i : ℕ, i < c → (φ (X (Y (z ^ i)))).coeff i =
      ∑ j ∈ Finset.range M, (φ (Y (z ^ i))).coeff j * (φ (X (z ^ j))).coeff i := by
    intro i hi
    obtain ⟨r, hr, he⟩ := coeff_sum_exists_lem_6 P φ hz hR (hY i) M
    conv_lhs => rw [he]
    rw [map_add, map_add, HahnSeries.coeff_add, h_step_hyp_61424 r hr i hi, add_zero, map_sum, map_sum,
      HahnSeries.coeff_sum]
    simp only [map_smul, coeff_eq_lem_772]
  have witt_subspace_eq_zero_lem_174 : ∀ i ∈ Finset.Ico c M, (φ (X (Y (z ^ i)))).coeff i = 0 := by
    intro i hi
    have hci : c ≤ i := (Finset.mem_Ico.1 hi).1
    have : z ^ i = z ^ c * z ^ (i - c) := by rw [← pow_add, Nat.add_sub_cancel' hci]
    rw [this, h_mem_hyp_2608 _ (h_step_hyp_11266 _), map_zero, map_zero, HahnSeries.coeff_zero]
  rw [← Finset.sum_range_add_sum_Ico _ hcM, Finset.sum_eq_zero witt_subspace_eq_zero_lem_174, add_zero,
    Finset.sum_congr rfl fun i hi => hleft i (Finset.mem_range.1 hi),
    Finset.sum_congr rfl fun i _ => hright i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

end CoreArithmeticNs442.MatrixLinearNs1502

end Arithmetic2.CoreArithmeticNs3662
