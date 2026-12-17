import Proofs.Measure.MeasureMvpolyPoly17

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs2265
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {ι : Type} [Fintype ι] {W : ι → X → ℂ}

theorem of_linear_map_complex_lem_2 {k : ℕ} (hW : ∀ i, U.AuxNs3221 (W i)) (A : (ι → ℂ) →ₗ[ℂ] Fin k → ℂ) (j : Fin k) :
    U.AuxNs3221 fun x => A (fun i => W i x) j := by
  classical
  refine aux_lem_3531 (sum_of_complex_lem_22 (s := Finset.univ) fun i _ =>
    aux_lem_8303 (hW i) (of_complex_lem_250 (A (Pi.single i 1) j))) fun x _ => ?_
  have h : (fun i => W i x) = ∑ i, W i x • (Pi.single i 1 : ι → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem aux_lem_11871 (sh : mvpolyComplexDerivDef_4) (al : aux_sym_335) (hU : U.auxDef_10289) (hW : ∀ i, U.AuxNs3221 (W i)) {a : ι}
    {b : Fin n → ι} (hi : U.Indep (W ∘ b) (W a)) : ∃ (A : (ι → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ) (C : ℝ),
      U.Indep (fun (j : Fin n) x => A (fun i => W i x) j.succ) (fun x => A (fun i => W i x) 0) ∧
        ∀ x ∈ U.Ω, ‖fun i => W i x‖ ≤ C * ‖A fun i => W i x‖ := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨k, A, C, hA, hC, hk⟩ := linear_map_complex_le_of_mvpoly_lem (Z := aux_decl_194 U W) ⟨_, x₀, hx₀, 0, rfl⟩
    (mvpoly_eval_eq_zero_of_complex_lem_3 sh hU fun i => (hW i).1)
  have h₁ : n + 1 ≤ k := hk (n + 1) (Fin.cons a b)
    ((iff_of_linear_map_complex_lem_4 W (LinearMap.funLeft ℂ ℂ (Fin.cons a b : Fin (n + 1) → ι))).2 hi)
  have h₂ : ¬ n + 2 ≤ k := fun hle => by
    have hA' : AuxNs5022 (aux_decl_194 U W) (LinearMap.funLeft ℂ ℂ (Fin.castLE hle) ∘ₗ A) :=
      hA.comp (Fin.castLE_injective hle)
    exact (al n X U _ hU (of_linear_map_complex_lem_2 hW _ 0)).1 _ (fun j => of_linear_map_complex_lem_2 hW _ j.succ)
      ((iff_of_linear_map_complex_lem_4 W _).1 hA')
  obtain rfl : k = n + 1 := by omega
  exact ⟨A, C, (iff_of_linear_map_complex_lem_4 W A).1 hA, fun x hx => norm_le_of_linear_map_complex_lem_2 hC hx⟩

private theorem norm_eq_of_complex_lem_36 {y : Fin (n + 1) → ℂ} {t : Fin n → ℂ} (h : y 0 ≠ 0)
    (ht : ∀ j, t j = y j.succ / y 0) : ‖y 0‖ ^ 2 * (1 + aux_sym_1914 t) = aux_sym_1914 y := by
  have h₀ : ‖y 0‖ ≠ 0 := norm_ne_zero_iff.2 h
  simp only [aux_sym_1914, Fin.sum_univ_succ, mul_add, mul_one, Finset.mul_sum, ht, norm_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by field_simp

private theorem le_of_norm_lem_5 {κ : Type} [Fintype κ] {v : ι → ℂ} {w : κ → ℂ} {C : ℝ} (h : ‖v‖ ≤ C * ‖w‖) :
    aux_sym_1914 v ≤ Fintype.card ι * C ^ 2 * aux_sym_1914 w :=
  calc aux_sym_1914 v ≤ Fintype.card ι * ‖v‖ ^ 2 := norm_le_lem_320 v
    _ ≤ Fintype.card ι * (C * ‖w‖) ^ 2 := by gcongr
    _ = Fintype.card ι * C ^ 2 * ‖w‖ ^ 2 := by ring
    _ ≤ Fintype.card ι * C ^ 2 * aux_sym_1914 w := by gcongr; exact norm_le_lem_319 w

end AuxNs2265

theorem aux_lem_17117 : auxDef_10713 := by
  intro sh _ al re n X _ U ι _ W a b hU hW hi
  obtain ⟨A, C, hA, hC⟩ := AuxNs2265.aux_lem_11871 sh al hU hW hi
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨V, J, hV, h⟩ := (re n X U (fun _ => 1) hU (of_complex_lem_250 1) ⟨x₀, hx₀, one_ne_zero⟩).2 _ _
    (fun j => AuxNs2265.of_linear_map_complex_lem_2 hW A j.succ) (AuxNs2265.of_linear_map_complex_lem_2 hW A 0) hA
  refine ⟨V, J, _, Fintype.card ι * C ^ 2 + Fintype.card (Fin (n + 1)) * ‖A.toContinuousLinearMap‖ ^ 2, hV,
    AuxNs2265.of_linear_map_complex_lem_2 hW A 0, fun x hx => ?_⟩
  obtain ⟨-, h₀, hp⟩ := h x hx
  rw [AuxNs2265.norm_eq_of_complex_lem_36 h₀ hp]
  have h₁ := AuxNs2265.le_of_norm_lem_5 (hC x (aux_subset_lem_88 hV hx))
  have h₂ := AuxNs2265.le_of_norm_lem_5 (A.toContinuousLinearMap.le_opNorm fun i => W i x)
  refine ⟨h₀, h₁.trans ?_, h₂.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (aux_sym_6697 _)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (aux_sym_6697 _)

end aux_sym_5167.aux_sym_7962.AuxNs362
