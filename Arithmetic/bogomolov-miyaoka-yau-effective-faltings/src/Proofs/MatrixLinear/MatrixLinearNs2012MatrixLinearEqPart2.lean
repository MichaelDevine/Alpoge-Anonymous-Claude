import Proofs.MatrixLinear.MatrixLinearNs1968ArtinGaloisEventually

namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V
open scoped Classical

theorem matrix_linear_eq_lem_7976 (h : WittSubspaceStruct60) : MatrixLinearNs2012.System := by
  intro K L _ _ _ _ _ _ W hW f hf x u hu hD s hs
  obtain ⟨matrixLinearDef_184, hb⟩ := (h.basic K L W hW).2.2.2.2 x
  obtain ⟨l1, -, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090, -⟩ := h.val_fld_5898 K L W hW f hf _ matrixLinearDef_184
  obtain ⟨φ, m, mU, tr⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ SchemesCurvesStruct118 W x ∧ Transcendental K φ :=
    ((SchemesCurvesStruct118 W x).mem_or_inv_mem f).elim (fun a => ⟨f, .inl rfl, a, hf⟩) fun a =>
      ⟨f⁻¹, .inr rfl, a, fun b => hf (IsAlgebraic.inv_iff.1 b)⟩
  obtain ⟨G, g1, g2⟩ := h.finite K L W hW φ tr
  have l := l1 φ m mU
  have cl : tendsto_eq_lem_112 W.toSubring φ ≤ core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W x) := fun z hz =>
    (l z).2 ⟨1, Subring.one_mem _, map_one _, by rwa [one_mul]⟩
  have gc : gen W.toSubring {φ} ≤ tendsto_eq_lem_112 W.toSubring φ := fun z hz =>
    core_arithmetic_iff_lem_894.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : gen W.toSubring {φ})))
  have cg : tendsto_eq_lem_112 W.toSubring φ ≤ gen W.toSubring ((insert φ G : Finset L) : Set L) := fun z hz => by
    have := g2 z hz
    clear hz
    induction this using Submodule.span_induction with
    | mem y hy => exact witt_subspace_mem_lem_370 (by simp [Finset.mem_coe.1 hy])
    | zero => exact Subring.zero_mem _
    | add y z _ _ a b => exact Subring.add_mem _ a b
    | smul a y _ b => exact Subring.mul_mem _ (matrix_linear_eq_lem_1564 le_rfl (by simp) a.2) b
  refine MatrixLinearNs1968.mvpolyPolyDef_368 (R := W.toSubring) hu (fun z hz => (hb z).2.1.1 (core_arithmetic_le_lem_1308 hz)) hD (insert φ G)
    (le_trans (ideal_eventually_lem.2 ⟨fun a ha => gc (core_arithmetic_iff_lem_466 ha), fun z hz => ?_⟩) cl) (fun z hz => ?_) s hs
  · rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [gc (witt_subspace_mem_lem_370 rfl), g1 hz]
  · obtain ⟨σ, a, b, c⟩ := (l z).1 hz
    exact ⟨σ, cg a, fun e => by simp [e] at b, core_arithmetic_le_lem_2090 σ (cl a) b, cg c⟩

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
