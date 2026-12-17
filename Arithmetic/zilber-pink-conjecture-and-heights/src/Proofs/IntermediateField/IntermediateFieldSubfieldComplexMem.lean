import Proofs.Polynomial.PolyMatrixLinearMapLe2
import Proofs.Complex.ComplexMod21
import Proofs.General.Subgroup8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165
open Set aux_sym_6671.AuxStruct23
open aux_sym_9078 (aux_sym_5591)

theorem aux_lem_20445 {ι : Type} [Finite ι] (K : Subfield ℂ) {x : ι → ℂ} (a : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ E : IntermediateField K ℂ, FiniteDimensional K E ∧ ∀ i, x i ∈ E :=
  ⟨IntermediateField.adjoin K (range x), IntermediateField.finiteDimensional_adjoin
    (forall_mem_range.2 fun i => ((a i).tower_top K).isIntegral), fun i => IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
theorem aux_lem_4469 (v : aux_sym_6649) (aux_sym_7769 : auxDef_4049) (aux_sym_638 : auxDef_4220) (D : AuxStruct54) {Γ} {M : ℕ} (ar : AuxNs326 D.L D.y₀ Γ) (M0 : 0 < M) (le : D.aux_sym_5807 M ≤ Γ) :
    ∃ c : AuxNs985 D.L D.y₀ Γ, ∀ S, AuxNs5216 D.L D.y₀ Γ S → dim D.L D.y₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.AuxNs6552 ∅ d J := by
  have h := aux_sym_5190 v ar
  obtain ⟨r, k, u, c, b, a⟩ := aux_sym_638 D Γ M M0 le h.g1
  obtain ⟨B, -, d2, d3⟩ := aux_sym_7769 D
  choose f f1 f2 using fun i => (d3 Γ h.g1 k).2 _ (c.aux_sym_5355 i).1.1 (c.aux_sym_5355 i).2 (b i)
  have q : ∀ y F, AuxNs564 D.L D.y₀ y F → aux_sym_5591 (u y) fun i => f i F := fun y F t => let ⟨s, s0, e⟩ := d2 y F t
    ⟨_, pow_ne_zero k s0, funext fun i => (e Γ k _ (f1 i)).trans (congrArg _ (f2 i y t.1))⟩
  have z : ∀ y F, AuxNs564 D.L D.y₀ y F → (fun i => f i F) ≠ 0 := fun y F t => let ⟨_, s0, e⟩ := q y F t
    e ▸ smul_ne_zero s0 (c.ne y t.1)
  refine ⟨⟨r, k, f, f1, fun y F t => Function.ne_iff.1 (z y F t), fun x F y G t t' m => (c.sep x t.1 y t'.1 (aux_lem_29024 (q x F t)
    (aux_lem_29024 (aux_lem_3815 (z x F t) (z y G t') m) (aux_lem_7253 (q y G t'))))).imp fun _ ⟨a, _, i, j⟩ => ⟨a, i ▸ j⟩⟩,
    fun T i d y j => ?_⟩
  unfold dim aux_decl_20 auxDef_14139 at d
  rw [h.e] at d
  have w := AuxNs383.aux_sym_5238.aux_subset_lem_65 ((h.snd v).1 T i).1 j
  obtain ⟨E, e1, e2⟩ := aux_lem_20445 (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)) fun p : Fin r × Fin r =>
    a y (((v.aux_sym_1033 D).2.1 y w).2 (Nat.le_zero.1 ((h.aux_lem_26632 v i j).trans_eq d))) p.1 p.2
  refine ⟨_, w, E, e1, le_rfl, fun F t i j => ?_⟩
  obtain ⟨s, s0, e⟩ := q y F t
  change f i F / f j F ∈ E
  rw [show f i F = s * u y i from congrFun e i, show f j F = s * u y j from congrFun e j, mul_div_mul_left _ _ s0]
  exact e2 (i, j)
theorem aux_sym_1762 (v : aux_sym_6649) (aux_sym_7769 : auxDef_4049) (aux_sym_638 : auxDef_4220) : aux_sym_309 := fun n L J _ M m ar M0 le =>
  aux_lem_4469 v aux_sym_7769 aux_sym_638 ⟨n, L, J, m⟩ ar M0 fun γ g => let t := ((v.lv _ M).1 γ).1 g; le γ t.1 t.2

end aux_sym_6671.AuxNs165
