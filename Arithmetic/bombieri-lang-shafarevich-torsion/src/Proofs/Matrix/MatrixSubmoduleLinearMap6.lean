import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.MvPolynomial.MvpolyMatrixSubmodule32
import Proofs.Submodule.SubmoduleSubgroupComplexEq

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix

namespace AuxNs3075

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : AuxNs3983 g k Γ)

def auxDef_9590 (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ aux_sym_9092 (Fin g) :=
  .mk' auxDef_9362 fun a b => by ext <;> simp [auxDef_9362]

def comapDef_10 : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) := X.lattice.comap (auxDef_9590 g)

theorem aux_mem_lem_2347 (l : (Fin g → ℤ) × (Fin g → ℤ)) : k • l ∈ comapDef_10 X := by
  show auxDef_9362 (k • l) ∈ X.lattice
  have e : auxDef_9362 (k • l) = k • auxDef_9362 l := by ext <;> simp [auxDef_9362]
  rw [e]
  exact X.exponent _ (aux_mem_lem_1041 l)

noncomputable def AuxNs334 : aux_sym_280 g k (V (Fin g) ⧸ (comapDef_10 X).map (auxDef_1591 g)) ⊥ :=
  auxDef_6744 X.aux_sym_5808 X.ne_zero (aux_mem_lem_2347 X)

theorem aux_iff_lem_1475 {a : V (Fin g)} : (AuxNs334 X).map a = 0 ↔ a ∈ X.auxDef_170 := by
  show (QuotientAddGroup.mk' _ a : V (Fin g) ⧸ (comapDef_10 X).map (auxDef_1591 g)) = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AuxNs3983.aux_iff_lem_123]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, hl, aux_eq_lem_2621 l⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨l, rfl⟩ := aux_iff_lem_994.1 (X.le hb)
    exact ⟨l, hb, (aux_eq_lem_2621 l).symm⟩

theorem aux_sym_3075 (G : V (Fin g) → ℂ) : (fun x : V (Fin g) => G (16 • x)) = fun x => G (((16 : ℕ) : ℝ) • x) :=
  funext fun x => by rw [Nat.cast_smul_eq_nsmul]

theorem of_complex_lem_89 {G : V (Fin g) → ℂ} (h : (AuxNs334 X).AuxNs431 G) :
    AuxNs3529 X.Ω X.lattice (16 ^ 2) fun x => G (16 • x) := by
  rw [aux_sym_3075]
  refine ⟨?_, fun l hl => ?_⟩
  · have e := aux_lem_1884 h.1 ((16 : ℕ) : ℝ)
    rwa [mul_one, ← Nat.cast_pow] at e
  · rw [eq_of_complex_lem_1004, aux_eq_lem_14763, Nat.cast_smul_eq_nsmul, h.2 (aux_sym_152 l) ((aux_iff_lem_1475 X).2 (AuxNs3983.aux_iff_lem_123.2 ⟨l, hl, rfl⟩))]

theorem aux_lem_21468 {F : V (Fin g) → ℂ} (hF : F ∈ matrixSubmoduleComplexDef_3 X.Ω X.lattice (16 ^ 2)) :
    ∃ G, (AuxNs334 X).AuxNs431 G ∧ F = fun x => G (16 • x) := by
  have hF' : AuxNs3529 X.Ω X.lattice (16 ^ 2) F := hF
  obtain ⟨G, hG, rfl⟩ := aux_eq_lem_3772 (r := 16) (by norm_num) hF'.1
  refine ⟨G, ⟨hG, fun l hl => ?_⟩, (aux_sym_3075 G).symm⟩
  obtain ⟨b, hb, rfl⟩ := (aux_iff_lem_1475 X).1 hl
  have e := hF'.2 b hb
  rw [eq_of_complex_lem_1004] at e
  have e' := aux_eq_lem_6339 (by norm_num) e
  rwa [aux_eq_lem_14763, Nat.cast_smul_eq_nsmul] at e'

end AuxNs3075

theorem aux_sym_4753 : AuxNs3075 := by
  intro g k Γ X
  classical
  let Y := AuxNs3075.AuxNs334 X
  let e := Fintype.equivFin (aux_sym_6119 (Fin g) (16 * k))
  let h_step_27602 : Fin (Fintype.card (aux_sym_6119 (Fin g) (16 * k))) → V (Fin g) → ℂ := fun i => Y.aux_decl_183 (e.symm i)
  have sub : Set.range Y.aux_decl_183 ⊆ Set.range h_step_27602 := by
    rintro _ ⟨b, rfl⟩
    exact ⟨e b, by simp [h_step_27602]⟩
  have sys : Y.AuxNs3886 h_step_27602 := ⟨fun i => aux_sym_280.aux_lem_14317 (X := Y) _,
    fun σ i => (aux_sym_280.aux_lem_14317 (X := Y) _).aux_sym_2455 σ, fun b => Submodule.subset_span (sub ⟨b, rfl⟩)⟩
  obtain ⟨f, Λ, M⟩ := sys.aux_exists_lem_33
  refine ⟨_, fun i a => h_step_27602 i (16 • a), f, Λ, le_antisymm ?_ fun F hF => ?_, M.embeds,
    fun a => (M.mem_iff a).trans (AuxNs3075.aux_iff_lem_1475 X), fun a => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact AuxNs3075.of_complex_lem_89 X (aux_sym_280.aux_lem_14317 (X := Y) _)
  · obtain ⟨G, hG, rfl⟩ := AuxNs3075.aux_lem_21468 X hF
    have m := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun x : V (Fin g) => 16 • x)
      (Submodule.span_mono sub (aux_lem_12097 _ _ _ _ Y G hG))
    rwa [Submodule.map_span, ← Set.range_comp] at m
  · obtain ⟨c, c₀, hc⟩ := M.value a
    exact ⟨c⁻¹, inv_ne_zero c₀, by rw [show f (aux_sym_5201 X.Ω a) = _ from hc, inv_smul_smul₀ c₀]⟩

end AuxNs4304.AuxNs98
