import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero3
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs3890
open MvPolynomial AuxNs6291

abbrev Z {K : Type} [Field K] [Algebra ℂ K] (u v : K) : Prop := ∃ P : aux_sym_9762 ℂ K, P.aux_decl_218 1 u ∧ P.aux_decl_218 1 v

theorem of_complex_lem_920 {Γ : AuxStruct121} {W V : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} (h : AuxNs3301 Γ W a)
    (f : ∀ π, V π → W π) : AuxNs3301 Γ V fun π x v => a π x (f π v) :=
  AuxNs3301.intro fun _ ρ j => h.aux_lem_373 ρ fun π => f _ (j π)

theorem aux_lem_17610 (dl : MvpolyComplexAevalStruct) (aux_sym_4070 : MvpolyMatrixDetStruct2) (rel : AuxNs185) (kl : SubmoduleLinIndepComplexStruct) {Γ : AuxStruct121}
    {C : ∀ π, Γ.X π → AuxNs3853} {u v : ∀ π x, (C π x).K} (hc : AuxNs4528 Γ C) (hu : AuxNs3672 Γ C u)
    (aux_sym_6589 : AuxNs3672 Γ C v) : AuxNs111 Γ fun π x => Z (u π x) (v π x) := by
  obtain ⟨aux_sym_538, h_step_18887, h_step_8547⟩ := hu.1
  obtain ⟨ev, h_step_40031, aux_sym_398⟩ := aux_sym_6589.1
  have aux_sym_8498 : AuxNs5212 fun π => aux_sym_538 π + ev π + 1 := (h_step_18887.add h_step_40031).add (.const 1)
  refine AuxNs111.congr (R := fun π x => ∀ y : ℕ × ℕ → ℂ,
      aeval ![u π x, v π x] (aux_sym_5331 (aux_sym_538 π + ev π + 1) y) = 0 → y (0, 0) = 0) ?_ fun π x =>
    (rel (C π x).K (u π x) (v π x) _ (by have := h_step_8547 π x; omega) (by have := aux_sym_398 π x; omega)).1
  refine dl.complex_fld_5 fun Γ' ρ a ha => dl.imp ?_ ?_
  · exact kl.eq (hc.pull ρ) (kl.aux_sym_5331 (hc.pull ρ) (aux_sym_8498.comp ρ.aux_sym_939) (hu.pull ρ) (aux_sym_6589.pull ρ) ha)
      (kl.zero (hc.pull ρ))
  · exact aux_sym_4070.eq (ha.aux_lem_373 (Hom.aux_sym_169 Γ') fun _ => ((0, 0) : ℕ × ℕ)) aux_sym_4070.zero

end aux_sym_5167.aux_sym_7037.AuxNs3890
