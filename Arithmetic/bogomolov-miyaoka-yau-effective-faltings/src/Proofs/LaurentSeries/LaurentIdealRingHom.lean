import Proofs.General.AuxDefs43
import Proofs.Submodule.FinrankSubmoduleLinearMap11
import Proofs.LaurentSeries.LaurentFinrankSubmodule
import Proofs.LaurentSeries.LaurentSubmoduleLinIndep2
import Proofs.MvPolynomial.MvpolyFinrankSubmodule13

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

open AuxNs3344.AuxNs433.FinrankSubmoduleNs17 AuxNs3344.AuxNs433.LaurentFinrankNs AuxNs3344.AuxNs433.LaurentSubmoduleNs
open AuxNs3344.AuxNs433.MvpolyFinrankNs

theorem aux_lem_14473 : auxDef_9538 := by
  intro s g
  have hfin : ∀ (L : Type) [Field L] (C : AuxStruct209 L g), C.AuxNs91 → ∀ x : C.ring, x ≠ 0 →
      Module.Finite L (C.ring ⧸ Ideal.span {x}) := fun L _ C hC x hx =>
    (aux_lem_520 s.aux_sym_9094 C hC x hx).1
  have aux_sym_9539 : ∀ (L : Type) [Field L] [IsAlgClosed L] (C : AuxStruct209 L g), C.AuxNs91 →
      (IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
        RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2) := by
    intro L _ _ C hC
    have := aux_lem_19278 s.aux_sym_9134 C hC
    exact ideal_ring_hom_iff_lem (hfin L C hC) (aux_lem_9023 s.aux_sym_9094 C hC)
  refine ⟨fun L _ _ C hC => ⟨aux_sym_9539 L C hC, fun χ => ?_, fun a y hy hya => ?_⟩, ?_⟩
  · have := aux_lem_19278 s.aux_sym_9134 C hC
    exact ring_hom_le_of_alg_hom_lem (aux_lem_9023 s.aux_sym_9094 C hC) χ
  · obtain ⟨h1, h2⟩ := aux_lem_520 s.aux_sym_9094 C hC y hy
    rw [hya, neg_neg, Int.toNat_natCast] at h2
    exact aux_sym_1711 y a h2
  · intro R _ C hC hS L _ _ ρ
    have hC' : (C.map ρ).AuxNs91 := ((s.aux_sym_9134 R g C hC).2.2.2.2.2.1 L ρ).1
    have : Algebra.FormallySmooth R C.ring := hS.formallySmooth
    have := of_ring_hom_lem_88 C hC ρ
    refine (aux_sym_9539 L (C.map ρ) hC').2 fun χ => ?_
    obtain ⟨x, hx, hx0, hxo⟩ := ring_hom_ne_zero_of_alg_hom_lem s.aux_sym_9134 (C.map ρ) hC' χ
    refine ideal_ring_hom_le_of_finrank_lem χ x hx (2 * g + 1) fun N _ => ?_
    obtain ⟨h1, h2⟩ := aux_lem_520 s.aux_sym_9094 (C.map ρ) hC' (x ^ N) (pow_ne_zero N hx0)
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    have aux_sym_5406 : (x ^ N).1.order = N • x.1.order := by
      rw [SubmonoidClass.coe_pow]; exact HahnSeries.order_pow _ _
    have h3 : -(N • -(((2 * g + 1 : ℕ) : ℤ))) = ((N * (2 * g + 1) : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]; push_cast; ring
    rw [aux_sym_5406, hxo, h3, Int.toNat_natCast]

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
