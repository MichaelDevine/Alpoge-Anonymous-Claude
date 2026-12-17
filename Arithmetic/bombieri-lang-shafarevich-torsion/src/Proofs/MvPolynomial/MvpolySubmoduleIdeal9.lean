import Proofs.General.AuxDefs10
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationIff2
import Proofs.NumberField.NumberFieldPlaceMvpolyLe15

set_option autoImplicit false
open MvPolynomial aux_sym_4033 aux_sym_7646.B aux_sym_7646.B.AuxNs1971

namespace aux_sym_7646.D

theorem AuxNs222.up {N D : ℕ} {K J : Type} [Field K] [Fintype J] {O : ValuationSubring K} {I : Ideal (aux_sym_123 N K)} {G : J → aux_sym_123 N O}
    (h : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous D) : submoduleIdealDef_4 D I (aux_sym_10091 O.subtype G) := fun f => by
  have a := fun j => (h _).1 (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨fun m => (Submodule.span_le (p := I.restrictScalars K ⊓ homogeneousSubmodule (Fin N) K D)).2
    (Set.range_subset_iff.2 fun j => ⟨(a j).1, (a j).2.map _⟩) m, fun m => ?_⟩
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O) f.coeffs
  obtain ⟨f₀, e⟩ := aux_sym_7646.E.AuxNs825.lift O.subtype (p := C (b.1 : K) * f) fun α => by
    rw [coeff_C_mul]
    by_cases z : f.coeff α = 0
    · exact ⟨0, by rw [z, mul_zero, map_zero]⟩
    · exact hb _ (coeff_mem_coeffs α z)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 ((h f₀).2 ⟨by rw [e]; exact I.mul_mem_left _ m.1,
    .of_map O.subtype_injective (by rw [e]; exact m.2.C_mul _)⟩)
  rw [← Submodule.smul_mem_iff _ (show (b.1 : K) ≠ 0 from fun z => nonZeroDivisors.ne_zero b.2 (Subtype.ext z)), smul_eq_C_mul, ← e, ← hc, map_sum]
  refine sum_mem fun j _ => ?_
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem aux_lem_8984 : AuxStruct94 → submoduleIdealCardDef → submoduleRingHomDef_3 → idealFinsetDef_4 := by
  intro o aux_sym_6786 ⟨aux_sym_7622, _, aux_sym_3555⟩ N n d
  have k := o.toAuxStruct3.toAuxStruct206.toAuxStruct246
  obtain ⟨aux_sym_6630, aux_sym_3555⟩ := aux_sym_3555 (N + d)
  generalize aux_sym_7622 (N + d) = D at aux_sym_6630 aux_sym_3555
  refine ⟨D, (finsetDef_141 N D).card, fun K _ _ T I ⟨aux_sym_10448, cut, gt, red⟩ => ?_⟩
  have m₀ : AuxNs6188 n d 0 0 I := ⟨cut, aux_sym_10448.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (aux_sym_10448.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.aux_sym_8186 N n K I).1 d 0 0 m₀).2.2 D (le_add_self.trans aux_sym_6630)
  refine ⟨fun g G h => ?_, fun O t => ?_⟩
  · obtain ⟨e, -, f, pr⟩ := alg_hom_eq_lem_29 k o.aux_sym_9916 ((k.fld_939 N n 0 0 K I g).2 D m₁) (G := G) (fun j => (h _).1 (Submodule.subset_span ⟨j, rfl⟩))
      fun f p => aux_sym_4680 ((h f).2 p)
    obtain ⟨R, _, _, x, aux_sym_6690, aux_sym_7125, ge⟩ := o.fld_577 N n D K _ _ f (pr _)
    exact ⟨e, f, R, _, _, x, aux_sym_6690, aux_sym_7125, ge, gt R _ (aux_sym_5926 k e aux_sym_6690)⟩
  · obtain ⟨g, h⟩ := red O t
    obtain ⟨G, e⟩ := (aux_sym_6786 N D K O (move g I)).1
    exact ⟨g, _, AuxNs222.up e, G, rfl, (aux_sym_3555 N n d 0 0 K O _ le_rfl ((k.fld_939 N n 0 0 K I g).2 d m₀) h _ G e).1⟩

end aux_sym_7646.D
