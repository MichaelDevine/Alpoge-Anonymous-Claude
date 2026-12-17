import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_lem_27939 (hC : AuxNs2638) (x : aux_sym_9762 k F) {u : F} (h : x.aux_decl_218 1 u) (n : ℕ) : x.aux_decl_218 n (u ^ n) := by
  induction n with
  | zero => simpa using x.aux_sym_1816 hC.fld_124 1
  | succ n ih => simpa [pow_succ] using x.aux_sym_1014 hC.aux_sym_7194 ih h

theorem aux_iff_lem_105 (hC : AuxNs2638) (x : aux_sym_9762 k F) {u : F} (hu : u ≠ 0) : ¬x.aux_decl_218 0 u⁻¹ ↔ x.aux_decl_218 1 u := by
  rw [x.aux_iff_lem_967 (inv_ne_zero hu), x.aux_iff_lem_967 hu, x.aux_eq_lem_15486 hC.aux_sym_7194 hu]
  omega

theorem aux_exists_lem_39 (hC : AuxNs2638) {u a : F} (hu : u ≠ 0) (ha : ∀ x : aux_sym_9762 k F, x.aux_decl_218 0 u⁻¹ → x.aux_decl_218 0 a) :
    ∃ n : ℕ, ∀ x : aux_sym_9762 k F, x.aux_decl_218 0 u → x.aux_decl_218 0 (a * u ^ n) := by
  by_cases a0 : a = 0
  · exact ⟨0, fun x _ => Or.inl (by simp [a0])⟩
  refine ⟨(hC.fld_2726 k F a a0).toFinset.sup fun x => (-x.aux_sym_61 a).toNat, fun x hx => ?_⟩
  by_cases h : x.aux_decl_218 0 a
  · simpa using x.aux_sym_1014 hC.aux_sym_7194 h (x.aux_lem_14900 hC hx _)
  · have h1 := Finset.le_sup (f := fun x : aux_sym_9762 k F => (-x.aux_sym_61 a).toNat)
      ((hC.fld_2726 k F a a0).mem_toFinset.2 fun h0 => h (Or.inr h0.ge))
    refine x.aux_lem_27824 ?_ (x.aux_sym_1014 hC.aux_sym_7194 (Or.inr le_rfl)
      (aux_lem_27939 hC x ((aux_iff_lem_105 hC x hu).1 fun hh => h (ha x hh)) _))
    omega

theorem aux_iff_lem_631 (hC : AuxNs2638) (x : aux_sym_9762 k F) (f : F) (l : k) :
    x.aux_decl_218 1 (f - algebraMap k F l) ↔ x.aux_decl_218 0 f ∧ x.val f = l := by
  refine ⟨fun h1 => ?_, fun h => h.2 ▸ x.alg_hom_lem_99 hC h.1⟩
  have h2 : x.aux_decl_218 0 f := by
    simpa using hC.aux_sym_3120 _ _ x 0 _ _ (x.aux_lem_27824 (by norm_num) h1) (x.aux_sym_1816 hC.fld_124 l)
  have h3 := (x.aux_iff_lem_8 hC (x.aux_lem_27824 (by norm_num) h1)).2 h1
  rw [x.aux_lem_432 hC h2 (x.aux_sym_1816 hC.fld_124 l), x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926] at h3
  exact ⟨h2, sub_eq_zero.1 h3⟩

theorem alg_hom_iff_lem_3 (hC : AuxNs2638) (x : aux_sym_9762 k F) (f : F) (l : k) : x.aux_decl_218 0 (f - algebraMap k F l) ↔ x.aux_decl_218 0 f :=
  ⟨fun h => by simpa using hC.aux_sym_3120 _ _ x 0 _ _ h (x.aux_sym_1816 hC.fld_124 l),
    fun h => x.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 h (x.aux_sym_1816 hC.fld_124 l)⟩

theorem aux_iff_lem_1602 (hC : AuxNs2638) (x : aux_sym_9762 k F) {f g : F} (hf : f ≠ 0) (n : ℕ) (h1 : x.aux_decl_218 0 f → x.aux_decl_218 0 g)
    (h2 : x.aux_decl_218 0 f⁻¹ → x.aux_decl_218 0 (g * f⁻¹ ^ n)) : x.aux_decl_218 0 (f ^ (n + 1) + g) ↔ x.aux_decl_218 0 f := by
  refine ⟨fun h => by_contra fun hn => hn ?_, fun h => hC.aux_sym_3120 _ _ x 0 _ _ (x.aux_lem_14900 hC h _) (h1 h)⟩
  have h3 : x.aux_decl_218 0 f⁻¹ := x.aux_lem_27824 (by norm_num) ((aux_iff_lem_105 hC x (inv_ne_zero hf)).1 (by rwa [inv_inv]))
  have := x.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 (x.aux_sym_1014 hC.aux_sym_7194 h (x.aux_lem_14900 hC h3 n)) (h2 h3)
  rw [add_zero] at this
  convert this using 1
  rw [inv_pow]
  field_simp
  ring

end aux_sym_5167.AuxNs6291.AuxNs6813
