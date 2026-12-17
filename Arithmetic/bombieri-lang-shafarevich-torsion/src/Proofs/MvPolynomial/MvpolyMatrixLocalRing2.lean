import Proofs.General.AuxDefs4
import Proofs.Derivation.DerivationMvpolyMatrixEq2

open MvPolynomial Matrix IsLocalRing

namespace aux_sym_7646

open DerivationMvpolyNs9 in
theorem aux_lem_23893 : AuxStruct3 → localRingRingHomEvalDef := by
  intro o N n a b e d A O J _ _ _ _ φ G γ l x hG can x1 z
  have ev : ∀ f : aux_sym_123 N A, residue O (eval₂ φ x f) = eval₂ ((residue O).comp φ) (residue O ∘ x) f := eval₂_comp_left _ φ x
  have un : ∀ f : aux_sym_123 N A, eval₂ ((residue O).comp φ) (residue O ∘ x) f ≠ 0 → IsUnit (eval₂ φ x f) := fun f h =>
    (residue_ne_zero_iff_isUnit _).1 ((ev f).trans_ne h)
  have aux_sym_2778 : (residue O ∘ x) l = 1 := (congrArg (residue O) x1).trans (map_one _)
  have g := (o.gen N A J G).1 _ ((residue O).comp φ) (residue O ∘ x)
  have on := g.1.2 ⟨fun h => one_ne_zero (aux_sym_2778.symm.trans (congrFun h l)), fun j => by rw [← ev, z, map_zero]⟩
  obtain ⟨w, c, li, sp, c0, val⟩ := can.2 _ _ _ on.1 on.2
  obtain ⟨S, hS⟩ := aux_sym_3327 li (sp.symm.subset (aux_mem_lem_452 o.gen hG on)) (aux_sym_2778.trans_ne one_ne_zero)
  obtain ⟨ι, κ, h, r⟩ := aux_sym_6674 hS (fun j i => eval₂ ((residue O).comp φ) (residue O ∘ x) (pderiv i (G j))) fun y h =>
    sp.symm.subset (((g.2 on).1 y).2 h)
  refine ⟨S, ι, κ, un _ ((val l _).trans_ne ?_), un _ ((RingHom.map_det (eval₂Hom ((residue O).comp φ) (residue O ∘ x)) _).trans_ne h),
    fun i => (r i).trans ?_⟩
  · rw [aux_sym_2778, one_pow, mul_one]
    exact mul_ne_zero c0 (Finset.prod_ne_zero_iff.2 fun _ _ => hS)
  · rw [Fin.range_cons, Set.mem_insert_iff, not_or]

end aux_sym_7646
