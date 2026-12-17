import Proofs.NumberField.NumberFieldPlaceMvpoly133
import Proofs.NumberField.NumberFieldPlaceMatrix55

namespace aux_sym_5167.AuxNs108.AuxNs2326
open NumberField Module IntermediateField
open aux_sym_4157 (ht)

theorem of_number_field_lem_23 {K : Type} [Field K] [NumberField K] (x : K) : ht x =
    aux_sym_5167.AuxNs191.AuxNs380.aux_decl_372 ![x, 1] := by
  have h1 : (![x, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  rw [ht, aux_sym_5167.AuxNs191.AuxNs380.aux_decl_372, aux_sym_5167.AuxNs191.AuxNs380.aux_eq_lem_11690 h1,
      Height.logHeight₁_eq_log_mulHeight₁,
    Height.mulHeight₁_eq_mulHeight]

theorem eq_of_number_field_ring_hom_lem_9 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (φ : K →+* L)
    (x : K) :
    ht (φ x) = ht x := by
  have aux_sym_6589 : (fun i => φ ((![x, 1] : Fin 2 → K) i)) = ![φ x, 1] := by
    funext i
    fin_cases i <;> simp
  rw [of_number_field_lem_23, of_number_field_lem_23, ← aux_sym_6589, aux_sym_5167.AuxNs191.AuxNs380.aux_lem_31056 K L φ 2 ![x, 1]]

theorem eq_of_number_field_alg_hom_lem_10 {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [NumberField L] [Algebra k L] (x : F) (r : L)
    (hr : ((minpoly k x).map (algebraMap k L)).IsRoot r) : ht r = ht x := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly k x).aroots L := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hx))]
    exact hr
  set φ := (algHomAdjoinIntegralEquiv k hx).symm ⟨r, hmem⟩
  have hφ : φ (AdjoinSimple.gen k x) = r := algHomAdjoinIntegralEquiv_symm_apply_gen k hx _
  have aux_sym_1515 : (k⟮x⟯).val (AdjoinSimple.gen k x) = x := rfl
  rw [← hφ]
  refine (eq_of_number_field_ring_hom_lem_9 (φ : k⟮x⟯ →+* L) (AdjoinSimple.gen k x)).trans ?_
  calc ht (AdjoinSimple.gen k x) = ht ((k⟮x⟯).val (AdjoinSimple.gen k x)) :=
        (eq_of_number_field_ring_hom_lem_9 ((k⟮x⟯).val : k⟮x⟯ →+* F) _).symm
    _ = ht x := by rw [aux_sym_1515]

end aux_sym_5167.AuxNs108.AuxNs2326
