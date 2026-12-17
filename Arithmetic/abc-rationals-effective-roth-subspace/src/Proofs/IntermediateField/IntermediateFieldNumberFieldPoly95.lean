import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs13
import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe5

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

variable {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω]

private theorem aux_lem_10214 (C : AuxStruct209 Ω) : aux_sym_6463.V.aux_sym_6047 aux_sym_4014 Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩

private theorem aux_lem_3985 (C : AuxStruct209 Ω) (b : aux_sym_4014) : aux_sym_4014⟮C.t - algebraMap aux_sym_4014 Ω b⟯ = aux_sym_4014⟮C.t⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact sub_mem (mem_adjoin_simple_self aux_sym_4014 C.t) (IntermediateField.algebraMap_mem _ b)
  · simpa using add_mem (mem_adjoin_simple_self aux_sym_4014 (C.t - algebraMap aux_sym_4014 Ω b))
      (IntermediateField.algebraMap_mem aux_sym_4014⟮C.t - algebraMap aux_sym_4014 Ω b⟯ b)

private theorem aux_lem_22710 (C : AuxStruct209 Ω) (b : aux_sym_4014) :
    Transcendental aux_sym_4014 (C.t - algebraMap aux_sym_4014 Ω b) := by
  have := aux_lem_10214 C
  rw [aux_sym_6463.V.alg_hom_iff_lem_7]
  rintro ⟨a, h⟩
  exact (aux_sym_6463.V.alg_hom_iff_lem_7.1 C.transcendental) ⟨a + b, by rw [map_add, h, sub_add_cancel]⟩

private theorem alg_hom_eq_lem_303 (C : AuxStruct209 Ω) (b : aux_sym_4014) :
    (aux_sym_6463.V.aux_sym_3308 aux_sym_4014 (C.t - algebraMap aux_sym_4014 Ω b))⁺.degree = C.aux_sym_327 := by
  have := aux_lem_10214 C
  rw [aux_sym_6463.V.finrank_eq_lem_89 (aux_lem_22710 C b)]
  exact_mod_cast congrArg (fun L : IntermediateField aux_sym_4014 Ω => finrank L Ω) (aux_lem_3985 C b)

private theorem alg_hom_eq_lem_400 (C : AuxStruct209 Ω) {v : aux_sym_6463.V.aux_sym_360 aux_sym_4014 Ω} {b : aux_sym_4014} {e : ℕ} (h : C.Over v b e) :
    (aux_sym_6463.V.aux_sym_3308 aux_sym_4014 (C.t - algebraMap aux_sym_4014 Ω b))⁺ v = e := by
  have := aux_lem_10214 C
  change (aux_sym_6463.V.aux_sym_3308 aux_sym_4014 (C.t - algebraMap aux_sym_4014 Ω b) v)⁺ = e
  rw [aux_sym_6463.V.aux_eq_lem_1001, aux_sym_6463.V.eq_of_exp_lem_5 h.2, neg_neg, posPart_eq_self.2 (Int.natCast_nonneg e)]

private theorem sum_le_of_finset_lem_81 {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) (S : Finset X) :
    ∑ x ∈ S, D x ≤ D.degree := by
  rw [← Finset.sum_filter_ne_zero, Finsupp.degree]
  exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hx).2)
    fun x _ _ => hD x

theorem aux_lem_22259 : auxDef_14189 := by
  intro Ω _ _ C
  have := aux_lem_10214 C
  change (∀ v : aux_sym_6463.V.aux_sym_360 aux_sym_4014 Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧
    (∀ (v : aux_sym_6463.V.aux_sym_360 aux_sym_4014 Ω) b e, C.Over v b e → e ≤ C.aux_sym_327) ∧
    (∀ b, {v : aux_sym_6463.V.aux_sym_360 aux_sym_4014 Ω | ∃ e, C.Over v b e}.encard ≤ C.aux_sym_327) ∧
    ∀ w : Ω, (∀ v : aux_sym_6463.V.aux_sym_360 aux_sym_4014 Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin aux_sym_4014 {C.t}) w
  refine ⟨fun P aux_sym_6589 => ?_, fun v b e h => ?_, fun b => ?_, fun w hw => ?_⟩
  · have hb := P.aux_lem_12156 (f := C.t) aux_sym_6589
    have h0 : C.t - algebraMap aux_sym_4014 Ω (P.ev C.t) ≠ 0 := fun e =>
      aux_lem_22710 C (P.ev C.t) (e ▸ isAlgebraic_zero)
    have hpos := (P.aux_lem_281 h0).2 hb
    refine ⟨P.ev C.t, (P.aux_sym_61 (C.t - algebraMap aux_sym_4014 Ω (P.ev C.t))).toNat, by omega, ?_⟩
    rw [P.aux_eq_lem_12141 h0, Int.toNat_of_nonneg hpos.le]
  · have hle := sum_le_of_finset_lem_81 (posPart_nonneg (aux_sym_6463.V.aux_sym_3308 aux_sym_4014 (C.t - algebraMap aux_sym_4014 Ω b))) {v}
    rw [Finset.sum_singleton, alg_hom_eq_lem_400 C h, alg_hom_eq_lem_303] at hle
    exact_mod_cast hle
  · set D := (aux_sym_6463.V.aux_sym_3308 aux_sym_4014 (C.t - algebraMap aux_sym_4014 Ω b))⁺ with hD
    have hsub : {v : aux_sym_6463.V.aux_sym_360 aux_sym_4014 Ω | ∃ e, C.Over v b e} ⊆ (D.support : Set (aux_sym_6463.V.aux_sym_360 aux_sym_4014 Ω)) := by
      rintro v ⟨e, h⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hD, alg_hom_eq_lem_400 C h]
      exact_mod_cast h.1.ne'
    have hfin := D.support.finite_toSet.subset hsub
    rw [hfin.encard_eq_coe_toFinset_card]
    have hle := sum_le_of_finset_lem_81 (posPart_nonneg (aux_sym_6463.V.aux_sym_3308 aux_sym_4014 (C.t - algebraMap aux_sym_4014 Ω b))) hfin.toFinset
    rw [alg_hom_eq_lem_303] at hle
    have hcard : (hfin.toFinset.card : ℤ) ≤ ∑ v ∈ hfin.toFinset, D v := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_le_sum fun v aux_sym_6589 => ?_
      obtain ⟨e, h⟩ := hfin.mem_toFinset.1 aux_sym_6589
      rw [hD, alg_hom_eq_lem_400 C h]
      exact_mod_cast h.1
    exact_mod_cast hcard.trans hle
  · exact aux_sym_6463.V.of_subalgebra_lem_49 _ (fun P hP =>
        hw P (hP _ (Algebra.self_mem_adjoin_singleton aux_sym_4014 C.t)))
      ⟨C.t, Algebra.self_mem_adjoin_singleton aux_sym_4014 C.t, C.transcendental⟩

end aux_sym_4781.AuxNs4211
