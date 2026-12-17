module
public import Proofs.IntermediateField.IntermediateFieldMatrixAlgHom2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

private theorem aux_eq_lem_6113 (m m' : auxDef_8359 g → ℤ) :
    aux_sym_5547 (m + m') = aux_sym_5547 m + aux_sym_5547 m' := by
  simp [aux_sym_5547, Finset.sum_add_distrib]

private theorem eq_of_complex_lem_827 (M d d' : ℕ) (m m' : auxDef_8359 g → ℤ) (x : optionDef_95 g → ℂ) :
    complexDef_264 M (d + d') (m + m') x = complexDef_264 M d m x * complexDef_264 M d' m' x := by
  simp only [complexDef_264, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem AuxNs3064.mul {L : Subfield ℂ} {M : ℕ} {F G : aux_sym_765 g} (hF : AuxNs3064 L M F)
    (hG : AuxNs3064 L M G) : AuxNs3064 L M (F * G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hF⟩ := hF
  obtain ⟨J, d', m', b, hb, hm', h_step_30417, hG⟩ := hG
  refine ⟨I × J, fun p => d p.1 + d' p.2, fun p => m p.1 + m' p.2, fun p => a p.1 * b p.2,
    fun p => L.mul_mem (ha p.1) (hb p.2), fun p => (hm p.1).add (hm' p.2), fun D B => ?_, fun x => ?_⟩
  · refine ((hfin D B).prod (h_step_30417 D B)).subset ?_
    rintro ⟨i, j⟩ ⟨hd, ht⟩
    dsimp only at hd ht
    rw [aux_eq_lem_6113] at ht
    have h1 := aux_le_lem_2018 (hm i)
    have h2 := aux_le_lem_2018 (hm' j)
    simp only [Set.mem_prod, Set.mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · obtain ⟨aux_sym_2568, aux_sym_4641⟩ := hF x
    obtain ⟨aux_sym_4939, aux_sym_7803⟩ := hG x
    have key : ∀ p : I × J, a p.1 * b p.2 * complexDef_264 M (d p.1 + d' p.2) (m p.1 + m' p.2) x.1 =
        a p.1 * complexDef_264 M (d p.1) (m p.1) x.1 * (b p.2 * complexDef_264 M (d' p.2) (m' p.2) x.1) := by
      intro p
      rw [eq_of_complex_lem_827]
      ring
    simp only [key]
    refine ⟨?_, aux_sym_4641.mul_norm aux_sym_7803⟩
    have aux_sym_6589 : (F * G).1 x = F.1 x * G.1 x := rfl
    rw [aux_sym_6589, ← aux_sym_2568.tsum_eq, ← aux_sym_4939.tsum_eq, tsum_mul_tsum_of_summable_norm aux_sym_4641 aux_sym_7803]
    exact (summable_mul_of_summable_norm aux_sym_4641 aux_sym_7803).hasSum

end aux_sym_5167.aux_sym_6953
