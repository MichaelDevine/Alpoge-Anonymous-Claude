import Proofs.IntermediateField.IntermediateFieldAlgHomFilter2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_sym_7686 : auxDef_4578 := by
  intro cl or k K _ _ _ _ X s b hb w φ hφ
  obtain ⟨-, -, -, -, ho⟩ := or k K X s b hb
  rw [aux_iff_lem_2001 cl] at hφ
  refine ⟨fun w' ψ hψ => ?_, fun ψ hψ => ?_, fun y hy => ?_, fun y hy hc => ?_⟩
  · rw [aux_iff_lem_2001 cl] at hψ ⊢
    intro y
    convert y.aux_sym_1014 cl.aux_sym_7194 (hφ y) (hψ y) using 1
    push_cast
    ring
  · rw [aux_iff_lem_2001 cl] at hψ ⊢
    intro y
    obtain ⟨h1, h2⟩ := X.aux_ne_zero_lem_1183 cl.fld_124 cl.aux_sym_4124 cl.fld_949 cl.fld_1197 y (y.aux_eq_lem_12895 cl.fld_1474)
    generalize X.D y.aux_sym_350 = θ at h1 h2
    have h3 : y.aux_decl_218 (X.K y) θ⁻¹ := .inr (by rw [y.aux_eq_lem_15486 cl.aux_sym_7194 h1, h2])
    have h4 : y.aux_decl_218 (-X.K y) θ := .inr (by rw [h2, neg_neg])
    have h5 (a) (h : y.aux_decl_218 (-(w * X.K y)) a) : ∃ f, y.aux_decl_218 0 f ∧ a = f * θ ^ w :=
      ⟨a * θ⁻¹ ^ w, by simpa using y.aux_sym_1014 cl.aux_sym_7194 h (aux_lem_32906 cl h3 w), by simp [h1]⟩
    obtain ⟨f, hf, rfl⟩ := h5 φ (hφ y)
    obtain ⟨f', hf', rfl⟩ := h5 ψ (hψ y)
    have e : f * θ ^ w * X.D (f' * θ ^ w) - f' * θ ^ w * X.D (f * θ ^ w) = θ ^ (2 * w) * (f * X.D f' - f' * X.D f) := by
      simp only [X.D.leibniz, smul_eq_mul]
      ring
    rw [e]
    convert y.aux_sym_1014 cl.aux_sym_7194 (aux_lem_32906 cl h4 (2 * w)) (y.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120
      (y.aux_sym_1014 cl.aux_sym_7194 hf (aux_lem_13935 cl X hf')) (y.aux_sym_1014 cl.aux_sym_7194 hf' (aux_lem_13935 cl X hf))) using 1
    push_cast
    ring
  · obtain ⟨-, -, h1, h2, -⟩ := (ho y).2 _ (cl.aux_sym_7926 k K y _ hy)
    have h3 : y.aux_decl_218 (X.K y) (aux_sym_310 X b) := by
      by_cases hc : y.val X.x ∈ Set.range b
      · obtain ⟨i, hi⟩ := hc
        rw [aux_sym_310, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← add_zero (X.K y)]
        exact y.aux_sym_1014 cl.aux_sym_7194 (.inr (by rw [h1, hi]; omega))
          (AuxNs346.aux_decl_100 cl _ fun j _ => AuxNs346.aux_sym_60 cl ⟨hy, rfl⟩ (.const cl (b j))).1
      · rw [h2 hc]
        exact (AuxNs346.aux_sym_310 cl ⟨hy, rfl⟩ b).1
    simpa using y.aux_sym_1014 cl.aux_sym_7194 (hφ y) (aux_lem_32906 cl h3 w)
  · have h1 := ((ho y).2 _ (cl.aux_sym_7926 k K y _ hy)).2.2.2.1 hc
    have h2 : y.aux_decl_218 0 φ := by simpa [h1] using hφ y
    exact ⟨h2, by simpa [h1] using aux_lem_13935 cl X h2⟩

end aux_sym_5167.AuxNs6225.AuxStruct29
