import Proofs.IntermediateField.IntermediateFieldAlgHomFilter2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K]

def auxDef_2025 (cl : AuxNs2638) (y : aux_sym_9762 k K) (β : Valuation k ℝ≥0) : ValuationSubring K where
  carrier := {a | ∃ c, AuxNs346 y a c ∧ β c ≤ 1}
  mul_mem' := fun ⟨_, h, hc⟩ ⟨_, h', hc'⟩ => ⟨_, h.mul cl h', by rw [map_mul]; exact mul_le_one' hc hc'⟩
  one_mem' := ⟨1, by simpa using AuxNs346.const cl (y := y) 1, by simp⟩
  add_mem' := fun ⟨_, h, hc⟩ ⟨_, h', hc'⟩ => ⟨_, h.add cl h', β.map_add_le hc hc'⟩
  zero_mem' := ⟨0, by simpa using AuxNs346.const cl (y := y) 0, by simp⟩
  neg_mem' := fun ⟨_, h, hc⟩ => ⟨_, h.aux_sym_191 cl, by simpa using hc⟩
  mem_or_inv_mem' a := by
    by_cases h : y.aux_decl_218 0 a
    · rcases le_or_gt (β (y.val a)) 1 with h1 | h1
      · exact .inl ⟨_, ⟨h, rfl⟩, h1⟩
      · refine .inr ⟨_, AuxNs346.aux_decl_130 cl ⟨h, rfl⟩ fun e => by simp [e] at h1, ?_⟩
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h1.le
    · exact .inr ⟨0, .aux_sym_308 cl h, by simp⟩

theorem eq_of_valuation_nnreal_lem_30 (va : Val.AuxNs263) {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : AuxNs364 X b) (β : Valuation k ℝ≥0)
    (w : ℕ) (φ : K) : ∃ e, aux_sym_5630 (aux_decl_53 β) X b w φ = β e := by
  have := AuxNs699.fld_78 (k := k) K
  have : Nonempty (Fin s) := ⟨⟨0, by have := hb.two; omega⟩⟩
  have : Nonempty (Fin (aux_sym_377 X)) := ⟨⟨0, (va.aux_sym_3699 k K X s b hb).2.2.1⟩⟩
  have h1 (p c e) : ∃ a, aux_sym_3533 (aux_decl_53 β) p c (β e) = β a := by
    by_cases he : e = 0
    · have h (j) : aux_decl_53 β ((Polynomial.taylor c p).coeff j) * (β e : ℝ) ^ j ≤ β ((Polynomial.taylor c p).coeff 0) := by
        cases j <;> simp [he]
      exact ⟨_, le_antisymm (ciSup_le h) (le_ciSup_of_le ⟨_, Set.forall_mem_range.mpr h⟩ 0 (by simp))⟩
    · obtain ⟨j, hj⟩ := (va.poly k β c _ (by exact_mod_cast (Valuation.pos_iff β).mpr he)).aux_sym_6565 p
      exact ⟨(Polynomial.taylor c p).coeff j * e ^ j, by simpa using hj⟩
  obtain ⟨π, hπ⟩ := exists_eq_ciSup_of_finite
    (f := fun π : Fin s × Fin s => aux_sym_7356 (aux_decl_53 β) X b w φ (b π.1) (aux_decl_53 β (b π.1 - b π.2)))
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin (aux_sym_377 X) =>
    aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ (i.1 + 1))) (b π.1) (aux_decl_53 β (b π.1 - b π.2)) ^ (1 / (i.1 + 1 : ℝ)))
  obtain ⟨a, ha⟩ := h1 (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ (i.1 + 1))) (b π.1) (b π.1 - b π.2)
  obtain ⟨a', rfl⟩ := IsAlgClosed.exists_pow_nat_eq a i.1.succ_pos
  have h2 (j) : ∃ c, max (aux_decl_53 β (b π.1 - b π.2)) (aux_decl_53 β (b π.1 - b j)) = β c :=
    (max_choice _ _).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  choose c hc using h2
  refine ⟨a' * ((b π.1 - b π.2) / ∏ j, c j) ^ w, ?_⟩
  rw [aux_sym_5630, ← hπ, aux_sym_7356, ← hi, ha, map_pow, NNReal.coe_pow, one_div, ← Nat.cast_succ,
    Real.pow_rpow_inv_natCast (NNReal.coe_nonneg _) i.1.succ_ne_zero]
  simp [hc]

theorem aux_lem_5027 : auxDef_6910 := by
  intro cl va re k K _ _ _ _ X s b hb β N w hN h1 φ hφ
  obtain ⟨aux_sym_9003, aux_sym_6212, -⟩ := va.aux_sym_3699 k K X s b hb
  have hom := va.aux_sym_5556 k K X s b hb (aux_decl_53 β) (fun _ => NNReal.coe_nonneg _) (by simp [aux_decl_53]) (by simp [aux_decl_53]) w φ hφ
  have pos (h : φ ≠ 0) : 0 < aux_sym_5630 (aux_decl_53 β) X b w φ := by
    have := hb.two
    have hρ : 0 < aux_decl_53 β (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) := by
      exact_mod_cast (Valuation.pos_iff β).mpr (sub_ne_zero.mpr (hb.inj.ne (by simp)))
    obtain ⟨ν, hν⟩ := (va.aux_sym_8326 k K β X.x (b ⟨0, by omega⟩)).1 _ hρ aux_sym_9003 inferInstance
    have h2 : (0 : ℝ) < ν φ := by exact_mod_cast (Valuation.pos_iff ν).mpr h
    exact ((mul_pos h2 (pow_pos hρ w)).trans_le (va.below k K X s b hb β N w hN h1 φ hφ _ _ hρ ν hν)).trans_le
      (le_ciSup (f := fun π : Fin s × Fin s => aux_sym_7356 (aux_decl_53 β) X b w φ (b π.1) (aux_decl_53 β (b π.1 - b π.2)))
        (Finite.bddAbove_range _) (_, _))
  refine ⟨pos, fun y hy hc => ?_⟩
  by_cases h0 : φ = 0
  · have : y.val φ = 0 := by simpa [h0] using (AuxNs346.const cl (y := y) 0).2
    simpa [this, aux_decl_53] using (hom 0).2.1
  obtain ⟨e, he⟩ := eq_of_valuation_nnreal_lem_30 va hb β w φ
  have h2 := he ▸ pos h0
  obtain ⟨i, c, h3, h4⟩ := va.aux_sym_9682 k K X s b hb β N w (auxDef_2025 cl y β) hN h1
    (fun a => ⟨fun ⟨_, h, hc⟩ => by rwa [← h.2, (AuxNs346.const cl a).2] at hc, fun h => ⟨a, .const cl a, h⟩⟩)
    (e⁻¹ • φ) (Submodule.smul_mem _ _ hφ) (by rw [(hom _).2.2, he]; simp [aux_decl_53, h2.ne'])
  have h5 := ((AuxNs346.smul cl ⟨((re k K X s b hb w φ hφ).2.2.2 y hy hc).1, rfl⟩ e⁻¹).mul cl
    ((AuxNs346.aux_sym_60 cl ⟨hy, rfl⟩ (.const cl (b i))).pow cl w)).2
  rw [← h3.2, h5, mul_assoc, map_mul, map_inv₀, inv_mul_le_iff₀ (by exact_mod_cast h2), mul_one, map_mul,
    map_pow] at h4
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.iInf_nonneg fun _ => NNReal.coe_nonneg _)
    (ciInf_le (Finite.bddBelow_range _) i) w) (NNReal.coe_nonneg _)) (by exact_mod_cast h4)

end aux_sym_5167.AuxNs6225.AuxStruct29
