import Proofs.NumberField.NumberFieldMatrixTraceEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078 aux_sym_9078.aux_sym_7320
open aux_sym_2859 (aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_7951 Std aux_decl_845)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_lem_18736 (m1 : auxDef_11792) (T : aux_sym_3628 (g + r)) : aux_sym_2974 ⊥ T = aux_sym_2832.aux_decl_364 T := sup_eq_left.2 fun A hA => by
  obtain ⟨_, rfl, rfl⟩ := ((m1 g r).2.2.1 ⊥ A).1 hA
  have := ((m1 g r).1 ℚ 0 0 1 0 0 0 0 0 0).1
  simp only [one_smul, add_zero, mul_zero, add_eq_left] at this
  exact this ▸ zero_mem _

theorem aux_lem_4942 (aux_sym_1112 : auxDef_12460) (v : aux_sym_2832.aux_sym_8656 g r ℚ) {s : AuxNs4330 r ℚ} (h : s.IsSymm) : aux_decl_405 (aux_sym_175 1 v s) :=
  (((aux_sym_1112 g r).1 ℚ).1 _).2 ⟨1, one_mem _, v, s, h, rfl⟩

theorem aux_eq_lem_14650 (aux_sym_1112 : auxDef_12460) (v : aux_sym_2832.aux_sym_8656 g r ℚ) {s : AuxNs4330 r ℚ} (h : s.IsSymm) (t : ℚ) {a} (w S) (ha : aux_sym_2941 a) :
    aux_sym_175 1 v s * aux_sym_241 t a w S * (aux_sym_175 1 v s)⁻¹ = aux_sym_241 t a (w - a * v + t • v) (S + aux_sym_6869 v w - (2 : ℚ)⁻¹ • aux_sym_6869 v (a * v) + (2 * t) • s) := by
  rw [(((aux_sym_1112 g r).1 ℚ).2.2 1 (one_mem _) v s).2.2 t a w S ha,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det (aux_lem_4942 aux_sym_1112 v h).1)]
  simp

theorem aux_eq_lem_8636 (aux_sym_9946 : auxDef_13014) (aux_sym_1247 : AuxNs459) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) (v : aux_sym_2832.aux_sym_8656 g r ℚ) {s : AuxNs4330 r ℚ} (hs : s.IsSymm)
    (hT : complexDef_601 (aux_sym_175 1 v s) T ∈ aux_sym_10858 g r) : aux_sym_358 (complexDef_601 (aux_sym_175 1 v s) T) = aux_sym_358 T ∧ aux_sym_4028 (complexDef_601 (aux_sym_175 1 v s) T) = aux_sym_4028 T + aux_sym_4062 v ∧
      aux_sym_9323 (complexDef_601 (aux_sym_175 1 v s) T) = aux_decl_399 T v + aux_sym_267 (aux_sym_4062 s) := by
  obtain ⟨a1, a2, -⟩ := (aux_sym_9946 g r).1 T h
  have e := ((aux_sym_9946 g r).2.1 (aux_sym_358 T) h.2 (aux_sym_4028 T) _ a2).2.2.2.2 1 (one_mem _) v s hs
  rw [show aux_sym_283 _ (aux_sym_4028 T) (aux_sym_9323 T) = T from a1, ((aux_sym_1247 g).2.2.1 _).1, show toR (1 : AuxNs196 g ℚ) = 1 from map_one aux_sym_2859.aux_sym_8297,
    Matrix.one_mul, show aux_sym_9323 T + aux_sym_267 _ = aux_decl_399 T v + aux_sym_267 (aux_sym_4062 s) by
      rw [aux_decl_399, add_assoc, add_comm (aux_sym_4062 s)]
      exact congrArg _ (Matrix.map_add _ ofReal_add _ _)] at e
  have := (aux_sym_9946 g r).2.1 (aux_sym_358 T) h.2 (aux_sym_4028 T + aux_sym_4062 v) (aux_decl_399 T v + aux_sym_267 (aux_sym_4062 s)) ((a2.add (IsSymm.map (IsSymm.smul (by
    simp [IsSymm, aux_sym_6869, Matrix.mul_assoc, sub_eq_neg_add, add_comm]) _) _)).add ((hs.map _).map _))
  rw [e]
  exact ⟨this.2.1, this.2.2.1, this.2.2.2.1⟩

theorem aux_sym_642 (x : Ext) : auxDef_5177 := by
  obtain ⟨f, -, -, ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723, aux_sym_6905⟩, -⟩ := x
  intro g r T hT v₀ U s₀ L mU aux_sym_3102
  have aux_sym_4629 : ∀ T ∈ aux_sym_10858 g r, ∀ v s, s.IsSymm → complexDef_601 (aux_sym_175 1 v s) T ∈ aux_sym_10858 g r ∧
      aux_sym_8668 (aux_sym_175 1 v s) (aux_sym_2832.aux_decl_364 T) (aux_sym_2832.aux_decl_364 (complexDef_601 (aux_sym_175 1 v s) T)) := fun T h v s hs =>
    ⟨((aux_sym_3185 g r T h).2.2.2 _ (aux_lem_4942 aux_sym_1112 v hs)).1, by simpa only [aux_lem_18736 m1] using (aux_sym_4723 g r _ (aux_lem_4942 aux_sym_1112 v hs)).2.2.1 ⊥ T h⟩
  obtain ⟨h0, c0⟩ := aux_sym_4629 T hT v₀ s₀ aux_sym_3102.1
  obtain ⟨e1, e2, aux_sym_7858⟩ := aux_eq_lem_8636 aux_sym_9946 f.hL2 hT v₀ aux_sym_3102.1 h0
  generalize complexDef_601 (aux_sym_175 1 v₀ s₀) T = T₀ at h0 c0 e1 e2 aux_sym_7858
  have am := ((f.aux_sym_2854 g).2.2.2.2 (aux_sym_358 T) hT.2).1
  have aux_sym_9805 : AuxNs2322 (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) U L := ⟨am.2.1, aux_sym_3102.2.1, mU.1, aux_sym_3102.2.2.1⟩
  refine le_antisymm (((aux_sym_8362 g r).2.2 T₀ h0).2.1 _ ((((aux_sym_6905 g r T₀ h0).2.1 _ _ _ aux_sym_9805).1.2
    ⟨e1 ▸ am, e2 ▸ mU.2.1, aux_sym_7858 ▸ aux_sym_3102.2.2.2.1⟩).2.2)) ?_ ▸ c0
  obtain ⟨v₁, s₁, aux_sym_4960, hw⟩ := (aux_sym_6905 g r T₀ h0).1
  obtain ⟨h1, c1⟩ := aux_sym_4629 T₀ h0 v₁ s₁ aux_sym_4960
  obtain ⟨d1, d2, d3⟩ := aux_eq_lem_8636 aux_sym_9946 f.hL2 h0 v₁ aux_sym_4960 h1
  generalize complexDef_601 (aux_sym_175 1 v₁ s₁) T₀ = T₁ at h1 c1 d1 d2 d3 hw
  have a1 := ((aux_sym_8362 g r).2.2 T₁ h1).1
  obtain ⟨t1, -, aux_sym_1323, -⟩ := (aux_sym_6905 g r T₁ h1).2.2.1 _ a1.2.1 (LieSubalgebra.le_normalizer _ hw)
  replace aux_sym_1323 := aux_sym_1323 hw
  rw [(aux_sym_6905 g r T₁ h1).2.2.2 hw, d1, e1] at t1 aux_sym_1323
  generalize aux_decl_233 (aux_sym_2832.aux_decl_364 T₁) = U₁ at t1 aux_sym_1323
  generalize aux_decl_287 (aux_sym_2832.aux_decl_364 T₁) = L₁ at t1 aux_sym_1323
  rw [aux_sym_1323] at a1 c1
  obtain ⟨-, aux_sym_8407, aux_sym_6691⟩ := ((aux_sym_6905 g r T₁ h1).2.1 _ _ _ t1).1.1 a1
  rw [d2, e2] at aux_sym_8407
  have h_step_731 : U ≤ U₁ := le_of_submodule_lem_52 f (τ := aux_sym_358 T) hT.2 mU t1.2.2.1 (v₁ := v₀ + v₁) (by
    rwa [show aux_sym_4062 (v₀ + v₁) = aux_sym_4062 v₀ + aux_sym_4062 v₁ from Matrix.map_add _ Rat.cast_add _ _, ← add_assoc])
  have u0 := Submodule.span_mono (Set.image_mono h_step_731) mU.2.1
  have u1 : v₁ ∈ U₁ := of_matrix_submodule_lem_10 (K := ℝ) ((Submodule.add_mem_iff_right _ u0).1 aux_sym_8407)
  rw [d3, aux_decl_399, add_right_comm, Submodule.add_mem_iff_left _ (complex_mem_lem_49 (Submodule.smul_mem _ _
    (mem_of_submodule_lem_29 (t1.2.2.2 _ u1) (e2 ▸ u0)))), aux_sym_7858] at aux_sym_6691
  have lL : L ≤ L₁ := le_of_submodule_complex_lem_6 aux_sym_3102 t1.2.1 (fun w hw w' hw' => t1.2.2.2 _ (h_step_731 hw) _ (h_step_731 hw')) (s₁ := s₀ + s₁) (by
    rwa [show aux_sym_267 (aux_sym_4062 (s₀ + s₁)) = aux_sym_267 (aux_sym_4062 s₀) + aux_sym_267 (aux_sym_4062 s₁) from Matrix.map_add _ (Rat.cast_add (α := ℂ)) _ _, ← add_assoc])
  have aux_sym_8753 : s₁ ∈ L₁ := of_matrix_submodule_lem_10 (K := ℂ) ((Submodule.add_mem_iff_right _
    (Submodule.span_mono (Set.image_mono lL) aux_sym_3102.2.2.2.1)).1 aux_sym_6691)
  intro A hA
  obtain ⟨c, -, a, ha, w, hw, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ _ _ _ aux_sym_9805).1 A).1 hA
  rw [c1, aux_eq_lem_14650 aux_sym_1112 _ aux_sym_4960 _ _ _ (aux_sym_9805.1 a ha)]
  exact (((m1 g r).2.2.2 _ _ _ _ t1).1 _).2 ⟨c, by simp, a, ha, _, add_mem (sub_mem (h_step_731 hw) (t1.2.2.1 a ha _ u1))
    (U₁.smul_mem _ u1), _, add_mem (sub_mem (add_mem (lL hS) (t1.2.2.2 _ u1 _ (h_step_731 hw)))
      (L₁.smul_mem _ (t1.2.2.2 _ u1 _ (t1.2.2.1 a ha _ u1)))) (L₁.smul_mem _ aux_sym_8753), rfl⟩

end aux_sym_2832.aux_sym_2594
