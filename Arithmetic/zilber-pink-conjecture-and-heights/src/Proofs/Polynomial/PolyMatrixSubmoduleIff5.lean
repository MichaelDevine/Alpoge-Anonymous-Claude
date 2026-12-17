import Mathlib
import Proofs.Galois.GaloisIntermediateFieldNumberField56
import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule20
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065
open Matrix

section Gen
open aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.E.AuxNs2752 aux_sym_6671.aux_sym_2639.R
variable {D : AuxStruct54}

theorem aux_iff_lem_2088 {W : aux_sym_5898 D.n} {w : aux_sym_3583 D.n ℚ} : w ∈ D.aux_sym_5619 W ↔ ∀ x ∈ W, ad D.L ℚ x *ᵥ w = 0 := by
  simp only [AuxStruct54.aux_sym_5619, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem aux_iff_lem_1102 {U : aux_sym_5898 D.n} {t : aux_sym_3583 D.n ℤ} {w : aux_sym_3583 D.n ℚ} :
    w ∈ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t ↔ w ∈ D.aux_sym_5619 U ∧ ad D.L ℚ (aux_sym_7755 t) *ᵥ w = 0 := by
  simp only [aux_sym_6671.aux_sym_2639.aux_sym_6077, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem eq_zero_of_linear_map_lem_10 {v : aux_sym_3583 D.n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ⇑φ ∘ v = 0) : v = 0 := by
  funext i; exact (Module.forall_dual_apply_eq_zero_iff ℚ (v i)).1 fun φ => congrFun (h φ) i

theorem aux_eq_lem_2019 (a b : aux_sym_3583 D.n ℚ) : aux_sym_8218 (a + b) = aux_sym_8218 a + aux_sym_8218 b := by funext i; simp [aux_sym_8218]

theorem aux_mem_lem_2292 {U : aux_sym_5898 D.n} {t : aux_sym_3583 D.n ℤ}
    (hsub : ∀ a ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U, ∀ b ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U, ad D.L ℚ a *ᵥ b ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U)
    (hc : ∀ s ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U, ∀ w ∈ D.aux_sym_5619 U, ad D.L ℚ s *ᵥ w = 0)
    (hab : ∀ w ∈ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t, ∀ w' ∈ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t, ad D.L ℚ w *ᵥ w' = 0) :
    ∀ a ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t, ∀ b ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t,
      ad D.L ℚ a *ᵥ b ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U := by
  intro a ha b hb
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨s', hs', w', hw', rfl⟩ := Submodule.mem_sup.1 hb
  have e1 : ad D.L ℚ s *ᵥ w' = 0 := hc s hs w' (aux_iff_lem_1102.1 hw').1
  have e2 : ad D.L ℚ w *ᵥ s' = 0 := by rw [aux_eq_lem_10312, hc s' hs' w (aux_iff_lem_1102.1 hw).1, neg_zero]
  rw [aux_sym_5935, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, e1, e2, hab w hw w' hw', add_zero, add_zero, add_zero]
  exact hsub s hs s' hs'

theorem complex_eq_lem_142 {y : aux_sym_3583 D.n ℝ} (hy : y ∈ aux_sym_8060 D.L) : D.aux_sym_905 y * D.pm y = -Complex.I • D.pm y := by
  have a3 : D.aux_sym_905 y ^ 3 = -D.aux_sym_905 y := complex_eq_lem_155 hy
  simp only [AuxStruct54.pm]
  calc D.aux_sym_905 y * ((2 : ℂ)⁻¹ • (Complex.I • D.aux_sym_905 y - D.aux_sym_905 y ^ 2))
        = (2 : ℂ)⁻¹ • (Complex.I • (D.aux_sym_905 y * D.aux_sym_905 y) - D.aux_sym_905 y * D.aux_sym_905 y ^ 2) := by
          rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul]
    _ = (2 : ℂ)⁻¹ • (Complex.I • D.aux_sym_905 y ^ 2 + D.aux_sym_905 y) := by rw [← pow_two, ← pow_succ', a3, sub_neg_eq_add]
    _ = -Complex.I • ((2 : ℂ)⁻¹ • (Complex.I • D.aux_sym_905 y - D.aux_sym_905 y ^ 2)) := by
          rw [smul_comm, smul_sub, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, sub_neg_eq_add,
            add_comm]

theorem aux_eq_zero_lem_1430 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_5615 : auxDef_11148) (y : aux_sym_3583 D.n ℝ) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (B : ℕ)
    (h : aux_sym_6671.aux_sym_2639.aux_sym_11009 D y U t B) :
    (D.aux_sym_7570 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t) y ∧ aux_sym_7755 t ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t ∧
      (∀ a ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t, ad D.L ℚ (aux_sym_7755 t) *ᵥ a = 0) ∧
      (∀ a ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t, (∀ a' ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t, ad D.L ℚ a *ᵥ a' = 0) →
        ∀ b, ad D.L ℚ (aux_sym_7755 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0)) ∧
    D.aux_sym_1508 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t) = aux_sym_6671.aux_sym_2639.aux_sym_251 D U ∧
    ∀ x, D.aux_sym_7570 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t) x → x ∈ D.aux_sym_179 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) y := by
  have hT : D.AuxNs458 U y := h.aux_sym_3986.1.1
  have hN : D.aux_sym_5787 U y := hT.1
  have h_step_38299 : D.aux_sym_5787 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) y := (aux_sym_6671.aux_sym_2639.R.aux_lem_8251 hT).1
  have aux_sym_4296 : D.aux_sym_5619 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) = D.aux_sym_5619 U := (aux_sym_5615 D U y hT).2.1
  have ht : aux_sym_7755 t ∈ D.aux_sym_5619 U := h.aux_sym_6069.1.1
  have hc : ∀ s ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U, ∀ w ∈ D.aux_sym_5619 U, ad D.L ℚ s *ᵥ w = 0 := fun s hs w hw =>
    aux_iff_lem_2088.1 (aux_sym_4296 ▸ hw) s hs
  have hab : ∀ w ∈ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t, ∀ w' ∈ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t, ad D.L ℚ w *ᵥ w' = 0 := fun w hw w' hw' =>
    h.aux_sym_6069.2.2 w hw w' (aux_iff_lem_1102.1 hw').2
  have hy0 : ∀ w ∈ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t, ad D.L ℝ y *ᵥ aux_sym_8218 w = 0 := fun w hw =>
    h.aux_sym_6069.1.2 w (aux_iff_lem_1102.1 hw).1 (by rw [aux_eq_lem_10312, (aux_iff_lem_1102.1 hw).2, neg_zero])
  have hsub : ∀ a ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U, ∀ b ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U, ad D.L ℚ a *ᵥ b ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U := h_step_38299.2.1
  have h_step_42392 := aux_mem_lem_2292 hsub hc hab
  have hSub : D.Sub (aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t) := fun a ha b hb =>
    Submodule.mem_sup_left (h_step_42392 a ha b hb)
  have h_step_10696 : aux_sym_7755 t ∈ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t := aux_iff_lem_1102.2 ⟨ht, aux_sym_6513 _⟩
  have hyV : y ∈ aux_sym_4713 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t) := by
    obtain ⟨a, ha, hz⟩ := (aux_sym_10256 D U y hN).2.2.1
    have hat : ad D.L ℝ a *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 := eq_zero_of_linear_map_lem_10 fun φ => by
      rw [aux_eq_lem_3564]; exact (aux_iff_lem_2088.1 ht) _ (aux_lem_33201.1 ha φ)
    have aux_sym_5826 : ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 := h.aux_sym_6069.1.2 _ ht (aux_sym_6513 _)
    have hz' : y - a ∈ aux_sym_4713 (aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t) := aux_lem_33201.2 fun φ => aux_iff_lem_1102.2 ⟨aux_lem_33201.1 hz φ, by
      rw [aux_eq_lem_10312, ← aux_eq_lem_3564, aux_sym_6328, Matrix.sub_mulVec, aux_sym_5826, hat, sub_zero]; funext i; simp⟩
    have : y = a + (y - a) := by abel
    rw [this]
    exact add_mem (aux_sym_2070.2 (aux_sym_6671.aux_sym_2639.R.aux_le_lem_5559.trans le_sup_left) ha) (aux_sym_2070.2 le_sup_right hz')
  have h_step_18726 : ∀ s ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U, (∀ a ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U, ad D.L ℚ s *ᵥ a = 0) → s = 0 := by
    intro s hs hk
    refine aux_sym_6671.aux_sym_122.aux_sym_5360 h_step_38299 hs fun a ha => ?_
    have hd : D.aux_sym_1508 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) = aux_sym_6671.aux_sym_2639.aux_sym_251 D U := ((aux_sym_5655 D (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) y).2 (aux_sym_6671.aux_sym_2639.R.aux_lem_8251 hT)).2.1
    rw [← hd] at ha
    refine Submodule.span_induction (p := fun a _ => s ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ a = 0) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      have := aux_eq_lem_8861 (L := D.L) x s x'
      rw [aux_eq_lem_10312, hk x hx, neg_zero, zero_dotProduct] at this
      exact neg_eq_zero.1 this.symm
    · simp
    · intro a b _ _ ha hb; rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    · intro c a _ ha; rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  refine ⟨⟨⟨hN.1, hSub, hyV⟩, Submodule.mem_sup_right h_step_10696, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    rw [Matrix.mulVec_add, aux_eq_lem_10312, hc s hs _ ht, neg_zero, (aux_iff_lem_1102.1 hw).2, add_zero]
  · intro a ha hk b hb
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    have hs0 : s = 0 := h_step_18726 s hs fun a' ha' => by
      have := hk a' (Submodule.mem_sup_left ha')
      rw [aux_sym_5935, Matrix.add_mulVec, aux_eq_lem_10312 w, hc a' ha' w (aux_iff_lem_1102.1 hw).1, neg_zero, add_zero] at this
      exact this
    rw [hs0, zero_add]
    exact h.aux_sym_6069.2.2 w hw b hb
  · apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact h_step_42392 a ha b hb
    · have hd : D.aux_sym_1508 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) = aux_sym_6671.aux_sym_2639.aux_sym_251 D U := ((aux_sym_5655 D (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) y).2 (aux_sym_6671.aux_sym_2639.R.aux_lem_8251 hT)).2.1
      calc aux_sym_6671.aux_sym_2639.aux_sym_251 D U = D.aux_sym_1508 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) := hd.symm
        _ ≤ _ := Submodule.span_mono (by
          rintro z ⟨a, ha, b, hb, e⟩; exact ⟨a, Submodule.mem_sup_left ha, b, Submodule.mem_sup_left hb, e⟩)
  · intro x hx
    have h_step_44478 : D.aux_sym_5787 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t) y := ⟨hN.1, hSub, fun v aux_sym_6589 => by
      obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 aux_sym_6589
      rw [aux_eq_lem_2019, Matrix.mulVec_add, hy0 w hw, add_zero]
      exact aux_sym_2070.2 le_sup_left (h_step_38299.2.2 s hs)⟩
    have h_step_5539 := (aux_sym_10256 D _ y h_step_44478).2.2.2.2.2.1
    have h_step_17981 := (aux_sym_10256 D _ y h_step_38299).2.2.2.2.2.1
    have hxV : x ∈ D.aux_sym_179 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t) y := ⟨hx.1, sub_mem hx.2.2 hyV⟩
    have hac : ∀ a, D.aux_sym_905 y *ᵥ aux_sym_5937 D.n a = aux_sym_135 (ad D.L ℝ y *ᵥ aux_sym_8218 a) := fun a => by
      rw [AuxStruct54.aux_sym_905, aux_eq_lem_16066, complex_eq_lem_106, ← eq_of_matrix_lem_759]
    have aux_sym_8119 : D.slice (aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t) y ≤ D.slice (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) y := by
      intro z hz
      obtain ⟨hzV, v, aux_sym_6589⟩ := Submodule.mem_inf.1 hz
      have hle : aux_sym_13 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t) ≤ aux_sym_13 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) ⊔ aux_sym_13 (aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t) :=
        aux_sym_6671.aux_sym_2639.R.aux_lem_4604.2 fun a ha => by
          obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
          rw [map_add]
          exact add_mem (Submodule.mem_sup_left (aux_sym_6671.aux_sym_2639.R.aux_lem_15541 hs)) (Submodule.mem_sup_right (aux_sym_6671.aux_sym_2639.R.aux_lem_15541 hw))
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (hle hzV)
      have hw0 : D.aux_sym_905 y *ᵥ w = 0 := by
        have := aux_sym_6671.aux_sym_2639.R.aux_lem_7480 (V := ⊥) (A := D.aux_sym_905 y) (fun a ha => by
          rw [hac, hy0 a ha, Submodule.mem_bot]; funext i; simp [aux_sym_135]) w hw
        exact (Submodule.mem_bot ℂ).1 this
      have hu1 : D.aux_sym_905 y *ᵥ u ∈ aux_sym_13 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) :=
        aux_sym_6671.aux_sym_2639.R.aux_lem_7480 (A := D.aux_sym_905 y) (fun a ha => by rw [hac]; exact aux_sym_6671.aux_sym_2639.R.aux_sym_3800 (h_step_38299.2.2 a ha)) u hu
      have aux_sym_10234 : D.aux_sym_905 y *ᵥ z = -Complex.I • z := by
        rw [← aux_sym_6589, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, complex_eq_lem_142 (aux_sym_6671.aux_sym_122.aux_sym_4841 hN.1), Matrix.smul_mulVec]
      rw [← huw, Matrix.mulVec_add, hw0, add_zero] at aux_sym_10234
      have hw1 : w = Complex.I • (D.aux_sym_905 y *ᵥ u + Complex.I • u) := by
        rw [aux_sym_10234, smul_add, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_smul, one_smul]; abel
      refine Submodule.mem_inf.2 ⟨?_, v, aux_sym_6589⟩
      rw [← huw, hw1]
      exact add_mem hu (Submodule.smul_mem _ _ (add_mem hu1 (Submodule.smul_mem _ _ hu)))
    exact (h_step_17981 x hx.1).2 (aux_sym_8119 ((h_step_5539 x hx.1).1 hxV))
theorem aux_eq_zero_lem_1526 {n : ℕ} (A T : aux_sym_5046 n ℚ) (hc : A * T = T * A) (hss : ∀ v, T *ᵥ (T *ᵥ v) = 0 → T *ᵥ v = 0) :
    ∃ m : ℕ, ∀ b, (A + (m : ℚ) • T) *ᵥ b = 0 → A *ᵥ b = 0 ∧ T *ᵥ b = 0 := by
  let aux_sym_5232 := T.mulVecLin
  let R := LinearMap.range aux_sym_5232
  have hTR : ∀ x ∈ R, aux_sym_5232 x ∈ R := fun x _ => LinearMap.mem_range_self aux_sym_5232 x
  have h_step_10155 : ∀ x ∈ R, A.mulVecLin x ∈ R := by
    rintro _ ⟨u, rfl⟩
    exact ⟨A *ᵥ u, by simp only [aux_sym_5232, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hc]⟩
  have h_step_52766 : ∀ x ∈ R, T *ᵥ x = 0 → x = 0 := by
    rintro _ ⟨u, rfl⟩ h0; exact hss u h0
  let aux_sym_10769 : R →ₗ[ℚ] R := aux_sym_5232.restrict hTR
  let aux_sym_7288 : R →ₗ[ℚ] R := A.mulVecLin.restrict h_step_10155
  have inj : Function.Injective aux_sym_10769 := by
    intro x y hxy
    have : T *ᵥ ((x : aux_sym_3583 n ℚ) - y) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 (congrArg Subtype.val hxy)
    exact Subtype.ext (sub_eq_zero.1 (h_step_52766 _ (sub_mem x.2 y.2) this))
  let e := LinearEquiv.ofInjectiveEndo aux_sym_10769 inj
  let C : Module.End ℚ R := e.symm.toLinearMap ∘ₗ aux_sym_7288
  have hp : minpoly ℚ C ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral C)
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective (f := fun m : ℕ => -(m : ℚ))
    (fun a b h => by simpa using h)).exists_notMem_finset (minpoly ℚ C).roots.toFinset
  refine ⟨m, fun b hb => ?_⟩
  obtain ⟨r, hr⟩ := e.surjective ⟨T *ᵥ b, ⟨b, rfl⟩⟩
  have hr' : T *ᵥ (r : aux_sym_3583 n ℚ) = T *ᵥ b := congrArg Subtype.val hr
  have hb' : A *ᵥ b + (m : ℚ) • (T *ᵥ b) = 0 := by rw [← hb, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hx : A *ᵥ (b - r) = -(A *ᵥ (r : aux_sym_3583 n ℚ) + (m : ℚ) • (T *ᵥ (r : aux_sym_3583 n ℚ))) := by
    rw [Matrix.mulVec_sub, hr']; linear_combination (norm := module) hb'
  have hxR : A *ᵥ (b - r) ∈ R := by
    rw [hx]; exact neg_mem (add_mem (h_step_10155 _ r.2) (Submodule.smul_mem _ _ (hTR _ r.2)))
  have h_step_17829 : T *ᵥ (A *ᵥ (b - r)) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hr', sub_self, Matrix.mulVec_zero]
  have hx0 := h_step_52766 _ hxR h_step_17829
  have h_step_25218 : A *ᵥ (r : aux_sym_3583 n ℚ) + (m : ℚ) • (T *ᵥ (r : aux_sym_3583 n ℚ)) = 0 := by
    rw [hx0] at hx; exact neg_eq_zero.1 hx.symm
  have hr0 : r = 0 := by
    by_contra aux_sym_8036
    have h_step_2826 : C r = (-(m : ℚ)) • r := by
      have h1 : aux_sym_7288 r = e ((-(m : ℚ)) • r) := by
        apply Subtype.ext
        show A *ᵥ (r : aux_sym_3583 n ℚ) = T *ᵥ ((-(m : ℚ)) • (r : aux_sym_3583 n ℚ))
        rw [Matrix.mulVec_smul, neg_smul, ← sub_eq_zero, sub_neg_eq_add, h_step_25218]
      show e.symm (aux_sym_7288 r) = _
      rw [h1, LinearEquiv.symm_apply_apply]
    have aux_sym_398 : C.HasEigenvalue (-(m : ℚ)) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h_step_2826, aux_sym_8036⟩
    exact hm (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp).2 (Module.End.hasEigenvalue_iff_isRoot.1 aux_sym_398)))
  have h_step_13259 : (r : aux_sym_3583 n ℚ) = 0 := by rw [hr0]; rfl
  rw [h_step_13259, Matrix.mulVec_zero] at hr'
  refine ⟨?_, hr'.symm⟩
  rw [h_step_13259, sub_zero] at hx0; exact hx0

theorem aux_eq_zero_lem_316 {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (t : aux_sym_3583 D.n ℚ) (aux_sym_5826 : ad D.L ℝ y *ᵥ aux_sym_8218 t = 0) :
    ∀ v, ad D.L ℚ t *ᵥ (ad D.L ℚ t *ᵥ v) = 0 → ad D.L ℚ t *ᵥ v = 0 := by
  intro v aux_sym_6589
  have h_step_9736 : ∀ u : aux_sym_3583 D.n ℚ, aux_sym_8218 (ad D.L ℚ t *ᵥ u) = ad D.L ℝ (aux_sym_8218 t) *ᵥ aux_sym_8218 u := fun u => by rw [aux_sym_6671.aux_sym_122.aux_eq_lem_11692, aux_sym_6671.aux_sym_122.eq_of_matrix_lem_167]
  have hw : ad D.L ℝ (aux_sym_8218 t) *ᵥ aux_sym_8218 (ad D.L ℚ t *ᵥ v) = 0 := by rw [← h_step_9736, aux_sym_6589]; funext i; simp [aux_sym_8218]
  have hcomm : Commute (ad D.L ℝ y) (ad D.L ℝ (aux_sym_8218 t)) := by
    have := aux_eq_lem_5927 (L := D.L) y (aux_sym_8218 t); rw [aux_sym_5826, aux_eq_zero_lem_1359] at this; exact (sub_eq_zero.1 this.symm)
  have htc : Commute (aux_sym_2332 D.L y) (ad D.L ℝ (aux_sym_8218 t)) :=
    show Commute (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) _ from (Commute.one_left _).add_left ((hcomm.pow_left 2).smul_left _)
  have key : aux_sym_8218 (ad D.L ℚ t *ᵥ v) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_2332 D.L y *ᵥ (ad D.L ℝ (aux_sym_8218 t) *ᵥ aux_sym_8218 v) = 0 := by
    rw [Matrix.mulVec_mulVec (aux_sym_8218 v) (aux_sym_2332 D.L y), htc.eq, ← Matrix.mulVec_mulVec]
    have := aux_eq_lem_8861 (L := D.L) (aux_sym_8218 t) (aux_sym_8218 (ad D.L ℚ t *ᵥ v)) (aux_sym_2332 D.L y *ᵥ aux_sym_8218 v)
    rw [hw, zero_dotProduct] at this
    exact neg_eq_zero.1 this.symm
  have h0 : aux_sym_8218 (ad D.L ℚ t *ᵥ v) ⬝ᵥ D.aux_sym_6532 y *ᵥ aux_sym_8218 (ad D.L ℚ t *ᵥ v) = 0 := by
    rw [aux_sym_6671.aux_sym_122.aux_lem_31129, show aux_sym_2332 D.L y *ᵥ aux_sym_8218 (ad D.L ℚ t *ᵥ v) = aux_sym_2332 D.L y *ᵥ (ad D.L ℝ (aux_sym_8218 t) *ᵥ aux_sym_8218 v) by rw [h_step_9736],
      key, neg_zero]
  by_contra aux_sym_8036
  have hne' : aux_sym_8218 (ad D.L ℚ t *ᵥ v) ≠ 0 := fun h_step_51736 => aux_sym_8036 (funext fun i => by
    have := congrFun h_step_51736 i; simpa [aux_sym_8218] using this)
  have := (aux_sym_6671.aux_sym_122.aux_lem_24295 hy).dotProduct_mulVec_pos hne'
  rw [star_trivial, h0] at this
  exact lt_irrefl _ this

theorem aux_eq_zero_lem_1791 (aux_sym_5615 : auxDef_11148) (y : aux_sym_3583 D.n ℝ) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (B : ℕ) (h : aux_sym_6671.aux_sym_2639.aux_sym_11009 D y U t B)
    (h_step_37784 : aux_sym_6671.E.aux_sym_2561 D (aux_sym_6671.aux_sym_2639.aux_sym_251 D U)) :
    ∃ a ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t := by
  have hT : D.AuxNs458 U y := h.aux_sym_3986.1.1
  have hN : D.aux_sym_5787 U y := hT.1
  have aux_sym_4296 : D.aux_sym_5619 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) = D.aux_sym_5619 U := (aux_sym_5615 D U y hT).2.1
  have ht : aux_sym_7755 t ∈ D.aux_sym_5619 U := h.aux_sym_6069.1.1
  have ht' : aux_sym_7755 t ∈ D.aux_sym_5619 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) := aux_sym_4296.symm ▸ ht
  obtain ⟨a₀, ha₀, hreg⟩ := h_step_37784
  have hat : ad D.L ℚ a₀ *ᵥ aux_sym_7755 t = 0 := aux_iff_lem_2088.1 ht' a₀ ha₀
  have hcomm : ad D.L ℚ a₀ * ad D.L ℚ (aux_sym_7755 t) = ad D.L ℚ (aux_sym_7755 t) * ad D.L ℚ a₀ := by
    have := aux_eq_lem_5927 (L := D.L) a₀ (aux_sym_7755 t); rw [hat, aux_eq_zero_lem_1359] at this; exact sub_eq_zero.1 this.symm
  have aux_sym_5826 : ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 := h.aux_sym_6069.1.2 _ ht (aux_sym_6513 _)
  obtain ⟨m, hm⟩ := aux_eq_zero_lem_1526 _ _ hcomm (aux_eq_zero_lem_316 hN.1 (aux_sym_7755 t) aux_sym_5826)
  refine ⟨a₀ + (m : ℚ) • aux_sym_7755 t, add_mem (Submodule.mem_sup_left ha₀)
    (Submodule.smul_mem _ _ (Submodule.mem_sup_right (aux_iff_lem_1102.2 ⟨ht, aux_sym_6513 _⟩))), fun b hb => ?_⟩
  rw [aux_sym_5935, aux_sym_8511] at hb
  obtain ⟨hA, h_step_44532⟩ := hm b hb
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 (hreg b hA)
  have aux_sym_1270 : ad D.L ℚ (aux_sym_7755 t) *ᵥ s = 0 := by rw [aux_eq_lem_10312, aux_iff_lem_2088.1 ht' s hs, neg_zero]
  refine Submodule.mem_sup.2 ⟨s, hs, c, aux_iff_lem_1102.2 ⟨aux_sym_4296 ▸ hc, ?_⟩, rfl⟩
  rw [Matrix.mulVec_add, aux_sym_1270, zero_add] at h_step_44532; exact h_step_44532
theorem aux_lem_4776 {P Q : aux_sym_5898 D.n} {N₁ N₂ : ℕ} (hPQ : ∀ p ∈ P, ∀ q ∈ Q, p ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ q = 0)
    (d1 : D.AuxNs313 P N₁) (d2 : D.AuxNs313 Q N₂) : D.AuxNs313 (P ⊔ Q) (N₁ * N₂) := by
  refine ⟨Nat.mul_pos d1.1 d2.1, fun a => ?_⟩
  obtain ⟨b₁, hb₁, o₁⟩ := d1.2 a
  obtain ⟨b₂, hb₂, o₂⟩ := d2.2 a
  have hcz : aux_sym_7755 ((N₂ : ℤ) • b₁ + (N₁ : ℤ) • b₂) = (N₂ : ℚ) • aux_sym_7755 b₁ + (N₁ : ℚ) • aux_sym_7755 b₂ := by
    funext i; simp [aux_sym_7755]
  refine ⟨(N₂ : ℤ) • b₁ + (N₁ : ℤ) • b₂, ?_, fun x hx => ?_⟩
  · rw [hcz]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ hb₁)) (Submodule.mem_sup_right (Submodule.smul_mem _ _ hb₂))
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
  have hsym : ∀ u v : aux_sym_3583 D.n ℚ, u ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ v = v ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ u := fun u v => aux_eq_lem_3627 (L := D.L) u v
  have e1 := o₁ p hp
  have e2 := o₂ q hq
  have aux_sym_7858 : aux_sym_7755 b₂ ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ p = 0 := by rw [hsym]; exact hPQ p hp _ hb₂
  have aux_sym_755 : aux_sym_7755 b₁ ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ q = 0 := hPQ _ hb₁ q hq
  rw [hcz, Matrix.mulVec_add, dotProduct_add]
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at e1 e2 ⊢
  push_cast
  linear_combination (N₂ : ℚ) * e1 - (N₁ : ℚ) * aux_sym_7858 + (N₁ : ℚ) * e2 - (N₂ : ℚ) * aux_sym_755

theorem aux_le_lem_8852 (aux_sym_5655 : F.AuxNs5713) (aux_sym_5615 : auxDef_11148) (c : ℕ)
    (hc : ∀ (U : aux_sym_5898 D.n) (X : ℕ), aux_sym_6671.aux_sym_2902.AuxNs4273 U X → (∀ y, D.aux_sym_5787 U y → ∃ N ≤ (X + 2) ^ c, D.AuxNs313 U N) ∧
      ∀ V, aux_sym_6671.aux_sym_2902.AuxNs4273 V X → aux_sym_6671.aux_sym_2902.AuxNs4273 (U ⊓ V) ((X + 2) ^ c) ∧ aux_sym_6671.aux_sym_2902.AuxNs4273 (aux_sym_6671.aux_sym_2902.aux_sym_6519 D U V) ((X + 2) ^ c))
    (y : aux_sym_3583 D.n ℝ) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (B : ℕ) (h : aux_sym_6671.aux_sym_2639.aux_sym_11009 D y U t B) :
    ∃ N ≤ (B + 2) ^ (((c + 1) * c + 1) * c + 1), D.AuxNs313 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U ⊔ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t) N := by
  have hT : D.AuxNs458 U y := h.aux_sym_3986.1.1
  have hN : D.aux_sym_5787 U y := hT.1
  have aux_sym_4296 : D.aux_sym_5619 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) = D.aux_sym_5619 U := (aux_sym_5615 D U y hT).2.1
  have ht : aux_sym_7755 t ∈ D.aux_sym_5619 U := h.aux_sym_6069.1.1
  have hcs : ∀ s ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U, ∀ w ∈ D.aux_sym_5619 U, ad D.L ℚ s *ᵥ w = 0 := fun s hs w hw =>
    aux_iff_lem_2088.1 (aux_sym_4296 ▸ hw) s hs
  have hab : ∀ w ∈ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t, ∀ w' ∈ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t, ad D.L ℚ w *ᵥ w' = 0 := fun w hw w' hw' =>
    h.aux_sym_6069.2.2 w hw w' (aux_iff_lem_1102.1 hw').2
  have hy0 : ∀ w ∈ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t, ad D.L ℝ y *ᵥ aux_sym_8218 w = 0 := fun w hw =>
    h.aux_sym_6069.1.2 w (aux_iff_lem_1102.1 hw).1 (by rw [aux_eq_lem_10312, (aux_iff_lem_1102.1 hw).2, neg_zero])
  set Z := aux_sym_6671.aux_sym_2902.aux_sym_6519 D (Submodule.span ℚ {aux_sym_7755 t}) ⊥ with aux_sym_5944
  have h_step_42417 : ∀ b, b ∈ Z ↔ ad D.L ℚ (aux_sym_7755 t) *ᵥ b = 0 := by
    intro b
    simp only [aux_sym_5944, aux_sym_6671.aux_sym_2902.aux_sym_6519, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · intro hb; exact hb _ (Submodule.mem_span_singleton_self _)
    · intro hb x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [aux_sym_8511, Matrix.smul_mulVec, hb, smul_zero]
  have h_step_13029 : aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t = aux_sym_6671.aux_sym_2902.aux_sym_6519 D Z ⊥ := by
    ext b
    simp only [aux_sym_6671.aux_sym_2902.aux_sym_6519, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · intro hb x hx
      rw [aux_eq_lem_10312, h.aux_sym_6069.2.2 b hb x ((h_step_42417 x).1 hx), neg_zero]
    · intro hb
      refine aux_iff_lem_1102.2 ⟨aux_iff_lem_2088.2 fun u hu => hb u ((h_step_42417 u).2 ?_), hb _ ((h_step_42417 _).2 (aux_sym_6513 _))⟩
      rw [aux_eq_lem_10312, aux_iff_lem_2088.1 ht u hu, neg_zero]
  obtain ⟨N₁, h_step_4489, aux_sym_1538⟩ := h.aux_sym_3986.2
  have h_step_12020 : aux_sym_6671.aux_sym_2902.AuxNs4273 (Submodule.span ℚ {aux_sym_7755 t}) B := Submodule.span_le.2 (Set.singleton_subset_iff.2
    (Submodule.subset_span ⟨Submodule.mem_span_singleton_self _, t, rfl, h.aux_sym_6069.2.1⟩))
  have h_step_38592 : ∀ X, aux_sym_6671.aux_sym_2902.AuxNs4273 (⊥ : aux_sym_5898 D.n) X := fun X => bot_le
  have sZ := ((hc _ B h_step_12020).2 ⊥ (h_step_38592 B)).2
  have h_step_34083 := ((hc Z _ sZ).2 ⊥ (h_step_38592 _)).2
  rw [← h_step_13029] at h_step_34083
  have h_step_9217 : D.aux_sym_5787 (aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t) y := ⟨hN.1, fun a ha b hb => by rw [hab a ha b hb]; exact zero_mem _,
    fun x hx => by rw [hy0 x hx]; exact zero_mem _⟩
  obtain ⟨N₂, hN₂, aux_sym_5488⟩ := (hc _ _ h_step_34083).1 y h_step_9217
  have hPQ : ∀ p ∈ aux_sym_6671.aux_sym_2639.aux_sym_251 D U, ∀ q ∈ aux_sym_6671.aux_sym_2639.aux_sym_6077 D U t, p ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ q = 0 := by
    intro p hp q hq
    have hd : D.aux_sym_1508 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) = aux_sym_6671.aux_sym_2639.aux_sym_251 D U := ((aux_sym_5655 D (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) y).2 (aux_sym_6671.aux_sym_2639.R.aux_lem_8251 hT)).2.1
    rw [← hd] at hp
    refine Submodule.span_induction (p := fun p _ => p ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ q = 0) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      rw [aux_eq_lem_8861, hcs x (hd ▸ hx) q (aux_iff_lem_1102.1 hq).1, Matrix.mulVec_zero, dotProduct_zero, neg_zero]
    · simp
    · intro a b _ _ ha hb; rw [add_dotProduct, ha, hb, add_zero]
    · intro r a _ ha; rw [smul_dotProduct, ha, smul_zero]
  refine ⟨N₁ * N₂, ?_, aux_lem_4776 hPQ aux_sym_1538 aux_sym_5488⟩
  have hq3 : 3 ≤ B + 2 := by have := aux_sym_1538.1; omega
  have aux : ∀ k X : ℕ, X ≤ (B + 2) ^ k → X + 2 ≤ (B + 2) ^ (k + 1) := by
    intro k X hX
    have h1 : 1 ≤ (B + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]; nlinarith
  have s1 := aux c ((B + 2) ^ c) le_rfl
  have s2 : ((B + 2) ^ c + 2) ^ c ≤ (B + 2) ^ ((c + 1) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left s1 c
  have aux_sym_7098 := aux _ _ s2
  have aux_sym_9858 : (((B + 2) ^ c + 2) ^ c + 2) ^ c ≤ (B + 2) ^ (((c + 1) * c + 1) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left aux_sym_7098 c
  calc N₁ * N₂ ≤ (B + 2) * (B + 2) ^ (((c + 1) * c + 1) * c) :=
        Nat.mul_le_mul (by omega) (hN₂.trans aux_sym_9858)
    _ = (B + 2) ^ (((c + 1) * c + 1) * c + 1) := by rw [pow_succ, mul_comm]
end Gen

theorem aux_decl_589 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_5615 : auxDef_11148) (aux_sym_10448 : aux_sym_6671.aux_sym_2902.aux_sym_5618) : aux_sym_8992 := by
  intro D
  obtain ⟨c, hc⟩ := aux_sym_10448 D
  refine ⟨((c + 1) * c + 1) * c + 1, fun y U t B h h_step_37784 => ?_⟩
  have r := aux_eq_zero_lem_1430 aux_sym_10256 aux_sym_5655 aux_sym_5615 y U t B h
  exact ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, aux_eq_zero_lem_1791 aux_sym_5615 y U t B h h_step_37784⟩, aux_le_lem_8852 aux_sym_5655 aux_sym_5615 c hc y U t B h, r.2.1, r.2.2⟩

theorem aux_lem_30909 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_10448 : aux_sym_6671.aux_sym_2902.aux_sym_5618) : aux_sym_8992 := aux_decl_589 aux_sym_10256 aux_sym_5655 (aux_decl_692 aux_sym_5655) aux_sym_10448

end aux_sym_6671.aux_sym_3065
