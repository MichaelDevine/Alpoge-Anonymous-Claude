import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.MatrixLinearNs630

variable {K L : Type} [Field K] [CommRing L] [Algebra K L]

private def submoduleDef_22 (W : Submodule K L) (A : Subalgebra K L) (h_le_hyp_7178 : ∀ f ∈ A, ∀ q ∈ W, f * q ∈ W)
    (f : A) : W →ₗ[K] W where
  toFun q := ⟨f * q, h_le_hyp_7178 f f.2 q q.2⟩
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_smul_comm]

theorem matrix_linear_le_of_submodule_lem_44 (W Z : Submodule K L) (A : Subalgebra K L) (B : Set L) (hB : B.Finite)
    (h_mem_hyp_3230 : B ⊆ W) (hW : W ≤ Z ⊔ Submodule.span K B) (hZW : Z ≤ W)
    (h_le_hyp_7178 : ∀ f ∈ A, ∀ q ∈ W, f * q ∈ W) (h_card_le_hyp_46 : ∀ f ∈ A, ∀ q ∈ Z, f * q ∈ Z)
    (h_eq_hyp_158 : ∀ f ∈ A, f ≠ 0 → ∀ q ∈ W, ∃ q' ∈ W, f * q' - q ∈ Z) (hA : ¬ Module.Finite K A) :
    W ≤ Z := by
  set Z' : Submodule K W := Z.comap W.subtype
  set ComplexAnalyticNs18 : Set W := {x | (x : L) ∈ B}
  have hBs : ComplexAnalyticNs18.Finite := hB.preimage (Subtype.val_injective.injOn)
  have h_mem_hyp_2074 : Submodule.span K (Z'.mkQ '' ComplexAnalyticNs18) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x⟩ -
    obtain ⟨z, hz, y, hy, hxy⟩ := Submodule.mem_sup.mp (hW x.2)
    have hyx : y = (x : L) - z := by rw [← hxy]; ring
    have h_step_hyp_4652 : y ∈ W := hyx ▸ W.sub_mem x.2 (hZW hz)
    have h_step_hyp_6472 : W.subtype '' ComplexAnalyticNs18 = B := by
      ext b
      exact ⟨fun ⟨c, hc, hcb⟩ => hcb ▸ hc, fun hb => ⟨⟨b, h_mem_hyp_3230 hb⟩, hb, rfl⟩⟩
    have hy' : y ∈ (Submodule.span K ComplexAnalyticNs18).map W.subtype := by
      rw [← Submodule.span_image, h_step_hyp_6472]; exact hy
    obtain ⟨y', h_step_hyp_55432, h_step_hyp_54270⟩ := hy'
    have hx : Z'.mkQ x = Z'.mkQ y' := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      show ((x - y' : W) : L) ∈ Z
      have : ((x - y' : W) : L) = z := by
        simp only [Submodule.coe_sub]; rw [show (y' : L) = y from h_step_hyp_54270, hyx]; ring
      rw [this]; exact hz
    change Z'.mkQ x ∈ _
    rw [hx, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem h_step_hyp_55432
  have : Module.Finite K (W ⧸ Z') := by
    rw [Module.finite_def, ← h_mem_hyp_2074]
    exact Submodule.fg_span (hBs.image _)
  let Ψ : A →ₗ[K] Module.End K (W ⧸ Z') :=
    { toFun := fun f => Z'.mapQ Z' (submoduleDef_22 W A h_le_hyp_7178 f) (fun q hq => h_card_le_hyp_46 f f.2 q hq)
      map_add' := fun f g => by
        ext q
        simp [submoduleDef_22, add_mul]
        rfl
      map_smul' := fun c f => by
        ext q
        simp [submoduleDef_22]
        rfl }
  have det_exists_lem_30 : LinearMap.ker Ψ ≠ ⊥ := by
    intro h
    exact hA (Module.Finite.of_injective Ψ (LinearMap.ker_eq_bot.mp h))
  obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46⟩ := Submodule.exists_mem_ne_zero_of_ne_bot det_exists_lem_30
  intro q hq
  obtain ⟨q', h_step_hyp_5242, hq'⟩ := h_eq_hyp_158 f f.2 (by simpa using core_arithmetic_eq_zero_lem_46) q hq
  have h0 : Ψ f (Z'.mkQ ⟨q', h_step_hyp_5242⟩) = 0 := by rw [LinearMap.mem_ker.mp hf]; rfl
  have hfq : f * q' ∈ Z := by
    have := (Submodule.Quotient.mk_eq_zero Z').mp h0
    simpa [Z', Submodule.mem_comap, submoduleDef_22] using this
  simpa using Z.sub_mem hfq hq'

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.MatrixLinearNs630
