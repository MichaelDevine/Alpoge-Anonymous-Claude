import Proofs.General.AuxLemmas912

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.SubmoduleLinearMapNs4

variable {K L : Type} [Field K] [CommRing L] [Algebra K L]

private def submoduleLinearMapSubalgebraDef (W : Submodule K L) (A : Subalgebra K L) (h_step_25723 : ∀ f ∈ A, ∀ q ∈ W, f * q ∈ W)
    (f : A) : W →ₗ[K] W where
  toFun q := ⟨f * q, h_step_25723 f f.2 q q.2⟩
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_smul_comm]

theorem le_of_submodule_subalgebra_lem (W Z : Submodule K L) (A : Subalgebra K L) (B : Set L) (hB : B.Finite)
    (h_step_41714 : B ⊆ W) (hW : W ≤ Z ⊔ Submodule.span K B) (hZW : Z ≤ W)
    (h_step_25723 : ∀ f ∈ A, ∀ q ∈ W, f * q ∈ W) (h_step_7981 : ∀ f ∈ A, ∀ q ∈ Z, f * q ∈ Z)
    (h_step_1037 : ∀ f ∈ A, f ≠ 0 → ∀ q ∈ W, ∃ q' ∈ W, f * q' - q ∈ Z) (hA : ¬ Module.Finite K A) :
    W ≤ Z := by
  set Z' : Submodule K W := Z.comap W.subtype
  set AuxStruct50 : Set W := {x | (x : L) ∈ B}
  have hBs : AuxStruct50.Finite := hB.preimage (Subtype.val_injective.injOn)
  have h_step_26873 : Submodule.span K (Z'.mkQ '' AuxStruct50) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x⟩ -
    obtain ⟨z, hz, y, hy, hxy⟩ := Submodule.mem_sup.mp (hW x.2)
    have hyx : y = (x : L) - z := by rw [← hxy]; ring
    have h_step_4077 : y ∈ W := hyx ▸ W.sub_mem x.2 (hZW hz)
    have h_step_5657 : W.subtype '' AuxStruct50 = B := by
      ext b
      exact ⟨fun ⟨c, hc, hcb⟩ => hcb ▸ hc, fun hb => ⟨⟨b, h_step_41714 hb⟩, hb, rfl⟩⟩
    have hy' : y ∈ (Submodule.span K AuxStruct50).map W.subtype := by
      rw [← Submodule.span_image, h_step_5657]; exact hy
    obtain ⟨y', h_step_49083, h_step_48050⟩ := hy'
    have hx : Z'.mkQ x = Z'.mkQ y' := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      show ((x - y' : W) : L) ∈ Z
      have : ((x - y' : W) : L) = z := by
        simp only [Submodule.coe_sub]; rw [show (y' : L) = y from h_step_48050, hyx]; ring
      rw [this]; exact hz
    change Z'.mkQ x ∈ _
    rw [hx, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem h_step_49083
  have : Module.Finite K (W ⧸ Z') := by
    rw [Module.finite_def, ← h_step_26873]
    exact Submodule.fg_span (hBs.image _)
  let Ψ : A →ₗ[K] Module.End K (W ⧸ Z') :=
    { toFun := fun f => Z'.mapQ Z' (submoduleLinearMapSubalgebraDef W A h_step_25723 f) (fun q hq => h_step_7981 f f.2 q hq)
      map_add' := fun f g => by
        ext q
        simp [submoduleLinearMapSubalgebraDef, add_mul]
        rfl
      map_smul' := fun c f => by
        ext q
        simp [submoduleLinearMapSubalgebraDef]
        rfl }
  have aux_sym_5181 : LinearMap.ker Ψ ≠ ⊥ := by
    intro h
    exact hA (Module.Finite.of_injective Ψ (LinearMap.ker_eq_bot.mp h))
  obtain ⟨f, hf, aux_sym_706⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_5181
  intro q hq
  obtain ⟨q', h_step_4602, hq'⟩ := h_step_1037 f f.2 (by simpa using aux_sym_706) q hq
  have h0 : Ψ f (Z'.mkQ ⟨q', h_step_4602⟩) = 0 := by rw [LinearMap.mem_ker.mp hf]; rfl
  have hfq : f * q' ∈ Z := by
    have := (Submodule.Quotient.mk_eq_zero Z').mp h0
    simpa [Z', Submodule.mem_comap, submoduleLinearMapSubalgebraDef] using this
  simpa using Z.sub_mem hfq hq'

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.SubmoduleLinearMapNs4
