import Proofs.Convex.ConvexGaloisIntermediateField
import Proofs.IntermediateField.IntermediateFieldPolyFinrankMem
set_option autoImplicit false

theorem aux_sym_4033.aux_lem_28224 : aux_sym_4033.auxDef_4648 := by
  intro K₀ K _ _ _ _ _ h Ω _ _ _ T r aux_sym_3610
  let : Algebra K₀ Ω := ((algebraMap K Ω).comp (algebraMap K₀ K)).toAlgebra
  have : IsScalarTower K₀ K Ω := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure K₀ Ω := .ofAlgebraic K₀ K Ω
  have : Algebra.IsAlgebraic K₀ Ω := IsAlgClosure.isAlgebraic
  obtain ⟨W, h_step_11895, hW⟩ := aux_sym_4033.aux_sym_9861.aux_sym_35 K₀ K (Ω := Ω)
  obtain ⟨T₀, f₀, h₀⟩ := aux_sym_4033.aux_sym_9861.aux_decl_4 K₀ (h_step_11895.union (aux_sym_3610.image (algebraMap K Ω)))
  obtain ⟨M₀, _, m⟩ := h Ω T₀ (Module.finrank K₀ K * r) f₀
  obtain ⟨M, fd, l⟩ := aux_sym_4033.aux_sym_9861.up K₀ K M₀
  refine ⟨M, fd, fun y d u => l y (m y ((aux_sym_4033.aux_sym_9861.aux_sym_377 K₀ K y).trans (Nat.mul_le_mul_left _ d)) fun O o σ i => ?_)⟩
  obtain ⟨τ, e⟩ := hW O (fun x a => h₀ O o x (.inl a)) σ i
  rw [← e] at i ⊢
  exact u O (fun t a => h₀ O o _ (.inr ⟨t, a, rfl⟩)) τ i
