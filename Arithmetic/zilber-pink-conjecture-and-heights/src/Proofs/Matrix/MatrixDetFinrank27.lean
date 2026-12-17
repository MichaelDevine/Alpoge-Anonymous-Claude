import Proofs.Matrix.MatrixDetFinrank21
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs199
open Matrix AuxNs6770
open L (aux_sym_10576 aux_sym_5248 aux_eq_lem_10312 aux_lem_3956 det_ne_zero_lem_7 trace_eq_lem_82 aux_lem_10768)
open aux_sym_2639 (aux_sym_251 aux_sym_6077 aux_sym_1505 auxDef_8316)
open aux_sym_10278 (aux_sym_9701)
section
variable {n m : ℕ} {U : aux_sym_5898 n}
end
section
variable {D : AuxStruct54} {U : aux_sym_5898 D.n} {e : aux_sym_5046 D.n ℂ}
end
theorem aux_lem_13671 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] [aux_sym_1382] : aux_sym_6671.aux_sym_6929.T.comapDef_14 := fun D D' => ⟨0, fun c _ => ⟨(2 * c + 1) ^ D.n * ((Module.finrank ℂ (aux_sym_5046 D.n ℂ)).factorial *
    (Module.finrank ℂ (aux_sym_5046 D'.n ℂ)).factorial), fun i q s τ l hl Γ _ ρ ρ' ϱ aux_sym_7594 h => by
  obtain ⟨-, -, -, aux_sym_6612, -, -, N, -, aux_sym_2072⟩ := τ.pl l hl
  intro Γ₁
  have aux_sym_6988 : ∀ g, (∀ a ∈ aux_sym_13 (aux_sym_6077 D i.U i.t), (aux_sym_3824 (τ.v l) (ϱ g)).1 *ᵥ a = a) →
      aux_sym_3824 (τ.v l) (ϱ g) ∈ ⨅ a ∈ aux_sym_13 (aux_sym_6077 D i.U i.t), aux_decl_371 a := fun g f =>
    Subgroup.mem_iInf.2 fun a => Subgroup.mem_iInf.2 fun m => aux_iff_lem_665.2 (f a m)
  have tor : ∀ (𝔱 : aux_sym_5898 D.n) (R : AuxNs2394 D.L (aux_sym_13 𝔱)) w, R.aux_sym_9112 i.e → aux_sym_6077 D i.U i.t ≤ 𝔱 → w ∈ aux_sym_13 𝔱 → (∀ j,
      aux_sym_7087 (τ.v l).toVal (τ.r l) (lo D.L w j) (lo D.L τ.h j) ∧ aux_sym_7087 (τ.v l).toVal (τ.r l) (lo D.L τ.h j) (lo D.L w j)) →
      (∀ g, auxDef_8316 𝔱 (ρ g)) → Γ₁.index = 1 := fun 𝔱 R w sl le m N f => Subgroup.index_eq_one.2 (eq_top_iff.2 fun g _ => by
    have a := aux_sym_6806 h (τ.v l) g
    have t := aux_sym_35 h (τ.v l) g (f g)
    refine ⟨⟨⟨a.1, aux_iff_lem_396.2 ?_⟩, aux_sym_6988 g fun a m => t a (aux_lem_4604.2 (fun a m => aux_lem_4604.1 le_rfl a (le m)) m)⟩,
      aux_sym_4428 aux_sym_6612.le N a (aux_iff_lem_665.2 (t w m))⟩
    rintro _ ⟨σ, rfl⟩
    refine aux_lem_290 R (fun x u => ?_) (aux_iff_lem_718.1 a.1).1 t
    rw [← aux_lem_16760 σ x, aux_eq_lem_6798, aux_lem_3792, aux_lem_3792, sl.1 _ (aux_mem_lem_1145 _ _ u)])
  have one : Γ₁.index = 1 → Γ₁.index ≠ 0 ∧ Γ₁.index ≤ (2 * c + 1) ^ D.n * ((Module.finrank ℂ (aux_sym_5046 D.n ℂ)).factorial *
      (Module.finrank ℂ (aux_sym_5046 D'.n ℂ)).factorial) := fun e => by
    rw [e]
    exact ⟨one_ne_zero, Nat.succ_le_of_lt (by positivity)⟩
  obtain ⟨aux_sym_5284, le', aux_sym_6886, sl, sl', -⟩ := s.aux_sym_5284
  obtain f | f | ⟨rep, f⟩ := aux_sym_7594.2
  · exact one (tor _ s.R τ.h sl aux_sym_5284.mu.2.2.2.2.2 τ.aux_sym_5862.mem.1 (fun _ => ⟨aux_sym_3679 aux_sym_6612.le _, aux_sym_3679 aux_sym_6612.le _⟩) f)
  · exact one (tor _ s.R' τ.hw sl' le' τ.aux_sym_5862.w.1 N f)
  obtain ⟨h_step_25787, h'⟩ := ex l rep
  have aux_sym_8248 := s.hy.2.2.1
  have d : (aux_sym_9261 D.L ℂ).det ≠ 0 := det_ne_zero_lem_7 D.mem
  have aux_sym_741 := fun g => aux_sym_1814 h (τ.v l) g (f g).1
  have aux_sym_3262 := fun g => aux_sym_3262 h (τ.v l) g h' (f g).2.2
  have ca' : ∀ g, ∀ a ∈ aux_sym_13 i.U', (aux_sym_3824 (τ.v l) (h_step_25787 g)).1 *ᵥ a ∈ aux_sym_13 i.U' := fun g =>
    (aux_lem_4604 (P := (aux_sym_13 i.U').comap (aux_sym_3824 (τ.v l) (h_step_25787 g)).1.mulVecLin)).2 fun a m => by
      obtain ⟨b, u, rfl⟩ := aux_sym_8248.iso.1.ge m
      have u' := aux_lem_4604.1 le_rfl b u
      rw [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, ← eq_of_matrix_lem_738, aux_sym_3262 g _ u']
      exact mem_of_matrix_lem_12 (fun a m => aux_sym_8248.iso.1.le ⟨a, m, rfl⟩) _ (aux_sym_741 g _ u')
  obtain ⟨A, aux_sym_2105, A1, A2⟩ := aux_sym_472 d ((Units.coeHom _).comp ((aux_sym_3824 (τ.v l)).comp ϱ)) (fun g => (aux_iff_lem_718.1 (aux_sym_6806 h _ g).1).1)
    fun g => aux_lem_22712 (aux_sym_6806 h _ g).1 (aux_sym_741 g)
  obtain ⟨B, aux_sym_9577, aux_sym_10729, aux_sym_7296⟩ := aux_sym_472 (det_ne_zero_lem_7 D'.mem) ((Units.coeHom _).comp ((aux_sym_3824 (τ.v l)).comp h_step_25787)) (fun g => (aux_iff_lem_718.1 (aux_sym_6806 h' _ g).1).1)
    fun g => aux_lem_22712 (aux_sym_6806 h' _ g).1 (ca' g)
  have aux_sym_5495 := aux_lem_23816 aux_sym_6886.1 (aux_sym_8840 aux_sym_8248.fac.1)
  have ce : ∀ g ∈ A, i.e * (aux_sym_3824 (τ.v l) (ϱ g)).1 = (aux_sym_3824 (τ.v l) (ϱ g)).1 * i.e := fun g m => A2 g m _ aux_sym_5495
  have h_step_50143 : ∀ g ∈ B, i.e' * (aux_sym_3824 (τ.v l) (h_step_25787 g)).1 = (aux_sym_3824 (τ.v l) (h_step_25787 g)).1 * i.e' := fun g m =>
    aux_sym_7296 g m _ (aux_lem_23816 aux_sym_6886.2.1 (aux_sym_8840 aux_sym_8248.fac.2))
  have aux_sym_2758 : i.ψ * s.ε = i.ψ := by
    rw [← aux_sym_8248.psi.1, Matrix.mul_assoc, swap d aux_sym_6886.1.2.1 (aux_eq_lem_3348 aux_sym_5284.fa.2.2.1) aux_sym_5284.fa.2.1]
  have eq : ∀ g ∈ A ⊓ B, ∀ y, i.ψ *ᵥ (aux_sym_3824 (τ.v l) (ϱ g)).1 *ᵥ y = (aux_sym_3824 (τ.v l) (h_step_25787 g)).1 *ᵥ i.ψ *ᵥ y := fun g m y => by
    have := (aux_sym_2810 (P := (i.ψ.mulVecLin ∘ₗ (aux_sym_3824 (τ.v l) (ϱ g)).1.mulVecLin).eqLocus
      ((aux_sym_3824 (τ.v l) (h_step_25787 g)).1.mulVecLin ∘ₗ i.ψ.mulVecLin))).2 (fun ω u a v => ?_) (aux_sym_5495.1.2.2.1 y)
    · replace this : i.ψ *ᵥ (aux_sym_3824 (τ.v l) (ϱ g)).1 *ᵥ i.e *ᵥ y = (aux_sym_3824 (τ.v l) (h_step_25787 g)).1 *ᵥ i.ψ *ᵥ i.e *ᵥ y := this
      rwa [mulVec_mulVec y, ← ce g m.1, ← mulVec_mulVec, mulVec_mulVec _ i.ψ i.e, mulVec_mulVec _ i.ψ i.e, aux_sym_8248.psi.1] at this
    · obtain ⟨z, hz⟩ := aux_sym_5284.fa.2.2.2 _ (complex_mem_lem_33 u)
      have k : ∀ b, i.ψ *ᵥ aux_sym_9701 ω *ᵥ b = z • i.ψ *ᵥ b := fun b => by
        rw [mulVec_mulVec, ← aux_sym_2758, Matrix.mul_assoc, hz, Matrix.mul_smul, smul_mulVec]
      show i.ψ *ᵥ (aux_sym_3824 (τ.v l) (ϱ g)).1 *ᵥ aux_sym_9701 ω *ᵥ a = (aux_sym_3824 (τ.v l) (h_step_25787 g)).1 *ᵥ i.ψ *ᵥ aux_sym_9701 ω *ᵥ a
      rw [mulVec_mulVec a, ← (aux_iff_lem_718.1 (aux_sym_6806 h _ g).1).2 _ (complex_mem_lem_33 u), ← mulVec_mulVec, k, k, mulVec_smul, aux_sym_8248.psi.2 _ (aux_sym_741 g a v),
        aux_sym_8248.psi.2 a v, ← aux_sym_3262 g a v, mulVec_mulVec _ i.e', h_step_50143 g m.2, ← mulVec_mulVec]
  obtain ⟨aux_sym_7350, aux_sym_8671⟩ := aux_sym_2072 ((A ⊓ B).map ((aux_sym_3824 (τ.v l)).comp ϱ)) ⟨by
    rintro _ ⟨g, m, rfl⟩
    exact ⟨aux_sym_6806 h _ g, aux_iff_lem_396.2 fun z u => u ▸ ce g m.1⟩, by
    rintro _ ⟨g, m, rfl⟩ y r b j
    have := (int h' (τ.v l) g).aux_sym_317 b one_pos.le (((τ.v l).ν.nonneg _).trans (b j)) j
    rwa [one_mul, ← eq g m] at this⟩
  rw [← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right] at aux_sym_7350 aux_sym_8671
  have aux_sym_3308 := Subgroup.index_dvd_of_le (K := Γ₁) (H := (aux_sym_7328 D.L (τ.v l).toVal τ.h (τ.r l)).comap ((aux_sym_3824 (τ.v l)).comp ϱ) ⊓ (A ⊓ B))
    fun g m => ⟨⟨⟨(aux_sym_6806 h _ g).1, aux_iff_lem_396.2 (by
      rintro _ ⟨σ, rfl⟩
      exact A2 g m.2.1 _ (aux_sym_5495.map σ aux_mem_lem_1145))⟩, aux_sym_6988 g (aux_sym_35 h _ g (f g).2.1)⟩, m.1⟩
  rw [← Subgroup.relIndex_mul_index inf_le_right] at aux_sym_3308
  have ne := mul_ne_zero aux_sym_7350 (Subgroup.index_inf_ne_zero aux_sym_2105 aux_sym_9577)
  exact ⟨ne_zero_of_dvd_ne_zero ne aux_sym_3308, (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) aux_sym_3308).trans
    (Nat.mul_le_mul aux_sym_8671 (Subgroup.index_inf_le.trans (Nat.mul_le_mul A1 aux_sym_10729)))⟩⟩⟩
end aux_sym_6671.aux_sym_6929.AuxNs199
