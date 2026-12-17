import Proofs.NumberField.NumberFieldMatrixLinearMap6
import Proofs.NumberField.NumberFieldMatrixLinearMapDefs

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M L : AuxStruct297} [NumberField K] [NumberField M] [NumberField L] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ}
  {ε : ℚ → aux_sym_4014} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 (Fin g)}
omit [NumberField K] [NumberField M]

theorem aux_sym_3305.aux_decl_215 (h : aux_sym_3305 A X π) (aux_sym_7933 : l ≠ 0) (k : ∀ a ∈ aux_sym_1701.AuxStruct291 _, π (l • a) = 0) :
    aux_sym_3254 X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.aux_sym_5355.sg, ⟨fun _ => aux_lem_13960, by simp, aux_sym_7933, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem aux_sym_3305.aux_sym_4565 (h : aux_sym_3305 A X π) (aux_sym_7933 : l ≠ 0) (k : ∀ a ∈ aux_sym_1701.AuxStruct291 _, π (l • a) = 0) {γ : AuxNs181 K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : AuxNs372.AuxStruct92 A, (8 * l) • P = 0 → γ • P = P) :
    aux_sym_10258 ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end aux_sym_4240.aux_sym_7528

end
