import Proofs.NumberField.NumberFieldPadicFinrankNonempty
import Proofs.Matrix.MatrixRingHomPrime
import Proofs.NumberField.NumberFieldMatrixLinearMapDefs

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M L : AuxStruct297} [NumberField K] [NumberField M] [NumberField L] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ}
  {ε : ℚ → aux_sym_4014} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 (Fin g)}

theorem subgroup_iff_lem_3 {G C : Type} [Group G] [AddCommGroup C] (w : G →* AddMonoid.End C) {N c : ℕ}
    (f : {y : C | N • y = 0}.Finite) (h : {y : C | N • y = 0}.ncard ≤ c) : ∃ H : Subgroup G,
      H.Normal ∧ H.index ≠ 0 ∧ H.index ≤ c.factorial ∧ ∀ γ, γ ∈ H ↔ ∀ y, N • y = 0 → w γ y = y := by
  let S := {y : C | N • y = 0}
  have := f.fintype
  let a : G →* Function.End S :=
    { toFun γ y := ⟨w γ y, show N • _ = 0 by rw [← map_nsmul, show N • y.1 = 0 from y.2, map_zero]⟩
      map_one' := funext fun y => Subtype.ext (DFunLike.congr_fun w.map_one y.1)
      map_mul' γ δ := funext fun y => Subtype.ext (DFunLike.congr_fun (w.map_mul γ δ) y.1) }
  have k := Subgroup.index_ker a.toHomPerm
  refine ⟨a.toHomPerm.ker, inferInstance, k ▸ Nat.card_pos.ne', k ▸ (Subgroup.card_le_card_group _).trans
    (Nat.card_perm.trans_le (Nat.factorial_le h)), fun γ => ⟨fun q y o =>
      (congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.1 q) (⟨y, o⟩ : S)) :), fun q => Equiv.ext fun y =>
        Subtype.ext (q _ y.2)⟩⟩

theorem aux_lem_22133 {A : SchemeGaloisNs.AuxNs4256 K} {m : ℕ}
    (h : ∀ (w : SchemeGaloisNs.AuxNs5604 K) (E : SchemeGaloisNs.AuxNs79 w), m < E.p → SchemeGaloisNs.AuxNs6688 A w) :
    aux_sym_8272 (fun (γ : AuxNs181 K) (P : AuxNs372.AuxStruct92 (aux_sym_3836 A)) => γ • P) m := by
  intro p _ i γ lt f N y n z
  let E : AuxNs79 (AuxNs5077.aux_decl_50 (i.comp (algebraMap K aux_sym_4014))) := ⟨p, i, fun _ => Iff.rfl⟩
  exact h _ ⟨p, i, E.above⟩ lt γ ⟨⟨p, i, E.above⟩, f⟩ N y
    (fun c => n (Int.natCast_dvd_natCast.1 ((E.aux_iff_lem_249 N).1 c))) z

end aux_sym_4240.aux_sym_7528

end
