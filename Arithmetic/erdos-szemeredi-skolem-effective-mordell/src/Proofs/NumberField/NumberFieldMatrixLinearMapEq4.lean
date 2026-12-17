import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix8
import Proofs.NumberField.NumberFieldMatrixLinearMap4
import Proofs.NumberField.NumberFieldMatrixRingHomEq9
import Proofs.Matrix.MatrixRingHomComplexEq2
import Proofs.NumberField.NumberFieldMatrixLinearMapNeZero

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M L : AuxStruct297} [NumberField K] [NumberField M] [NumberField L] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ}
  {ε : ℚ → aux_sym_4014} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 (Fin g)}

theorem aux_sym_3254.aux_decl_200 (z : aux_sym_3254 X π W φ l) (le : K ≤ L) (f : ∀ γ : AuxNs181 L, aux_sym_10258 ε π φ (AuxNs1944.aux_sym_81 le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ (∀ γ (a a' : aux_sym_9092 n),
      (∀ i, AuxNs1944.aux_sym_81 le γ • π (φ i a) = π (φ i a')) → Y.Φ γ a = a') ∧
      ∀ m, aux_sym_8272 (fun (γ : AuxNs181 K) (P : AuxNs372.AuxStruct92 A) => γ • P) m → aux_sym_8272 (fun γ => Y.Φ γ) m := by
  classical
  obtain ⟨c, θ, aux_sym_5355, law⟩ := z.aux_decl_3
  let w : AuxNs181 L →* AddMonoid.End (AuxNs372.AuxStruct92 A) :=
    (DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 A)).comp (AuxNs1944.aux_sym_81 le)
  let ρ : ι → aux_sym_9092 n →+ AuxNs372.AuxStruct92 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, aux_sym_3759, hN⟩ := AuxNs4764.aux_lem_29426 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N aux_sym_3759
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ aux_sym_1701.AuxStruct291 n := z.low
  have up : ∀ a ∈ aux_sym_1701.AuxStruct291 n, ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := aux_eq_lem_8208 w ρ (aux_sym_1701.AuxStruct291 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, aux_sym_3308⟩ := aux_sym_2950.T.MvpolyMatrixNs24.aux_decl_365 (r := 2) l z.iso.ne
  have fx : ∀ γ : AuxNs181 L, (∀ (j : ℕ) (P : AuxNs372.AuxStruct92 A), 2 ^ j • P = 0 → AuxNs1944.aux_sym_81 le γ • P = P) →
      ∀ j, aux_decl_496 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_lem_2 (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := aux_sym_3308
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have aux_sym_7835 : aux_sym_3574 ε θ Φ := by
    refine of_complex_lem_636 aux_sym_5355 ⟨fun γ N aux_sym_3759 => ?_, fun N aux_sym_3759 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N aux_sym_3759
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : aux_sym_6119 n N × ι => aux_sym_4240.aux_sym_4831.finset_eq_lem_59 (ρ x.2 (aux_sym_9366 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := aux_sym_1701.MvpolyMatrixNs52.aux_mem_lem_2344 aux_sym_3759 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (AuxNs1944.aux_sym_81 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.aux_sym_8675.aux_sym_4978.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, aux_sym_7835, aux_sym_5355⟩, rfl, hΦ, fun m u p _ i γ lt fr N y nd hy => ?_⟩
  have pp : p.Prime := Fact.out
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : aux_sym_9092 n ⧸ aux_sym_1701.AuxStruct291 n) = x • (p ^ s • a : aux_sym_9092 n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u p i (AuxNs1944.aux_sym_81 le γ) lt fr (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end aux_sym_4240.aux_sym_7528

end
