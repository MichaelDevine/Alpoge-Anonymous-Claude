import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.General.AuxEqLemmas3
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff
import Proofs.NumberField.NumberFieldMatrixLinearMapEqZero2
import Proofs.Matrix.MatrixRingHomComplexEq4
import Proofs.NumberField.NumberFieldFinsetIUnion
import Proofs.NumberField.NumberFieldMod18
import Proofs.NumberField.NumberFieldPolyMatrixNeZero3
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P.AuxNs4090
open AuxNs1944 AuxNs372 AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Module
variable {K M : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g l h : ℕ}

theorem aux_sym_4696 [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : AuxNs372.dim A = g) : ∃ (k : AuxStruct297) (_ : NumberField k) (le : K ≤ k),
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * (finrank ℚ K * 16) ∧ ∀ γ : AuxNs181 k, aux_sym_4240.aux_sym_7528.aux_sym_4831 A ε (AuxNs1944.aux_sym_81 le γ) := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, aux_sym_3360, -⟩ := AuxNs5712.number_field_finrank_le_lem_18 (K := K) (by norm_num) one
  have h_step_21241 : 8 ≠ 0 := by norm_num
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 A h_step_21241
  obtain ⟨K₂, i, le₂, aux_sym_5474, h_step_37264⟩ := AuxNs5712.number_field_finrank_iff_of_finset_lem
    ((DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 A)).comp (AuxNs1944.aux_sym_81 le₁)) fin (d ▸ (aux_sym_1701.aux_sym_199 _ A _ h_step_21241).2.le)
    ((aux_sym_2639.finset_eq_lem_165 fin).imp fun S k γ => k (AuxNs1944.aux_sym_81 le₁ γ))
  exact ⟨K₂, i, le₁.trans le₂, aux_sym_5474.trans (Nat.mul_le_mul_left _ aux_sym_3360), fun γ =>
    ⟨(h_step_37264 (AuxNs1944.aux_sym_81 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩⟩

theorem aux_sym_5807 {X : Ab M e ε (Fin g)} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {W : Matrix (Fin h) (Fin h) ℂ}
    {φ : Fin 8 → aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin g)} (z : aux_sym_3254 X π W φ l) {k : AuxStruct297} [NumberField k] (le : K ≤ k)
    (H : ∀ (γ : AuxNs181 k) a, ∃ a', (∀ i, AuxNs1944.aux_sym_81 le γ • π (φ i a) = π (φ i a')) ∧ (a ∈ aux_sym_1701.AuxStruct291 _ → a' ∈ aux_sym_1701.AuxStruct291 _)) :
    ∃ (k' : AuxStruct297) (_ : NumberField k') (le' : k ≤ k'), finrank ℚ k' ≤ (32 ^ (2 * h)).factorial * finrank ℚ k ∧
      ∀ (γ : AuxNs181 k') a a', 32 • a ∈ aux_sym_1701.AuxStruct291 _ → (∀ i, AuxNs1944.aux_sym_81 (le.trans le') γ • π (φ i a) = π (φ i a')) → a' - a ∈ aux_sym_1701.AuxStruct291 _ := by
  obtain ⟨w, hw⟩ := AuxNs885.aux_sym_47 ((DistribMulAction.toAddMonoidEnd (AuxNs181 K) (Fin 8 → AuxNs372.AuxStruct92 A)).comp (AuxNs1944.aux_sym_81 le))
    (AddMonoidHom.mk' (fun a i => π (φ i a)) fun a b => funext fun i => by rw [map_add, map_add]; rfl) (aux_sym_1701.AuxStruct291 _)
    (fun a o => z.low a fun i => congrFun o i) fun γ a => (H γ a).imp fun a' q => ⟨funext q.1, q.2⟩
  have h32 : 32 ≠ 0 := by norm_num
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 A (mul_ne_zero z.iso.ne h32)
  obtain ⟨S, hS⟩ := aux_sym_2639.finset_eq_lem_165 (X := A) (s := {P | (l * 32) • P = 0}) fin
  obtain ⟨k', i, le', deg, fx⟩ := AuxNs5712.number_field_finrank_iff_of_finset_lem w (aux_eq_zero_lem_1411 h32).1 (aux_eq_zero_lem_1411 h32).2 ⟨S, fun γ f y o => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have m : 32 • a ∈ aux_sym_1701.AuxStruct291 _ := (QuotientAddGroup.eq_zero_iff _).1 o
    refine hw γ a a (funext fun i => hS (AuxNs1944.aux_sym_81 le γ) f (π (φ i a)) ?_)
    have := z.up _ m i
    rw [map_nsmul, map_nsmul, map_nsmul, ← mul_smul] at this
    exact this⟩
  refine ⟨k', i, le', deg, fun γ a a' m q => QuotientAddGroup.eq_iff_sub_mem.1 ?_⟩
  exact (hw (AuxNs1944.aux_sym_81 le' γ) a a' (funext q)).symm.trans
    ((fx (AuxNs1944.aux_sym_81 le' γ)).1 γ.2 a ((QuotientAddGroup.eq_zero_iff (32 • a)).2 m))
end aux_sym_3085.P.AuxNs4090

open AuxNs1944 Module in
theorem aux_sym_3085.P.aux_sym_4294 (t : aux_sym_3085.auxDef_8356) (aux_sym_1346 : aux_sym_3085.auxDef_3961) (aux_sym_8675 : aux_sym_3085.aux_sym_4394) (sh : aux_sym_5167.aux_sym_6953.Dual.AuxNs1558) : aux_sym_3085.auxDef_5343 := by
  intro K _ A m c
  have e : aux_sym_3085.Q →+* ℂ := (IsAlgClosed.lift : aux_sym_3085.Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨y, Ω, j, Λ, u, em⟩ := aux_sym_1346 K A m c e
  obtain ⟨M, i, X, π, rfl, b, aux_sym_5420⟩ := aux_sym_8675 K (aux_sym_3085.aux_sym_7835 A) e ε _ Ω j hε em.tr
  obtain ⟨W, φ, l, z, aux_sym_4565, s⟩ := sh K M _ e ε _ X π b
  obtain ⟨κ, θ, aux_sym_5355, lw⟩ := z.aux_decl_3
  obtain ⟨k, _, le, deg, fx⟩ := AuxNs4090.aux_sym_4696 hε em.tr.dim
  obtain ⟨k', _, le', aux_sym_10888, fx'⟩ := AuxNs4090.aux_sym_5807 z le fun γ a => by
    obtain ⟨N, aux_sym_3759, hN⟩ := aux_sym_1701.AuxNs4764.aux_lem_29426 a
    obtain ⟨U, ac, hU⟩ := lw _ (aux_sym_4565 _ (fx γ)) N aux_sym_3759
    exact ⟨U a, hU a hN, ac.1 a⟩
  refine ⟨{ e := e, ε := ε, M := M, k := k', X := X, y := y, j := j, Λ := Λ, u := u, π := π, W := W, φ := φ, l := l, κ := κ,
            θ := θ, aux_sym_1319 := i, emb := em, aux_sym_5420 := aux_sym_5420, un := z, aux_sym_4519 := s, aux_sym_5355 := aux_sym_5355, le := le.trans le',
            fd := ⟨inferInstance, ?_⟩, fix := fun σ P o => (fx (aux_sym_3085.aux_sym_7594 le' σ)).1 P o, law := fun σ N aux_sym_3759 => ?_ }⟩
  · have q := (AuxNs885.size A.dim _ (t.2.1 0 A.dim)).trans (t.2.2.1 0 A.dim _ le_rfl)
    refine aux_sym_10888.trans ((Nat.mul_le_mul_left _ deg).trans (le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ q)))
    rw [mul_comm _ 16, ← mul_assoc _ 16, ← mul_assoc]
  · obtain ⟨U, ac, hU⟩ := lw _ (aux_sym_4565 _ (fx (aux_sym_3085.aux_sym_7594 le' σ))) (32 * N) (mul_ne_zero (by norm_num) aux_sym_3759)
    refine ⟨U, ac, fun a o => fx' (aux_sym_3085.aux_sym_7594 le_rfl σ) a _ o (hU a ?_), fun a o => hU a ?_⟩
    · rw [mul_comm 32 N, mul_smul]
      exact nsmul_mem o N
    · rw [mul_smul]
      exact nsmul_mem o 32
