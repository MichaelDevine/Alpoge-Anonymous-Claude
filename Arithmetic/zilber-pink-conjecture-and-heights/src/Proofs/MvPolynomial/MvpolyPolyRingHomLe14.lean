import Proofs.MvPolynomial.MvpolyPolyRingHom88
import Proofs.General.AuxLemmas123

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.AuxNs5354.AuxNs5273
open MvPolynomial aux_sym_9078.aux_sym_3096.aux_sym_787 aux_sym_6671.H.AuxNs991
open aux_sym_9078.aux_sym_3096 hiding aux_sym_5800
open aux_sym_3620 (E)
open aux_sym_4729.AuxNs2420 (aux_sym_10453 aux_decl_150 sum_of_card_lem_2 aux_lem_27216)

theorem aux_sym_373 {B N M n : ℕ} (hB : aux_sym_3620.aux_sym_6058 B) (h1 : N ≤ B) (h2 : M ≤ B) (h3 : n ≤ B) : ∃ W aux_sym_10046 aux_sym_6327, aux_sym_3620.aux_sym_6058 W ∧ B + 9 ≤ W ∧
    E 1 B + N * M + 1 ≤ W ∧ n ^ n ≤ W ∧ W ≤ aux_sym_10046 ∧ E 1 W = aux_sym_10046 ∧ aux_sym_10046 ≤ E 9 B ∧ E 5 (E 1 B) = aux_sym_6327 ∧ aux_sym_6327 ≤ E 9 B := by
  have l := aux_sym_3620.aux_le_lem_6896 1 B
  have a1 := h1.trans l
  have a2 := h2.trans l
  have a3 := h3.trans l
  refine ⟨E 1 (E 1 B), _, _, (hB.E 1).E 1, aux_decl_150 (hB.E 1), aux_decl_150 (hB.E 1), aux_decl_150 (hB.E 1), aux_sym_3620.aux_le_lem_6896 1 _, rfl, ?_, rfl, ?_⟩
  · rw [aux_sym_3620.aux_eq_lem_9873, aux_sym_3620.aux_eq_lem_9873]; exact aux_sym_3620.aux_le_lem_9176 (by decide) B
  · rw [aux_sym_3620.aux_eq_lem_9873]; exact aux_sym_3620.aux_le_lem_9176 (by decide) B
theorem rel {σ L : Type} [Field L] {T : σ → L} {a : L} {N B : ℕ} (hB : aux_sym_3620.aux_sym_6058 B) (aux_sym_3759 : 0 < N) (hN : N ≤ B) (h : aux_sym_10453 T (N * a) B) :
    ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ AuxNs30 P (E 1 B) ∧ aeval (fun o : Option σ => o.elim a T) P = 0 := by
  obtain ⟨p, u, z⟩ := h
  have ev : ∀ {F : Type} [Field F] (v : F) (w : σ → F), aux_sym_1037 (fun o : Option σ => o.elim v w)
      (p.eval₂ (rename some : _ →ₐ[ℤ] _).toRingHom (C (N : ℤ) * X none)) = p.eval₂ (aux_sym_1037 w) (N * v) := fun v w => by
    rw [Polynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun f => aeval_rename _ _ f
    · simp [aux_sym_1037]
  refine ⟨_, fun e => (u.1.map (aux_sym_1037 fun _ : σ => (0 : ℂ))).ne_zero (Polynomial.zero_of_eval_zero _ fun x => ?_), ?_, (ev a T).trans z⟩
  · rw [Polynomial.eval_map, ← mul_div_cancel₀ x (Nat.cast_ne_zero.2 aux_sym_3759.ne' : (N : ℂ) ≠ 0), ← ev, e, map_zero]
  · rw [Polynomial.eval₂_eq_sum_range]
    refine aux_sym_2248 (sum_of_card_lem_2 (X := B) (Y := B + B * (B + 1)) (fun i m => aux_sym_2248 (aux_lem_8308 (aux_lem_27216 some (u.2.2 i))
      (aux_lem_19969 (aux_lem_8308 (mvpoly_lem_190 (hN.trans Nat.lt_two_pow_self.le)) (aux_sym_10128 none)) i)) ?_) ?_) (aux_decl_150 hB)
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.lt_succ_iff.1 (Finset.mem_range.1 m)).trans u.2.1)) _
    · rw [Finset.card_range]
      exact u.2.1.trans_lt Nat.lt_two_pow_self
theorem aux_sym_23 {K σ : Type} [Field K] [CharZero K] {N B : ℕ} (hB : aux_sym_3620.aux_sym_6058 B) (j : K →+* ℂ) (Ψ : Finset K) {t : σ → K}
    (ht : AlgebraicIndependent ℚ t) (m : ∀ r, t r ∈ Ψ) (c : Ψ.card ≤ B) (aux_sym_3759 : 0 < N) (hN : N ≤ B) (h : ∀ ψ ∈ Ψ, aux_sym_10453 t (N * ψ) B) :
    ∃ 𝓔 : Finset (MvPolynomial Ψ ℤ), (∀ f ∈ 𝓔, AuxNs30 f (E 5 (E 1 B)) ∧ aeval Subtype.val f = 0) ∧
      ∀ (F : Type) [Field F] [CharZero F] (_ : F →+* ℂ) (x : Ψ → F), (∀ f ∈ 𝓔, aeval x f = 0) →
        ∀ f : MvPolynomial Ψ ℤ, aeval Subtype.val f = 0 → aeval x f = 0 := by
  obtain ⟨𝓔, a, b⟩ := aux_sym_3620.Q.aux_lem_25393 Ψ σ (fun ψ => j ψ) (fun r => ⟨t r, m r⟩) (E 1 B) (hB.E 1)
    ((Fintype.card_coe Ψ).trans_le (c.trans (aux_sym_3620.aux_le_lem_6896 1 B))) (ht.map' (f := j.toRatAlgHom) j.injective) fun ψ => by
      obtain ⟨P, p, q, r⟩ := rel hB aux_sym_3759 hN (h ψ ψ.2)
      refine ⟨P, p, q, Eq.trans ?_ ((aeval_eq_of_ring_hom_lem_2 j _ P).symm.trans (by rw [r, map_zero]))⟩
      exact congrArg (aeval · P) (funext fun o => by cases o <;> rfl)
  refine ⟨𝓔, fun f m => ⟨(a f m).1, (map_eq_zero j).1 ((aeval_eq_of_ring_hom_lem_2 j _ f).trans (a f m).2)⟩, fun F _ _ J x u f v =>
    (map_eq_zero J).1 ((aeval_eq_of_ring_hom_lem_2 J _ f).trans (b _ (fun g m => ?_) f ?_))⟩
  · rw [← aeval_eq_of_ring_hom_lem_2, u g m, map_zero]
  · rw [← aeval_eq_of_ring_hom_lem_2 j Subtype.val, v, map_zero]

end aux_sym_6671.H.AuxNs5354.AuxNs5273
