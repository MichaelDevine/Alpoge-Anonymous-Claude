import Proofs.Polynomial.PolyMatrixDetEq59
import Proofs.MvPolynomial.MvpolyMatrixDet218

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.T.H
open Matrix Complex aux_sym_9078
open aux_sym_9078.AuxNs6879 hiding aux_sym_9701 aux_sym_1372 aux_sym_7755
open aux_sym_7303 (aux_sym_1830)
open aux_sym_7303.P aux_sym_4958
open Polynomial (aeval)
theorem aux_lem_11084 (R k : ℕ) : aux_sym_1830 (k * R) ((R : ℂ) ^ k) := by simpa using int (B := k * R) (R ^ k) (by simpa using aux_le_lem_9885 R k)
theorem aux_lem_26878 {x a : ℝ} {c : ℕ} (aux_sym_9368 : 2 ≤ x) (h : a ≤ x ^ c) (E : ℕ) : a + E ≤ x ^ (c + E + 1) := by
  have x1 := one_le_two.trans aux_sym_9368
  have : (E : ℝ) ≤ x ^ E := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two aux_sym_9368 E)
  rw [pow_succ]
  nlinarith [pow_le_pow_right₀ x1 (Nat.le_add_right c E), pow_le_pow_right₀ x1 (Nat.le_add_left E c), one_le_pow₀ (n := c + E) x1]
theorem det_card_ne_zero_of_matrix_lem_2 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (β : Matrix ι ι ℤ) {X : ℝ} (b : Matrix κ κ ℂ)
    (h : ∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ X) (hb : spectrum ℂ b ⊆ spectrum ℂ (β.map (Int.cast : ℤ → ℂ))) :
    b.det ≠ 0 ∧ aux_sym_1830 (Fintype.card κ * (X + Fintype.card ι)) b.det := by
  have m : ∀ x, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) ↔ Polynomial.aeval x β.charpoly = 0 := fun x => by
    rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.eval_map_algebraMap, ← charpoly_map]; rfl
  have k : ∀ x ∈ b.charpoly.roots, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) := fun x hx =>
    hb (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hx))
  rw [det_eq_prod_roots_charpoly, ← b.charpoly_natDegree_eq_dim, ← IsAlgClosed.card_roots_eq_natDegree]
  generalize b.charpoly.roots = s at k
  induction s using Multiset.induction_on with
  | empty => simpa using aux_sym_62
  | cons a s ih =>
    obtain ⟨aux_sym_7635, aux_sym_4725⟩ := ih fun x hx => k x (Multiset.mem_cons_of_mem hx)
    have aux_sym_5702 := k a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, Multiset.card_cons, Nat.cast_succ, add_one_mul, add_comm]
    have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    obtain ⟨L, l1, -, aux_sym_1247⟩ := aux_sym_7303.aux_lem_8385.aux_sym_196 (y := Fintype.card ι) (β.charpoly_monic.map (algebraMap ℤ ℂ)).ne_zero
      (fun i => by rw [Polynomial.coeff_map]; exact intCast_mem _ _) ((Polynomial.eval_map_algebraMap _ _).trans ((m a).1 aux_sym_5702)) (by
        rw [β.charpoly_monic.natDegree_map, charpoly_natDegree_eq_dim]; linarith [aux_sym_7303.aux_sym_8114 (Fintype.card ι)])
    exact ⟨mul_ne_zero (h a aux_sym_5702).1 aux_sym_7635, mul (.aux_decl_157 ⟨⟨_, β.charpoly_monic, (m a).1 aux_sym_5702⟩, fun σ => (h (σ a) ((m _).2
      ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom a _).trans (by rw [(m a).1 aux_sym_5702, map_zero])))).2.trans (by
        linarith [aux_sym_7303.aux_sym_8114 (X + Fintype.card ι)])⟩ l1 aux_sym_1247 (by
          linarith [aux_sym_7303.aux_sym_8114 (X + Fintype.card ι), (norm_nonneg a).trans (h a aux_sym_5702).2])) aux_sym_4725⟩
theorem aux_sym_369 : aux_sym_7303.auxDef_502 → polyComplexCoeffDef_3 → aux_sym_7303.auxDef_388 := fun aux_sym_5344 cf g => by
  obtain ⟨c₀, r, aux_sym_6612, cf⟩ := cf (g + g)
  obtain ⟨M₀, m0, aux_sym_5344⟩ := aux_sym_5344 (g * r)
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨c₁, aux_sym_5344⟩ := aux_sym_5344 M hM hd
  refine ⟨g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3) + (r * (g * (g + g)) + 2 + r) + 1,
    fun τ hτ τ' hτ' φ N B Λ hB ⟨aux_sym_5027, ⟨q₀, q0, h_step_15625, hq⟩, aux_sym_8154, aux_sym_2139⟩ hΛ
    ⟨n0, s, s0, hs⟩ => ?_⟩
  let ε : Fin (g * r) ≃ Fin g × Fin r := finProdFinEquiv.symm
  obtain ⟨F, hF : aux_sym_345 F = _⟩ := clear hq
  obtain ⟨F', hF'⟩ : ∃ F', F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, W, h2⟩ := complex_eq_lem_489 hτ.1 hτ'.1 (X := AuxNs6879.aux_sym_9701 F) (Λ := (q₀ : ℂ) • Λ) (by
    rw [← aux_eq_lem_5979, hF, complex_eq_of_matrix_lem_94, Matrix.mul_smul, hΛ, Matrix.smul_mul, Rat.cast_natCast])
  rw [← Matrix.map_J _ (Int.castRingHom ℂ)] at h1
  replace h1 : AuxNs6879.aux_sym_9701 F' * aux_sym_1179 τ' = aux_sym_1179 τ * ((q₀ : ℂ) • Λ)ᵀ := by rw [hF', map_neg, map_mul, map_mul]; exact h1
  have sp : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨-, aux_sym_7635, aux_sym_4725, -⟩ := (aux_lem_18853 g).1 τ hτ
    obtain ⟨-, aux_sym_7167, aux_sym_4350, -⟩ := (aux_lem_18853 g).1 τ' hτ'
    have c1 : AuxNs6879.aux_sym_1372 F * aux_sym_822 τ = aux_sym_822 τ' * AuxNs6879.aux_sym_1372 F := by rw [← aux_eq_lem_8692, hF, aux_eq_lem_5416, smul_mul_assoc, mul_smul_comm, aux_sym_2139]
    have c2 : aux_sym_9137 τ * AuxNs6879.aux_sym_1372 (F' * F) = (AuxNs6879.aux_sym_1372 F)ᴴ * aux_sym_9137 τ' * AuxNs6879.aux_sym_1372 F := by
      rw [aux_sym_9137, aux_sym_9137, ← eq_neg_of_add_eq_zero_left aux_sym_7635, ← eq_neg_of_add_eq_zero_left aux_sym_7167, conjTranspose_eq_transpose_of_trivial,
        ← mul_assoc, ← transpose_mul, ← c1, transpose_mul, hF', map_mul, map_neg, map_mul, map_mul, aux_eq_lem_14722, eq_of_matrix_lem_570]
      simp only [mul_assoc, neg_mul, mul_neg, ← mul_assoc (J (Fin g) ℝ) (J _ _), J_squared, neg_neg, one_mul]
    have aux_sym_1305 : (AuxNs6879.aux_sym_1372 F).det ≠ 0 := by
      rw [← aux_eq_lem_8692, hF, aux_eq_lem_5416, det_smul, show (toR φ).det = φ.det from ((Rat.castHom ℝ).map_det φ).symm]
      simp [aux_sym_5027, q0.ne']
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := spec aux_sym_4725 (c2 ▸ aux_sym_4350.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 aux_sym_1305.isUnit))) x (by convert hx using 2; exact aux_eq_lem_13068 _)
    refine ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657.trans ?_⟩
    have : (aux_sym_345 (F' * F)).trace = q₀ ^ 2 * aux_decl_777 φ := by
      rw [hF', neg_mul, ← neg_one_smul ℤ, aux_eq_lem_8133, aux_sym_2869, aux_sym_2869, aux_sym_2869, aux_eq_lem_7955, aux_sym_9508, hF, aux_decl_777]
      simp
      ring
    rw [← aux_eq_lem_8692, aux_sym_7320.T.trace_eq_lem_32, this]
    have : (q₀ : ℚ) ^ 2 * aux_decl_777 φ ≤ N ^ 2 * N := (mul_le_mul_of_nonneg_left aux_sym_8154 (by positivity)).trans (by gcongr)
    exact_mod_cast this
  have aux_sym_7584 : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := sp x hx
    exact ⟨fun h => by simp [h] at aux_sym_5555, by rwa [← abs_re_eq_norm.2 aux_sym_5336, abs_of_pos aux_sym_5555]⟩
  obtain ⟨d1, -, d2⟩ := det_lem_60 _ _ aux_sym_7584 subset_rfl
  obtain ⟨e1, e2⟩ := det_card_ne_zero_of_matrix_lem_2 _ (((q₀ : ℂ) • Λ)ᵀ * W) aux_sym_7584 fun x hx => by
    obtain ⟨v, v0, aux_sym_6589⟩ := aux_sym_7358.1 hx
    refine aux_sym_7358.2 ⟨aux_sym_1179 τ *ᵥ v, fun h => v0 (funext fun i => by simpa [aux_sym_1179] using congrFun h (.inr i)), ?_⟩
    change AuxNs6879.aux_sym_9701 (F' * F) *ᵥ _ = _
    rw [mulVec_mulVec, map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← mulVec_mulVec, aux_sym_6589, mulVec_smul]
  replace d2 := d2 (RingEquiv.refl ℂ)
  rw [← Int.cast_det, det_mul] at d1 d2
  have d3 : F'.det.natAbs ≤ (N ^ 3) ^ (g + g) := by
    refine (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right _ F.det) (by exact_mod_cast d1)).trans ?_
    rw [RingEquiv.refl_apply, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Fintype.card_sum, Fintype.card_fin] at d2
    exact_mod_cast d2
  have d0 : F'.det ≠ 0 := fun h => d1 (by simp [h])
  let ρ := reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := g) (n := g))
  obtain ⟨T, q, hq, qc, t1, -, t2⟩ := cf (ρ (F' * F)) (N ^ 3) fun x hx =>
    sp x (AlgHom.spectrum_apply_subset (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))) _ hx)
  obtain ⟨α, a1, a2, a3, aux_sym_6438⟩ := aux_sym_216 ε F F' hF' d0 h1 h2 e1 T hq t1 (by
    ext1 k l
    have := congrFun (congrFun t2 k) l
    rw [map_apply, Polynomial.aeval_algHom_apply, diagonal_apply] at this
    refine ρ.injective (this.trans ?_)
    rw [diagonal_apply]
    split_ifs
    exacts [(map_nsmul _ _ _).symm, (map_zero _).symm])
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 n0
  have dg : ∀ σ ∈ aux_sym_5808 g, ∀ i : aux_sym_6119 g M, aux_sym_9136 M (aux_decl_102 ε ℂ σ) (fun j => i (aux_sym_2758 ε j).1) = aux_sym_9136 M σ i ^ r := fun σ h i => by
    rw [complex_prod_eq_lem_5 ε h, ← Fin.prod_const]
    exact Finset.prod_congr rfl fun k _ => congrArg _ (funext fun j => by simp [aux_decl_224])
  obtain ⟨-, t, t0, ht⟩ := (aux_sym_5344 _ (complex_eq_lem_561 ε hτ).1 (r * B) _ (by positivity) (Nat.mul_pos hq (Int.natAbs_pos.2 d0))
    ⟨Function.ne_iff.2 ⟨_, (dg τ hτ i₀).trans_ne (pow_ne_zero r hi)⟩, s ^ r, pow_ne_zero r s0, fun c => by
      simpa [complex_prod_eq_lem_5 ε hτ, Finset.prod_mul_distrib] using
        aux_decl_100 Finset.univ _ (fun _ => B) fun k _ => hs (aux_decl_224 (aux_sym_2758 ε) c k)⟩).2 α a1 a2
  rw [a3] at ht
  generalize ((aux_sym_9701 α).toBlocks₂₁ * aux_decl_102 ε ℂ τ + (aux_sym_9701 α).toBlocks₂₂).det = Δ at aux_sym_6438 ht
  rw [det_transpose, det_smul, Fintype.card_fin] at aux_sym_6438
  have aux_sym_3759 : (0 : ℝ) ≤ N := N.cast_nonneg
  have aux_sym_9368 : 2 ≤ B + N + 2 := by linarith
  have x1 := one_le_two.trans aux_sym_9368
  have h_step_28263 : (N : ℝ) ^ 3 + 2 ≤ (B + N + 2) ^ 3 := le_trans (by nlinarith [sq_nonneg (N : ℝ)])
    (pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ B + N + 2 by linarith) 3)
  have aux_sym_2926 : (g * r : ℕ) * (N ^ 3 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁ ≤
      (B + N + 2) ^ (g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3)) := by
    have aux_sym_7014 : ((q * F'.det.natAbs : ℕ) : ℝ) ≤ (B + N + 2) ^ (3 * c₀ + 3 * (g + g) + 1) := by
      refine le_trans (by exact_mod_cast Nat.mul_le_mul qc d3) (le_trans (b := (B + N + 2) ^ (3 * c₀ + 3 * (g + g))) ?_
        (pow_le_pow_right₀ x1 (Nat.le_succ _))) (b := ((N : ℝ) ^ 3 + 2) ^ c₀ * (N ^ 3) ^ (g + g))
      rw [pow_add _ (3 * c₀), pow_mul, pow_mul]
      gcongr
      linarith
    have aux_sym_619 := le_self_pow₀ x1 (n := 3 * c₀ + 3 * (g + g) + 1) (by omega)
    have aux_sym_2634 : r * B + (q * F'.det.natAbs : ℕ) + 2 ≤ (B + N + 2) ^ (r + 2 + (3 * c₀ + 3 * (g + g) + 1)) := by
      refine le_trans ?_ (aux_decl_80 _ _ aux_sym_9368)
      rw [Nat.cast_add, Nat.cast_two]
      nlinarith [mul_le_mul_of_nonneg_left (show B ≤ _ from le_trans (by linarith) aux_sym_619) (r.cast_nonneg (α := ℝ))]
    have aux_sym_6603 := (pow_le_pow_left₀ (by positivity) aux_sym_2634 c₁).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ 3)))
    have h_step_14060 := h_step_28263.trans (pow_le_pow_right₀ x1 (Nat.le_add_left 3 ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁)))
    refine le_trans ?_ (aux_decl_80 _ _ aux_sym_9368)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) aux_sym_6603
  obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (t * Δ * q₀ ^ (g * r)) aux_sym_6612
  have h_step_1397 : Δ ≠ 0 := fun h => pow_ne_zero r e1 (by rw [← aux_sym_6438, h]; simp)
  refine ⟨Function.ne_iff.2 ⟨.inl i₀, pow_ne_zero 2 hi⟩, s', fun h => ?_, fun i => mono (aux_lem_363 (B := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ) +
    (2 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁) aux_sym_6612 (by positivity) ?_) (le_of_eq_of_le (by push_cast; ring) (aux_lem_26878 aux_sym_9368 aux_sym_2926 _))⟩
  · rw [h, zero_pow aux_sym_6612.ne'] at hs'
    exact absurd hs'.symm (by simp [t0, h_step_1397, q0.ne'])
  rw [mul_pow, hs']
  obtain i | i := i
  · convert mul (mono (B' := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ) + (2 : ℕ))
      (aux_lem_11084 q₀ (g * r)) ?_) (ht (.inr fun j => i (aux_sym_2758 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ hτ]
      ring
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by
        exact_mod_cast h_step_15625.trans (Nat.le_self_pow three_ne_zero N)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · convert mul (aux_lem_363 (B := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ)) two_pos (by positivity)
      (aux_sym_6438.symm ▸ mono (pow e2 r) ?_))
      (ht (.inl fun j => i (aux_sym_2758 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ' hτ']
      ring
    · simp only [Fintype.card_sum, Fintype.card_fin]
      exact le_of_eq (by push_cast; ring)
end aux_sym_6671.aux_sym_10278.T.H
