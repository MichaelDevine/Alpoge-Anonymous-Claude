module
public import Proofs.Polynomial.PolyMatrixDetEq35

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem aux_eq_lem_1080 (Z : aux_sym_5890 B ι R) : R.aux_sym_127 = M.aux_sym_127 := by
  have h := Z.aux_sym_9838 (⊤ : M.Sub Unit)
  rw [Z.aux_sym_8649] at h
  exact h

theorem aux_eq_lem_6522 (e : ℕ) : Z.red (⊤ : M.Sub (Fin e)) = ⊤ := by
  refine eq_of_le_of_not_lt le_top fun hlt => ?_
  have h := aux_sym_3844.aux_sym_4351 hlt
  rw [Z.aux_sym_9838, aux_sym_3844.aux_eq_lem_930, aux_sym_3844.aux_eq_lem_930, aux_eq_lem_1080 Z] at h
  exact lt_irrefl _ h

theorem aux_eq_lem_10375 (e : ℕ) : Z.red (⊥ : M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := aux_sym_3844.aux_sym_4351 hlt
  rw [Z.aux_sym_9838, aux_sym_3844.aux_eq_zero_lem_1398, aux_sym_3844.aux_eq_zero_lem_1398] at h
  exact lt_irrefl _ h

theorem aux_eq_lem_7678 (𝔟 : AuxNs4727 M) (x : OnePoint (aux_sym_7243 P)) (q : ℕ) :
    (Z.aux_sym_3935 𝔟 x (q + 1)).map (trunc (aux_sym_7243 P) q (q + 1)) = Z.aux_sym_3935 𝔟 x q := by
  have h_step_36891 : ∀ e, trunc (aux_sym_7243 P) q (q + 1) * trunc (aux_sym_7243 P) (q + 1) e = trunc (aux_sym_7243 P) q e := by
    intro e
    ext i j
    simp only [Matrix.mul_apply, trunc]
    by_cases hij : (i : ℕ) = j
    · have hn : (i : ℕ) < q + 1 := by omega
      rw [Finset.sum_eq_single ⟨i, hn⟩]
      · simp [hij]
      · intro k _ hk
        have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
        simp [this]
      · simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : (i : ℕ) = k
      · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
        simp [this]
      · simp [hk]
  unfold aux_sym_3935
  rw [aux_sym_3844.i_sup_eq_of_matrix_lem]
  refine iSup_congr fun e => ?_
  rw [AuxStruct26.Sub.aux_eq_lem_195]
  unfold matrixDef_76
  rw [← Matrix.mul_assoc, h_step_36891]

theorem aux_lem_29087 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) (x : OnePoint (aux_sym_7243 P)) (q : ℕ) : 0 ≤ Z.aux_sym_61 𝔟 x q := by
  have hg : (aux_sym_439 x).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  have h1 := aux_sym_3844.aux_sym_4351.monotone (Z.aux_le_lem_9788 h x q)
  rw [(Z.auxDef_10034 𝔟).aux_eq_lem_8157 hg q, (Z.aux_le_lem_5633 h).2.1] at h1
  unfold aux_sym_61
  linarith

theorem aux_mono_lem_2 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) (x : OnePoint (aux_sym_7243 P)) : Monotone fun q => Z.aux_sym_61 𝔟 x q := by
  have hg : (aux_sym_439 x).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun q => ?_
  have hsplit := aux_sym_3844.eq_of_matrix_lem_354 (trunc (aux_sym_7243 P) q (q + 1)) (Z.aux_sym_3935 𝔟 x (q + 1))
  rw [Z.aux_eq_lem_7678] at hsplit
  have aux_sym_5952 := aux_sym_3844.eq_of_matrix_lem_354 (trunc (aux_sym_7243 P) q (q + 1)) ((Z.auxDef_10034 𝔟).aux_sym_3864 (aux_sym_439 x) (q + 1))
  rw [(Z.auxDef_10034 𝔟).aux_eq_lem_2829 hg (Nat.le_succ q), (Z.auxDef_10034 𝔟).aux_eq_lem_8157 hg, (Z.auxDef_10034 𝔟).aux_eq_lem_8157 hg,
    (Z.aux_le_lem_5633 h).2.1] at aux_sym_5952
  have hk := aux_sym_3844.aux_sym_4351.monotone
    (inf_le_inf_right (AuxStruct26.Sub.aux_sym_254 (trunc (aux_sym_7243 P) q (q + 1)) ⊥) (Z.aux_le_lem_9788 h x (q + 1)))
  push_cast at aux_sym_5952
  show Z.aux_sym_61 𝔟 x q ≤ Z.aux_sym_61 𝔟 x (q + 1)
  unfold aux_sym_61
  push_cast
  linarith

theorem aux_eq_zero_lem_1809 (x : OnePoint (aux_sym_7243 P)) (q : ℕ) : Z.aux_sym_61 (AuxNs4727.const (⊤ : M.Sub Unit)) x q = 0 := by
  have hu := isUnit_iff_ne_zero.2
    (det_ne_zero_of_matrix_lem_22 (by rw [det_eq_lem_43]; exact one_ne_zero : (aux_sym_439 x).det ≠ 0) q)
  have hF : Z.auxDef_9907 (AuxNs4727.const (⊤ : M.Sub Unit)) q = ⊤ := by
    simp only [auxDef_9907, AuxNs4727.aux_eq_lem_15885, aux_eq_lem_6522]
  have aux_sym_1270 : trunc (aux_sym_7243 P) q q = 1 := by
    ext i j
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have aux_sym_5952 : Z.aux_sym_3935 (AuxNs4727.const (⊤ : M.Sub Unit)) x q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    rw [hF]
    unfold matrixDef_76
    rw [← AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.eq_of_matrix_lem_882 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu),
      AuxStruct26.Sub.eq_of_matrix_lem_10, aux_sym_1270, AuxStruct26.Sub.aux_lem_78]
  unfold aux_sym_61
  rw [aux_sym_5952, aux_sym_3844.aux_eq_lem_930, AuxNs4727.aux_eq_lem_12304, aux_sym_3844.aux_eq_lem_930, aux_eq_lem_1080 Z]
  simp

theorem aux_eq_zero_lem_620 (x : OnePoint (aux_sym_7243 P)) (q : ℕ) : Z.aux_sym_61 (AuxNs4727.const (⊥ : M.Sub Unit)) x q = 0 := by
  have aux_sym_5952 : Z.aux_sym_3935 (AuxNs4727.const (⊥ : M.Sub Unit)) x q = ⊥ :=
    iSup_eq_bot.2 fun e => by simp only [auxDef_9907, AuxNs4727.aux_eq_lem_1469, aux_eq_lem_10375, AuxStruct26.Sub.eq_of_matrix_lem_14]
  unfold aux_sym_61
  rw [aux_sym_5952, AuxNs4727.aux_eq_lem_12304]
  simp [aux_sym_3844.aux_eq_zero_lem_1398]

end aux_sym_5890

end aux_sym_9833.Field
