module
public import Proofs.Ideal.IdealRingHom4
public import Proofs.Measure.MeasurePolySubmoduleLe
public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Polynomial.PolyMatrixDetEq23
public import Proofs.Polynomial.PolyMatrixSubmoduleLe2
public import Proofs.Polynomial.PolyMatrixFinset9
public import Proofs.Matrix.MatrixDetFinsetIff

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

section AuxNs1889
open Polynomial

theorem aux_ne_zero_lem_898 {K : Type} [Field K] (s : OnePoint K) : aux_sym_283 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [aux_sym_283]
  | coe a => simp [aux_sym_283]

theorem aux_eq_lem_15100 {K : Type} [Field K] (α β : K) (n : ℕ) :
    polyMatrixCoeffDef_3 (C α * X + C β) n (n + 1) = auxDef_4167 α β n := by
  ext i j
  simp only [polyMatrixCoeffDef_3, auxDef_4167, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero]

theorem aux_sym_305.prod_ne_zero_lem_15 {K : Type} [Field K] {N : aux_sym_3844.{0} K} {a : AuxStruct302 N} (h : a.aux_sym_305) :
    ∀ (m : ℕ) (l : Fin m → K × K), (∀ i, l i ≠ 0) → ∀ e : ℕ,
      (a (e + m)).aux_sym_254 (polyMatrixCoeffDef_3 (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m)) = a e := by
  intro m
  induction m with
  | zero =>
    intro l _ e
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    show (a e).aux_sym_254 (polyMatrixCoeffDef_3 (1 : K[X]) e e) = a e
    rw [AuxNs777.aux_sym_7607, AuxStruct26.Sub.aux_lem_27450]
  | succ m ih =>
    intro l hl e
    have aux_sym_8921 : (∏ i : Fin m, (C (l i.succ).1 * X + C (l i.succ).2)).natDegree + e ≤ e + m := by
      have := (AuxNs1519.prod_lem_76 (fun i : Fin m => l i.succ) fun i => hl _).poly_le_lem_3
      omega
    rw [Fin.prod_univ_succ, ← AuxNs777.eq_of_poly_lem_68 _ aux_sym_8921, ← AuxStruct26.Sub.aux_eq_lem_255]
    show ((a (e + m + 1)).aux_sym_254 (polyMatrixCoeffDef_3 (C (l 0).1 * X + C (l 0).2) (e + m) (e + m + 1))).aux_sym_254 _ = a e
    rw [aux_eq_lem_15100, h _ _ _ (hl 0)]
    exact ih _ (fun i => hl _) e

theorem aux_sym_305.aux_eq_lem_15232 {K : Type} [Field K] {N : aux_sym_3844.{0} K} {a : AuxStruct302 N} (h : a.aux_sym_305) : a.iSupProdDef = a := by
  funext e
  refine le_antisymm ?_ (AuxNs1519.aux_le_lem_10704 a e)
  exact iSup_le fun m => iSup_le fun l => iSup_le fun hl => (aux_sym_305.prod_ne_zero_lem_15 h m l hl e).le


theorem aux_le_lem_7410 {K : Type} [Field K] {N : aux_sym_3844.{0} K} {a : AuxStruct302 N} (h : a.AuxNs387) {ρ : ℝ}
    (hlg : ∀ e : ℕ, aux_sym_3844.aux_sym_6360 (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (M := N) ((a e).map (aux_sym_8762 p e)) ≤ ρ := by
  set L := aux_sym_3844.aux_sym_6360 (M := N) ((a e).map (aux_sym_8762 p e))
  have step : ∀ j : ℕ, aux_sym_3844.aux_sym_6360 (a (e + j)) + L ≤ aux_sym_3844.aux_sym_6360 (a (e + j + 1)) := by
    intro j
    have h1 := AuxNs1519.aux_eq_lem_10335 (M := N) hp (a (e + j + 1))
    have h2 : a (e + j) ≤ (a (e + j + 1)).aux_sym_254 (auxDef_4167 p.2 (-p.1) (e + j)) :=
      AuxStruct26.Sub.iff_of_matrix_lem_7.1 (h _ _ _)
    have h3 : (a e).map (aux_sym_8762 p e) ≤ (a (e + j + 1)).map (aux_sym_8762 p (e + j + 1)) :=
      AuxNs1519.aux_lem_9123 h hp (by omega)
    have h4 := aux_sym_3844.aux_le_lem_1915 h2
    have h5 := aux_sym_3844.aux_le_lem_1915 h3
    linarith
  have ind : ∀ j : ℕ, j * L + aux_sym_3844.aux_sym_6360 (a e) ≤ aux_sym_3844.aux_sym_6360 (a (e + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := step j
      have h' : aux_sym_3844.aux_sym_6360 (a (e + (j + 1))) = aux_sym_3844.aux_sym_6360 (a (e + j + 1)) := rfl
      push_cast
      linarith
  have hj : ∀ j : ℕ, (j : ℝ) * L ≤ (e + j) * ρ := by
    intro j
    have := ind j
    have := hlg (e + j)
    have := aux_sym_3844.aux_le_lem_9167 (a e)
    push_cast at *
    linarith
  by_contra hc
  rw [not_le] at hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hpos : 0 < L - ρ := by linarith
  have := hj j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

end AuxNs1889


namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem aux_eq_lem_8812 {κ : Type} [Fintype κ] : Z.red (⊥ : M.Sub κ) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := aux_sym_3844.aux_sym_4351 hlt
  rw [Z.aux_sym_9838, aux_sym_3844.aux_eq_zero_lem_1398, aux_sym_3844.aux_eq_zero_lem_1398] at h
  exact lt_irrefl _ h

theorem le_of_matrix_lem_91 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.aux_sym_254 (toF t)) ≤ (Z.red S).aux_sym_254 (t.map ι) :=
  AuxStruct26.Sub.iff_of_matrix_lem_7.1 ((Z.aux_sym_8319 t _).trans (Z.red.monotone (AuxStruct26.Sub.iff_of_matrix_lem_7.2 le_rfl)))

theorem aux_eq_lem_3294 {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (aux_sym_3244 U) = aux_sym_3244 fun j => Z.red (U j) := by
  classical
  have hle : Z.red (aux_sym_3244 U) ≤ aux_sym_3244 fun j => Z.red (U j) := by
    refine le_iInf fun j => ?_
    let t : Matrix Unit J O := Matrix.of fun _ i => if i = j then 1 else 0
    have ht : toF t = (fun (_ : Unit) i => if i = j then (1 : 𝔽) else 0) := by
      ext _ i; simp only [t, toF, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    have ht' : t.map ι = (fun (_ : Unit) i => if i = j then (1 : aux_sym_7243 P) else 0) := by
      ext _ i; simp only [t, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    refine (Z.red.monotone (iInf_le _ j)).trans ?_
    have := Z.le_of_matrix_lem_91 t (U j)
    rw [ht, ht'] at this
    exact this
  refine AuxNs777.aux_eq_lem_4652 hle (le_of_eq ?_)
  rw [Z.aux_sym_9838, sum_eq_lem_866, sum_eq_lem_866]
  exact Finset.sum_congr rfl fun j _ => Z.aux_sym_9838 _

theorem aux_le_lem_5633 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) :
    (Z.auxDef_10034 𝔟).AuxNs586 ∧ (Z.auxDef_10034 𝔟).aux_sym_332 = 𝔟.aux_sym_332 ∧ (Z.auxDef_10034 𝔟).aux_sym_92 ≤ 𝔟.aux_sym_92 ∧
      ∀ e, Z.auxDef_9907 𝔟 e ≤ (Z.auxDef_10034 𝔟).b e := by
  have h0 : aux_sym_3844.aux_sym_6360 (𝔟.b 0) = 0 := AuxNs1519.aux_eq_zero_lem_495 _
  have hle : ∀ e : ℕ, aux_sym_3844.aux_sym_6360 (Z.auxDef_9907 𝔟 e) ≤ e * 𝔟.aux_sym_332 := by
    intro e
    have := 𝔟.aux_mono_lem_150 (Nat.zero_le e)
    simp only [auxDef_9907, Z.aux_sym_9838]
    simp only [Nat.cast_zero, zero_mul, h0] at this
    linarith
  have aux_sym_398 : ∀ s e, aux_sym_3844.aux_sym_6360 (M := R) ((Z.auxDef_9907 𝔟 e).map (aux_sym_8762 (aux_sym_283 s) e)) ≤ 𝔟.aux_sym_332 :=
    fun s e => aux_le_lem_7410 (Z.aux_lem_15767 𝔟) hle (aux_ne_zero_lem_898 s) e
  have hlg : ∀ e : ℕ, e * 𝔟.aux_sym_332 - 𝔟.aux_sym_92 ≤ aux_sym_3844.aux_sym_6360 (Z.auxDef_9907 𝔟 e) := by
    intro e
    simp only [auxDef_9907, Z.aux_sym_9838]
    have := le_ciSup h e
    unfold AuxNs4727.aux_sym_92
    linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := AuxNs4727.aux_lem_20550 (Z.aux_lem_15767 𝔟) 𝔟.aux_sym_332 𝔟.aux_sym_92 aux_sym_398 hlg
  exact ⟨h1, h2, h3, h4⟩

theorem aux_le_lem_1163 {𝔟 h_step_20252 : AuxNs4727 M} (h : 𝔟 ≤ h_step_20252) : Z.auxDef_10034 𝔟 ≤ Z.auxDef_10034 h_step_20252 := by
  rw [AuxNs4727.aux_iff_lem_16]
  intro e
  show (Z.auxDef_9907 𝔟).iSupProdDef e ≤ (Z.auxDef_9907 h_step_20252).iSupProdDef e
  rw [AuxNs1519.i_sup_eq_lem_44, AuxNs1519.i_sup_eq_lem_44]
  refine iSup_mono fun x => ?_
  exact AuxStruct26.Sub.aux_lem_427 _ (Z.red.monotone (AuxNs4727.aux_iff_lem_16.1 h _))

theorem aux_eq_lem_1563 (S : M.Sub Unit) : Z.auxDef_10034 (AuxNs4727.const S) = AuxNs4727.const (Z.red S) := by
  have aux_sym_9871 : Z.auxDef_9907 (AuxNs4727.const S) = (AuxNs4727.const (Z.red S)).b := by
    funext e
    exact Z.aux_eq_lem_3294 _
  apply AuxNs4727.ext
  show (Z.auxDef_9907 (AuxNs4727.const S)).iSupProdDef = _
  rw [aux_sym_9871]
  exact aux_sym_305.aux_eq_lem_15232 (AuxNs4727.const (Z.red S)).sat

end aux_sym_5890

end aux_sym_9833.Field
