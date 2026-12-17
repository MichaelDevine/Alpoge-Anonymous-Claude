import Proofs.Matrix.MatrixDetSubmodule48

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.R
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_1830 AuxNs173 aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open AuxStruct23 (aux_sym_304)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 up aux_eq_lem_6066)
open aux_sym_6671.aux_sym_10278.T (clear complex_eq_of_matrix_lem_94 aux_eq_lem_5979)
variable {g : ℕ} {σ σ' : aux_sym_3628 g}

open scoped MatrixOrder in
theorem aux_sym_1026 {ι : Type} [Fintype ι] [DecidableEq ι] {Q N : Matrix ι ι ℝ} (h : Q.PosDef) (n : N.PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ N *ᵥ v ≤ (Q⁻¹ * N).trace * v ⬝ᵥ Q *ᵥ v := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 n.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, trace_mul_comm, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := aux_lem_24476 h.posSemidef v (Q⁻¹ *ᵥ A i)
  rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec, sq, dotProduct_comm v, mul_comm (_ ⬝ᵥ Q *ᵥ v),
    dotProduct_comm _ (A i)] at this
  exact this
theorem aux_lem_1546 {ι d : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℤ) (S : Matrix ι d ℤ) :
    (F * S).map (Int.cast : ℤ → ℂ) = aux_sym_10798 F * S.map (Int.cast : ℤ → ℂ) := Matrix.map_mul (f := Int.castRingHom ℂ)
theorem aux_lem_19258 (h : σ ∈ aux_sym_5808 g) (h' : σ' ∈ aux_sym_5808 g) {N : ℕ} {φ : AuxNs196 g ℚ} (i : AuxNs2893 N σ σ' φ) : ∃ (Λ : aux_sym_3628 g) (F : AuxNs196 g ℤ) (q : ℕ),
    aux_sym_9036 σ' * aux_sym_9701 φ = Λ * aux_sym_9036 σ ∧ 0 < q ∧ q ≤ N ∧ Λ.det ≠ 0 ∧ (∀ S, aux_sym_6886 σ' (F * S) = q ^ g * Λ.det * aux_sym_6886 σ S) ∧ ∀ s,
      |(matrixDef_73 F *ᵥ s) ⬝ᵥ (J (Fin g) ℝ * aux_sym_822 σ') *ᵥ (matrixDef_73 F *ᵥ s)| ≤ N ^ 3 * |s ⬝ᵥ (J (Fin g) ℝ * aux_sym_822 σ) *ᵥ s| := by
  obtain ⟨aux_sym_5027, ⟨q, q0, aux_sym_1323, hq⟩, aux_sym_8154, c⟩ := i
  obtain ⟨F, hF : aux_sym_345 F = _⟩ := clear hq
  have r1 : aux_sym_267 (toR φ) = aux_sym_9701 φ := Matrix.ext fun i j => ofReal_ratCast _
  have e := aux_sym_3937 (τ := σ) (Y := aux_sym_9036 σ' * aux_sym_9701 φ) (by
    have := congrArg (fun M => aux_sym_9036 σ' * aux_sym_267 M * aux_sym_1179 σ) c
    simp only [map_mul, r1, ← Matrix.mul_assoc (aux_sym_9036 σ'), (aux_sym_7358 h').2.2.1, Matrix.mul_assoc _ (aux_sym_267 (aux_sym_822 σ)), (aux_sym_7358 h).2.1, Matrix.smul_mul,
      Matrix.mul_smul] at this
    refine (smul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
    linear_combination (norm := module) this)
  refine ⟨_, F, q, e, q0, aux_sym_1323, left_ne_zero_of_mul (b := (aux_sym_9036 σ * (aux_sym_9701 φ⁻¹ * fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g) :) :).det) ?_, fun S => ?_,
    fun s => ?_⟩
  · rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_9701 φ), ← T.aux_eq_lem_11993, mul_nonsing_inv _ aux_sym_5027.isUnit,
      ← aux_sym_9078.aux_sym_7320.T.aux_eq_lem_9282, aux_eq_lem_5979, map_one, Matrix.one_mul, aux_sym_9036, fromCols_mul_fromRows]
    simp
  · generalize (aux_sym_9036 σ' * aux_sym_9701 φ).toCols₁ = Λ at e
    rw [aux_sym_6886, aux_sym_6886, aux_lem_1546, ← aux_eq_lem_5979, hF, complex_eq_of_matrix_lem_94,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, e, Matrix.mul_assoc, det_smul, det_mul, Fintype.card_fin, Rat.cast_natCast,
      mul_assoc]
  obtain ⟨-, aux_sym_7635, aux_sym_4725, -⟩ := (aux_lem_18853 g).1 σ h
  obtain ⟨-, aux_sym_7167, aux_sym_4350, -⟩ := (aux_lem_18853 g).1 σ' h'
  have k : ∀ σ ∈ aux_sym_5808 g, ∀ s, |s ⬝ᵥ (J (Fin g) ℝ * aux_sym_822 σ) *ᵥ s| = s ⬝ᵥ aux_sym_9078.aux_sym_9137 σ *ᵥ s := fun σ h s => by
    rw [← abs_neg, ← dotProduct_neg, ← neg_mulVec]
    exact abs_of_nonneg (((aux_lem_18853 g).1 σ h).2.2.1.posSemidef.dotProduct_mulVec_nonneg s)
  have c2 : (toR φ)ᴴ * aux_sym_9078.aux_sym_9137 σ' * toR φ = aux_sym_9078.aux_sym_9137 σ * -toR (J (Fin g) ℚ * φᵀ * J (Fin g) ℚ * φ) := by
    have := congrArg transpose c
    rw [transpose_mul, transpose_mul] at this
    rw [aux_sym_9078.aux_sym_9137, aux_sym_9078.aux_sym_9137, ← eq_neg_of_add_eq_zero_left aux_sym_7635, ← eq_neg_of_add_eq_zero_left aux_sym_7167, conjTranspose_eq_transpose_of_trivial,
      aux_sym_9078.aux_sym_7320.T.aux_eq_lem_4133, aux_sym_9078.aux_sym_7320.T.aux_eq_lem_4133, aux_sym_9078.aux_sym_7320.T.aux_eq_lem_4133, aux_sym_9078.aux_sym_7320.T.aux_eq_lem_7760, show toR φᵀ = (toR φ)ᵀ from rfl]
    linear_combination (norm := noncomm_ring) ((aux_sym_822 σ)ᵀ * J_squared (Fin g) ℝ * (toR φ)ᵀ - this) * J (Fin g) ℝ * toR φ
  have := aux_sym_1026 aux_sym_4725 (aux_sym_4350.posSemidef.conjTranspose_mul_mul_same (toR φ)) s
  nth_rw 2 [c2] at this
  rw [nonsing_inv_mul_cancel_left _ _ aux_sym_4725.det_pos.ne'.isUnit, trace_neg, aux_sym_9078.aux_sym_7320.T.trace_eq_lem_32, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial, vecMul_transpose] at this
  rw [k _ h, k _ h', ← aux_eq_lem_6066, hF, aux_sym_9078.aux_sym_7320.T.aux_eq_lem_5416, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Rat.cast_natCast, pow_three, mul_assoc, mul_assoc]
  have s0 : 0 ≤ s ⬝ᵥ aux_sym_9078.aux_sym_9137 σ *ᵥ s := k _ h s ▸ abs_nonneg _
  have s1 : 0 ≤ (toR φ *ᵥ s) ⬝ᵥ aux_sym_9078.aux_sym_9137 σ' *ᵥ toR φ *ᵥ s := k _ h' _ ▸ abs_nonneg _
  gcongr
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_8154) s0)

theorem aux_sym_5342 : aux_sym_6529.auxDef_7529 := fun aux_sym_4711 aux_sym_3836 aux_sym_6077 is g => by
  obtain ⟨M₀, m0, aux_sym_6077⟩ := aux_sym_6077 g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, aux_sym_6077⟩ := aux_sym_6077 M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, aux_sym_3836⟩ := aux_sym_3836 n g q
  obtain ⟨h_step_17870, aux_sym_4711⟩ := aux_sym_4711 n
  obtain ⟨K, e1, e2, aux_sym_7858⟩ : ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * h_step_17870 ≤ K := ⟨c₁ + (3 + 2 * c₄) + 2 * h_step_17870, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, aux_sym_2616⟩ : ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L :=
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 h_step_48746 γ φ y n1 s1 aux_sym_5336 hB h h' a f f' s i aux_sym_3336 h_step_105 aux_sym_3823 => ?_⟩
  have hy : y ∈ aux_sym_4831 D (aux_sym_1372 l) := ⟨s.1.1, f⟩
  have hy' : aux_sym_47 γ y ∈ aux_sym_4831 D (aux_sym_1372 l') := ⟨(aux_lem_15042 a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((aux_sym_3836 D l r τ B n1 s1 aux_sym_5336 h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, aux_sym_8753⟩ := U s
  obtain ⟨P, hP⟩ := (aux_sym_4711 D B n1 s1 aux_sym_5336 3 B y s.1).1
  obtain ⟨Λ, F, q₀, aux_sym_7635, q0, aux_sym_1323, h_step_25883, aux_sym_4725, aux_sym_5959⟩ := aux_lem_19258 (aux_sym_178 h hy) (aux_sym_178 h' hy') i
  have H := aux_sym_6077 _ (aux_sym_178 h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(aux_sym_8753 A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (aux_eq_lem_13430 _ _).symm.trans ((congrArg matrixDef_73 ((aux_sym_8753 A' m').2.2 A m)).trans (aux_eq_lem_13430 _ _))) _ u1).eq,
      by exact_mod_cast (aux_sym_8753 A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (aux_sym_178 h hy) _ (aux_sym_178 h' hy') φ B _ Λ (by positivity) i aux_sym_7635 H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, h_step_32677, ht'⟩ := aux_sym_3823 ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have aux_sym_9577 : (0 : ℝ) ≤ B := B.cast_nonneg
  have aux_sym_9368 : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have aux_sym_9616 : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have aux_sym_647 : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact aux_sym_5684 aux_sym_9368 l
  obtain ⟨I, hI⟩ := aux_ne_zero_lem_390 (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, aux_sym_8905 D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (det_complex_ne_zero_lem_4 hB hy.1).1
    rw [Matrix.mul_assoc, ← aux_eq_lem_2448 (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, det_prod_eq_of_matrix_lem_7] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [aux_sym_8905, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (aux_decl_228 (aux_sym_178 h hy) δ hδ (I j)).1.trans (aux_sym_9616 _)
  have w := fun j => (hP (I' j)).trans ((aux_sym_9616 _).trans (aux_sym_647 _ aux_sym_7858))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (aux_sym_647 _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (aux_eq_lem_7753 γ.1 (P.1ᵀ (I' j)))).trans (aux_eq_lem_16018 a y _)).trans_le (w j)⟩)
  have aux_sym_6438 := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (aux_sym_5959 _).trans ((aux_le_lem_395 aux_sym_9368 (pow_le_pow_left₀ aux_sym_9577 (by linarith) 3) (v j) (abs_nonneg _)).trans (aux_sym_647 _ e2)) using 3 <;>
      simp only [matrixDef_73, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have aux_sym_6135 : aux_sym_8905 D B₀ (aux_sym_47 γ y) (γ.1 * P.1.submatrix id I') * D.aux_sym_9256 (aux_sym_364 D γ) y = aux_sym_8905 D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := aux_sym_3577 hB a hy.1
    rw [aux_sym_8905, aux_sym_8905, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, aux_lem_1546,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (aux_sym_9261 D.L ℂ),
      Matrix.mul_assoc _ _ (aux_sym_10798 γ.1), show (aux_sym_10798 γ.1)ᵀ * aux_sym_9261 D.L ℂ * aux_sym_10798 γ.1 = _ from aux_eq_lem_15457 (aux_decl_416 a)]
  have aux_sym_9256 := aux_sym_8001 hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, aux_sym_4725] at a1 a2 a3 aux_sym_6438
  rw [← aux_sym_6135] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := aux_sym_9368.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (aux_le_lem_9298 aux_sym_9368 k).trans (aux_sym_5684 aux_sym_9368 l)
  have m₁ : ∀ {z}, aux_sym_1830 ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → aux_sym_1830 (((B + 2) ^ L) ^ 1) z := fun z => W.aux_sym_3091.mono z
    ((up aux_sym_9368 (by positivity) (by push_cast; rfl) c₁).trans ((aux_sym_5684 aux_sym_9368 f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => aux_sym_5406 t (d b (by omega)) (W.aux_sym_3091.mono (hs i) ((up aux_sym_9368 (by positivity) ((add_le_add ((up aux_sym_9368 (by positivity)
    (by push_cast; exact aux_sym_9616 _) c₂).trans (aux_sym_5684 aux_sym_9368 (Nat.le_succ _))) (x1 _)).trans (aux_decl_287 aux_sym_9368 _)) c₃).trans ((aux_sym_5684 aux_sym_9368 f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ aux_sym_9256) (mul_ne_zero aux_sym_3336 (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * aux_sym_8905 D B₀ (aux_sym_47 γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * aux_sym_6886 (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, h_step_32677, left_ne_zero_of_mul hI', hI, h_step_25883, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert aux_sym_10764 t (aux_lem_237 t (aux_lem_237 t (aux_lem_237 t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (aux_sym_5406 t (d b (by omega)) (aux_sym_5406 t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 aux_sym_1323).trans ((x1 0).trans (aux_sym_5684 aux_sym_9368 (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, aux_sym_5955, Int.cast_natCast]
    ring
  · convert aux_sym_10764 t (aux_lem_237 t (aux_lem_237 t (m₁ a1) (m₁ aux_sym_6438)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, aux_sym_5955, Pi.smul_apply, smul_eq_mul]
    ring

end aux_sym_6671.aux_sym_10278.R
