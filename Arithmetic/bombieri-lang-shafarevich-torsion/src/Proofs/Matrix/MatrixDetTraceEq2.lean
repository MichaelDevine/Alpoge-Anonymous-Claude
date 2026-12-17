import Proofs.Matrix.MatrixTraceRingHom
import Proofs.NumberField.NumberFieldMatrixDet11
import Proofs.Matrix.MatrixDetFinrankLe2

namespace AuxNs4304

open Matrix

section
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ} {j' : Matrix κ' κ' ℝ}
  {E : Matrix κ κ ℤ} {g h d k t : ℕ} {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ}

omit [DecidableEq κ] in
private theorem AuxNs5872.eq_of_matrix_complex_lem_32 (p : AuxNs5872 P j) {ι : Type} {X Y : Matrix κ ι ℤ}
    (e : P * X.map ((↑) : ℤ → ℂ) = P * Y.map ((↑) : ℤ → ℂ)) : X = Y :=
  Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.aux_lem_114 (by
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rwa [complex_eq_of_matrix_lem_69, complex_eq_of_matrix_lem_69]))

omit [DecidableEq κ'] in
private theorem AuxNs5872.matrix_lem_41 (p : AuxNs5872 P j) (p' : AuxNs5872 P' j') {T : Matrix (Fin h) (Fin g) ℂ}
    (hT : ∀ m : κ → ℤ, ∃ m' : κ' → ℤ, P' *ᵥ (fun i => (m' i : ℂ)) = T *ᵥ P *ᵥ fun i => (m i : ℂ)) :
    ∃ a : Matrix κ' κ ℤ, P' * a.map ((↑) : ℤ → ℂ) = T * P ∧ a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) := by
  choose m hm using fun a => hT (Pi.single a 1)
  have he : P' * (Matrix.of fun a b => m b a).map ((↑) : ℤ → ℂ) = T * P := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  refine ⟨_, he, p'.aux_lem_114 ?_⟩
  rw [eq_of_matrix_lem_157, eq_of_matrix_lem_157, complex_eq_of_matrix_lem_69, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, p'.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

private theorem AuxNs1000.aux_sym_339 (H : AuxNs1000 j d) (e : d ∣ k) : AuxNs1000 j k := fun φ => by
  obtain ⟨c, rfl⟩ := e
  obtain ⟨b, hb⟩ := H (c • φ)
  exact ⟨b, fun a => by rw [hb]; simp [mul_assoc]⟩

private theorem AuxNs1974.aux_sym_339 (H : AuxNs1974 j E d) (e : d ∣ k) : AuxNs1974 j E k := by
  obtain ⟨c, rfl⟩ := e
  obtain ⟨E', hE⟩ := H.exponent
  exact ⟨H.alternating, H.positive, c • E', by rw [smul_mul_assoc, hE, smul_smul, mul_comm]⟩

private theorem AuxNs186.aux_decl_978 (hE : AuxNs186 j E) (hκ : Fintype.card κ ≤ t) (hS : AuxNs4926 j E t) :
    AuxNs1000 j (AuxNs5799.auxDef_14166 (t * t)) := fun φ => by
  obtain ⟨F, adjoint, norm⟩ := hE.aux_lem_30805
  have aux_sym_10555 : F.AuxNs1695 (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (matrixSubringComapDef j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨χ, hχ⟩ := aux_sym_10555.aux_lem_11435 (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) φ
  refine ⟨F.adjoint χ, fun a => ?_⟩
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, hE.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ hE.fld_1968])
  have symm : ((χ : Matrix κ κ ℤ) * (E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E)).trace =
      ((a : Matrix κ κ ℤ) * (E⁻¹ * (χ : Matrix κ κ ℤ)ᵀ * E)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, inv, hE.alternating,
      mul_neg, neg_mul_neg, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  have polar := norm_add_sq_real (F.embed a) (F.embed χ)
  rw [← map_add, norm, norm, norm, hχ] at polar
  simp only [matrixTraceDef, Subring.coe_add, transpose_add, mul_add, add_mul, trace_add, symm] at polar
  rw [adjoint]
  refine Int.cast_injective (α := ℝ) ?_
  push_cast at polar ⊢
  linarith

private theorem AuxNs1000.aux_lem_498 (H : AuxNs1000 j' d) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ} (AB : A * B = 1)
    (hA : A.map ((↑) : ℤ → ℝ) * j' = j * A.map ((↑) : ℤ → ℝ)) (hB : B.map ((↑) : ℤ → ℝ) * j = j' * B.map ((↑) : ℤ → ℝ)) :
    AuxNs1000 j d := fun φ => by
  have down : ∀ x : matrixSubringComapDef j', A * x.1 * B ∈ matrixSubringComapDef j := fun x => aux_iff_lem_891.1 <| by
    rw [AuxNs246, aux_eq_lem_6163, aux_eq_lem_6163, Matrix.mul_assoc, hB, Matrix.mul_assoc, ← Matrix.mul_assoc _ j',
      aux_iff_lem_891.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA]
    simp only [Matrix.mul_assoc]
  have up : ∀ x : matrixSubringComapDef j, B * x.1 * A ∈ matrixSubringComapDef j' := fun x => aux_iff_lem_891.1 <| by
    rw [AuxNs246, aux_eq_lem_6163, aux_eq_lem_6163, Matrix.mul_assoc, hA, Matrix.mul_assoc, ← Matrix.mul_assoc _ j,
      aux_iff_lem_891.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB]
    simp only [Matrix.mul_assoc]
  obtain ⟨b, hb⟩ := H (φ.comp (AddMonoidHom.mk' (fun x => ⟨_, down x⟩) fun x y =>
    Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])))
  refine ⟨⟨_, down b⟩, fun a => ?_⟩
  have e : (⟨_, down ⟨_, up a⟩⟩ : matrixSubringComapDef j) = a := Subtype.ext <| by
    simp only [Matrix.mul_assoc, AB, Matrix.mul_one]
    rw [← Matrix.mul_assoc, AB, Matrix.one_mul]
  refine Eq.trans ?_ ((hb ⟨_, up a⟩).trans (congrArg (fun x => (d : ℤ) * φ x) e))
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm B]
  simp only [Matrix.mul_assoc]

private theorem AuxNs186.aux_decl_258 {j' : Matrix κ κ ℝ} (hE : AuxNs186 j' E) {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0)
    (aux_sym_7604 : D * C = k • 1) (aux_sym_4261 : C * D = k • 1) (hC : C.map (↑) * j = j' * C.map (↑)) :
    AuxNs1974 j (Cᵀ * E * C) (k * k) := by
  refine ⟨?_, ?_, D * E⁻¹ * Dᵀ, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hE.alternating, neg_mul, mul_neg, mul_assoc]
  · have inj : Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      have e' := congrArg (D.map ((↑) : ℤ → ℝ) *ᵥ ·) e
      have c : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
        (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
      simp only [mulVec_mulVec, ← aux_eq_lem_6163, aux_sym_7604, c, smul_mulVec, one_mulVec] at e'
      exact nsmul_right_injective k₀ e'
    have := hE.positive.conjTranspose_mul_mul_same inj
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← hC, transpose_mul, ← transpose_map,
      mul_assoc, mul_assoc, ← aux_eq_lem_6163, ← aux_eq_lem_6163, ← mul_assoc] at this
  · rw [mul_assoc Cᵀ, mul_assoc _ Dᵀ, ← mul_assoc Dᵀ, ← transpose_mul, aux_sym_4261, transpose_smul, transpose_one, smul_one_mul,
      mul_smul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ hE.fld_1968, aux_sym_7604, smul_smul]

private theorem AuxNs6634.aux_decl_978 {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ} (f : AuxNs6634 Λ Ω)
    (p : AuxNs5872 P j) (aux_sym_5846 : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ, z = P *ᵥ fun i => (m i : ℂ)) {j'}
    (p' : AuxNs5872 (matrixComplexDef_84 Ω) j') (H : AuxNs1000 j' d) : AuxNs1000 j d := by
  obtain ⟨-, N, Q, h_step_45585, hQ, hN⟩ := f
  obtain ⟨A, hA, aux_sym_966⟩ := p'.matrix_lem_41 p (T := Q) fun m =>
    ((aux_sym_5846 _).1 (hQ _ (aux_iff_lem_123.2 ⟨m, rfl⟩))).imp fun _ => Eq.symm
  obtain ⟨B, hB, h_step_35810⟩ := p.matrix_lem_41 p' (T := N) fun m => aux_iff_lem_123.1 ((hN _).1 ((aux_sym_5846 _).2 ⟨m, rfl⟩))
  refine H.aux_lem_498 (p.eq_of_matrix_complex_lem_32 ?_) aux_sym_966 h_step_35810
  rw [aux_eq_lem_6163, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, h_step_45585,
    Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul, Matrix.mul_one]

private theorem AuxNs5040.exists_of_matrix_complex_lem {Λ : AddSubgroup (Fin g → ℂ)} (c : AuxNs5040 Λ k) (k₀ : k ≠ 0)
    {P : Matrix (Fin g) (AuxNs257 g) ℂ} {j} (p : AuxNs5872 P j)
    (aux_sym_5846 : ∀ z, z ∈ Λ ↔ ∃ m : AuxNs257 g → ℤ, z = P *ᵥ fun i => (m i : ℂ)) : ∃ E, AuxNs1974 j E (k * k) := by
  obtain ⟨Ω, N, h_step_54887, N₀, h₁, h₂⟩ := c
  obtain ⟨j', p', pr⟩ := exists_of_matrix_complex_lem_16 h_step_54887
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨C, hC, h_step_748⟩ := p.matrix_lem_41 p' (T := N⁻¹) fun m => aux_iff_lem_123.1 (h₁ _ ((aux_sym_5846 _).2
    ⟨m, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩))
  obtain ⟨D, hD, -⟩ := p'.matrix_lem_41 p (T := k • N) fun m =>
    ((aux_sym_5846 _).1 (h₂ _ (aux_iff_lem_123.2 ⟨m, rfl⟩))).imp fun _ e => e.symm.trans (smul_mulVec _ _ _).symm
  have c : (k • (1 : Matrix (AuxNs257 g) (AuxNs257 g) ℤ)).map ((↑) : ℤ → ℂ) = k • 1 :=
    (map_nsmul (Int.castRingHom ℂ).mapMatrix k 1).trans (by rw [map_one])
  refine ⟨_, pr.aux_decl_258 (D := D) k₀ (p.eq_of_matrix_complex_lem_32 ?_) (p'.eq_of_matrix_complex_lem_32 ?_) h_step_748⟩
  · rw [aux_eq_lem_6163, ← Matrix.mul_assoc, hD, Matrix.mul_assoc, hC, c, Matrix.smul_mul,
      mul_nonsing_inv_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]
  · rw [aux_eq_lem_6163, ← Matrix.mul_assoc, hC, Matrix.mul_assoc, hD, c, Matrix.smul_mul, Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]

end

theorem of_computable_lem_27 {β : ℕ → ℕ} (hβ : Computable β) (s : AuxNs3176 β) : computableDef_148 β := by
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨H, hH, f⟩ := aux_decl_115
  let t : ℕ → ℕ := fun n => S n + 16 * β n
  have ht : Computable t := by fun_prop
  have hs : Computable fun n => t n * t n := aux_sym_9224.aux_sym_7783.mul ht ht
  have hk : Computable fun n => (H (t n)).factorial := aux_sym_9224.aux_sym_7783.aux_decl_18 (hH.comp ht)
  refine ⟨fun n => (t n * t n).factorial * (t n * t n * (t n * t n) + 1) ^ (t n * t n) +
    (H (t n)).factorial * (H (t n)).factorial, aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.mul (aux_sym_9224.aux_sym_7783.aux_decl_18 hs)
      (aux_sym_9224.aux_sym_7783.pow (aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.mul hs hs) (.const 1)) hs)) (aux_sym_9224.aux_sym_7783.mul hk hk),
    fun n K _ A e g F hb hd hK good => ?_⟩
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, aux_sym_5201, span⟩ := s n K A _ _ _ _ hb hd hK good F.exp_fld_19
  obtain ⟨j', aux_sym_745, pr⟩ := exists_of_matrix_complex_lem_16 fac.1
  obtain rfl : j = j' := aux_sym_5201.aux_lem_114 (aux_sym_5201.1.trans aux_sym_745.1.symm)
  have card : Fintype.card (Fin (8 * SchemeGaloisNs.dim A) ⊕ Fin (8 * SchemeGaloisNs.dim A)) ≤ t n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact le_add_left (by omega)
  replace span : AuxNs4926 j (-J _ ℤ) (t n) := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (Nat.le_add_right _ _)))) h.2⟩
  exact ⟨(fac.aux_decl_978 F.fld_501 F.kernel aux_sym_5201 (pr.aux_decl_978 card span)).aux_sym_339
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)),
    ((fac.of_matrix_complex_lem_43 aux_sym_5201 (Nat.factorial_ne_zero _) (f _ j _ _ card pr span)).exists_of_matrix_complex_lem
      (Nat.factorial_ne_zero _) F.fld_501 F.kernel).imp
      fun E h => h.aux_sym_339 (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

end AuxNs4304
