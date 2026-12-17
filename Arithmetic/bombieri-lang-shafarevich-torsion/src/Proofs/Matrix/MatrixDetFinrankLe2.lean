import Proofs.NumberField.NumberFieldMatrixDet10
import Proofs.Matrix.MatrixSubmoduleLinearMapEq6
import Proofs.Matrix.MatrixSubringNorm

namespace AuxNs5799

open RealInnerProductSpace Module Matrix

private theorem aux_le_lem_5809 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b * a) : a ≤ b := by
  by_contra! c
  nlinarith

namespace AuxNs180

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : AuxNs180 R V} {t : ℕ}
  [FiniteDimensional ℝ V]

theorem AuxNs1695.sum_le_of_finrank_lem (h : F.AuxNs1695 t) (ht : finrank ℝ V ≤ t) {e : R} (he : e * e = e) :
    ∃ (r : ℕ) (x : Fin r → R) (w : R), r ≤ t ∧ (∀ k, x k * e = x k) ∧
      w * ∑ k, F.adjoint (x k) * x k = (auxDef_5010 t).factorial • e := by
  let M : Submodule R R := LinearMap.eqLocus (LinearMap.toSpanSingleton R R e) LinearMap.id
  let u : M := ⟨e, he⟩
  have hu : ∀ m : M, (m : R) • u = m := fun m => Subtype.ext m.2
  obtain ⟨r, n, x, c, hr, n₀, hc, c1, c2⟩ := h.aux_lem_44 ht M
  choose χ hχ using fun l => h.aux_lem_11435 ht
    (((Pi.evalAddMonoidHom _ l).comp c).comp (LinearMap.toSpanSingleton R M u).toAddMonoidHom)
  replace hχ : ∀ l (m : M), ⟪F.embed m, F.embed (χ l)⟫ = auxDef_14166 t * c m l := fun l m =>
    (hχ l m).trans (congrArg (fun y => (auxDef_14166 t : ℝ) * c y l) (hu m))
  set s : M := ∑ k, F.adjoint (x k) • x k with hs
  have expand : ∀ a : R, a • s = ∑ k, (a * F.adjoint (x k)) • x k := fun a => by
    simp only [hs, Finset.smul_sum, mul_smul]
  have linear : ∀ z : Fin r → ℤ, c ((∑ l, z l • χ l) • s) = z ᵥ* of fun l => c (χ l • s) := fun z => by
    simp only [Finset.sum_smul, smul_assoc, map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have short : ∀ l k, ‖F.embed (χ l * F.adjoint (x k))‖ ≤ auxDef_14166 t * (auxDef_7805 t * (t + 2) ^ t) :=
    fun l k => by
      refine aux_le_lem_5809 (by positivity) ?_
      rw [← real_inner_self_eq_norm_sq, ← F.fld_2493, mul_assoc (auxDef_14166 t : ℝ)]
      exact (hχ l (_ • x k)).trans_le (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (c2 _ k l)) (Nat.cast_nonneg _))
  obtain ⟨G, hG⟩ := matrix_lem_147 (G := of fun l => c (χ l • s))
    (X := auxDef_7805 t * (t * (auxDef_14166 t * (auxDef_7805 t * (t + 2) ^ t) * (t + 2) ^ t))) (t := t)
    (fun e => by
      obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
      have pair : ∀ m : M, ⟪F.embed m, F.embed (∑ l, z l • χ l)⟫ = auxDef_14166 t * (z ⬝ᵥ c m : ℤ) := fun m => by
        rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul, mul_left_comm]
      have p := pair ((∑ l, z l • χ l) • s)
      rw [linear, hz, dotProduct_zero, Int.cast_zero, mul_zero, expand, Submodule.coe_sum, map_sum, sum_inner] at p
      simp only [Submodule.coe_smul, smul_eq_mul, F.fld_2493 (_ * _)] at p
      refine z₀ (funext fun k => ?_)
      have q := pair (x k)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg] at p
      rw [← one_mul (x k : R), F.fld_2493, inner_self_eq_zero.1 (p k (Finset.mem_univ k)), inner_zero_right, c1,
        dotProduct_single] at q
      simpa [auxDef_14166, Nat.factorial_ne_zero, n₀] using q)
    (fun l k => by
      rw [← Int.cast_le (R := ℝ), of_apply, expand, map_sum, Finset.sum_apply]
      push_cast
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        (c2 _ i k).trans (mul_le_mul_of_nonneg_left (short l i) (by positivity)))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)).trans_eq ?_
      ring)
    ((Fintype.card_fin r).trans_le hr)
  refine ⟨r, fun k => x k, ∑ l, (c u ᵥ* G) l • χ l, hr, fun k => (x k).2, ?_⟩
  have key : (∑ l, (c u ᵥ* G) l • χ l) • s = (auxDef_5010 t).factorial • u := hc <| by
    rw [linear, vecMul_vecMul, hG, vecMul_smul, vecMul_one, map_nsmul, auxDef_5010]
  simpa only [hs, Submodule.coe_smul, Submodule.coe_sum, smul_eq_mul, AddSubmonoidClass.coe_nsmul]
    using congrArg Subtype.val key

end AuxNs180

end AuxNs5799

namespace AuxNs4304

open Matrix AuxNs5799 aux_sym_9224

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {t k g : ℕ}

private theorem computable_lem_799 : Computable auxDef_5010 := by
  have hρ : Computable fun t : ℕ => (t + 2) ^ t := aux_sym_7783.pow (aux_sym_7783.add .id (.const 2)) .id
  have hd : Computable auxDef_14166 :=
    aux_sym_7783.aux_decl_18 (aux_sym_7783.mul (aux_sym_7783.aux_decl_18 .id) (aux_sym_7783.pow (aux_sym_7783.add (aux_sym_7783.mul .id .id) (.const 1)) .id))
  have hi : Computable aux_sym_2436 := aux_sym_7783.pow (aux_sym_7783.add (aux_sym_7783.mul (aux_sym_7783.mul (.const 2) .id) hρ) (.const 1)) .id
  have hc : Computable auxDef_7805 := aux_sym_7783.mul (aux_sym_7783.mul (.const 2) hi) (aux_sym_7783.aux_decl_18 hi)
  exact aux_sym_7783.mul (aux_sym_7783.aux_decl_18 .id)
    (aux_sym_7783.pow (aux_sym_7783.add (aux_sym_7783.mul hc (aux_sym_7783.mul .id (aux_sym_7783.mul (aux_sym_7783.mul hd (aux_sym_7783.mul hc hρ)) hρ))) (.const 1)) .id)

private theorem aux_le_lem_7192 (t : ℕ) : t ≤ (auxDef_5010 t).factorial :=
  ((Nat.self_le_factorial t).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans (Nat.self_le_factorial _)

theorem AuxNs186.matrix_sum_le_of_card_lem (hE : AuxNs186 j E) (hκ : Fintype.card κ ≤ t) (hS : AuxNs4926 j E t)
    (he : e ∈ matrixSubringComapDef j) (aux_sym_2758 : e * e = e) : ∃ r ≤ t * t, ∃ (x : Fin r → Matrix κ κ ℤ) (w : Matrix κ κ ℤ),
      (∀ i, x i ∈ matrixSubringComapDef j) ∧ (∀ i, x i * e = x i) ∧
        w * ∑ i, (x i)ᵀ * E * x i = (auxDef_5010 (t * t)).factorial • e := by
  obtain ⟨F, adjoint, norm⟩ := hE.aux_lem_30805
  have aux_sym_10555 : F.AuxNs1695 (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (matrixSubringComapDef j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hr, hx, hw⟩ := aux_sym_10555.sum_le_of_finrank_lem
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext aux_sym_2758)
  refine ⟨r, hr, fun i => x i, w * E⁻¹, fun i => (x i).2, fun i => congrArg Subtype.val (hx i), ?_⟩
  rw [mul_assoc, Finset.mul_sum]
  simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, adjoint, mul_assoc]
    using congrArg Subtype.val hw

theorem AuxNs186.sum_of_matrix_lem (hE : AuxNs186 j E) {r : ℕ} {x : Fin r → Matrix κ κ ℤ}
    (hx : ∀ i, x i ∈ matrixSubringComapDef j) : (jᵀ * (∑ i, (x i)ᵀ * E * x i).map ((↑) : ℤ → ℝ)).PosSemidef := by
  change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
  rw [map_sum, Finset.mul_sum]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  have c : j * _ = _ * j := hx i j rfl
  convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix (x i)) using 1
  rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← transpose_mul, c, transpose_mul]
  rfl

theorem AuxNs5872.aux_lem_8023 {P : Matrix (Fin g) κ ℂ} (p : AuxNs5872 P j) (he : e ∈ matrixSubringComapDef j) :
    ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P * e.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    have := congrFun (hx a) b
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using this⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ → ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key : ∀ Y : Matrix (Fin g) κ ℂ, Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y →
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ → ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := fun Y hY => by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, eq_of_matrix_lem_157, eq_of_matrix_lem_157, eq_of_matrix_lem_157,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.aux_lem_114 (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one])
  have c : j * e.map ((↑) : ℤ → ℝ) = e.map ((↑) : ℤ → ℝ) * j := he j rfl
  refine ⟨P * e.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← complex_eq_of_matrix_lem_69, Matrix.mul_assoc, ← eq_of_matrix_lem_157, ← c, eq_of_matrix_lem_157, ← Matrix.mul_assoc, p.1,
    Matrix.smul_mul]

theorem AuxNs5872.matrix_det_ne_zero_lem_35 {P : Matrix (Fin g) κ ℂ} (p : AuxNs5872 P j) (alt : Eᵀ = -E)
    (aux_sym_1035 : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosSemidef) (k₀ : k ≠ 0) {S : Matrix κ κ ℤ} (hS : S * E = k • 1) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ) (D : Matrix κ (Fin g ⊕ Fin g) ℤ),
      AuxNs2092.K.aux_sym_4990 Ω ∧ N.det ≠ 0 ∧ N * (matrixComplexDef_84 Ω * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E ∧
        C * D = k • 1 := by
  have scale : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ),
      (k • (1 : Matrix ι ι ℤ)).map ((↑) : ℤ → ℝ) *ᵥ x = k • x := fun x => by
    change (Int.castRingHom ℝ).mapMatrix _ *ᵥ x = _
    rw [map_nsmul, map_one, smul_mulVec, one_mulVec]
  obtain ⟨Ω, N, C, h_step_54887, hN, hP, hE⟩ := matrix_det_ne_zero_lem_33 p alt (aux_lem_875 p.aux_eq_lem_225 k₀ aux_sym_1035 fun x y hy =>
    ⟨S *ᵥ y, by rw [← eq_of_matrix_lem_692, ← hy, mulVec_mulVec, ← aux_eq_lem_6163, hS, scale]⟩)
  refine ⟨Ω, N, C, S * (Cᵀ * -J (Fin g) ℤ), h_step_54887, hN, hP, hE, ?_⟩
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hN))
  obtain ⟨j', p', -⟩ := exists_of_matrix_complex_lem_16 h_step_54887
  refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (Matrix.ext_iff_mulVec.2 fun m => ?_)
  obtain ⟨x, hx⟩ := p.2.2 (N *ᵥ matrixComplexDef_84 Ω *ᵥ fun i => (m i : ℂ))
  have hx' : P *ᵥ (fun i => (x i : ℂ)) = N *ᵥ matrixComplexDef_84 Ω *ᵥ fun i => (m i : ℂ) := hx
  rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, complex_eq_of_matrix_lem_62] at hx'
  obtain rfl : C.map ((↑) : ℤ → ℝ) *ᵥ x = m := p'.2.1 (inj hx')
  change Matrix.map _ _ *ᵥ _ = Matrix.map _ _ *ᵥ _
  rw [scale, mulVec_mulVec, ← aux_eq_lem_6163, Matrix.mul_assoc C, Matrix.mul_assoc S, hE, hS, aux_eq_lem_6163,
    ← mulVec_mulVec, scale, mulVec_smul]

theorem matrix_complex_iff_lem_2 {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (h_step_43046 : Q * M = 1)
    (hQ : ∀ z ∈ auxDef_170 Ω, Q *ᵥ z ∈ Λ) (hM : ∀ z, z ∈ Λ ↔ M *ᵥ z ∈ auxDef_170 Ω) {j}
    (p : AuxNs5872 (matrixComplexDef_84 Ω) j) : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin h ⊕ Fin h) ℤ)
      (B : Matrix (Fin h ⊕ Fin h) (Fin r) ℤ) (P : Matrix (Fin g) (Fin r) ℂ), B * A ∈ matrixSubringComapDef j ∧ A * B = 1 ∧
        AuxNs5872 P (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ → ℝ)) ∧
          M * P = matrixComplexDef_84 Ω * B.map ((↑) : ℤ → ℂ) ∧ ∀ z, z ∈ Λ ↔ ∃ m : Fin r → ℤ, P *ᵥ ((↑) ∘ m) = z := by
  obtain ⟨e, aux_sym_2758, he⟩ := p.complex_eq_of_matrix_lem_6 (T := M * Q) fun z hz => by
    rw [← mulVec_mulVec]; exact (hM _).1 (hQ z hz)
  set P := matrixComplexDef_84 Ω with hP
  have h_step_53775 : Q * P * e.map ((↑) : ℤ → ℂ) = Q * P := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_step_43046, Matrix.one_mul]
  have idem : e * e = e := by
    refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.aux_lem_114 ?_)
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rw [complex_eq_of_matrix_lem_69, complex_eq_of_matrix_lem_69, aux_eq_lem_6163, ← Matrix.mul_assoc, he, Matrix.mul_assoc M,
      Matrix.mul_assoc M, h_step_53775]
  obtain ⟨r, A, B, aux_sym_4949, AB⟩ := matrix_eq_lem_22 idem
  have eB : e * B = B := by rw [← aux_sym_4949, Matrix.mul_assoc, AB, Matrix.mul_one]
  have h_step_51584 : ∀ x : Fin r → ℝ, A.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, ← aux_eq_lem_6163, AB, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  have aux_sym_5201 : AuxNs5872 (Q * P * B.map ((↑) : ℤ → ℂ)) (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ → ℝ)) := by
    refine ⟨?_, fun x y hxy => ?_, fun z => ?_⟩
    · rw [eq_of_matrix_lem_157, eq_of_matrix_lem_157, complex_eq_of_matrix_lem_69, complex_eq_of_matrix_lem_69, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc (Q * P), ← aux_eq_lem_6163, aux_sym_4949, h_step_53775, Matrix.mul_assoc Q, p.1,
        Matrix.mul_smul, Matrix.smul_mul]
    · have key : ∀ x : Fin r → ℝ, M *ᵥ (Q * P * B.map ((↑) : ℤ → ℂ)) *ᵥ (fun i => (x i : ℂ)) =
          P *ᵥ fun i => ((B.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := fun x => by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← aux_eq_lem_6163, eB,
          ← mulVec_mulVec, complex_eq_of_matrix_lem_62]
      have := congrArg (M *ᵥ ·) hxy
      simp only [key] at this
      rw [← h_step_51584 x, ← h_step_51584 y, p.2.1 this]
    · obtain ⟨y, hy⟩ := p.2.2 (M *ᵥ z)
      refine ⟨A.map ((↑) : ℤ → ℝ) *ᵥ y, ?_⟩
      have hy' : P *ᵥ (fun i => (y i : ℂ)) = M *ᵥ z := hy
      change _ *ᵥ (fun i => ((A.map ((↑) : ℤ → ℝ) *ᵥ y) i : ℂ)) = z
      rw [← complex_eq_of_matrix_lem_62, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← aux_eq_lem_6163, aux_sym_4949, h_step_53775,
        ← mulVec_mulVec, hy', mulVec_mulVec, h_step_43046, one_mulVec]
  refine ⟨r, A, B, _, aux_sym_4949 ▸ aux_sym_2758, AB, aux_sym_5201, ?_, fun z => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← aux_eq_lem_6163, eB]
  · constructor
    · intro hz
      obtain ⟨m, hm⟩ := aux_iff_lem_123.1 ((hM z).1 hz)
      refine ⟨A *ᵥ m, ?_⟩
      rw [← eq_of_matrix_lem_692, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← aux_eq_lem_6163, aux_sym_4949, h_step_53775,
        ← mulVec_mulVec]
      exact (congrArg (Q *ᵥ ·) hm).trans (by simp only [mulVec_mulVec, h_step_43046, one_mulVec])
    · rintro ⟨m, rfl⟩
      rw [← mulVec_mulVec, ← mulVec_mulVec, eq_of_matrix_lem_692]
      exact hQ _ (aux_iff_lem_123.2 ⟨_, rfl⟩)

theorem aux_lem_31570 : matrixDetComplexDef_67 := by
  refine ⟨fun t => auxDef_5010 (t * t), computable_lem_799.comp (aux_sym_7783.mul .id .id),
    fun g h t Λ W j ht ⟨hW, M, Q, h_step_43046, hQ, hM⟩ p hS => ?_⟩
  obtain ⟨j', p', hE⟩ := exists_of_matrix_complex_lem_16 hW
  obtain rfl : j = j' := p.aux_lem_114 (p.1.trans p'.1.symm)
  obtain ⟨n, A, B, P, aux_sym_2758, AB, aux_sym_5201, h_step_37566, aux_sym_5846⟩ := matrix_complex_iff_lem_2 h_step_43046 hQ hM p
  obtain ⟨r, hr, x, w, hx, aux_sym_4502, hw⟩ := hE.matrix_sum_le_of_card_lem (by simpa [two_mul] using ht) hS aux_sym_2758
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, AB, Matrix.one_mul])
  replace hr := hr.trans (aux_le_lem_7192 _)
  have aux_sym_1035 := hE.sum_of_matrix_lem hx
  have k₀ := (auxDef_5010 (t * t)).factorial_ne_zero
  generalize (auxDef_5010 (t * t)).factorial = k at hr hw k₀ ⊢
  obtain ⟨G, hG⟩ : ∃ G, ∑ i, (x i)ᵀ * -J (Fin h) ℤ * x i = G := ⟨_, rfl⟩
  have alt : Gᵀ = -G := by simp [← hG, transpose_sum, mul_assoc]
  have AE : Aᵀ * (Bᵀ * G * B) = G * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← hG, Finset.mul_sum]
    simp only [← mul_assoc, ← transpose_mul, aux_sym_4502]
  rw [hG] at hw aux_sym_1035
  obtain ⟨Ω, N, C, D, h_step_54887, hN, hP, hC, aux_sym_4261⟩ := aux_sym_5201.matrix_det_ne_zero_lem_35 (E := Bᵀ * G * B) (S := A * w * Aᵀ)
    (by rw [transpose_mul, transpose_mul, transpose_transpose, alt, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc])
    (by
      have := aux_sym_1035.conjTranspose_mul_mul_same (B.map ((↑) : ℤ → ℝ))
      rw [conjTranspose_eq_transpose_of_trivial] at this
      rwa [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map (M := A),
        ← aux_eq_lem_6163, AE, aux_eq_lem_6163, ← Matrix.mul_assoc jᵀ, ← Matrix.mul_assoc]) k₀
    (by rw [Matrix.mul_assoc, AE, Matrix.mul_assoc, ← Matrix.mul_assoc w, hw, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, AB, Matrix.mul_one, AB])
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hN))
  have PD : P * D.map ((↑) : ℤ → ℂ) = k • (N * matrixComplexDef_84 Ω) := by
    rw [← hP, Matrix.mul_assoc, Matrix.mul_assoc, ← aux_eq_lem_6163, aux_sym_4261]
    change N * (_ * (Int.castRingHom ℂ).mapMatrix _) = _
    rw [map_nsmul, map_one, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  choose T hT using fun i => p.aux_lem_8023 (hx i)
  refine ⟨Ω, N, h_step_54887, hN, fun z hz => ?_, fun z hz => ?_, r, hr, fun i => k • (T i * M * N), fun i => x i * B * D,
    fun i => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := (aux_sym_5846 _).1 hz
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, eq_of_matrix_lem_692] at hm
    exact ⟨C *ᵥ m, inj hm⟩
  · obtain ⟨m, rfl⟩ := aux_iff_lem_123.1 hz
    refine (aux_sym_5846 _).2 ⟨D *ᵥ m, ?_⟩
    rw [← eq_of_matrix_lem_692, mulVec_mulVec, PD, mulVec_mulVec, smul_mulVec]
    rfl
  · rw [aux_eq_lem_6163, aux_eq_lem_6163, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hT, Matrix.mul_assoc (T i) _ (B.map _),
      ← h_step_37566, Matrix.mul_assoc (T i) _ (D.map _), Matrix.mul_assoc M, PD]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  · have sum : ∑ i, (x i * B * D)ᵀ * -J (Fin h) ℤ * (x i * B * D) = Dᵀ * (Bᵀ * G * B) * D := by
      simp only [← hG, Matrix.mul_sum, Matrix.sum_mul, transpose_mul, Matrix.mul_assoc]
    rw [← hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, aux_sym_4261, transpose_smul,
      transpose_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, ← pow_two] at sum
    refine neg_injective ?_
    simpa only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, smul_neg] using sum

end AuxNs4304
