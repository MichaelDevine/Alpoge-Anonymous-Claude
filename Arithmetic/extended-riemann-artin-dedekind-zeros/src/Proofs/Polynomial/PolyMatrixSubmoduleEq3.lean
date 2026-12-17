module

public import Proofs.Polynomial.PolyMatrix3
public import Proofs.Polynomial.PolyMatrixFinsetEq3
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Polynomial.PolyMatrixFinset9
public import Proofs.Matrix.MatrixFinsetEq5
public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Matrix.MatrixSubmoduleFinsetEq4
public import Proofs.Measure.MeasureMatrixDetLe7
public import Proofs.Matrix.MatrixSubmoduleLinearMapEq23

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.PolyMatrixNs6

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

section auxDef_4178

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]

theorem matrix_eq_lem_111 (K : Matrix m n ℚ) (T : Matrix p n ℚ)
    (h : ∀ x, K *ᵥ x = 0 → T *ᵥ x = 0) : ∃ H : Matrix p m ℚ, T = H * K := by
  have hle : LinearMap.ker (Matrix.toLin' K) ≤ LinearMap.ker (Matrix.toLin' T) := fun x hx => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
    exact h x hx
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
    ((LinearMap.ker (Matrix.toLin' K)).liftQ (Matrix.toLin' T) hle ∘ₗ
      (Matrix.toLin' K).quotKerEquivRange.symm.toLinearMap)
  refine ⟨LinearMap.toMatrix' ψ, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have hx := LinearMap.congr_fun hψ ⟨Matrix.toLin' K x, LinearMap.mem_range_self _ x⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at hx
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply, hx, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply]

end auxDef_4178

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem aux_ne_zero_lem_217 (v : Fin k) : F.aux_sym_8326 v ≠ 0 := by
  unfold AuxNs5834.aux_sym_8326 AuxNs5834.polyFinsetProdDef_3
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hw).1 (F.inj h).symm

theorem matrix_eq_lem_289 : ∃ L : Matrix (Fin (2 * F.aux_sym_7579) × Fin k) (Fin (k * (2 * F.aux_sym_7579))) ℚ,
    L * aux_sym_9362 ℚ F.AuxNs51 = 1 := by
  choose Q hQ using fun v => aux_sym_10207.aux_sym_4778.AuxNs5911.matrix_eq_lem_202 F v
  refine ⟨Matrix.of fun aux_sym_1850 r => ((F.aux_sym_8326 aux_sym_1850.2 : ℚ) ^ (2 * (2 * F.aux_sym_7579)))⁻¹ * (Q aux_sym_1850.2 aux_sym_1850.1 r : ℚ), ?_⟩
  ext ⟨i, v⟩ ⟨j, w⟩
  have hd : ((F.aux_sym_8326 v : ℚ) ^ (2 * (2 * F.aux_sym_7579))) ≠ 0 :=
    pow_ne_zero _ (Int.cast_ne_zero.mpr (aux_ne_zero_lem_217 F v))
  have h : ∑ r, (Q v i r : ℚ) * (F.AuxNs51 r (j, w) : ℚ) =
      (F.aux_sym_8326 v : ℚ) ^ (2 * (2 * F.aux_sym_7579)) * (if (j, w) = (i, v) then 1 else 0) := by
    have e1 : ∑ r, (Q v i r : ℚ) * (F.AuxNs51 r (j, w) : ℚ) = (((Q v * F.AuxNs51) i (j, w) : ℤ) : ℚ) := by
      rw [Matrix.mul_apply]
      push_cast
      rfl
    rw [e1, hQ v]
    simp only [Matrix.smul_apply, aux_sym_10991, smul_eq_mul]
    split_ifs <;> simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [aux_sym_9362, Matrix.map_apply, Matrix.of_apply]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, h, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  by_cases h_step_26083 : (j, w) = (i, v)
  · rw [if_pos h_step_26083, if_pos h_step_26083.symm]
  · rw [if_neg h_step_26083, if_neg fun h' => h_step_26083 h'.symm]

def matrixDef_220 (a : ℕ) : Matrix (Fin (2 * F.aux_sym_7579) × Fin k) (Fin (2 * F.aux_sym_7579) × Fin k) ℚ :=
  diagonal fun aux_sym_10603 => (a : ℚ) ^ ((2 * F.aux_sym_7579 - aux_sym_10603.1 : ℕ) : ℤ)

theorem aux_eq_lem_915 {a : ℕ} (ha : 1 ≤ a) : F.aux_sym_235 a * matrixDef_220 F a = 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [AuxNs5834.aux_sym_235, matrixDef_220, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext aux_sym_10603
  rw [← zpow_add₀ ha', neg_add_cancel, zpow_zero]

theorem aux_eq_lem_1565 {a : ℕ} (ha : 1 ≤ a) : matrixDef_220 F a * F.aux_sym_235 a = 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [AuxNs5834.aux_sym_235, matrixDef_220, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext aux_sym_10603
  rw [← zpow_add₀ ha', add_neg_cancel, zpow_zero]

theorem aux_le_lem_1926 (w : Fin (2 * F.aux_sym_7579) × Fin k → ℚ) :
    (F.S.map (diagonal w) : A.M.Sub (Fin (2 * F.aux_sym_7579) × Fin k)) ≤ F.S := by
  rw [AuxStruct26.Sub.aux_iff_lem_969]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.mp hy
  rw [AuxNs5834.S, AuxStruct26.Sub.aux_sym_46] at hx ⊢
  intro v
  have hxv := hx v
  unfold aux_sym_640 at hxv ⊢
  rw [aux_sym_10033.aux_iff_lem_857] at hxv ⊢
  intro j
  have e : (fun _ : Unit => aux_sym_47 A.M.W (diagonal w) x (j, v)) = w (j, v) • (fun _ : Unit => x (j, v)) := by
    funext _
    simp [aux_sym_9294, diagonal_apply]
  exact e ▸ Submodule.smul_mem _ _ (hxv j)

theorem aux_eq_lem_13853 {a : ℕ} (ha : 1 ≤ a) : (F.S.map (F.aux_sym_235 a) : A.M.Sub (Fin (2 * F.aux_sym_7579) × Fin k)) = F.S := by
  refine le_antisymm (aux_le_lem_1926 F _) ?_
  calc F.S = (F.S.map (matrixDef_220 F a)).map (F.aux_sym_235 a) := by
        rw [AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_915 F ha, AuxStruct26.Sub.aux_lem_78]
    _ ≤ F.S.map (F.aux_sym_235 a) := AuxStruct26.Sub.aux_lem_91 _ (aux_le_lem_1926 F _)

theorem matrix_eq_lem_134 {a : ℕ} (ha : 1 ≤ a) :
    ∃ aux_sym_8813 : Matrix (Fin (2 * F.aux_sym_7579) × Fin k) (Fin (k * (2 * F.aux_sym_7579))) ℚ,
      aux_sym_8813 * (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) = 1 ∧ (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) * aux_sym_8813 = 1 := by
  obtain ⟨L, hL⟩ := matrix_eq_lem_289 F
  have h1 : (matrixDef_220 F a * L) * (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul, aux_eq_lem_1565 F ha]
  refine ⟨matrixDef_220 F a * L, h1, ?_⟩
  exact (Matrix.mul_eq_one_comm_of_equiv
    ((finCongr (Nat.mul_comm k (2 * F.aux_sym_7579))).trans finProdFinEquiv.symm).symm).mp h1

theorem aux_lem_7880 : A.AuxNs457 F.S := by
  unfold AuxNs5834.S
  exact aux_lem_31152 fun v => by unfold aux_sym_640; exact aux_lem_25029 fun i => (F.E.fin v).2 _

def polyDef_84 (a : ℕ) (c : Fin k) (m : ℕ) : ℤ[X] :=
  C (a : ℤ) * Polynomial.X - C ((a : ℤ) * F.node (F.aux_decl_47 c m) + 1)

theorem poly_eq_lem_178 (a : ℕ) (c : Fin k) (m : ℕ) :
    polyDef_84 F a c m = C (a : ℤ) * Polynomial.X + C (-((a : ℤ) * F.node (F.aux_decl_47 c m) + 1)) := by
  rw [polyDef_84, C_neg, sub_eq_add_neg]

theorem poly_eq_lem_74 (a : ℕ) (c : Fin k) (m : ℕ) :
    F.aux_sym_9993 a c m = C (a : ℚ) * Polynomial.X + C (-((a : ℚ) * F.node (F.aux_decl_47 c m) + 1)) := by
  rw [AuxNs5834.aux_sym_9993, C_neg, sub_eq_add_neg]

theorem finset_prod_mem_lem_6 (a : ℕ) (c : Fin k) (n e e' : ℕ) :
    aux_sym_9362 ℚ (polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, polyDef_84 F a c m) e e') =
      polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) e e' := by
  rw [show aux_sym_9362 ℚ (polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, polyDef_84 F a c m) e e') =
      (polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, polyDef_84 F a c m) e e').map (Int.castRingHom ℚ) from rfl,
    eq_of_poly_ring_hom_lem_10, Polynomial.map_prod]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  simp [polyDef_84, AuxNs5834.aux_sym_9993]

theorem eq_of_poly_lem_133 (p' p : ℤ[X]) {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    polyMatrixCoeffDef_3 p' e' e'' * polyMatrixCoeffDef_3 p e e' = polyMatrixCoeffDef_3 (p' * p) e e'' := by
  apply AuxNs5324.matrix_injective_lem
  rw [AuxNs5324.eq_of_matrix_lem_2]
  change (polyMatrixCoeffDef_3 p' e' e'').map (Int.castRingHom ℚ) * (polyMatrixCoeffDef_3 p e e').map (Int.castRingHom ℚ) =
    (polyMatrixCoeffDef_3 (p' * p) e e'').map (Int.castRingHom ℚ)
  rw [eq_of_poly_ring_hom_lem_10, eq_of_poly_ring_hom_lem_10, eq_of_poly_ring_hom_lem_10, Polynomial.map_mul]
  have := Polynomial.natDegree_map_le (f := Int.castRingHom ℚ) (p := p)
  exact AuxNs777.eq_of_poly_lem_68 _ (by omega) e''

theorem matrix_finset_eq_lem_3 {a : ℕ} (c : Fin k) (n : ℕ) :
    ∀ e e' : ℕ, e' = e + n → ∃ s : Matrix (Fin e) (Fin e') ℤ,
      s * polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, polyDef_84 F a c m) e e' = 1 := by
  induction n with
  | zero =>
    intro e e' he
    subst he
    refine ⟨1, ?_⟩
    rw [Matrix.one_mul, Finset.prod_range_zero]
    ext i j
    simp [polyMatrixCoeffDef_3, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff]
  | succ n ih =>
    intro e e' he
    obtain ⟨s, hs⟩ := ih (e + 1) e' (by omega)
    have hcop : IsCoprime (a : ℤ) (-((a : ℤ) * F.node (F.aux_decl_47 c n) + 1)) :=
      IsCoprime.neg_right ⟨-F.node (F.aux_decl_47 c n), 1, by ring⟩
    obtain ⟨s', hs'⟩ := matrix_eq_lem_318 hcop e
    refine ⟨s' * s, ?_⟩
    have aux_sym_8921 : (polyDef_84 F a c n).natDegree + e ≤ e + 1 := by
      rw [poly_eq_lem_178]
      have := natDegree_linear_le (a := (a : ℤ)) (b := -((a : ℤ) * F.node (F.aux_decl_47 c n) + 1))
      omega
    rw [Finset.prod_range_succ, ← eq_of_poly_lem_133 _ _ aux_sym_8921 e', ← Matrix.mul_assoc,
      Matrix.mul_assoc s', hs, Matrix.mul_one, poly_eq_lem_178, ← aux_sym_1805, hs']

theorem aux_lem_16534 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) {s : ℚ} (hs : s ≠ 0) :
    F.E.aux_sym_10349 (s * ((a : ℚ) * F.node w + 1), s * a) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp only [Prod.snd_zero] at h2
    exact mul_ne_zero hs (by exact_mod_cast (show a ≠ 0 by omega)) h2
  · have hg : F.E.g v = aux_sym_9362 ℚ (aux_sym_3825 (F.node v)) := by rw [F.E.cast, F.fld_1395]
    have aux_sym_6981 : aux_sym_9362 ℚ (aux_sym_3825 (F.node v)) 0 0 = 1 := by simp [aux_sym_3825, aux_sym_9362]
    have h_step_39727 : aux_sym_9362 ℚ (aux_sym_3825 (F.node v)) 0 1 = -(F.node v : ℚ) := by simp [aux_sym_3825, aux_sym_9362]
    intro h
    simp only [aux_sym_10033.AuxStruct29.aux_sym_378, hg, aux_sym_6981, h_step_39727] at h
    apply (Int.cast_ne_zero (α := ℚ)).mpr (hu w v)
    apply mul_left_cancel₀ hs
    push_cast [AuxNs5834.u]
    linear_combination h

theorem finset_prod_eq_lem_23 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : ℕ) :
    ∀ e e' : ℕ, e' = e + n →
      (F.E.aux_decl_973 e').aux_sym_254 (polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) e e') = F.E.aux_decl_973 e := by
  induction n with
  | zero =>
    intro e e' he
    subst he
    rw [Finset.prod_range_zero, AuxNs777.aux_sym_7607, AuxStruct26.Sub.aux_lem_27450]
  | succ n ih =>
    intro e e' he
    have aux_sym_8921 : (F.aux_sym_9993 a c n).natDegree + e ≤ e + 1 := by
      rw [poly_eq_lem_74]
      have := natDegree_linear_le (a := (a : ℚ)) (b := -((a : ℚ) * F.node (F.aux_decl_47 c n) + 1))
      omega
    rw [Finset.prod_range_succ, ← AuxNs777.eq_of_poly_lem_68 _ aux_sym_8921 e', ← AuxStruct26.Sub.aux_eq_lem_255,
      ih (e + 1) e' (by omega), poly_eq_lem_74, ← aux_sym_1805]
    have h : F.E.aux_sym_10349 (-((a : ℚ) * F.node (F.aux_decl_47 c n) + 1), -(a : ℚ)) := by
      simpa [neg_one_mul] using aux_lem_16534 F ha hu (F.aux_decl_47 c n) (s := -1) (by norm_num)
    exact F.E.aux_eq_lem_15587 h e

variable (d : AuxNs273 A)

theorem aux_eq_lem_1892 {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} (hS : A.AuxNs457 S)
    (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    tor d S (q • t) = tor d S t + aux_sym_3844.aux_sym_6360 (M := A.M) (S.map t : A.M.Sub κ) * Real.log |(q : ℝ)| := by
  unfold tor
  rw [d.log_eq_of_matrix_lem_2 hS t hq, AuxStruct26.Sub.eq_of_matrix_lem_555 (IsUnit.mk0 q hq),
    AuxStruct26.Sub.eq_of_matrix_lem_911 (IsUnit.mk0 q hq)]
  ring

theorem aux_lem_20259 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    tor d (⊥ : A.M.Sub ι) t = 0 := by
  unfold tor
  rw [d.eq_zero_of_matrix_lem_27 aux_sym_9692 (AuxStruct26.Sub.eq_of_matrix_lem_14 t), bot_inf_eq, AuxStruct26.Sub.eq_of_matrix_lem_14, d.aux_lem_32774, d.aux_lem_32774]
  ring

theorem finset_prod_eq_zero_lem {a : ℕ} (c : Fin k) (n e e' : ℕ) (he : e' = e + n) {X : A.M.Sub (Fin e)}
    (hX : A.AuxNs457 X) : tor d X (polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) e e') = 0 := by
  obtain ⟨s, hs⟩ := matrix_finset_eq_lem_3 F (a := a) c n e e' he
  rw [← finset_prod_mem_lem_6, eq_of_matrix_lem_799 d hX]
  refine (eq_zero_of_matrix_lem_44 hX _ s ?_).1
  rw [hs, sub_self, AuxNs5324.matrix_eq_zero_lem, AuxStruct26.Sub.matrix_eq_lem]
  exact le_top

end aux_sym_10207.aux_sym_4778.PolyMatrixNs6
