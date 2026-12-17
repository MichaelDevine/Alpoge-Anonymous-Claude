import Proofs.Norm.ComplexNorm
import Proofs.Matrix.MatrixDetComplex32

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace aux_sym_6671.L
open Matrix Complex Finset
variable {n : ℕ} {L : MatrixSumStruct n} {c c' : Fin n → ℂ} {g g' : Matrix (Fin n) (Fin n) ℂ}

variable (L) in
def aux_decl_427 (c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := I • ad L ℂ c
variable (L) in
def AuxNs307 (c : Fin n → ℂ) : Prop := aux_decl_427 L c * aux_decl_427 L c * aux_decl_427 L c = aux_decl_427 L c
variable (L) in
def aux_sym_10408 (c v : Fin n → ℂ) : Prop := complexDef_523 (aux_decl_427 L c) *ᵥ v = v

theorem aux_lem_30361 {y : Fin n → ℝ} (h : y ∈ aux_sym_8060 L) : AuxNs307 L (aux_sym_135 y) := by
  rw [AuxNs307, ← pow_three', aux_decl_427, smul_pow, complex_eq_lem_155 h, I_pow_three, neg_smul_neg]
theorem complex_eq_lem_354 (c : Fin n → ℂ) : aux_decl_427 L c * aux_decl_427 L c = -ad L ℂ c ^ 2 := by
  rw [aux_decl_427, smul_mul_smul_comm, I_mul_I, neg_one_smul, pow_two]
theorem aux_eq_lem_16556 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : D.pm y = complexDef_267 (aux_decl_427 D.L (aux_sym_135 y)) := by
  rw [complexDef_267, complex_eq_lem_354, ← sub_eq_add_neg]; rfl
theorem aux_eq_lem_15987 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : D.aux_sym_68 y = complexDef_523 (aux_decl_427 D.L (aux_sym_135 y)) := by
  rw [complexDef_523, complex_eq_lem_354, ← neg_add', smul_neg, add_comm]; rfl
theorem aux_sym_6701 (D : AuxStruct54) (v : aux_sym_5046 D.n ℂ) (y : aux_sym_3583 D.n ℝ) : D.AuxNs5301 v y ↔ aux_sym_7328 (aux_decl_427 D.L (aux_sym_135 y)) v := by
  rw [AuxStruct54.AuxNs5301, aux_eq_lem_16556, aux_eq_lem_15987]; rfl
theorem complex_eq_lem_507 (c w : Fin n → ℂ) : ad L ℂ (aux_decl_427 L c *ᵥ w) = aux_decl_427 L c * ad L ℂ w - ad L ℂ w * aux_decl_427 L c := by
  rw [aux_decl_427, smul_mulVec, aux_sym_8511, aux_eq_lem_5927, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem aux_sym_10408.wt (h : AuxNs307 L c) {v : Fin n → ℂ} (u : aux_sym_10408 L c v) : aux_decl_427 L c *ᵥ v = -v := by
  conv_lhs => rw [← u, mulVec_mulVec, aux_eq_lem_2701 h, neg_mulVec, u]
theorem aux_sym_10408.add {v w : Fin n → ℂ} (u : aux_sym_10408 L c v) (u' : aux_sym_10408 L c w) : aux_sym_10408 L c (v + w) := by rw [aux_sym_10408, mulVec_add, u, u']
theorem aux_sym_10408.aux_sym_60 {v w : Fin n → ℂ} (u : aux_sym_10408 L c v) (u' : aux_sym_10408 L c w) : aux_sym_10408 L c (v - w) := by rw [aux_sym_10408, mulVec_sub, u, u']
theorem aux_sym_10408.rel (h : AuxNs307 L c) (u : aux_sym_10408 L c (c - c')) : aux_decl_427 L c * aux_decl_427 L c' - aux_decl_427 L c' * aux_decl_427 L c = aux_decl_427 L c - aux_decl_427 L c' := by
  have e := complex_eq_lem_507 (L := L) c (c - c')
  rw [u.wt h, aux_eq_lem_14178, aux_sym_6328] at e
  simp only [aux_decl_427] at e ⊢
  linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) I • e
theorem aux_sym_10408.aux_sym_1626 (h : AuxNs307 L c) (h' : AuxNs307 L c') (u : aux_sym_10408 L c (c - c')) (v : Fin n → ℂ) : aux_sym_10408 L c v ↔ aux_sym_10408 L c' v :=
  ⟨fun k => by rw [aux_sym_10408, ← k, mulVec_mulVec, (aux_sym_4638 h (u.rel h)).2],
    fun k => by rw [aux_sym_10408, ← k, mulVec_mulVec, (aux_sym_4638 h' (aux_sym_2220 (u.rel h))).2]⟩
theorem aux_sym_10576.aux_decl_427 (a : aux_sym_10576 L g) (e : g * g' = 1) (c : Fin n → ℂ) : aux_decl_427 L (g *ᵥ c) = g * aux_decl_427 L c * g' := by
  rw [aux_sym_6671.L.aux_decl_427, a.aux_eq_lem_13733 e, aux_sym_6671.L.aux_decl_427, mul_smul_comm, smul_mul_assoc]
theorem aux_sym_10576.aux_sym_3044 (a : aux_sym_10576 L g) (e : g * g' = 1) (h : AuxNs307 L c) : AuxNs307 L (g *ᵥ c) := by
  rw [AuxNs307, a.aux_decl_427 e]; exact aux_eq_lem_15690 (mul_eq_one_comm.1 e) h
theorem aux_sym_10576.up (a : aux_sym_10576 L g) (e : g * g' = 1) {v : Fin n → ℂ} (u : aux_sym_10408 L c v) : aux_sym_10408 L (g *ᵥ c) (g *ᵥ v) := by
  rw [aux_sym_10408, a.aux_decl_427 e, aux_eq_lem_11307 (mul_eq_one_comm.1 e), mulVec_mulVec, mul_assoc, mul_eq_one_comm.1 e, mul_one, ← mulVec_mulVec, u]
theorem complex_lem_91 {Z : Fin n → ℂ} (h : ad L ℂ Z ^ 3 = 0) : aux_sym_10576 L (aux_sym_7377 (ad L ℂ Z)) := fun x => by
  have a := congrArg (fun M => ad L ℂ (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, zero_mulVec, aux_eq_zero_lem_1359, aux_eq_lem_5927] at a
  rw [complex_eq_lem_411 h a]
  simp only [aux_sym_7377, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, aux_sym_5935, aux_sym_8511, aux_eq_lem_5927]
theorem aux_eq_zero_lem_1588 {y d : Fin n → ℝ} (h : aux_decl_427 L (aux_sym_135 y) *ᵥ aux_sym_135 d = -aux_sym_135 d) : d = 0 := funext fun i => by
  rw [aux_decl_427, smul_mulVec, complex_eq_lem_106, ← eq_of_matrix_lem_759] at h
  simpa [aux_sym_135] using congrArg re (congrFun h i)
theorem eq_of_matrix_lem_796 {A v : Matrix (Fin n) (Fin n) ℝ} (k : aux_sym_7328 (I • A.map ofReal) (v.map ofReal)) : v * A = A * v := by
  let σ : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ := (starRingEnd ℂ).mapMatrix
  have s1 : ∀ M, σ ((2 : ℂ)⁻¹ • M) = (2 : ℂ)⁻¹ • σ M := fun M => by ext; simp [σ, map_ofNat]
  have s2 : σ (I • A.map ofReal) = -(I • A.map ofReal) := by ext; simp [σ]
  have aux_sym_7098 : σ (v.map ofReal) = v.map ofReal := by ext; simp [σ]
  have aux_sym_5336 := congrArg σ k.1
  have aux_sym_5555 := congrArg σ k.2
  simp only [complexDef_267, complexDef_523, map_mul, map_sub, map_add, map_one, map_zero, s1, s2, aux_sym_7098] at aux_sym_5336 aux_sym_5555
  refine Matrix.map_injective ofReal_injective (smul_right_injective _ I_ne_zero ?_)
  have m : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, (X * Y).map ofReal = X.map ofReal * Y.map ofReal := fun X Y =>
    Matrix.map_mul (f := ofRealHom)
  simp only [m]
  rw [← mul_smul_comm, ← smul_mul_assoc]
  obtain ⟨aux_sym_3657, aux_sym_9236⟩ := k
  generalize I • A.map ofReal = H at *
  linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) aux_sym_5555 - aux_sym_3657 + aux_sym_5336 - aux_sym_9236

theorem eq_of_complex_lem_1092 (D : AuxStruct54) (a : D.AuxNs3719) (z z' : Fin a.m → ℂ) : D.e2 (a.aux_sym_4347 (z + z')) = D.e2 (a.aux_sym_4347 z) * D.e2 (a.aux_sym_4347 z') := by
  have mp : ∀ y : Fin D.n → ℤ, ad D.L ℂ (fun i => y i) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ y) := fun y => by
    ext p q
    simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ z, ad D.L ℂ (a.aux_sym_4347 z) = ∑ j, z j • (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun z => by
    simp only [AuxStruct54.AuxNs3719.aux_sym_4347, sum_eq_of_finset_lem_161, aux_sym_8511, mp]
  have t : ∀ z z' h_step_48239, ad D.L ℂ (a.aux_sym_4347 z) * ad D.L ℂ (a.aux_sym_4347 z') * ad D.L ℂ (a.aux_sym_4347 h_step_48239) = 0 := fun z z' h_step_48239 => by
    simp only [e, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (a.aux_sym_1126 _ _ _).2, map_zero, smul_zero,
      sum_const_zero]
  have k : Commute (ad D.L ℂ (a.aux_sym_4347 z)) (ad D.L ℂ (a.aux_sym_4347 z')) := by
    rw [e, e]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← aux_eq_lem_5927, (a.aux_sym_1126 i j i).1, aux_eq_zero_lem_1359])
  show aux_sym_7377 _ = aux_sym_7377 _ * aux_sym_7377 _
  rw [← aux_eq_lem_7702 k (t _ _ _) (t _ _ _)]
  simp only [e, Pi.add_apply, add_smul, sum_add_distrib]

theorem aux_lem_11768 : N.auxDef_11238 := fun D => by
  have aux_sym_3044 : ∀ {y}, y ∈ D.X → AuxNs307 D.L (aux_sym_135 y) := fun h => aux_lem_30361 (connectedComponentIn_subset _ _ h)
  have tr : ∀ g x y, N.complexDef_122 D g x y ↔ y ∈ D.X ∧ aux_sym_10408 D.L (aux_sym_135 y) (aux_sym_135 y - g *ᵥ aux_sym_135 x) := fun g x y => by
    rw [N.complexDef_122, aux_eq_lem_15987]; rfl
  refine ⟨fun Z h => ⟨isUnit_det_of_right_inverse (aux_eq_lem_1726 h), complex_lem_91 h⟩, eq_of_complex_lem_1092 D, fun x hx => ?_⟩
  have aux_sym_1945 : ad D.L ℝ x ^ 3 = -ad D.L ℝ x := (connectedComponentIn_subset _ _ hx).1
  refine ⟨⟨isUnit_det_of_right_inverse (aux_eq_lem_5418 aux_sym_1945), aux_lem_19859 aux_sym_1945⟩, fun ξ h => ?_,
    fun v k => eq_of_matrix_lem_796 (by rwa [aux_sym_6701, aux_decl_427, complex_eq_lem_106] at k), fun g y a t => ?_⟩
  · have e := complex_eq_lem_507 (L := D.L) (aux_sym_135 x) ξ
    rw [show aux_decl_427 D.L (aux_sym_135 x) *ᵥ ξ = ξ by conv_lhs => rw [← h, mulVec_mulVec, aux_eq_lem_16556, aux_eq_lem_1232 (aux_sym_3044 hx), ← aux_eq_lem_16556, h]] at e
    have c : _ * _ * _ = _ := aux_sym_3044 hx
    exact (aux_decl_171 (H := -aux_decl_427 D.L (aux_sym_135 x)) (by linear_combination (norm := noncomm_ring) -c)
      (by linear_combination (norm := noncomm_ring) e)).2.2
  simp only [tr] at t ⊢
  have e := mul_nonsing_inv g a.1
  have a2 : aux_sym_10576 D.L g := a.2
  have c' := a2.aux_sym_3044 e (aux_sym_3044 hx)
  have u := (t.2.aux_sym_1626 (aux_sym_3044 t.1) c' _).1 t.2
  refine ⟨fun y' t' => ?_, fun g' y' a' => and_congr_right fun hy' => ?_, fun v => ?_⟩
  · have := (((t.2.aux_sym_1626 (aux_sym_3044 t.1) c' _).2 ((t'.2.aux_sym_1626 (aux_sym_3044 t'.1) c' _).1 t'.2)).aux_sym_60 t.2).wt (aux_sym_3044 t.1)
    rw [sub_sub_sub_cancel_right, show aux_sym_135 y' - aux_sym_135 y = aux_sym_135 (y' - y) from funext fun i => (ofReal_sub _ _).symm] at this
    exact sub_eq_zero.1 (aux_eq_zero_lem_1588 this)
  · have e' := mul_nonsing_inv g' a'.1
    have a3 : aux_sym_10576 D.L g' := a'.2
    rw [← mulVec_mulVec]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := k.add ((k.aux_sym_1626 (aux_sym_3044 hy') (a3.aux_sym_3044 e' (aux_sym_3044 t.1)) _).2 (a3.up e' t.2))
      rwa [mulVec_sub, sub_add_sub_cancel] at this
    · have := k.aux_sym_60 ((k.aux_sym_1626 (aux_sym_3044 hy') (a3.aux_sym_3044 e' c') _).2 (a3.up e' u))
      rwa [mulVec_sub, sub_sub_sub_cancel_right] at this
  · rw [aux_sym_6701, aux_sym_6701, ← aux_iff_lem_593 (mul_eq_one_comm.1 e) e, ← a2.aux_decl_427 e]
    exact ⟨aux_sym_7328.aux_sym_79 (aux_sym_3044 t.1) c' (t.2.rel (aux_sym_3044 t.1)), aux_sym_7328.aux_sym_79 c' (aux_sym_3044 t.1) (aux_sym_2220 (t.2.rel (aux_sym_3044 t.1)))⟩

end aux_sym_6671.L
