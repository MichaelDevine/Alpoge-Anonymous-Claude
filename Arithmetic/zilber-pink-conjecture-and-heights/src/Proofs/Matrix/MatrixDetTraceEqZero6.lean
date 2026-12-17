import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero7
import Proofs.Matrix.MatrixDetSubmodule10
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.G
open Matrix Complex Filter Topology Metric
open aux_sym_6671.L
section
variable {m : Type} [Fintype m] [DecidableEq m] {a U Z W : Matrix m m ℂ} {c : ℂ}
theorem aux_eq_zero_lem_621 (h : a ^ 3 = -a) (e : a * W = c • W) (hc : c ^ 3 + c ≠ 0) : W = 0 := by
  have := congrArg (· * W) h
  simp only [pow_three, mul_assoc, e, mul_smul_comm, neg_mul] at this
  exact (smul_eq_zero.1 (show (c ^ 3 + c) • W = 0 by linear_combination (norm := module) this)).resolve_left hc
theorem aux_eq_zero_lem_592 (h : a ^ 3 = -a) (e : W * a = c • W) (hc : c ^ 3 + c ≠ 0) : W = 0 := by
  have := congrArg (W * ·) h
  simp only [pow_three, ← mul_assoc, e, smul_mul_assoc, mul_neg] at this
  exact (smul_eq_zero.1 (show (c ^ 3 + c) • W = 0 by linear_combination (norm := module) this)).resolve_left hc
def aux_decl_188 (s : ℂ) (a : Matrix m m ℂ) : Matrix m m ℂ := -((2 : ℂ)⁻¹ • (s • a + a ^ 2))
theorem eq_of_complex_lem_576 (h : a ^ 3 = -a) {s : ℂ} (hs : s ^ 2 = -1) : aux_decl_188 s a * a = s • aux_decl_188 s a ∧ a * aux_decl_188 s a = s • aux_decl_188 s a := by
  have h1 : a * (a * a) = -a := (pow_three a).symm.trans h
  simp only [aux_decl_188, sq a, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, h1, and_self]
  linear_combination (norm := module) ((2 : ℂ)⁻¹ * hs) • a
theorem aux_eq_lem_4524 {s : ℂ} (hs : s ^ 2 = -1) (e : a * W = s • W) : aux_decl_188 s a * W = W := by
  simp only [aux_decl_188, sq a, neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_assoc, e]
  linear_combination (norm := module) (-hs) • W
theorem aux_sym_2390 {s : ℂ} (hs : s ^ 2 = -1) : (2 * s) ^ 3 + 2 * s ≠ 0 := fun h => by
  have : s = 0 := by linear_combination (-1 / 6 : ℂ) * h + (4 / 3 : ℂ) * s * hs
  simp [this] at hs
theorem eq_zero_of_complex_lem_94 (h : a ^ 3 = -a) {s : ℂ} (hs : s ^ 2 = -1) (e : a * U - U * a = s • U) : U * aux_decl_188 s a = 0 ∧ aux_decl_188 (-s) a * U = 0 := by
  have hs' : (-s) ^ 2 = -1 := by rw [neg_sq, hs]
  refine ⟨aux_eq_zero_lem_621 h ?_ (aux_sym_2390 hs), aux_eq_zero_lem_592 h ?_ (aux_sym_2390 hs')⟩
  · rw [← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc, (eq_of_complex_lem_576 h hs).2, smul_mul_assoc, mul_smul_comm]
    module
  · rw [mul_assoc, show U * a = a * U - s • U by rw [← e, sub_sub_cancel], mul_sub, ← mul_assoc, (eq_of_complex_lem_576 h hs').1,
      smul_mul_assoc, mul_smul_comm]
    module
theorem aux_eq_lem_1799 (h : a ^ 3 = -a) (e : a * U - U * a = -I • U) (g1 : a ^ 2 * Z * a = a * Z * a ^ 2)
    (g2 : a ^ 2 * Z * a ^ 2 = -(a * Z * a)) : aux_decl_188 I a * (U * Z - Z * U) = aux_decl_188 I a * (U * Z - Z * U) * aux_decl_188 I a := by
  have hs : (-I) ^ 2 = -1 := by rw [neg_sq, I_sq]
  obtain ⟨h1, h2⟩ := eq_zero_of_complex_lem_94 h hs e
  rw [neg_neg] at h2
  have h3 : a * (1 - aux_decl_188 I a) = -I • aux_decl_188 (-I) a := by
    rw [mul_sub, mul_one, (eq_of_complex_lem_576 h I_sq).2, aux_decl_188, aux_decl_188]
    linear_combination (norm := module) I_sq • a
  have h4 := aux_eq_lem_4524 (W := U * (1 - aux_decl_188 I a)) hs (by
    rw [← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc U a, h3, mul_smul_comm, h1, smul_zero, add_zero,
      smul_mul_assoc])
  have h5 : aux_decl_188 I a * Z * aux_decl_188 (-I) a = 0 := by
    simp only [aux_decl_188, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, g1, g2]
    linear_combination (norm := module) ((-4⁻¹ : ℂ) * I_sq) • (a * Z * a)
  rw [← sub_eq_zero, ← mul_one_sub, mul_sub (aux_decl_188 I a), ← mul_assoc, h2, zero_mul, zero_sub, neg_mul, ← mul_assoc, mul_assoc _ U,
    ← h4, ← mul_assoc, h5, zero_mul, neg_zero]
end
variable {n : ℕ} {L : MatrixSumStruct n} {κ : Type} [Fintype κ] [DecidableEq κ]
theorem trace_complex_eq_zero_lem {x : Fin n → ℝ} (hx : x ∈ aux_sym_8060 L) {T u : Fin n → ℂ} (e : ad L ℂ T *ᵥ u = -I • u) (z : Fin n → ℂ) :
    2 * (aux_decl_188 I (ad L ℂ T) * ad L ℂ (ad L ℂ u *ᵥ z)).trace + u ⬝ᵥ aux_sym_9261 L ℂ *ᵥ z = 0 := by
  have h1 := aux_eq_lem_8861 (L := L) u T z
  rw [aux_eq_lem_10312 u T, e, trace_eq_lem_82 T] at h1
  generalize ad L ℂ u *ᵥ z = y at h1 ⊢
  have h2 : (ad L ℂ T ^ 2 * ad L ℂ y)ᵀ * aux_sym_9261 L ℂ = -(aux_sym_9261 L ℂ * (ad L ℂ y * ad L ℂ T ^ 2)) := by
    simp only [sq, transpose_mul, mul_assoc, aux_eq_lem_351, mul_neg]
    simp only [← mul_assoc, aux_eq_lem_351, neg_mul, mul_neg, neg_neg]
  have hk : IsUnit (aux_sym_9261 L ℂ).det := (det_ne_zero_lem_7 hx).isUnit
  have h3 := congrArg (fun M => (M * (aux_sym_9261 L ℂ)⁻¹).trace) h2
  simp only [mul_nonsing_inv_cancel_right _ _ hk, trace_transpose, neg_mul, trace_neg] at h3
  rw [trace_mul_cycle, nonsing_inv_mul _ hk, one_mul, trace_mul_comm (ad L ℂ y)] at h3
  simp only [aux_decl_188, neg_mul, smul_mul_assoc, add_mul, trace_neg, trace_smul, trace_add, smul_eq_mul, neg_smul, neg_neg,
    smul_dotProduct] at h1 ⊢
  linear_combination (-I) * h1 - 2⁻¹ * h3 + (u ⬝ᵥ aux_sym_9261 L ℂ *ᵥ z) * I_sq
variable (L κ) in
def aux_sym_3475 (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] Matrix (κ → Fin n) (κ → Fin n) R :=
  LinearMap.mk₂ R (fun u z => (2 : R) • matrixLinearMapRingHomDef_7 κ (ad L R (ad L R u *ᵥ z)) + (u ⬝ᵥ aux_sym_9261 L R *ᵥ z) • 1)
    (fun _ _ _ => by simp only [aux_sym_5935, add_mulVec, map_add, add_dotProduct]; module)
    (fun _ _ _ => by simp only [aux_sym_8511, smul_mulVec, map_smul, smul_dotProduct, smul_eq_mul]; module)
    (fun _ _ _ => by simp only [aux_sym_5935, mulVec_add, map_add, dotProduct_add]; module)
    (fun _ _ _ => by simp only [aux_sym_8511, mulVec_smul, map_smul, dotProduct_smul, smul_eq_mul]; module)
theorem aux_eq_lem_10227 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin n → R) :
    (ad L R u).map f = ad L S (f ∘ u) := by
  ext i j
  simp [ad, Matrix.sum_apply]
theorem aux_eq_lem_8367 {S : Type} [CommRing S] (f : ℤ →+* S) (u z : Fin n → ℤ) :
    (aux_sym_3475 L κ ℤ u z).map f = aux_sym_3475 L κ S (f ∘ u) (f ∘ z) := by
  have h1 : f ∘ (ad L ℤ u *ᵥ z) = ad L S (f ∘ u) *ᵥ (f ∘ z) := funext fun i => by
    rw [← aux_eq_lem_10227]; exact RingHom.map_mulVec f _ _ i
  have h2 : f (u ⬝ᵥ aux_sym_9261 L ℤ *ᵥ z) = (f ∘ u) ⬝ᵥ aux_sym_9261 L S *ᵥ (f ∘ z) := by simp [dotProduct, mulVec, aux_sym_9261]
  rw [aux_sym_3475, aux_sym_3475, LinearMap.mk₂_apply, LinearMap.mk₂_apply, ← h1, ← h2, ← aux_eq_lem_10227, ← eq_of_matrix_ring_hom_lem_3]
  ext I J
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_ofNat, one_apply,
    apply_ite f, map_one, map_zero]
theorem eq_of_matrix_lem_446 {R : Type} [CommRing R] {g g' : Matrix (Fin n) (Fin n) R} (h : aux_sym_10576 L g) (e : g * g' = 1) (u z : Fin n → R) :
    aux_sym_7793 κ g * aux_sym_3475 L κ R u z = aux_sym_3475 L κ R (g *ᵥ u) (g *ᵥ z) * aux_sym_7793 κ g := by
  have h1 : (g *ᵥ u) ⬝ᵥ aux_sym_9261 L R *ᵥ g *ᵥ z = u ⬝ᵥ aux_sym_9261 L R *ᵥ z := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.aux_sym_9261 e]
  simp only [aux_sym_3475, LinearMap.mk₂_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h1, ← h.aux_sym_1028,
    eq_of_matrix_lem_244 (h _)]
theorem eq_zero_of_matrix_lem_45 {R p : Type} [CommRing R] {W : Matrix p (κ → Fin n) R} {u : Fin n → R}
    (h : ∀ i, W * aux_sym_3475 L κ R u (Pi.single i 1) = 0) (z : Fin n → R) : W * aux_sym_3475 L κ R u z = 0 := by
  rw [pi_eq_sum_univ' z, map_sum, Matrix.mul_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, Matrix.mul_smul, h, smul_zero]

theorem aux_eq_lem_2314 (D : AuxStruct54) {Z : aux_sym_3583 D.n ℂ} (h : ad D.L ℂ Z ^ 3 = 0) : D.e2 Z * D.e2 (-Z) = 1 := by
  have h1 : ad D.L ℂ Z * (ad D.L ℂ Z * ad D.L ℂ Z) = 0 := (pow_three _).symm.trans h
  simp only [AuxStruct54.e2, aux_eq_lem_14178, sq, neg_mul, mul_neg, neg_neg, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, mul_assoc, h1, mul_zero, smul_zero]
  module
theorem aux_eq_lem_9622 (u v : Fin n → ℝ) : aux_sym_135 (u + v) = aux_sym_135 u + aux_sym_135 v := funext fun _ => ofReal_add _ _
theorem complex_eq_lem_619 (u v : Fin n → ℝ) : ad L ℂ (aux_sym_135 u) *ᵥ aux_sym_135 v = aux_sym_135 (ad L ℝ u *ᵥ v) := by rw [complex_eq_lem_106, eq_of_matrix_lem_759]
theorem aux_lem_10617 {g : Matrix (Fin n) (Fin n) ℝ} (h : aux_sym_10576 L g) : aux_sym_10576 L (g.map ofRealHom) := fun x => by
  have h1 : ∀ v, g.map ofRealHom * ad L ℂ (aux_sym_135 v) = ad L ℂ (g.map ofRealHom *ᵥ aux_sym_135 v) * g.map ofRealHom := fun v => by
    have := congrArg (·.map ofRealHom) (h v)
    simp only [Matrix.map_mul] at this
    rw [show g.map ofRealHom *ᵥ aux_sym_135 v = _ from (eq_of_matrix_lem_759 g v).symm, complex_eq_lem_106, complex_eq_lem_106]
    exact this
  rw [show x = aux_sym_135 (fun i => (x i).re) + I • aux_sym_135 fun i => (x i).im from funext fun i => by simp [aux_sym_135, mul_comm I]]
  simp only [aux_sym_5935, aux_sym_8511, mulVec_add, mulVec_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1]

theorem aux_sym_722 (aut : N.auxDef_11238) (D : AuxStruct54) {x h : aux_sym_3583 D.n ℝ} (t : AuxNs2322 D.L x h) : ∃ η : aux_sym_3583 D.n ℂ, ad D.L ℂ η ^ 3 = 0 ∧
    D.e2 (-η) * D.aux_sym_68 x = D.aux_sym_68 x ∧ η = aux_sym_135 h + I • aux_sym_135 (ad D.L ℝ h *ᵥ x) ∧
    ∀ u ∈ aux_sym_7418 D.L h 1, ad D.L ℂ (D.e2 η *ᵥ aux_sym_135 x) *ᵥ aux_sym_135 u = -I • aux_sym_135 u := by
  obtain ⟨η, hη⟩ : ∃ η, η = aux_sym_135 h + I • aux_sym_135 (ad D.L ℝ h *ᵥ x) := ⟨_, rfl⟩
  have cn : ∀ v : aux_sym_3583 D.n ℝ, aux_sym_135 (-v) = -aux_sym_135 v := fun v => funext fun _ => ofReal_neg _
  have h1 : ad D.L ℂ (aux_sym_135 x) *ᵥ η = I • η := by
    rw [hη, mulVec_add, mulVec_smul, complex_eq_lem_619, complex_eq_lem_619, t.aux_sym_273, aux_eq_lem_10312 x h, cn]
    linear_combination (norm := module) (-I_sq) • aux_sym_135 (ad D.L ℝ h *ᵥ x)
  have hm : -x ∈ aux_sym_8060 D.L := ⟨by rw [aux_eq_lem_14178, Odd.neg_pow (n := 3) ⟨1, rfl⟩, t.mem.1], by rw [aux_eq_lem_14178, neg_sq]; exact t.mem.2⟩
  have h2 : ad D.L ℂ η ^ 3 = 0 := ((aut ⟨D.n, D.L, -x, hm⟩).2.2 _ (mem_connectedComponentIn hm)).2.1 η (by
    simp only [AuxStruct54.pm, AuxStruct54.aux_sym_905, cn, aux_eq_lem_14178, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, neg_mulVec, h1, mulVec_neg,
      mulVec_smul]
    linear_combination (norm := module) (-I_sq) • η)
  have h3 := (eq_zero_of_complex_lem_94 (complex_eq_lem_155 t.mem) I_sq (U := ad D.L ℂ η) (by rw [← aux_eq_lem_5927, h1, aux_sym_8511])).1
  refine ⟨η, h2, ?_, hη, ?_⟩
  · show _ * aux_decl_188 I _ = aux_decl_188 I _
    simp only [AuxStruct54.e2, AuxStruct54.aux_sym_905, aux_eq_lem_14178, sq, add_mul, one_mul, neg_mul, smul_mul_assoc, mul_assoc, h3, neg_zero, mul_zero,
      smul_zero, add_zero]
  have h4 : D.e2 η *ᵥ aux_sym_135 x = aux_sym_135 (x + ad D.L ℝ h *ᵥ x) - I • aux_sym_135 h := by
    rw [AuxStruct54.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, aux_eq_lem_10312 η, h1, mulVec_neg,
      mulVec_smul, aux_sym_6513, aux_eq_lem_9622, hη]
    linear_combination (norm := module) (-I_sq) • aux_sym_135 (ad D.L ℝ h *ᵥ x)
  have e := aux_eq_lem_2314 D h2
  have h5 : ad D.L ℂ (D.e2 η *ᵥ aux_sym_135 x) ^ 3 = -ad D.L ℂ (D.e2 η *ᵥ aux_sym_135 x) := by
    rw [aux_sym_10576.aux_eq_lem_13733 ((aut D).1 η h2).2 e, ← neg_mul, ← mul_neg, ← complex_eq_lem_155 t.mem]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), mul_eq_one_comm.1 e, one_mul]
  rw [h4] at h5 ⊢
  obtain ⟨p, hp, q, hq, e1, -⟩ := t.aux_sym_74
  have aux_sym_10106 : ∀ u ∈ aux_sym_7418 D.L h 1, ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) *ᵥ u ∈ aux_sym_7418 D.L h 1 ∧
      ad D.L ℂ (aux_sym_135 (x + ad D.L ℝ h *ᵥ x) - I • aux_sym_135 h) *ᵥ aux_sym_135 u = aux_sym_135 (ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) *ᵥ u) - I • aux_sym_135 u :=
    fun u hu => ⟨by
      rw [aux_iff_lem_1556, aux_sym_211, aux_iff_lem_1556.1 hu, mulVec_smul, mulVec_add (ad D.L ℝ h), add_eq_right, e1, mulVec_add, aux_iff_lem_1556.1 hp,
        aux_iff_lem_1556.1 hq, show p + q + ((1 : ℝ) • p + (-1 : ℝ) • q) = (2 : ℝ) • p by module, aux_sym_8511, smul_mulVec,
        t.aux_sym_7269 (aux_mem_lem_1383 hp hu) (by norm_num), smul_zero], by
      rw [aux_sym_6328, aux_sym_8511, sub_mulVec, smul_mulVec, complex_eq_lem_619, complex_eq_lem_619, aux_iff_lem_1556.1 hu, one_smul]⟩
  intro u hu
  have h7 := congrArg (· *ᵥ aux_sym_135 u) h5
  obtain ⟨a1, aux_sym_8407⟩ := aux_sym_10106 u hu
  obtain ⟨a2, aux_sym_6691⟩ := aux_sym_10106 _ a1
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, mulVec_sub, mulVec_smul, aux_sym_8407, aux_sym_6691, (aux_sym_10106 _ a2).2] at h7
  generalize ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) = S at *
  have h_step_21241 : S *ᵥ S *ᵥ u = 0 := funext fun i => by
    have := congrArg im (congrFun h7 i)
    simp only [aux_sym_135, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_im, mul_im, neg_im, sub_re, mul_re, I_re,
      I_im, ofReal_re, ofReal_im] at this
    show _ = (0 : ℝ)
    linarith
  have h_step_256 : S *ᵥ u = 0 := funext fun i => by
    have := congrArg re (congrFun h7 i)
    simp only [h_step_21241, mulVec_zero, Pi.zero_apply, aux_sym_135, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_im, mul_im,
      neg_re, sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im] at this
    show _ = (0 : ℝ)
    linarith
  rw [aux_sym_8407, h_step_256, show aux_sym_135 (0 : aux_sym_3583 D.n ℝ) = 0 from funext fun _ => ofReal_zero, zero_sub, neg_smul]

end aux_sym_6671.aux_sym_10665.G
