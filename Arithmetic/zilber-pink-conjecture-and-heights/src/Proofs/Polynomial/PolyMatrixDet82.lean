import Proofs.Matrix.MatrixDetSubmoduleEq48
import Proofs.Matrix.MatrixSubmoduleComplexEqZero3

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.AuxNs30
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S Set Filter Topology
open aux_sym_2832 (aux_sym_2758 aux_sym_267)
variable {n : ℕ} {D : aux_sym_2482 n} {J χ : aux_sym_3583 n ℝ} {x y z s : aux_sym_3583 n ℂ} {a b : aux_sym_5046 n ℝ} {k : ℕ}

def complexDef_265 (D : aux_sym_2482 n) (J : aux_sym_3583 n ℝ) : aux_sym_3583 n ℂ := -I • aux_sym_135 J - (2 : ℂ)⁻¹ • aux_decl_221 ℂ D.w
def aux_sym_10141 (D : aux_sym_2482 n) (J : aux_sym_3583 n ℝ) (x : aux_sym_3583 n ℂ) : Prop := x ∈ G D ℂ 1 ∧ ad D.L ℂ (complexDef_265 D J) *ᵥ x = -x
def aux_sym_6559 (D : aux_sym_2482 n) (J : aux_sym_3583 n ℝ) (x : aux_sym_3583 n ℂ) : Prop := x ∈ G D ℂ 1 ∧ ad D.L ℂ (complexDef_265 D J) *ᵥ x = 0
def aux_sym_9083 (D : aux_sym_2482 n) (χ : aux_sym_3583 n ℝ) (x : aux_sym_3583 n ℂ) : ℝ := (aux_sym_135 χ ⬝ᵥ ad D.L ℂ x *ᵥ star x).im
structure aux_sym_5908 (D : aux_sym_2482 n) (a : aux_sym_5046 n ℝ) : Prop where
  hm : aux_sym_10576 D.L a
  fix : ∀ s ∈ G D ℂ 2, aux_sym_267 a *ᵥ s = s
  w : AuxNs49 D ℂ *ᵥ aux_sym_267 a *ᵥ aux_decl_221 ℂ D.w = aux_decl_221 ℂ D.w
theorem aux_mem_lem_2735 {R : Type} [Field R] [CharZero R] {x y : aux_sym_3583 n R} (h : x ∈ G D R 0) (h' : y ∈ G D R k) : ad D.L R x *ᵥ y ∈ G D R k := by
  simpa using aux_lem_12509 h h'
theorem complex_mem_lem_52 (h : x ∈ G D ℂ 1) (h' : y ∈ G D ℂ 1) : ad D.L ℂ x *ᵥ y ∈ G D ℂ 2 := aux_lem_12509 (j := 1) (k := 1) h h'
theorem eq_of_matrix_complex_lem_91 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : aux_sym_3583 n ℂ) : star (aux_sym_267 A *ᵥ x) = aux_sym_267 A *ᵥ star x :=
  funext fun i => by simp [aux_sym_267, mulVec, dotProduct]
theorem complex_eq_lem_449 (x y : aux_sym_3583 n ℂ) : star (ad D.L ℂ x *ᵥ y) = ad D.L ℂ (star x) *ᵥ star y :=
  funext fun i => by simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem aux_eq_lem_2997 (v : aux_sym_3583 n ℝ) : star (aux_sym_135 v) = aux_sym_135 v := funext fun _ => conj_ofReal _
theorem complex_mem_lem_4 (h : x ∈ G D ℂ k) : star x ∈ G D ℂ k := aux_sym_5801 (starRingEnd ℂ) h
theorem complex_eq_lem_741 : aux_sym_267 (AuxNs49 D ℝ) = AuxNs49 D ℂ ∧ aux_sym_267 (aux_sym_918 D ℝ) = aux_sym_918 D ℂ ∧ aux_sym_267 (aux_sym_3199 D ℝ) = aux_sym_3199 D ℂ := ⟨aux_eq_lem_6086 ofRealHom, aux_eq_lem_7983 ofRealHom, aux_eq_lem_9379 ofRealHom⟩
theorem complex_eq_lem_113 : aux_sym_135 (aux_decl_221 ℝ D.w) = aux_decl_221 ℂ D.w := eq_of_ring_hom_lem_252 ofRealHom _
theorem complex_eq_lem_35 (u v : aux_sym_3583 n ℝ) : ad D.L ℂ (aux_sym_135 u) *ᵥ aux_sym_135 v = aux_sym_135 (ad D.L ℝ u *ᵥ v) := by rw [complex_eq_lem_106, eq_of_matrix_lem_759]
theorem of_complex_lem_855 (h : x ∈ G D ℂ k) : ∃ p ∈ G D ℝ k, ∃ q ∈ G D ℝ k, x = aux_sym_135 p + I • aux_sym_135 q := by
  have := aux_iff_lem_718.1 h
  rw [← aux_eq_lem_2979 ofRealHom] at this
  exact ⟨_, funext fun i => by simpa [W, mulVec, dotProduct, -aux_eq_lem_10227] using congrArg re (congrFun this i), _,
    funext fun i => by simpa [W, mulVec, dotProduct, -aux_eq_lem_10227] using congrArg im (congrFun this i), aux_lem_30934 x⟩
theorem complex_eq_lem_474 (u : x ∈ G D ℂ k) : ad D.L ℂ (complexDef_265 D J) *ᵥ x = -I • ad D.L ℂ (aux_sym_135 J) *ᵥ x - ((2 : ℂ)⁻¹ * k) • x := by
  rw [complexDef_265, aux_sym_6328, aux_sym_8511, aux_sym_8511, sub_mulVec, smul_mulVec, smul_mulVec, ← W, aux_iff_lem_718.1 u, smul_smul]
theorem complex_eq_lem_147 : star (complexDef_265 D J) = -aux_decl_221 ℂ D.w - complexDef_265 D J := funext fun i => by simp [complexDef_265, aux_sym_135, aux_decl_221]; ring
theorem aux_sym_10141.aux_sym_212 (u : aux_sym_10141 D J x) : aux_sym_6559 D J (star x) := ⟨complex_mem_lem_4 u.1, by
  have := congrArg star u.2
  rw [complex_eq_lem_449, complex_eq_lem_147, aux_sym_6328, aux_eq_lem_14178, sub_mulVec, neg_mulVec, ← W, aux_iff_lem_718.1 (complex_mem_lem_4 u.1), star_neg] at this
  simpa using this⟩
theorem aux_sym_6559.aux_sym_212 (u : aux_sym_6559 D J x) : aux_sym_10141 D J (star x) := ⟨complex_mem_lem_4 u.1, by
  have := congrArg star u.2
  rw [complex_eq_lem_449, complex_eq_lem_147, aux_sym_6328, aux_eq_lem_14178, sub_mulVec, neg_mulVec, ← W, aux_iff_lem_718.1 (complex_mem_lem_4 u.1), star_zero, sub_eq_zero] at this
  simpa using this.symm⟩
theorem aux_sym_369 {c : ℂ} (h : ∀ s ∈ G D ℂ 2, ad D.L ℂ y *ᵥ s = -s) (u : x ∈ G D ℂ 1) (v : z ∈ G D ℂ 1) (e : ad D.L ℂ y *ᵥ x = c • x)
    (e' : ad D.L ℂ y *ᵥ z = c • z) (c0 : 2 * c + 1 ≠ 0) : ad D.L ℂ x *ᵥ z = 0 := by
  have := aux_sym_211 (L := D.L) y x z
  rw [h _ (complex_mem_lem_52 u v), e, e', aux_sym_8511, smul_mulVec, mulVec_smul] at this
  exact (smul_eq_zero_iff_right c0).1 (by linear_combination (norm := module) -this)
theorem aux_eq_lem_15940 (p q : aux_sym_3583 n ℝ) : aux_sym_9083 D χ (aux_sym_135 p + I • aux_sym_135 q) = -2 * χ ⬝ᵥ ad D.L ℝ p *ᵥ q := by
  have : ad D.L ℂ (aux_sym_135 p + I • aux_sym_135 q) *ᵥ star (aux_sym_135 p + I • aux_sym_135 q) = (-2 * I) • aux_sym_135 (ad D.L ℝ p *ᵥ q) := by
    rw [star_add, star_smul, aux_eq_lem_2997, aux_eq_lem_2997, star_def, conj_I, aux_sym_5935, aux_sym_8511, add_mulVec, smul_mulVec, mulVec_add, mulVec_add, mulVec_smul,
      mulVec_smul, aux_sym_6513, aux_sym_6513, aux_eq_lem_10312 (aux_sym_135 q), complex_eq_lem_35]
    module
  rw [aux_sym_9083, this]; simp [aux_sym_135, dotProduct, Finset.mul_sum, mul_left_comm]
theorem eq_of_complex_lem_697 (x : aux_sym_3583 n ℂ) : aux_sym_9083 D χ (star x) = -aux_sym_9083 D χ x := by rw [aux_sym_9083, star_star, aux_eq_lem_10312, dotProduct_neg, neg_im, aux_sym_9083]
theorem norm_eq_of_complex_lem_14 (c : ℂ) (x : aux_sym_3583 n ℂ) : aux_sym_9083 D χ (c • x) = ‖c‖ ^ 2 * aux_sym_9083 D χ x := by
  rw [aux_sym_9083, star_smul, aux_sym_8511, smul_mulVec, mulVec_smul, smul_smul, dotProduct_smul, star_def, mul_conj, normSq_eq_norm_sq, smul_eq_mul,
    im_ofReal_mul, aux_sym_9083]
theorem aux_sym_10141.aux_sym_191 (P : aux_sym_7951 D J χ) (u : aux_sym_10141 D J x) (v : 0 ≤ aux_sym_9083 D χ x) : x = 0 := by
  obtain ⟨p, p1, q, -, rfl⟩ := of_complex_lem_855 u.1
  have e := u.2
  rw [complex_eq_lem_474 u.1, mulVec_add, mulVec_smul, complex_eq_lem_35, complex_eq_lem_35] at e
  obtain rfl : q = (2 : ℝ) • ad D.L ℝ J *ᵥ p := funext fun i => by
    have := congrArg im (congrFun e i)
    simp [aux_sym_135] at this ⊢
    linarith
  rw [aux_eq_lem_15940, mulVec_smul, dotProduct_smul, smul_eq_mul] at v
  rw [show p = 0 from by_contra fun c => by linarith [P p p1 c]]
  exact funext fun i => by simp [aux_sym_135]
theorem aux_sym_10141.le (P : aux_sym_7951 D J χ) (u : aux_sym_10141 D J x) : aux_sym_9083 D χ x ≤ 0 := (le_total _ _).elim id fun v => by simp [u.aux_sym_191 P v, aux_sym_9083]
theorem aux_sym_6559.aux_decl_218 (P : aux_sym_7951 D J χ) (u : aux_sym_6559 D J x) : 0 ≤ aux_sym_9083 D χ x := by simpa [eq_of_complex_lem_697] using u.aux_sym_212.le P
theorem aux_sym_5908.aux_sym_1028 (A : aux_sym_5908 D a) (x y : aux_sym_3583 n ℂ) : aux_sym_267 a *ᵥ ad D.L ℂ x *ᵥ y = ad D.L ℂ (aux_sym_267 a *ᵥ x) *ᵥ aux_sym_267 a *ᵥ y := (aux_lem_10617 A.hm).aux_sym_1028 x y
theorem aux_sym_5908.aux_decl_421 (A : aux_sym_5908 D a) (u : x ∈ G D ℂ 1) : AuxNs49 D ℂ *ᵥ aux_sym_267 a *ᵥ x = 0 := by
  have := congrArg (AuxNs49 D ℂ *ᵥ ·) (A.aux_sym_1028 (aux_decl_221 ℂ D.w) x)
  simpa only [(aux_sym_2134 _ _).1, A.w, ← W.eq_1, aux_iff_lem_718.1 u, aux_iff_lem_718.1 (aux_lem_419 _), Nat.cast_one, Nat.cast_zero, one_smul, zero_smul] using this
theorem aux_sym_5908.aux_decl_233 (A : aux_sym_5908 D a) (y) (u : x ∈ G D ℂ 1) :
    aux_sym_918 D ℂ *ᵥ aux_sym_267 a *ᵥ ad D.L ℂ y *ᵥ x = ad D.L ℂ (AuxNs49 D ℂ *ᵥ aux_sym_267 a *ᵥ y) *ᵥ aux_sym_918 D ℂ *ᵥ aux_sym_267 a *ᵥ x := by
  rw [A.aux_sym_1028, (aux_sym_2134 _ _).2.1, A.aux_decl_421 u, mulVec_zero, add_zero]
theorem aux_sym_5908.aux_sym_106 (A : aux_sym_5908 D a) (u : x ∈ G D ℂ 1) : aux_sym_9083 D χ (aux_sym_918 D ℂ *ᵥ aux_sym_267 a *ᵥ x) = aux_sym_9083 D χ x := by
  have := congrArg (aux_sym_3199 D ℂ *ᵥ ·) (A.aux_sym_1028 x (star x))
  simp only [A.fix _ (complex_mem_lem_52 u (complex_mem_lem_4 u)), (aux_sym_8228 (complex_mem_lem_52 u (complex_mem_lem_4 u))).2.2, (aux_sym_2134 (aux_sym_267 a *ᵥ x) _).2.2, A.aux_decl_421 u, A.aux_decl_421 (complex_mem_lem_4 u), aux_eq_zero_lem_1359, zero_mulVec,
    mulVec_zero, add_zero, zero_add] at this
  rw [aux_sym_9083, aux_sym_9083, this, ← complex_eq_lem_741.2.1, eq_of_matrix_complex_lem_91, eq_of_matrix_complex_lem_91]
theorem aux_sym_5908.aux_sym_2786 (A : aux_sym_5908 D a) (P : aux_sym_7951 D J χ) (u : aux_sym_6559 D J x) (v : aux_sym_10141 D J (aux_sym_918 D ℂ *ᵥ aux_sym_267 a *ᵥ x)) : x = 0 :=
  star_eq_zero.1 (u.aux_sym_212.aux_sym_191 P (by rw [eq_of_complex_lem_697, ← A.aux_sym_106 u.1]; exact neg_nonneg.2 (v.le P)))
theorem aux_sym_5908.aux_eq_lem_10339 (A : aux_sym_5908 D a) (x) : AuxNs49 D ℂ *ᵥ aux_sym_267 a *ᵥ AuxNs49 D ℂ *ᵥ x = AuxNs49 D ℂ *ᵥ aux_sym_267 a *ᵥ x := by
  conv_rhs => rw [← aux_decl_456 (D := D) x, mulVec_add, mulVec_add, mulVec_add, mulVec_add, A.aux_decl_421 (aux_sym_341 x), A.fix _ (aux_sym_1112 x), (aux_sym_8228 (aux_sym_1112 x)).1, add_zero,
    add_zero]
variable (h : AuxNs94 D J)
include h
theorem complex_mem_lem_63 : complexDef_265 D J ∈ G D ℂ 0 := sub_mem (Submodule.smul_mem _ _ (complex_mem_lem_14 h.1)) (Submodule.smul_mem _ _ aux_sym_6643)
theorem complex_eq_lem_757 (u : s ∈ G D ℂ 2) : ad D.L ℂ (complexDef_265 D J) *ᵥ s = -s := by
  rw [complex_eq_lem_474 u, aux_eq_lem_7754 (aux_sym_9502 h) _ u, complex_eq_zero_lem_59 h]; simp
theorem complex_lem_39 (u : x ∈ G D ℂ 1) : aux_sym_10141 D J (ad D.L ℂ (complexDef_265 D J) *ᵥ x) ∧ aux_sym_6559 D J (x + ad D.L ℂ (complexDef_265 D J) *ᵥ x) := by
  have e : ∀ v ∈ G D ℝ 1, ad D.L ℂ (aux_sym_135 J) *ᵥ ad D.L ℂ (aux_sym_135 J) *ᵥ aux_sym_135 v = -(4 : ℂ)⁻¹ • aux_sym_135 v := fun v m => by
    have := (h.2.2.1.choose_spec v m).1
    rw [smul_mulVec, pow_two, ← mulVec_mulVec] at this
    rw [complex_eq_lem_35, complex_eq_lem_35, show ad D.L ℝ J *ᵥ _ = -(4 : ℝ)⁻¹ • v by linear_combination (norm := module) (4 : ℝ)⁻¹ • this]
    exact funext fun i => by simp [aux_sym_135]
  have e' : ad D.L ℂ (aux_sym_135 J) *ᵥ ad D.L ℂ (aux_sym_135 J) *ᵥ x = -(4 : ℂ)⁻¹ • x := by
    obtain ⟨p, p1, q, aux_sym_1323, rfl⟩ := of_complex_lem_855 u
    simp only [mulVec_add, mulVec_smul, e p p1, e q aux_sym_1323]; module
  have : ad D.L ℂ (complexDef_265 D J) *ᵥ ad D.L ℂ (complexDef_265 D J) *ᵥ x = -(ad D.L ℂ (complexDef_265 D J) *ᵥ x) := by
    rw [complex_eq_lem_474 (aux_mem_lem_2735 (complex_mem_lem_63 h) u), complex_eq_lem_474 u, mulVec_sub, mulVec_smul, mulVec_smul, e']
    linear_combination (norm := module) I_mul_I • (-(4 : ℂ)⁻¹ • x)
  exact ⟨⟨aux_mem_lem_2735 (complex_mem_lem_63 h) u, this⟩, add_mem u (aux_mem_lem_2735 (complex_mem_lem_63 h) u), by rw [mulVec_add, this, add_neg_cancel]⟩
theorem complex_eq_lem_436 (u : x ∈ G D ℂ 0) : ad D.L ℂ (complexDef_265 D J) *ᵥ ad D.L ℂ (complexDef_265 D J) *ᵥ ad D.L ℂ (complexDef_265 D J) *ᵥ x = ad D.L ℂ (complexDef_265 D J) *ᵥ x := by
  have e : ∀ v ∈ G D ℝ 0, ad D.L ℂ (aux_sym_135 J) *ᵥ ad D.L ℂ (aux_sym_135 J) *ᵥ ad D.L ℂ (aux_sym_135 J) *ᵥ aux_sym_135 v = -(ad D.L ℂ (aux_sym_135 J) *ᵥ aux_sym_135 v) := fun v m => by
    have := (h.2.1 v m).1
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this
    rw [complex_eq_lem_35, complex_eq_lem_35, complex_eq_lem_35, this]
    exact funext fun i => ofReal_neg _
  have e' : ad D.L ℂ (aux_sym_135 J) *ᵥ ad D.L ℂ (aux_sym_135 J) *ᵥ ad D.L ℂ (aux_sym_135 J) *ᵥ x = -(ad D.L ℂ (aux_sym_135 J) *ᵥ x) := by
    obtain ⟨p, p1, q, aux_sym_1323, rfl⟩ := of_complex_lem_855 u
    simp only [mulVec_add, mulVec_smul, e p p1, e q aux_sym_1323]; module
  rw [complex_eq_lem_474 (aux_mem_lem_2735 (complex_mem_lem_63 h) (aux_mem_lem_2735 (complex_mem_lem_63 h) u)), complex_eq_lem_474 (aux_mem_lem_2735 (complex_mem_lem_63 h) u), complex_eq_lem_474 u]
  simp only [Nat.cast_zero, mul_zero, zero_smul, sub_zero, mulVec_smul, e']
  linear_combination (norm := module) I_mul_I • (I • ad D.L ℂ (aux_sym_135 J) *ᵥ x)
theorem aux_sym_8069 (x : aux_sym_3583 n ℂ) : AuxNs49 D ℂ *ᵥ ad D.L ℂ (complexDef_265 D J) *ᵥ x = ad D.L ℂ (complexDef_265 D J) *ᵥ AuxNs49 D ℂ *ᵥ x ∧
    aux_sym_918 D ℂ *ᵥ ad D.L ℂ (complexDef_265 D J) *ᵥ x = ad D.L ℂ (complexDef_265 D J) *ᵥ aux_sym_918 D ℂ *ᵥ x ∧
    aux_sym_3199 D ℂ *ᵥ ad D.L ℂ (complexDef_265 D J) *ᵥ x = ad D.L ℂ (complexDef_265 D J) *ᵥ aux_sym_3199 D ℂ *ᵥ x := by
  simpa only [aux_eq_zero_lem_1977 (complex_mem_lem_63 h), aux_eq_zero_lem_1359, zero_mulVec, add_zero] using aux_sym_2134 (D := D) (complexDef_265 D J) x
theorem complex_eq_zero_lem_20 (u : ad D.L ℂ (complexDef_265 D J) *ᵥ x = -x) (v : s ∈ G D ℂ 2) : ad D.L ℂ x *ᵥ s = 0 := by
  rw [← neg_neg x, ← u, aux_eq_lem_14178, neg_mulVec, aux_eq_lem_7754 (aux_sym_9502 h) _ v, aux_eq_zero_lem_352, mul_zero, zero_smul, neg_zero]
theorem aux_sym_3533 (A : aux_sym_5908 D a) (B : aux_sym_5908 D b) (e : a * b = 1) {η : aux_sym_3583 n ℂ} (t : ad D.L ℂ (complexDef_265 D J) *ᵥ η = -η)
    (f : ad D.L ℂ (complexDef_265 D J) *ᵥ ad D.L ℂ (complexDef_265 D J) *ᵥ aux_sym_267 b *ᵥ (complexDef_265 D J + η) = ad D.L ℂ (complexDef_265 D J) *ᵥ aux_sym_267 b *ᵥ (complexDef_265 D J + η)) :
    aux_sym_10141 D J (aux_sym_918 D ℂ *ᵥ η) ∧ (∀ χ, aux_sym_7951 D J χ → -aux_sym_9083 D χ (aux_sym_918 D ℂ *ᵥ η) ≤ 4 * (aux_sym_135 χ ⬝ᵥ aux_sym_3199 D ℂ *ᵥ η).im) ∧
      ad D.L ℂ (AuxNs49 D ℂ *ᵥ aux_sym_267 a *ᵥ complexDef_265 D J) *ᵥ (aux_sym_918 D ℂ *ᵥ aux_sym_267 a *ᵥ aux_decl_221 ℂ D.w + aux_sym_918 D ℂ *ᵥ η) = 0 := by
  have P : aux_sym_7951 D J h.2.2.1.choose := fun v m => (h.2.2.1.choose_spec v m).2
  have aux_sym_1303 : ∀ x, aux_sym_267 a *ᵥ aux_sym_267 b *ᵥ x = x := fun x => by rw [mulVec_mulVec, ← aux_eq_lem_698, e, aux_eq_lem_3313, one_mulVec]
  have t0 : ad D.L ℂ (complexDef_265 D J) *ᵥ AuxNs49 D ℂ *ᵥ η = -(AuxNs49 D ℂ *ᵥ η) := by rw [← (aux_sym_8069 h η).1, t, mulVec_neg]
  have t1 : aux_sym_10141 D J (aux_sym_918 D ℂ *ᵥ η) := ⟨aux_sym_341 η, by rw [← (aux_sym_8069 h η).2.1, t, mulVec_neg]⟩
  obtain ⟨c0, c1, c2⟩ : AuxNs49 D ℂ *ᵥ (complexDef_265 D J + η) = complexDef_265 D J + AuxNs49 D ℂ *ᵥ η ∧ aux_sym_918 D ℂ *ᵥ (complexDef_265 D J + η) = aux_sym_918 D ℂ *ᵥ η ∧
    aux_sym_3199 D ℂ *ᵥ (complexDef_265 D J + η) = aux_sym_3199 D ℂ *ᵥ η := by simp only [mulVec_add, aux_eq_zero_lem_1977 (complex_mem_lem_63 h), zero_add, and_self]
  have y2 : ∀ s ∈ G D ℂ 2, ad D.L ℂ (complexDef_265 D J + η) *ᵥ s = -s ∧ ad D.L ℂ (AuxNs49 D ℂ *ᵥ (complexDef_265 D J + η)) *ᵥ s = -s := fun s u => by
    rw [c0, aux_sym_5935, aux_sym_5935, add_mulVec, add_mulVec, complex_eq_lem_757 h u, complex_eq_zero_lem_20 h t u, complex_eq_zero_lem_20 h t0 u, add_zero, and_self]
  have aux_sym_2778 : ∀ x ∈ G D ℂ 1, aux_sym_10141 D J (ad D.L ℂ (AuxNs49 D ℂ *ᵥ (complexDef_265 D J + η)) *ᵥ x) := fun x u => ⟨aux_mem_lem_2735 (aux_lem_419 _) u, by
    have j : ∀ x, ad D.L ℂ (complexDef_265 D J) *ᵥ ad D.L ℂ (AuxNs49 D ℂ *ᵥ η) *ᵥ x = -(ad D.L ℂ (AuxNs49 D ℂ *ᵥ η) *ᵥ x) +
      ad D.L ℂ (AuxNs49 D ℂ *ᵥ η) *ᵥ ad D.L ℂ (complexDef_265 D J) *ᵥ x := fun x => by rw [aux_sym_211, t0, aux_eq_lem_14178, neg_mulVec]
    have r := (complex_lem_39 h (aux_mem_lem_2735 (aux_lem_419 η) u)).1.2
    rw [j, mulVec_add, mulVec_neg, j, j, (complex_lem_39 h u).1.2, mulVec_neg] at r
    rw [c0, aux_sym_5935, add_mulVec, mulVec_add, j, (complex_lem_39 h u).1.2]
    linear_combination (norm := module) -(2 : ℂ)⁻¹ • r⟩
  generalize complexDef_265 D J + η = y at f c0 c1 c2 y2 aux_sym_2778
  have aux_sym_619 : aux_sym_3199 D ℂ *ᵥ aux_sym_267 b *ᵥ y = 0 := by
    have := congrArg (aux_sym_3199 D ℂ *ᵥ ·) f
    simp only [(aux_sym_8069 h _).2.2, complex_eq_lem_757 h (aux_sym_1112 _), mulVec_neg, neg_neg] at this
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this
  have aux_sym_7014 : aux_sym_6559 D J (aux_sym_918 D ℂ *ᵥ aux_sym_267 b *ᵥ y) := ⟨aux_sym_341 _, by
    have := congrArg (aux_sym_918 D ℂ *ᵥ ·) f
    simp only [(aux_sym_8069 h _).2.1, (complex_lem_39 h (aux_sym_341 _)).1.2] at this
    linear_combination (norm := module) -(2 : ℂ)⁻¹ • this⟩
  have k := A.aux_sym_1028 (aux_decl_221 ℂ D.w) (aux_sym_267 b *ᵥ y)
  rw [aux_sym_1303, ← aux_decl_456 (D := D) (aux_sym_267 b *ᵥ y), aux_sym_619, add_zero, ← W, mulVec_add, aux_iff_lem_718.1 (aux_lem_419 _), aux_iff_lem_718.1 (aux_sym_341 _), Nat.cast_zero, zero_smul, zero_add,
    Nat.cast_one, one_smul] at k
  have aux_sym_5336 := congrArg (aux_sym_918 D ℂ *ᵥ ·) k
  have aux_sym_5555 := congrArg (aux_sym_3199 D ℂ *ᵥ ·) k
  simp only [(aux_sym_2134 (aux_sym_267 a *ᵥ _) y).2, A.w, ← W.eq_1, c1, c2, aux_iff_lem_718.1 (aux_sym_341 _), aux_iff_lem_718.1 (aux_sym_1112 _), Nat.cast_one, one_smul,
    aux_eq_lem_10312 _ (AuxNs49 D ℂ *ᵥ y), (y2 _ (aux_sym_1112 _)).2, neg_neg] at aux_sym_5336 aux_sym_5555
  have h_step_51088 := A.aux_sym_2786 P aux_sym_7014 (aux_sym_5336 ▸ ⟨add_mem (aux_sym_341 _) (neg_mem (aux_sym_2778 _ (aux_sym_341 _)).1), by
    rw [mulVec_add, mulVec_neg, t1.2, (aux_sym_2778 _ (aux_sym_341 _)).2, neg_add]⟩)
  have z0 : AuxNs49 D ℂ *ᵥ aux_sym_267 b *ᵥ y = aux_sym_267 b *ᵥ y := by simpa only [aux_sym_619, h_step_51088, add_zero] using aux_decl_456 (D := D) (aux_sym_267 b *ᵥ y)
  rw [h_step_51088, mulVec_zero, mulVec_zero] at aux_sym_5336 aux_sym_5555
  have tt : ad D.L ℂ (AuxNs49 D ℂ *ᵥ η) *ᵥ aux_sym_918 D ℂ *ᵥ η = 0 := by
    have r := (aux_sym_2778 _ t1.1).2
    rw [c0, aux_sym_5935, add_mulVec, t1.2, mulVec_add, mulVec_neg, t1.2, aux_sym_211, t0, t1.2, aux_eq_lem_14178, neg_mulVec, mulVec_neg] at r
    linear_combination (norm := module) -r
  have U := add_mem (aux_sym_341 (D := D) (aux_sym_267 a *ᵥ aux_decl_221 ℂ D.w)) (aux_sym_341 η)
  have u0 : ad D.L ℂ (AuxNs49 D ℂ *ᵥ y) *ᵥ (aux_sym_918 D ℂ *ᵥ aux_sym_267 a *ᵥ aux_decl_221 ℂ D.w + aux_sym_918 D ℂ *ᵥ η) = 0 := by
    rw [mulVec_add, ← add_neg_eq_zero.1 aux_sym_5336.symm, c0, aux_sym_5935, add_mulVec, t1.2, tt, add_zero, add_neg_cancel]
  have aux_sym_6589 : ∀ χ, aux_sym_9083 D χ (aux_sym_918 D ℂ *ᵥ aux_sym_267 a *ᵥ aux_decl_221 ℂ D.w + aux_sym_918 D ℂ *ᵥ η) - aux_sym_9083 D χ (aux_sym_918 D ℂ *ᵥ η) = 4 * (aux_sym_135 χ ⬝ᵥ aux_sym_3199 D ℂ *ᵥ η).im := fun χ => by
    have r : ∀ M : aux_sym_5046 n ℝ, aux_sym_267 M *ᵥ aux_sym_267 a *ᵥ aux_decl_221 ℂ D.w = aux_sym_135 (M *ᵥ a *ᵥ aux_decl_221 ℝ D.w) := fun M => by rw [eq_of_matrix_lem_759, eq_of_matrix_lem_759, complex_eq_lem_113]; rfl
    obtain ⟨p, -, q, -, o⟩ := of_complex_lem_855 (aux_sym_341 (D := D) η)
    have aux_sym_3657 := congrArg (fun v => (aux_sym_135 χ ⬝ᵥ v).im) aux_sym_5555
    generalize aux_sym_3199 D ℂ *ᵥ η = ζ at aux_sym_3657 ⊢
    rw [o, ← complex_eq_lem_741.2.1, r] at aux_sym_3657 ⊢
    rw [← add_assoc, show aux_sym_135 _ + aux_sym_135 _ = aux_sym_135 (_ + _) from funext fun _ => (ofReal_add _ _).symm, aux_eq_lem_15940, aux_eq_lem_15940, aux_sym_5935, add_mulVec, dotProduct_add]
    simp only [← complex_eq_lem_741.2.2, r, mulVec_add, mulVec_smul, complex_eq_lem_35, dotProduct_add, dotProduct_smul, smul_eq_mul,
      show ∀ v, aux_sym_135 χ ⬝ᵥ aux_sym_135 v = ((χ ⬝ᵥ v : ℝ) : ℂ) from fun v => by simp [aux_sym_135, dotProduct]] at aux_sym_3657
    simp [-mulVec_mulVec] at aux_sym_3657
    linarith
  generalize aux_sym_918 D ℂ *ᵥ aux_sym_267 a *ᵥ aux_decl_221 ℂ D.w + aux_sym_918 D ℂ *ᵥ η = u at U u0 aux_sym_6589
  have aux_sym_6713 : aux_sym_267 b *ᵥ y ∈ G D ℂ 0 := z0 ▸ aux_lem_419 _
  have aux_sym_4428 : ∀ x, aux_sym_6559 D J x → ad D.L ℂ (aux_sym_267 b *ᵥ y) *ᵥ x = 0 := fun x v => A.aux_sym_2786 P ⟨aux_mem_lem_2735 aux_sym_6713 v.1, by
    have r := (complex_lem_39 h (aux_mem_lem_2735 aux_sym_6713 v.1)).1.2
    rw [aux_sym_211 _ _ x, v.2, mulVec_zero, add_zero] at r ⊢
    rw [aux_sym_211, f, v.2, mulVec_zero, add_zero] at r
    linear_combination (norm := module) (2 : ℂ)⁻¹ • r⟩ (by rw [A.aux_decl_233 _ v.1, aux_sym_1303]; exact aux_sym_2778 _ (aux_sym_341 _))
  have aux_sym_5271 : ad D.L ℂ (aux_sym_267 b *ᵥ y) *ᵥ aux_sym_918 D ℂ *ᵥ aux_sym_267 b *ᵥ u = 0 := by rw [← z0, ← B.aux_eq_lem_10339, ← B.aux_decl_233 _ U, u0, mulVec_zero, mulVec_zero]
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := complex_lem_39 h (aux_sym_341 (D := D) (aux_sym_267 b *ᵥ u))
  have up : aux_sym_6559 D J (aux_sym_918 D ℂ *ᵥ aux_sym_267 b *ᵥ u) := ⟨aux_sym_341 _, aux_sym_1323.aux_sym_191 P (by
    have := aux_sym_4428 _ aux_sym_1492
    rw [mulVec_add, aux_sym_5271, zero_add] at this
    rw [aux_sym_9083, aux_sym_369 (y := aux_sym_267 b *ᵥ y) (c := 0) (fun s v => by rw [← B.fix s v, ← B.aux_sym_1028, (y2 s v).1, mulVec_neg]) aux_sym_1323.1 aux_sym_1323.aux_sym_212.1
      (by rw [this, zero_smul]) (by rw [aux_sym_4428 _ aux_sym_1323.aux_sym_212, zero_smul]) (by simp)]
    simp)⟩
  refine ⟨t1, fun χ v => by linarith [aux_sym_6589 χ, up.aux_decl_218 v, B.aux_sym_106 (χ := χ) U], ?_⟩
  have := A.aux_decl_233 (complexDef_265 D J) up.1
  rw [up.2, mulVec_zero, mulVec_zero, eq_sub_of_add_eq (show aux_sym_918 D ℂ *ᵥ aux_sym_267 b *ᵥ u + _ = _ by
    simpa only [B.aux_decl_421 U, zero_add] using aux_decl_456 (D := D) (aux_sym_267 b *ᵥ u)), mulVec_sub, aux_sym_1303, A.fix _ (aux_sym_1112 _), mulVec_sub, (aux_lem_15571 U).2.1,
    (aux_sym_8228 (aux_sym_1112 _)).2.1, sub_zero] at this
  exact this.symm
omit h in
theorem det_le_lem_11 {X : aux_sym_5046 n ℂ} (h : ∀ (c : ℂ) x, x ≠ 0 → X *ᵥ x = c • x → 1 ≤ ‖c‖) : 1 ≤ ‖X.det‖ := by
  rw [det_eq_prod_roots_charpoly]
  refine Multiset.prod_induction (fun z : ℂ => 1 ≤ ‖z‖) _ (fun a b u v => norm_mul a b ▸ one_le_mul_of_one_le_of_one_le u v) norm_one.ge
    fun c u => ?_
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly X c).symm.trans (Polynomial.isRoot_of_mem_roots u))
  exact h c x x0 ((sub_eq_zero.1 (sub_mulVec _ _ x ▸ e)).symm.trans (funext fun i => by simp [scalar_apply, mulVec_diagonal]))
def aux_decl_244 (D : aux_sym_2482 n) (J : aux_sym_3583 n ℝ) : aux_sym_5046 n ℂ := (2 : ℂ)⁻¹ • (ad D.L ℂ (complexDef_265 D J) - 1) * ad D.L ℂ (complexDef_265 D J) * AuxNs49 D ℂ
def aux_sym_1323 (D : aux_sym_2482 n) (J : aux_sym_3583 n ℝ) : aux_sym_5046 n ℂ := -(ad D.L ℂ (complexDef_265 D J) * aux_sym_918 D ℂ)
theorem aux_lem_25567 (B : aux_sym_5908 D b) : 1 ≤ ‖(1 + aux_sym_1323 D J * (aux_sym_267 b - 1)).det‖ := det_le_lem_11 fun c x x0 e => by
  have P : aux_sym_7951 D J h.2.2.1.choose := fun v m => (h.2.2.1.choose_spec v m).2
  by_cases c1 : c = 1
  · rw [c1, norm_one]
  have aux_sym_10448 : ∀ (c : ℂ) x, aux_sym_10141 D J x → aux_sym_10141 D J (c • x) := fun c x u => ⟨Submodule.smul_mem _ _ u.1, by rw [mulVec_smul, u.2, smul_neg]⟩
  rw [add_mulVec, one_mulVec, aux_sym_1323, ← mulVec_mulVec, neg_mulVec, ← mulVec_mulVec] at e
  have u : aux_sym_10141 D J x := by
    have := aux_sym_10448 (1 - c)⁻¹ _ (complex_lem_39 h (aux_sym_341 ((aux_sym_267 b - 1) *ᵥ x))).1
    rwa [show _ *ᵥ _ *ᵥ _ = (1 - c) • x by linear_combination (norm := module) -e, inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm c1))] at this
  rw [sub_mulVec, one_mulVec, mulVec_sub, (aux_lem_15571 u.1).2.1, mulVec_sub, u.2] at e
  have v := (complex_lem_39 h (aux_sym_341 (aux_sym_267 b *ᵥ x))).2
  have k := B.aux_sym_106 (χ := h.2.2.1.choose) u.1
  rw [show aux_sym_918 D ℂ *ᵥ aux_sym_267 b *ᵥ x = (aux_sym_918 D ℂ *ᵥ aux_sym_267 b *ᵥ x + ad D.L ℂ (complexDef_265 D J) *ᵥ aux_sym_918 D ℂ *ᵥ aux_sym_267 b *ᵥ x) + c • x by
    linear_combination (norm := module) e] at k
  have u' := aux_sym_10448 c x u
  generalize _ + ad D.L ℂ (complexDef_265 D J) *ᵥ _ = z at v k
  rw [aux_sym_9083, star_add, aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, aux_sym_369 (c := 0) (fun _ => complex_eq_lem_757 h) v.1 u'.aux_sym_212.1 (by rw [v.2, zero_smul])
    (by rw [u'.aux_sym_212.2, zero_smul]) (by simp), aux_sym_369 (c := -1) (fun _ => complex_eq_lem_757 h) u'.1 v.aux_sym_212.1 (by rw [u'.2, neg_one_smul])
    (by rw [v.aux_sym_212.2, neg_one_smul]) (by norm_num), add_zero, zero_add, dotProduct_add, add_im, ← aux_sym_9083, ← aux_sym_9083, norm_eq_of_complex_lem_14] at k
  have := v.aux_decl_218 P
  have := lt_of_not_ge (mt (u.aux_sym_191 P) x0)
  exact (one_le_sq_iff_one_le_abs _).1 (by nlinarith) |>.trans (abs_norm c).le
theorem aux_decl_778 (B : aux_sym_5908 D b) : (1 + (aux_decl_244 D J + aux_sym_1323 D J + aux_sym_3199 D ℂ) * (aux_sym_267 b - 1)).det = (1 + aux_decl_244 D J * (aux_sym_267 b - 1)).det * (1 + aux_sym_1323 D J * (aux_sym_267 b - 1)).det := by
  have aux_sym_7014 : aux_decl_244 D J * (aux_sym_267 b - 1) * aux_sym_1323 D J = 0 := aux_eq_lem_4159 fun v => by
    have u := neg_mem (aux_mem_lem_2735 (complex_mem_lem_63 h) (aux_sym_341 v))
    simp only [aux_decl_244, aux_sym_1323, ← mulVec_mulVec, neg_mulVec, sub_mulVec (aux_sym_267 b), one_mulVec, mulVec_sub (AuxNs49 D ℂ), B.aux_decl_421 u, (aux_lem_15571 u).1, sub_zero,
      mulVec_zero, zero_mulVec]
  have aux_sym_619 : (aux_sym_267 b - 1) * aux_sym_3199 D ℂ = 0 := aux_eq_lem_4159 fun v => by rw [← mulVec_mulVec, sub_mulVec, B.fix _ (aux_sym_1112 v), one_mulVec, sub_self, zero_mulVec]
  generalize aux_sym_267 b - 1 = c at aux_sym_7014 aux_sym_619
  rw [show 1 + (aux_decl_244 D J + aux_sym_1323 D J + aux_sym_3199 D ℂ) * c = (1 + aux_decl_244 D J * c) * (1 + aux_sym_1323 D J * c) * (1 + aux_sym_3199 D ℂ * c) by
    linear_combination (norm := noncomm_ring) -(aux_sym_7014 * c * (1 + aux_sym_3199 D ℂ * c)) - (aux_decl_244 D J + aux_sym_1323 D J) * aux_sym_619 * c, det_mul, det_mul,
    det_one_add_mul_comm (aux_sym_3199 D ℂ), aux_sym_619, add_zero, det_one, mul_one]
theorem det_lem_24 (cone : aux_sym_10665.auxDef_10560) : ∃ C : ℝ, ∀ a b J', aux_sym_5908 D a → aux_sym_5908 D b → a * b = 1 → J' ∈ aux_sym_7783 D J → AuxNs49 D ℂ *ᵥ aux_sym_267 a *ᵥ complexDef_265 D J = complexDef_265 D J' →
    1 ≤ ‖(1 + aux_decl_244 D J * (aux_sym_267 b - 1)).det‖ ∧ ‖J'‖ ≤ C * ‖(1 + aux_decl_244 D J * (aux_sym_267 b - 1)).det‖ ^ 2 := by
  obtain ⟨m, L', α, β, A⟩ := aux_decl_76 D
  obtain ⟨c1, -, -, -, C, _, c2, -⟩ := cone ⟨m, L', _, A.aux_sym_8060 h⟩
  obtain ⟨K, -, k⟩ := ((aux_sym_3042 ℝ α).mulVecLin.domRestrict (G D ℝ 0 ⊓ ⨅ z ∈ {z ∈ G D ℝ 0 | aux_sym_3042 ℝ α *ᵥ z = 0},
    LinearMap.ker (dotProductBilin ℝ ℝ z ∘ₗ (aux_sym_9261 D.L ℝ).mulVecLin))).exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun ⟨d, d0, d1⟩ q => by
      simp only [SetLike.mem_coe, Submodule.mem_iInf] at d1
      exact Subtype.ext (A.aux_sym_7755 h d0 q (d1 _ ⟨aux_sym_6643, A.aux_sym_7481⟩) (d1 _ ⟨d0, q⟩)))
  refine ⟨‖J‖ + K * (C + ‖aux_sym_3042 ℝ α *ᵥ J‖), fun a b J' aux_sym_3372 Ab e p f => ?_⟩
  have aux_sym_1303 : aux_sym_3042 ℂ α * aux_sym_3042 ℂ β = 1 := by rw [← eq_of_matrix_lem_643, A.inv, aux_eq_lem_9661]
  have aux_sym_5270 : ∀ v, AuxNs49 D ℂ * ad D.L ℂ (aux_sym_3042 ℂ β *ᵥ aux_sym_3042 ℂ α *ᵥ v - v) = 0 := fun v => A.aux_sym_3937.1 (by rw [mulVec_sub, A.aux_eq_lem_11462, sub_self])
  have t : ∀ a b, aux_sym_5908 D a → a * b = 1 → aux_sym_3042 ℂ α * aux_sym_267 a * aux_sym_3042 ℂ β * aux_sym_3042 ℂ α = aux_sym_3042 ℂ α * aux_sym_267 a := fun a b u e => aux_eq_lem_4159 fun v => by
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, A.aux_sym_3937, (aux_lem_10617 u.hm).aux_eq_lem_13733 (g' := aux_sym_267 b) (by rw [← aux_eq_lem_698, e, aux_eq_lem_3313])]
    refine aux_eq_lem_4159 fun z => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← u.aux_eq_lem_10339, mulVec_mulVec _ (AuxNs49 D ℂ) (ad D.L ℂ _), aux_sym_5270, zero_mulVec, mulVec_zero,
      mulVec_zero, zero_mulVec]
  have t1 := t a b aux_sym_3372 e
  have st : (aux_sym_3042 ℂ α * aux_sym_267 a * aux_sym_3042 ℂ β).map star = aux_sym_3042 ℂ α * aux_sym_267 a * aux_sym_3042 ℂ β := by ext; simp [mul_apply, aux_sym_3042, aux_sym_267]
  have aux_sym_1850 : aux_sym_3042 ℂ α * aux_sym_267 a * aux_sym_3042 ℂ β * (aux_sym_3042 ℂ α * aux_sym_267 b * aux_sym_3042 ℂ β) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t1, Matrix.mul_assoc _ (aux_sym_267 a), ← aux_eq_lem_698, e, aux_eq_lem_3313, Matrix.mul_one, aux_sym_1303]
  have am : ∀ J, aux_sym_3042 ℂ α *ᵥ complexDef_265 D J = -I • aux_sym_135 (aux_sym_3042 ℝ α *ᵥ J) := fun J => by
    rw [complexDef_265, mulVec_sub, mulVec_smul, mulVec_smul, A.aux_sym_7481, smul_zero, sub_zero, eq_of_matrix_lem_759, ← eq_of_ring_hom_lem_161 ofRealHom]; rfl
  have d1 : (1 + aux_decl_244 D J * (aux_sym_267 b - 1)).det = (1 + (aux_sym_3042 ℂ α * aux_sym_267 b * aux_sym_3042 ℂ β - 1) * AuxStruct54.pm ⟨m, L', _, A.aux_sym_8060 h⟩ (aux_sym_3042 ℝ α *ᵥ J)).det := by
    have e1 : aux_decl_244 D J = aux_decl_244 D J * aux_sym_3042 ℂ β * aux_sym_3042 ℂ α := aux_eq_lem_4159 fun v => by
      have := congrArg (· *ᵥ complexDef_265 D J) (aux_sym_5270 v)
      simp only [← mulVec_mulVec, aux_eq_lem_10312 _ (complexDef_265 D J), mulVec_neg, (aux_sym_8069 h _).1, zero_mulVec, neg_eq_zero, mulVec_sub, sub_eq_zero] at this
      simp only [aux_decl_244, ← mulVec_mulVec, this]
    have e2 : aux_sym_3042 ℂ α * aux_decl_244 D J = AuxStruct54.pm ⟨m, L', _, A.aux_sym_8060 h⟩ (aux_sym_3042 ℝ α *ᵥ J) * aux_sym_3042 ℂ α := aux_eq_lem_4159 fun v => by
      simp only [aux_decl_244, AuxStruct54.pm, AuxStruct54.aux_sym_905, pow_two, ← mulVec_mulVec, smul_mulVec, sub_mulVec, one_mulVec, mulVec_smul, mulVec_sub, A.aux_eq_lem_3631, am, aux_sym_8511]
      rw [mulVec_mulVec v, A.aux_eq_lem_9396]
      linear_combination (norm := module) I_mul_I • ((2 : ℂ)⁻¹ • ad L' ℂ (aux_sym_135 (aux_sym_3042 ℝ α *ᵥ J)) *ᵥ ad L' ℂ (aux_sym_135 (aux_sym_3042 ℝ α *ᵥ J)) *ᵥ aux_sym_3042 ℂ α *ᵥ v)
    have t2 := t b a Ab (mul_eq_one_comm.1 e)
    generalize aux_sym_3042 ℂ α * aux_sym_267 b * aux_sym_3042 ℂ β = b' at t2
    rw [e1, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_sub, ← t2, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc b',
      ← Matrix.mul_assoc (aux_sym_3042 ℂ α), e2, Matrix.mul_assoc _ (aux_sym_3042 ℂ α), aux_sym_1303, Matrix.mul_one, sub_mul, one_mul]
  have ay : (aux_sym_3042 ℂ α * aux_sym_267 a * aux_sym_3042 ℂ β) *ᵥ aux_sym_135 (aux_sym_3042 ℝ α *ᵥ J) = aux_sym_135 (aux_sym_3042 ℝ α *ᵥ J') := smul_right_injective _ (neg_ne_zero.2 I_ne_zero) (by
    show -I • _ = -I • _
    rw [← mulVec_smul, ← am, ← am, mulVec_mulVec, t1, ← f, mulVec_mulVec _ _ (AuxNs49 D ℂ), A.aux_eq_lem_9396, mulVec_mulVec])
  have hm : aux_sym_10576 L' (aux_sym_3042 ℂ α * aux_sym_267 a * aux_sym_3042 ℂ β) := fun u => aux_eq_lem_4159 fun v => by
    rw [← mulVec_mulVec, ← A.aux_eq_lem_11462 u, ← A.aux_eq_lem_11462 v, ← A.aux_eq_lem_3631, ← mulVec_mulVec _ (ad L' ℂ _)]
    simp only [mulVec_mulVec _ (aux_sym_3042 ℂ α * aux_sym_267 a * aux_sym_3042 ℂ β) (aux_sym_3042 ℂ α), t1]
    simp only [← mulVec_mulVec, aux_sym_3372.aux_sym_1028, A.aux_eq_lem_3631]
  generalize aux_sym_3042 ℂ α * aux_sym_267 a * aux_sym_3042 ℂ β = a' at st aux_sym_1850 ay hm
  generalize aux_sym_3042 ℂ α * aux_sym_267 b * aux_sym_3042 ℂ β = b' at aux_sym_1850 d1
  have aux_sym_3129 := A.aux_lem_221 h (mem_connectedComponentIn h)
  have aux_sym_2778 := A.aux_lem_221 h p
  have u := isUnit_det_of_right_inverse aux_sym_1850
  have g := (c1 a' ⟨u, hm⟩ _ aux_sym_3129 _ ⟨aux_sym_2778, by rw [ay, sub_self, mulVec_zero]⟩).2.2
  obtain ⟨g1, g2, aux_sym_8244, -⟩ := c2 _ aux_sym_2778
  have nm := ZeroHomClass.bound_of_antilipschitz _ k ⟨J' - J, sub_mem (S := Submodule ℝ _) (aux_sym_7783.aux_lem_276 p).1 h.1, by
    simp only [SetLike.mem_coe, Submodule.mem_iInf]; exact fun z v => (A.aux_sym_3262 h p).2 z v.1 v.2⟩
  replace nm : ‖J' - J‖ ≤ K * ‖aux_sym_3042 ℝ α *ᵥ J' - aux_sym_3042 ℝ α *ᵥ J‖ := nm.trans_eq (congrArg (K * ‖·‖) (mulVec_sub (aux_sym_3042 ℝ α) J' J))
  have aux_sym_1945 : ad L' ℂ (aux_sym_135 (aux_sym_3042 ℝ α *ᵥ J)) * (ad L' ℂ (aux_sym_135 (aux_sym_3042 ℝ α *ᵥ J)) * ad L' ℂ (aux_sym_135 (aux_sym_3042 ℝ α *ᵥ J))) = -ad L' ℂ (aux_sym_135 (aux_sym_3042 ℝ α *ᵥ J)) := by
    have := congrArg ofRealHom.mapMatrix (A.aux_sym_8060 h).1
    rw [map_pow, map_neg, pow_three] at this
    rw [complex_eq_lem_106]; exact this
  clear c1 c2 k
  have aux_sym_5284 := det_ne_zero_lem_7 (R := ℂ) (A.aux_sym_8060 h)
  have aux_sym_5702 := aux_eq_lem_351 (L := L') (aux_sym_135 (aux_sym_3042 ℝ α *ᵥ J))
  have aux_sym_1352 : aux_sym_9261 L' ℂ * b' = a'ᵀ * aux_sym_9261 L' ℂ := by rw [← mul_one (a'ᵀ * _), ← aux_sym_1850, ← mul_assoc, hm.aux_sym_9261 aux_sym_1850]
  rw [st, nonsing_inv_mul_cancel_right _ _ u] at g
  simp only [aux_sym_10665.aux_sym_6806, AuxStruct54.aux_sym_9256, AuxStruct54.co, AuxStruct54.e2, AuxStruct54.pm, AuxStruct54.aux_sym_68, AuxStruct54.aux_sym_905, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, aux_sym_6513, mulVec_zero, smul_zero,
    sub_zero, star_zero, neg_zero, aux_eq_zero_lem_1359, mul_zero, add_zero, mul_one] at g d1
  generalize ad L' ℂ (aux_sym_135 (aux_sym_3042 ℝ α *ᵥ J)) = Y at g d1 aux_sym_1945 aux_sym_5702
  have pp : -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) * -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) = -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) := by
    simp only [neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, aux_sym_1945, mul_neg]
    linear_combination (norm := module) I_mul_I • ((4 : ℂ)⁻¹ • (Y * Y))
  have aux_sym_4428 : aux_sym_9261 L' ℂ * (2 : ℂ)⁻¹ • (I • Y - Y * Y) = (-((2 : ℂ)⁻¹ • (I • Y + Y * Y)))ᵀ * aux_sym_9261 L' ℂ := by
    simp only [transpose_neg, transpose_smul, transpose_add, transpose_mul, neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub,
      mul_assoc, aux_sym_5702, mul_neg, ← mul_assoc Yᵀ (aux_sym_9261 L' ℂ), neg_neg]
    module
  generalize -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) = pl at g pp aux_sym_4428
  generalize (2 : ℂ)⁻¹ • (I • Y - Y * Y) = pm at d1 aux_sym_4428
  have d2 : (1 + (b' - 1) * pm).det = (pl * a' * pl + (1 - pl)).det := mul_left_cancel₀ aux_sym_5284 (by
    rw [show pl * a' * pl + (1 - pl) = 1 + pl * (a' - 1) * pl by linear_combination (norm := noncomm_ring) pp, det_one_add_mul_comm _ pl,
      ← mul_assoc pl, pp, ← det_mul, ← det_transpose (1 + pl * _), mul_comm (det _), ← det_mul]
    simp only [transpose_add, transpose_mul, transpose_sub, transpose_one]
    exact congrArg det (by linear_combination (norm := noncomm_ring) aux_sym_1352 * pm + (a'ᵀ - 1) * aux_sym_4428))
  rw [pp, add_sub_cancel, det_one, norm_one, ← d2, ← d1, ← pow_two] at g
  have δ0 := norm_nonneg (1 + aux_decl_244 D J * (aux_sym_267 b - 1)).det
  generalize ‖(1 + aux_decl_244 D J * (aux_sym_267 b - 1)).det‖ = δ at g δ0
  have h_step_52365 : 1 ≤ δ ^ 2 := by nlinarith
  have a1 : ‖aux_sym_3042 ℝ α *ᵥ J'‖ ≤ C * δ ^ 2 := by
    have := mul_le_mul_of_nonneg_right aux_sym_8244 (sq_nonneg δ)
    rwa [mul_assoc, g, mul_one] at this
  have a2 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add a1 (le_mul_of_one_le_right (norm_nonneg (aux_sym_3042 ℝ α *ᵥ J)) h_step_52365))) K.2
  exact ⟨by nlinarith, by
    linarith [norm_le_insert' J' J, le_mul_of_one_le_right (norm_nonneg J) h_step_52365, show (K : ℝ) * _ ≤ K * _ from a2]⟩
end AuxNs1671.AuxNs30
