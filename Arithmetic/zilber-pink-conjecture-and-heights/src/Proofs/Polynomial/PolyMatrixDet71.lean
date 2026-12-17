import Proofs.Polynomial.PolyMatrixTraceMem
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly100
import Proofs.IntermediateField.IntermediateFieldPolyMatrix28
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.Polynomial.PolyRingHomComplex2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace aux_sym_4729.W.AuxNs760
open Matrix Finset aux_sym_6671 aux_sym_6671.L AuxNs924 aux_sym_6671.aux_sym_6529 aux_sym_6671.aux_sym_6529.AuxNs502 aux_sym_6671.aux_sym_6529.AuxStruct26 Filter
open aux_sym_4729.aux_sym_10314 (Sc aux_sym_9732 aux_lem_24355 aux_lem_15454 aux_iff_lem_965)
open aux_sym_6671.W (aux_sym_816 aux_sym_1372 Pair)
open aux_sym_6671.aux_sym_10278 (AuxStruct249)
section
variable {K a b c : Type} [Field K] {R i k : ℕ} {x y : K} {M M' : Matrix a b K}
def Z (R k : ℕ) (x : K) : Prop := aux_sym_1701 (aux_sym_9569^[4 * k] R) x
def aux_sym_10380 (R k : ℕ) (M : Matrix a b K) : Prop := ∀ i j, Z R k (M i j)
theorem aux_sym_212 (h : aux_sym_1701 (aux_sym_9569^[4] (aux_sym_9569^[4 * k] R)) x) : Z R (k + 1) x := by rwa [← Function.iterate_add_apply, add_comm] at h
theorem Z.up (h : Z R i x) (e : i ≤ k := by omega) : Z R k x := aux_sym_8505 h (aux_lem_25700 (by omega) R)
theorem aux_sym_10380.up (h : aux_sym_10380 R i M) (e : i ≤ k := by omega) : aux_sym_10380 R k M := fun u v => (h u v).up e
theorem Z.aux_sym_39 {s : Finset a} {f : a → K} (n : #s ≤ R) (h : ∀ j, Z R k (f j)) : Z R (k + 1) (∑ j ∈ s, f j) :=
  aux_sym_212 (sum_mem_of_card_lem_2 (n.trans (aux_sym_2349 _ R)) fun j _ => h j)
theorem aux_sym_10380.aux_sym_39 {s : Finset c} {f : c → Matrix a b K} (n : #s ≤ R) (h : ∀ j, aux_sym_10380 R k (f j)) : aux_sym_10380 R (k + 1) (∑ j ∈ s, f j) := fun u v =>
  Matrix.sum_apply u v s f ▸ Z.aux_sym_39 n fun j => h j u v
theorem aux_lem_13312 {m : ℕ} {M : aux_sym_5046 m ℚ} (h : (aux_sym_10314.aux_sym_10453 M).p R) : aux_sym_10380 R k (aux_sym_1372 M) := fun u v => Z.up (i := 0) (_root_.aux_sym_4729.K.AuxNs6209.aux_sym_2284 (Rat.castHom ℝ) (aux_lem_24355 (h u v)))
variable (g : aux_sym_6058 R)
include g
theorem aux_sym_105 (k : ℕ) : 2 ≤ aux_sym_9569^[k] R := le_trans (le_trans (by norm_num) g) (aux_sym_2349 k R)
theorem aux_sym_178 {z : ℤ} (h : |z| ≤ 2) : Z R k (z : K) := have := aux_sym_105 g (4 * k); aux_lem_17504 (by omega) (by omega)
theorem Z.add (h : Z R k x) (h' : Z R k y) : Z R (k + 1) (x + y) := aux_sym_212 (aux_lem_16060 h h' (aux_sym_105 g _))
theorem Z.mul (h : Z R k x) (h' : Z R k y) : Z R (k + 1) (x * y) := aux_sym_212 (aux_lem_24486 h h' (aux_sym_105 g _))
theorem aux_sym_10380.add (h : aux_sym_10380 R k M) (h' : aux_sym_10380 R k M') : aux_sym_10380 R (k + 1) (M + M') := fun u v => (h u v).add g (h' u v)
theorem aux_sym_10380.smul (h : Z R k x) (h' : aux_sym_10380 R k M) : aux_sym_10380 R (k + 1) (x • M) := fun u v => h.mul g (h' u v)
theorem aux_sym_10380.aux_sym_62 [DecidableEq a] : aux_sym_10380 R k (1 : Matrix a a K) := fun u v => by
  rw [one_apply]
  split_ifs
  exacts [by simpa using aux_sym_178 (K := K) g (z := 1) (by simp), by simpa using aux_sym_178 (K := K) g (z := 0) (by simp)]
variable {n : ℕ} (l : n ≤ R)
include l
theorem aux_decl_262 {u v : Fin n → K} (p : ∀ j, Z R k (u j)) (r : ∀ j, Z R k (v j)) : Z R (k + 2) (∑ j, u j * v j) :=
  Z.aux_sym_39 ((card_fin n).trans_le l) fun j => (p j).mul g (r j)
theorem aux_sym_10380.mul {A : Matrix a (Fin n) K} {C : Matrix (Fin n) c K} (h : aux_sym_10380 R k A) (h' : aux_sym_10380 R k C) : aux_sym_10380 R (k + 2) (A * C) :=
  fun u v => aux_decl_262 g l (h u) (h' · v)
theorem aux_sym_10380.det {A : aux_sym_5046 n K} (h : aux_sym_10380 R k A) : Z R (k + 3) A.det := by
  rw [det_apply']
  refine aux_sym_212 (sum_mem_of_card_lem_2 ?_ fun σ _ => Z.mul g (aux_sym_178 g (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; simp))
    (aux_sym_212 (prod_lem_103 (((card_fin n).trans_le l).trans (aux_sym_2349 _ R)) fun j _ => h _ j)))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  exact ((Nat.factorial_le l).trans (aux_lem_14268 R)).trans (aux_lem_25700 (k := 1) (by omega) R)
theorem aux_sym_10380.aux_decl_130 {A : aux_sym_5046 n K} (h : aux_sym_10380 R k A) : aux_sym_10380 R (k + 4) A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  refine aux_sym_10380.smul g (aux_lem_4805 (h.det g l)) fun x y => adjugate_apply A x y ▸ aux_sym_10380.det g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using aux_sym_178 (K := K) g (z := 1) (by simp), by simpa using aux_sym_178 (K := K) g (z := 0) (by simp), h u v]
omit l
variable {L : MatrixSumStruct n} (s : aux_sym_270 L R)
include s
theorem aux_lem_23353 (u v w) : Z R k (L.c u v w : K) := aux_lem_17504 ((s.2 u v w).trans (Nat.cast_le.2 (aux_sym_2349 _ R))) (one_le_two.trans (aux_sym_105 g _))
theorem aux_lem_20179 {v : aux_sym_3583 n K} (h : ∀ j, Z R k (v j)) : aux_sym_10380 R (k + 2) (ad L K v) := fun x y => by
  simpa [ad, Matrix.sum_apply] using aux_decl_262 g s.1 h fun j => aux_lem_23353 g s j x y
theorem aux_lem_8776 : aux_sym_10380 R 3 (aux_sym_9261 L K) := fun u v => by
  simpa [aux_sym_9261, trace, mul_apply] using Z.aux_sym_39 (s := univ) ((card_fin n).trans_le s.1) fun x => aux_decl_262 (K := K) (k := 0) g s.1 (aux_lem_23353 g s u x) (aux_lem_23353 g s v · x)
end

theorem aux_lem_24476 {n : ℕ} {M : aux_sym_5046 n ℝ} (h : M.PosDef) (x : aux_sym_3583 n ℝ) (i : Fin n) : x i ^ 2 ≤ M⁻¹ i i * (x ⬝ᵥ M *ᵥ x) := by
  have e : M *ᵥ M⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (M⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from h.1, e, single_one_dotProduct]
  rw [show M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize M⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ M *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    exact this.trans_eq (by ring)
  rw [discrim] at this
  linarith
theorem aux_le_lem_8366 {m R : ℕ} (g : aux_sym_6058 R) (l : m ≤ R) {Q b : aux_sym_5046 m ℝ} (h : Q.PosDef) (p : aux_sym_10380 R 20 Q) (r : aux_sym_10380 R 20 b) :
    ∃ C : ℕ, C ≤ A 1 R ∧ ∀ u, |u ⬝ᵥ b *ᵥ u| ≤ C * (u ⬝ᵥ Q *ᵥ u) := by
  have aux_sym_1303 : ∀ x : ℝ, Z R 24 x → |x| ≤ (aux_sym_9569^[96] R + 1 : ℕ) := fun x e => by
    rw [Nat.cast_succ, ← Real.norm_eq_abs, ← Complex.norm_real]
    exact (_root_.aux_sym_4729.K.AuxNs6209.aux_sym_1298 _ _ (_root_.aux_sym_4729.K.AuxNs6209.aux_sym_2284 Complex.ofRealHom e)).1
  have t := aux_sym_105 g 96
  have l' := l.trans (aux_sym_2349 96 R)
  refine ⟨(aux_sym_9569^[96] R + 1) ^ 4, (aux_sym_32 (x := aux_sym_9569^[96] R) (by omega) (by omega)).trans
    ((Function.iterate_succ_apply' _ _ _).ge.trans (aux_le_lem_5047 g (k := 97))), fun u => ?_⟩
  have q0 : 0 ≤ u ⬝ᵥ Q *ᵥ u := h.posSemidef.dotProduct_mulVec_nonneg u
  have k := fun i => (aux_lem_24476 h u i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (aux_sym_1303 _ (p.aux_decl_130 g l i i))) q0)
  replace r := fun i j => aux_sym_1303 _ ((r i j).up (k := 24))
  replace l' : (m : ℝ) ≤ (aux_sym_9569^[96] R + 1 : ℕ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_pow]
  have aux_sym_8380 : (0 : ℝ) ≤ (aux_sym_9569^[96] R + 1 : ℕ) := Nat.cast_nonneg _
  clear aux_sym_1303 t p
  generalize ((aux_sym_9569^[96] R + 1 : ℕ) : ℝ) = T, u ⬝ᵥ Q *ᵥ u = S at *
  have s : ∀ (f : Fin m → ℝ) (c : ℝ), 0 ≤ c → (∀ i, |f i| ≤ c) → |∑ i, f i| ≤ T * c := fun f c c0 e =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => e i).trans (by
      rw [card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right l' c0))
  refine (s _ (T * (T * (T * S))) (by positivity) fun i => ?_).trans_eq (by ring)
  rw [mulVec, dotProduct, mul_sum]
  refine s _ _ (by positivity) fun j => ?_
  rw [mul_left_comm, abs_mul]
  exact mul_le_mul (r i j) (abs_le.2 ⟨by linarith [k i, k j, sq_nonneg (u i + u j), add_sq (u i) (u j)],
    by linarith [k i, k j, sq_nonneg (u i - u j), sub_sq (u i) (u j)]⟩) (abs_nonneg _) aux_sym_8380
theorem aux_sym_5664 {b : ℕ} (A : aux_sym_5046 b ℚ) : ∀ᶠ N : ℕ in atTop, ∀ u v, (A u v).den ∣ N.factorial :=
  eventually_all.2 fun u => eventually_all.2 fun v => (eventually_ge_atTop _).mono fun _ => Nat.dvd_factorial (A u v).den_pos
theorem aux_decl_156 {n m : ℕ} {ρ B : Fin n → aux_sym_5046 m ℚ} (h : ∑ k, ρ k * B k = 1) : ∑ k, ρ k * ((ρ k)ᵀ * (∑ k, ρ k * (ρ k)ᵀ)⁻¹) = 1 := by
  simp only [← Matrix.mul_assoc]
  rw [← sum_mul]
  refine mul_nonsing_inv _ (Ne.isUnit fun z => ?_)
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have := congrArg (v ⬝ᵥ ·) e
  simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_zero, mulVec_transpose, dotProduct_mulVec] at this
  have k := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun j _ => mul_self_nonneg ((v ᵥ* ρ k) j)).1 this
  refine v0 ((vecMul_one v).symm.trans ?_)
  rw [← h, vecMul_sum]
  exact sum_eq_zero fun j m => by rw [← vecMul_vecMul, dotProduct_self_eq_zero.1 (k j m), zero_vecMul]

variable [Sc] {D : AuxStruct54} {m : ℕ} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ} {z : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ} {y : aux_sym_3583 D.n ℝ}
theorem aux_sym_373 (M : ℕ) : aux_sym_10314.aux_sym_6738 (aux_sym_10314.aux_sym_10453 M) (aux_sym_10314.aux_sym_10453 ((M.factorial + 1 + (M + 1) * M) * 20 + (M + M + M + M * M * M.factorial ^ 2 * M * M))) 99 :=
  inferInstance
theorem den (ψ a y z t e) {B : Fin D.n → aux_sym_5046 m ℚ} (h : ∑ k, ρ k * B k = 1) : aux_sym_10314.aux_sym_2678 (aux_sym_9732 ρ ψ a y z t e) 3 aux_sym_10314.aux_sym_10453 fun N : ℕ => ∃ B : Fin D.n → aux_sym_5046 m ℚ, ∑ k, ρ k * B k = 1 ∧
    (((∀ k u v, (ρ k u v).den ∣ N.factorial) ∧ ∀ k u v, (B k u v).den ∣ N.factorial) ∧ (∀ k u v, (e k u v).den ∣ N.factorial) ∧
      ∀ u v, (ψ u v).den ∣ N.factorial) ∧ (∀ u v, (ψ⁻¹ u v).den ∣ N.factorial) ∧ (∀ u v, (a u v).den ∣ N.factorial) ∧
        ∀ u v, ((aux_sym_9261 D.L ℚ)⁻¹ u v).den ∣ N.factorial :=
  .aux_sym_1392 (j := 1) (((((eventually_all.2 fun k => aux_sym_5664 (ρ k)).and (eventually_all.2 fun k => aux_sym_5664 (B k))).and
    ((eventually_all.2 fun k => aux_sym_5664 (e k)).and (aux_sym_5664 ψ))).and ((aux_sym_5664 ψ⁻¹).and ((aux_sym_5664 a).and (aux_sym_5664 (aux_sym_9261 D.L ℚ)⁻¹)))).exists.imp
      fun _ k => ⟨B, h, k⟩) fun R g s => by
    have d := (aux_iff_lem_965.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have o : ∀ {n} {M : aux_sym_5046 n ℚ}, aux_sym_10380 R 9 M → ∀ u v, (M u v).den ∣ (A 1 R).factorial := fun h u v =>
      Nat.dvd_factorial (Rat.den_pos _) (aux_lem_15454 (aux_sym_8505 (h u v) (aux_le_lem_5047 g))).2
    have q : ∀ {M : aux_sym_5046 m ℚ}, (aux_sym_10314.aux_sym_10453 M).p R → aux_sym_10380 R 0 M := fun h u v => aux_lem_24355 (h u v)
    have r := fun k => q (s.2.2.1 k)
    have r' : ∀ k, aux_sym_10380 R 0 (ρ k)ᵀ := fun k u v => r k v u
    exact ⟨_, le_rfl, _, aux_decl_156 h, ⟨⟨fun k => o (r k).up, fun k => o (aux_sym_10380.mul g l (r' k).up ((aux_sym_10380.aux_sym_39 ((card_fin _).trans_le d.1) fun k =>
      (r k).mul g l (r' k)).aux_decl_130 g l))⟩, fun k => o (q (s.2.2.2.2.2.2 k)).up, o (q s.2.2.2.1).up⟩, o ((q s.2.2.2.1).aux_decl_130 g l).up,
      o (q s.2.2.2.2.1).up, o ((aux_lem_8776 g d).aux_decl_130 g d.1).up⟩
theorem trace_le_lem_8 (ρ : Fin D.n → aux_sym_5046 m ℚ) (ψ a z t e) (h : y ∈ D.X) : aux_sym_10314.aux_sym_2678 (aux_sym_9732 ρ ψ a y z t e) 3 aux_sym_10314.aux_sym_10453 fun C : ℕ => ∀ u,
    |u ⬝ᵥ (of fun k l => (aux_sym_1372 (ρ k) * aux_sym_1372 (ρ l)).trace) *ᵥ u| ≤ C * (u ⬝ᵥ D.aux_sym_6532 y *ᵥ u) :=
  .aux_sym_1392 (j := 1) (aux_sym_8406 (aux_sym_9078.AuxNs6879.sum_le_of_matrix_lem_34 (aux_sym_122.aux_lem_24295 h)) _) fun R g s => by
    have d := (aux_iff_lem_965.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have u := aux_lem_20179 (k := 0) g d s.1.2.1
    refine aux_le_lem_8366 g d.1 (aux_sym_122.aux_lem_24295 h) ?_ fun k j => Z.up (Z.aux_sym_39 ((card_fin _).trans_le l) fun i =>
      aux_sym_10380.mul (k := 0) g l (aux_lem_13312 (s.2.2.1 k)) (aux_lem_13312 (s.2.2.1 j)) i i)
    have := aux_sym_10380.smul g (aux_sym_178 g (z := -1) (by simp)) (aux_sym_10380.mul g d.1 ((aux_lem_8776 g d).up (k := 6)) ((aux_sym_10380.aux_sym_62 g).add g
      (aux_sym_10380.smul g (aux_sym_178 g (z := 2) (by simp)) (u.mul g d.1 u))))
    rw [Int.cast_neg, Int.cast_one, neg_one_smul, Int.cast_ofNat, ← sq] at this
    exact this.up
theorem aux_le_lem_10643 (ρ : Fin D.n → aux_sym_5046 m ℚ) (ψ a y z t e) : aux_sym_10314.aux_sym_2678 (aux_sym_9732 ρ ψ a y z t e) 3 aux_sym_10314.aux_sym_10453 fun C : ℕ => ∀ u,
    |u ⬝ᵥ (aux_sym_1372 a * aux_sym_1372 a) *ᵥ u| ≤ C * (u ⬝ᵥ (1 : aux_sym_5046 m ℝ) *ᵥ u) :=
  .aux_sym_1392 (j := 1) (aux_sym_8406 (aux_sym_9078.AuxNs6879.sum_le_of_matrix_lem_34 .one) _) fun _ g s =>
    aux_le_lem_8366 g s.2.1 .one (aux_sym_10380.aux_sym_62 g) (aux_sym_10380.mul (k := 18) g s.2.1 (aux_lem_13312 s.2.2.2.2.1) (aux_lem_13312 s.2.2.2.2.1))
theorem aux_sym_4062 (p : Pair D m ρ ψ a z t e) (hy : y ∈ D.X) (f : ∀ i, aux_sym_816 (t i) y = y) : aux_sym_10314.aux_sym_2678 (aux_sym_9732 ρ ψ a y z t e) 3 aux_sym_10314.aux_sym_10453 fun q : ℚ => 0 < q ∧
    ∀ i, ∀ v ∈ D.pp y, aux_sym_816 (t i) v = v → (aux_sym_248 ρ v ^ 2 * aux_sym_1372 (e i)).trace = q * (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) :=
  .aux_sym_1392 (j := 1) (trace_lt_lem_5 p hy f) fun R g s => by
    by_cases o : ∀ i, ∀ v ∈ D.pp y, aux_sym_816 (t i) v = v → v = 0
    · have := one_le_two.trans ((aux_sym_105 g 0).trans (aux_le_lem_5047 g))
      exact ⟨1, ⟨this, this⟩, one_pos, fun i v a b => by simp [o i v a b, aux_sym_248]⟩
    push Not at o
    obtain ⟨i, _, ⟨w, rfl⟩, aux_sym_3389, c0⟩ := o
    refine (trace_lt_lem_5 p hy f).imp fun q h => ⟨aux_lem_15454 ?_, h⟩
    have d := (aux_iff_lem_965.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have c : aux_sym_1372 (t i) * ad D.L ℝ y = ad D.L ℝ y * aux_sym_1372 (t i) :=
      (aux_eq_lem_6556 (p.inv i).1.2.2 y).trans (congrArg (ad D.L ℝ · * _) (f i))
    have tt : aux_sym_1372 (t i) * aux_sym_1372 (t i) = 1 := ((Rat.castHom ℝ).mapMatrix.map_mul _ _).symm.trans (by rw [(p.inv i).2.1, map_one])
    have aux_sym_10683 := aux_sym_10380.mul g d.1 (aux_lem_20179 (k := 0) g d s.1.2.1) ((aux_sym_10380.aux_sym_62 g).add g (aux_lem_13312 (s.1.2.2 i)))
    have fx : aux_sym_1372 (t i) * (ad D.L ℝ y * (1 + aux_sym_1372 (t i))) = ad D.L ℝ y * (1 + aux_sym_1372 (t i)) := by
      rw [← mul_assoc, c, mul_assoc, mul_add, mul_one, tt, add_comm]
    obtain ⟨k, n⟩ : ∃ k, (ad D.L ℝ y * (1 + aux_sym_1372 (t i))) *ᵥ Pi.single k 1 ≠ 0 := by
      by_contra! z
      have := congrArg (· *ᵥ w) (show ad D.L ℝ y * (1 + aux_sym_1372 (t i)) = 0 from Matrix.ext fun u v =>
        congrFun ((mulVec_single_one _ v).symm.trans (z v)) u)
      simp only [mul_add, mul_one, ← c, add_mulVec, ← mulVec_mulVec, zero_mulVec] at this
      exact c0 (funext fun j => add_self_eq_zero.1 (congrFun ((congrArg (ad D.L ℝ y *ᵥ w + ·) aux_sym_3389.symm).trans this) j))
    have mv : (ad D.L ℝ y * (1 + aux_sym_1372 (t i))) *ᵥ Pi.single k 1 ∈ D.pp y := ⟨_, (mulVecLin_apply _ _).trans (mulVec_mulVec _ _ _)⟩
    have aux_sym_529 : ∀ j, Z R 4 (((ad D.L ℝ y * (1 + aux_sym_1372 (t i))) *ᵥ Pi.single k 1) j) := fun j => by rw [mulVec_single_one]; exact aux_sym_10683 j k
    have e1 := h.2 i _ mv ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) fx))
    generalize (ad D.L ℝ y * (1 + aux_sym_1372 (t i))) *ᵥ Pi.single k 1 = v at n mv aux_sym_529 e1
    have aux_sym_5270 : v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v ≠ 0 := (aux_eq_lem_9650 ((aux_iff_lem_1288 hy).1 mv) v).symm.trans_ne ((aux_sym_122.aux_lem_24295 hy).dotProduct_mulVec_pos n).ne'
    have aux_sym_3459 : aux_sym_10380 R 6 (aux_sym_248 ρ v) := aux_sym_10380.aux_sym_39 ((card_fin _).trans_le d.1) fun j => aux_sym_10380.smul g (aux_sym_529 j) (aux_lem_13312 (s.2.2.1 j))
    have aux_sym_7014 : Z R 11 (aux_sym_248 ρ v ^ 2 * aux_sym_1372 (e i)).trace := sq (aux_sym_248 ρ v) ▸ Z.aux_sym_39 ((card_fin _).trans_le l) fun j =>
      aux_sym_10380.mul g l (aux_sym_3459.mul g l aux_sym_3459) (aux_lem_13312 (s.2.2.2.2.2.2 i)) j j
    have aux_sym_619 : Z R 11 (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) := Z.up (aux_decl_262 (k := 6) g d.1 (fun j => (aux_sym_529 j).up) fun j =>
      aux_decl_262 g d.1 (fun u => (aux_lem_8776 g d j u).up) aux_sym_529)
    obtain ⟨P, p0, p1, p2, aux_sym_838⟩ := aux_sym_8505 (aux_sym_7014.mul g (aux_lem_4805 aux_sym_619)) (aux_le_lem_5047 g)
    rw [e1, mul_inv_cancel_right₀ aux_sym_5270] at aux_sym_838
    exact ⟨P, p0, p1, p2, (Rat.castHom ℝ).injective (((Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom q P).symm.trans aux_sym_838).trans
      (map_zero _).symm)⟩
open aux_sym_10314 (aux_sym_6738 aux_sym_8743) in
theorem fin {n N aux_sym_7755 aux_sym_741 C₁ C₂ i j j' k : ℕ} {aux_sym_1771 : Fin 2 → ℕ} (bN : aux_sym_6738 (aux_sym_9732 ρ ψ a y z t e) (aux_sym_10314.aux_sym_10453 N) 3) (aux_sym_8407 : aux_sym_6738 (aux_sym_9732 ρ ψ a y z t e) (aux_sym_10314.aux_sym_10453 C₁) 3)
    (aux_sym_6691 : aux_sym_6738 (aux_sym_9732 ρ ψ a y z t e) (aux_sym_10314.aux_sym_10453 C₂) 3) (aux_sym_490 : aux_sym_6738 ((aux_sym_10314.aux_sym_10453 n).aux_decl_400 .top) (aux_sym_10314.aux_sym_10453 aux_sym_7755) i) (aux_sym_10261 : aux_sym_6738 (aux_sym_10314.aux_sym_10453 (n * n)) (aux_sym_10314.aux_sym_10453 aux_sym_741) j)
    (aux_sym_3823 : ∀ u, aux_sym_6738 ((aux_sym_10314.aux_sym_10453 D).aux_decl_400 (aux_sym_10314.aux_sym_10453 (t u))) (aux_sym_10314.aux_sym_10453 (aux_sym_1771 u)) j') (l : 99 + (i + j + j' + 3) ≤ k) :
    aux_sym_6738 ((aux_sym_9732 ρ ψ a y z t e).aux_decl_400 (aux_sym_10314.aux_sym_10453 n))
      (aux_sym_10314.aux_sym_10453 ((N.factorial + 1 + (aux_sym_7755 + 1) * aux_sym_741) * 20 + (aux_sym_1771 0 + aux_sym_1771 1 + C₁ + n * n * N.factorial ^ 2 * C₂ * m))) k := ⟨fun R s => by
  have u : ∀ {x h : ℕ}, x ≤ aux_sym_8743 h R → h ≤ i + j + j' + 3 → x ≤ aux_sym_8743 (i + j + j' + 3) R := fun p q => p.trans (aux_sym_10314.aux_lem_29977 q le_rfl)
  have h1 := u (bN.le R s.1) (by omega)
  have h2 := u (aux_sym_8407.le R s.1) (by omega)
  have h3 := u (aux_sym_6691.le R s.1) (by omega)
  have h4 := u (aux_sym_490.le R ⟨s.2, trivial⟩) (by omega)
  have h5 := u (le_trans (aux_sym_10261.le _ (((Nat.mul_le_mul s.2 s.2).trans (aux_sym_10314.aux_sym_9569 R).2.1).trans (aux_sym_10314.aux_sym_7269 R).1)) (aux_sym_10314.aux_eq_lem_5506 j 1 R).ge) (by omega)
  have aux_sym_10106 := fun v => u ((aux_sym_3823 v).le R ⟨s.1.1.1.1, s.1.1.2.2 v⟩) (by omega)
  have h7 := u (h := 0) s.2 (by omega)
  have h_step_21241 := u (h := 0) s.1.2.1 (by omega)
  refine le_trans ?_ ((aux_sym_10314.aux_eq_lem_5506 _ _ R).ge.trans (aux_sym_10314.aux_lem_29977 l le_rfl))
  generalize aux_sym_8743 (i + j + j' + 3) R = M at h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241
  refine le_trans ?_ ((aux_sym_373 M).le M le_rfl)
  have := Nat.factorial_le h1
  have := aux_sym_10106 0
  have := aux_sym_10106 1
  show _ ≤ _
  gcongr⟩

end aux_sym_4729.W.AuxNs760
