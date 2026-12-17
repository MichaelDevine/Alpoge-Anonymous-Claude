import Proofs.Matrix.MatrixSubmoduleLinearMap74

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.aux_sym_7646
open Matrix aux_sym_6671 AuxNs1671.S AddSubgroup Kronecker
open aux_sym_9078 (AuxNs1460)
variable {a b c d : Type} {q q' : ℚ}

theorem aux_lem_9112 {P Q : ℕ → Prop} (h : AuxNs1460 P) (h' : AuxNs1460 Q) : AuxNs1460 fun M => P M ∧ Q M :=
  let ⟨m, p, h⟩ := h; let ⟨m', p', h'⟩ := h'
  ⟨m * m', Nat.mul_pos p p', fun M o e => ⟨h M o (dvd_of_mul_right_dvd e), h' M o (dvd_of_mul_left_dvd e)⟩⟩
theorem aux_sym_6693 {P Q : ℕ → Prop} (h : AuxNs1460 P) (i : ∀ M, 0 < M → P M → Q M) : AuxNs1460 Q :=
  let ⟨m, p, h⟩ := h; ⟨m, p, fun M o e => i M o (h M o e)⟩
theorem aux_lem_5978 [Fintype a] {P : a → ℕ → Prop} (h : ∀ i, AuxNs1460 (P i)) : AuxNs1460 fun M => ∀ i, P i M := by
  choose m p h using h
  exact ⟨∏ i, m i, Finset.prod_pos fun i _ => p i, fun M o e i => h i M o ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans e)⟩
theorem aux_lt_lem_1085 {P : ℕ → Prop} (h : AuxNs1460 P) : ∃ M, 0 < M ∧ P M := let ⟨m, p, h⟩ := h; ⟨m, p, h m p dvd_rfl⟩

def AuxStruct101 (q : ℚ) (A : Matrix a b ℚ) : Prop := ∀ i j, A i j ∈ zmultiples q
theorem aux_lem_29046 {x y : ℚ} (h : x ∈ zmultiples q) (h' : y ∈ zmultiples q') : x * y ∈ zmultiples (q * q') := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, rfl⟩ := h'
  exact ⟨k * l, by simp only [zsmul_eq_mul]; push_cast; ring⟩
theorem aux_lem_16816 {x : ℚ} (k : ℤ) (e : q = k * q') (h : x ∈ zmultiples q) : x ∈ zmultiples q' := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨l * k, by simp only [zsmul_eq_mul, e]; push_cast; ring⟩
section
variable {A A' : Matrix a b ℚ} {B : Matrix b c ℚ}
theorem AuxStruct101.mul [Fintype b] (h : AuxStruct101 q A) (h' : AuxStruct101 q' B) : AuxStruct101 (q * q') (A * B) := fun i j => sum_mem fun k _ => aux_lem_29046 (h i k) (h' k j)
theorem AuxStruct101.aux_sym_1372 [Fintype b] (h : AuxStruct101 q A) (h' : AuxStruct101 1 B) : AuxStruct101 q (A * B) := by simpa using h.mul h'
theorem AuxStruct101.aux_sym_2765 [Fintype b] (h : AuxStruct101 1 A) (h' : AuxStruct101 q B) : AuxStruct101 q (A * B) := by simpa using h.mul h'
theorem AuxStruct101.add (h : AuxStruct101 q A) (h' : AuxStruct101 q A') : AuxStruct101 q (A + A') := fun i j => add_mem (h i j) (h' i j)
theorem AuxStruct101.aux_sym_60 (h : AuxStruct101 q A) (h' : AuxStruct101 q A') : AuxStruct101 q (A - A') := fun i j => sub_mem (h i j) (h' i j)
theorem AuxStruct101.aux_sym_191 (h : AuxStruct101 q A) : AuxStruct101 q (-A) := fun i j => neg_mem (h i j)
theorem AuxStruct101.aux_sym_79 (h : AuxStruct101 q A) : AuxStruct101 q Aᵀ := fun i j => h j i
theorem AuxStruct101.mono (h : AuxStruct101 q A) (k : ℤ) (e : q = k * q') : AuxStruct101 q' A := fun i j => aux_lem_16816 k e (h i j)
theorem AuxStruct101.aux_sym_62 {N : ℕ} (h : AuxStruct101 N A) : AuxStruct101 1 A := h.mono N (by simp)
theorem AuxStruct101.aux_sym_10448 (h : AuxStruct101 q A) (t : ℚ) : AuxStruct101 (t * q) (t • A) := fun i j => aux_lem_29046 (mem_zmultiples t) (h i j)
theorem matrix_lem_98 : AuxStruct101 q (0 : Matrix a b ℚ) := fun _ _ => zero_mem _
theorem aux_lem_29562 (A : Matrix a b ℤ) : AuxStruct101 1 (A.map (Int.cast : ℤ → ℚ)) := fun i j => ⟨A i j, by simp⟩
theorem aux_lem_851 [DecidableEq a] : AuxStruct101 1 (1 : Matrix a a ℚ) := by simpa using aux_lem_29562 (1 : Matrix a a ℤ)
theorem AuxStruct101.lift (h : AuxStruct101 1 A) : ∃ Z : Matrix a b ℤ, Z.map (Int.cast : ℤ → ℚ) = A := by
  choose k e using h
  exact ⟨of k, Matrix.ext fun i j => by simpa using e i j⟩
theorem of_matrix_lem_385 {N : ℕ} {Z : Matrix a b ℤ} (h : ∀ i j, (N : ℤ) ∣ Z i j) : AuxStruct101 N (Z.map (Int.cast : ℤ → ℚ)) := fun i j =>
  let ⟨k, e⟩ := h i j; ⟨k, by simp [e, mul_comm]⟩
theorem of_matrix_lem_380 [DecidableEq a] {N : ℕ} {Z : Matrix a a ℤ} (h : ∀ i j, (N : ℤ) ∣ (Z - 1) i j) :
    AuxStruct101 N (Z.map (Int.cast : ℤ → ℚ) - 1) := by
  simpa [Matrix.map_sub] using of_matrix_lem_385 h
theorem AuxStruct101.aux_sym_7739 {B : Matrix a d ℚ} {C : Matrix c b ℚ} {E : Matrix c d ℚ} (h : AuxStruct101 q A) (h' : AuxStruct101 q B) (k : AuxStruct101 q C) (k' : AuxStruct101 q E) :
    AuxStruct101 q (fromBlocks A B C E) := by
  rintro (i | i) (j | j)
  exacts [h i j, h' i j, k i j, k' i j]
theorem AuxStruct101.aux_sym_6806 {E : Matrix c d ℚ} (h : AuxStruct101 q A) (h' : AuxStruct101 q' E) : AuxStruct101 (q * q') (A ⊗ₖ E) := fun i j => aux_lem_29046 (h i.1 j.1) (h' i.2 j.2)
end
variable [Fintype a] [Fintype b] [Fintype c] [Fintype d]
theorem of_matrix_lem_22 {f : Matrix a b ℚ → Matrix c d ℚ} (l : IsLinearMap ℚ f) {N : ℕ} (hN : 0 < N) : AuxNs1460 fun M => ∀ X, AuxStruct101 M X → AuxStruct101 N (f X) := by
  classical
  refine aux_sym_6693 (aux_lem_5978 (P := fun (p : (a × b) × c × d) M => (M : ℚ) * f (single p.1.1 p.1.2 1) p.2.1 p.2.2 ∈ zmultiples (N : ℚ)) fun p => ?_)
    fun M _ h X x i j => ?_
  · generalize f (single p.1.1 p.1.2 1) p.2.1 p.2.2 = t
    refine ⟨t.den * N, Nat.mul_pos t.den_pos hN, ?_⟩
    rintro _ - ⟨k, rfl⟩
    exact ⟨k * t.num, by simp only [zsmul_eq_mul]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  · rw [show f X = ∑ p, ∑ p', X p p' • f (single p p' 1) by
      conv_lhs => rw [matrix_eq_sum_single X, ← l.mk'_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun p' _ => ?_)
      rw [l.mk'_apply, ← l.map_smul, smul_single, smul_eq_mul, mul_one]]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine sum_mem fun p _ => sum_mem fun p' _ => ?_
    obtain ⟨k, e⟩ := x p p'
    rw [← e, smul_mul_assoc]
    exact zsmul_mem (h ((p, p'), i, j)) k
theorem aux_decl_300 {R : Type} [Field R] (G : Matrix a b R) : ∃ C : Matrix b a R, G * C * G = G := by
  classical
  obtain ⟨s, hs⟩ := (toLin' G).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨p, hp⟩ := (LinearMap.range (toLin' G)).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (s ∘ₗ p), toLin'.injective (LinearMap.ext fun v => ?_)⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hs (p (toLin' G v)))
  rw [show p (toLin' G v) = _ from LinearMap.congr_fun hp ⟨_, v, rfl⟩] at this
  rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
  exact (congrArg (fun u => toLin' G (s u)) (LinearMap.congr_fun hp ⟨_, v, rfl⟩)).trans this
variable [DecidableEq a] [DecidableEq b]
theorem eq_of_matrix_lem_739 {R : Type} [Field R] (A : Matrix a b ℚ) : aux_sym_3042 R Aᵀ = (aux_sym_3042 R A)ᵀ := rfl
theorem eq_of_matrix_lem_194 {R : Type} [Field R] [CharZero R] {A B : Matrix c d ℚ} (h : aux_sym_3042 R A = aux_sym_3042 R B) : A = B :=
  Matrix.ext fun i j => Rat.cast_injective (α := R) (congrFun (congrFun h i) j)
theorem eq_of_matrix_lem_578 {Q : Matrix a a ℝ} (p : Q.PosDef) : Qᵀ = Q := p.isHermitian
theorem aux_sym_8819 {K : Matrix a a ℚ} {θ : Matrix a a ℝ} (p : (aux_sym_3042 ℝ K * θ).PosDef) : K⁻¹ * K = 1 := nonsing_inv_mul _ (Ne.isUnit fun e => by
  have := p.det_pos
  rw [det_mul, show (aux_sym_3042 ℝ K).det = _ from ((Rat.castHom ℝ).map_det K).symm, e, map_zero, zero_mul] at this
  exact this.false)
theorem aux_sym_2804 {K x : Matrix a a ℚ} {θ : Matrix a a ℝ} (p : (aux_sym_3042 ℝ K * θ).PosDef) (c : aux_sym_3042 ℝ x * θ = θ * aux_sym_3042 ℝ x) :
    x = 0 ∨ 0 < (K⁻¹ * xᵀ * K * x).trace := or_iff_not_imp_left.2 fun z => by
  have k : aux_sym_3042 ℝ K⁻¹ * aux_sym_3042 ℝ K = 1 := by rw [← eq_of_matrix_lem_643, aux_sym_8819 p, aux_eq_lem_9661]
  have i := mul_nonsing_inv _ p.det_pos.ne'.isUnit
  have := (p.inv.kronecker p).dotProduct_mulVec_pos (x := (aux_sym_3042 ℝ x).vec) fun e =>
    z (Matrix.ext fun i j => by simpa [aux_sym_3042] using congrFun e (j, i))
  rw [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, eq_of_matrix_lem_578 p.inv, mul_assoc _ θ, ← c, mul_assoc, mul_assoc,
    show θ * (aux_sym_3042 ℝ K * θ)⁻¹ = aux_sym_3042 ℝ K⁻¹ by rw [← one_mul θ, ← k, mul_assoc, mul_assoc, k, one_mul, ← mul_assoc _ θ, i, mul_one],
    ← mul_assoc, ← mul_assoc, trace_mul_comm, ← eq_of_matrix_lem_739, ← eq_of_matrix_lem_643, ← eq_of_matrix_lem_643, ← eq_of_matrix_lem_643,
    show (aux_sym_3042 ℝ _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at this
  simpa [mul_assoc] using this
theorem aux_sym_5093 (K e : Matrix a a ℚ) : AuxNs1460 fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ), g * g' = 1 → AuxStruct101 M (g - 1) → AuxStruct101 1 g' →
    gᵀ * K * g = K → (aux_sym_3042 ℝ K * θ').PosDef → aux_sym_3042 ℝ e * θ = θ * aux_sym_3042 ℝ e → aux_sym_3042 ℝ e * θ' = θ' * aux_sym_3042 ℝ e → aux_sym_3042 ℝ g * θ = θ' * aux_sym_3042 ℝ g →
      g * e = e * g := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * (K⁻¹ * eᵀ * K * e).trace)
  obtain ⟨N, hN, l⟩ := aux_lt_lem_1085 (of_matrix_lem_22 (f := fun X => K⁻¹ * Xᵀ * K) ⟨by simp [mul_add, add_mul], by simp⟩ k.succ_pos)
  refine aux_sym_6693 (of_matrix_lem_22 (f := fun X => X * e - e * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ hN)
    fun M _ h g g' θ θ' i m m' s p c c' t => ?_
  have i' := mul_eq_one_comm.1 i
  have d : AuxStruct101 N (g * e * g' - e) := by
    convert (h _ m).aux_sym_1372 m' using 1
    linear_combination (norm := noncomm_ring) e * i
  have iR : aux_sym_3042 ℝ g * aux_sym_3042 ℝ g' = 1 := by rw [← eq_of_matrix_lem_643, i, aux_eq_lem_9661]
  have x : aux_sym_3042 ℝ (g * e * g') * θ' = θ' * aux_sym_3042 ℝ (g * e * g') := by
    have := mul_eq_one_comm.1 iR
    rw [eq_of_matrix_lem_643, eq_of_matrix_lem_643, ← mul_assoc, ← mul_assoc, ← t, mul_assoc _ θ, ← c, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [← mul_one θ', ← iR, ← mul_assoc θ', ← t, ← mul_assoc (aux_sym_3042 ℝ g'), ← mul_assoc (aux_sym_3042 ℝ g'), this, one_mul]
  have aux_sym_2730 : g' * K⁻¹ * g'ᵀ = K⁻¹ := (inv_eq_left_inv (by
    conv_lhs => enter [2]; rw [← s]
    rw [mul_assoc, ← mul_assoc g'ᵀ, ← mul_assoc g'ᵀ, ← transpose_mul, i, transpose_one, one_mul, mul_assoc, ← mul_assoc K⁻¹, aux_sym_8819 p,
      one_mul, i'])).symm
  have n : (K⁻¹ * (g * e * g')ᵀ * K * (g * e * g')).trace = (K⁻¹ * eᵀ * K * e).trace := by
    rw [← mul_assoc, trace_mul_comm]
    congr 1
    conv_rhs => rw [← aux_sym_2730]; enter [1, 2]; rw [← s]
    simp only [transpose_mul, mul_assoc]
  generalize hx : g * e * g' = y at d x n
  have n1 := aux_sym_2804 (x := y + e) p (by rw [show aux_sym_3042 ℝ (y + e) = aux_sym_3042 ℝ y + aux_sym_3042 ℝ e from Matrix.ext fun _ _ => Rat.cast_add _ _, add_mul, mul_add, x, c'])
  rcases aux_sym_2804 (x := y - e) p (by rw [show aux_sym_3042 ℝ (y - e) = aux_sym_3042 ℝ y - aux_sym_3042 ℝ e from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mul, mul_sub, x, c'])
    with z | z
  · rw [← mul_one (g * e), ← i', ← mul_assoc, hx, sub_eq_zero.1 z]
  obtain ⟨j, hj⟩ : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ∈ zmultiples (k.succ : ℚ) := sum_mem fun i _ => (l _ d).aux_sym_1372 d.aux_sym_62 i i
  have aux_sym_6544 : 0 ≤ (K⁻¹ * (y + e)ᵀ * K * (y + e)).trace := n1.elim (fun z => by simp [z]) le_of_lt
  have aux_sym_1186 : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ≤ 4 * (K⁻¹ * eᵀ * K * e).trace := by
    simp only [transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub] at aux_sym_6544 ⊢
    linarith
  rw [← hj] at z aux_sym_1186
  simp only [zsmul_eq_mul, Nat.cast_succ] at z aux_sym_1186
  have aux_sym_5270 : (0 : ℚ) < k + 1 := by positivity
  have : (1 : ℚ) ≤ j := by exact_mod_cast (show (0 : ℤ) < j by exact_mod_cast (mul_pos_iff_of_pos_right aux_sym_5270).1 z)
  nlinarith
theorem matrix_eq_lem_173 (K : Matrix a a ℚ) (hK : Kᵀ = K) (A : Matrix a b ℚ) : AuxNs1460 fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ) (t t' : Matrix b b ℝ),
    g * g' = 1 → AuxStruct101 M (g - 1) → AuxStruct101 1 g' → gᵀ * K * g = K → (aux_sym_3042 ℝ K * θ).PosDef → (aux_sym_3042 ℝ K * θ').PosDef → θ * aux_sym_3042 ℝ A = aux_sym_3042 ℝ A * t →
      θ' * aux_sym_3042 ℝ A = aux_sym_3042 ℝ A * t' → aux_sym_3042 ℝ g * θ = θ' * aux_sym_3042 ℝ g → ∃ h : Matrix b b ℚ, g * A = A * h := by
  obtain ⟨C, aux_sym_8766, hC⟩ : ∃ C : Matrix b b ℚ, Cᵀ = C ∧ Aᵀ * K * A * C * (Aᵀ * K * A) = Aᵀ * K * A := by
    obtain ⟨C, h⟩ := aux_decl_300 (Aᵀ * K * A)
    have s : (Aᵀ * K * A)ᵀ = Aᵀ * K * A := by simp [transpose_mul, hK, Matrix.mul_assoc]
    have h' := congrArg transpose h
    rw [transpose_mul, s, transpose_mul, s, ← mul_assoc] at h'
    refine ⟨(2 : ℚ)⁻¹ • (C + Cᵀ), by simp [add_comm], ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h', ← two_smul ℚ, smul_smul]; simp
  have key : ∀ (θ : Matrix a a ℝ) (t : Matrix b b ℝ), (aux_sym_3042 ℝ K * θ).PosDef → θ * aux_sym_3042 ℝ A = aux_sym_3042 ℝ A * t → A * C * Aᵀ * K * A = A ∧
      aux_sym_3042 ℝ (A * C * Aᵀ * K) * θ = θ * aux_sym_3042 ℝ (A * C * Aᵀ * K) := fun θ t p h => by
    have k : aux_sym_3042 ℝ K⁻¹ * aux_sym_3042 ℝ K = 1 := by rw [← eq_of_matrix_lem_643, aux_sym_8819 p, aux_eq_lem_9661]
    have hC := congrArg (aux_sym_3042 ℝ) hC
    have hK := congrArg (aux_sym_3042 ℝ) hK
    have aux_sym_8766 := congrArg (aux_sym_3042 ℝ) aux_sym_8766
    suffices aux_sym_3042 ℝ (A * C * Aᵀ * K * A) = aux_sym_3042 ℝ A ∧ _ from ⟨eq_of_matrix_lem_194 this.1, this.2⟩
    simp only [eq_of_matrix_lem_643, eq_of_matrix_lem_739] at *
    generalize aux_sym_3042 ℝ K = K, aux_sym_3042 ℝ A = A, aux_sym_3042 ℝ C = C, aux_sym_3042 ℝ K⁻¹ = K' at *
    have e1 : A * C * Aᵀ * K * A = A := sub_eq_zero.1 (aux_eq_lem_4159 fun v => by
      by_contra z
      have := p.dotProduct_mulVec_pos (by simpa using z)
      have z0 : (A * C * Aᵀ * K * A - A)ᵀ * K * A = 0 := by
        simpa [transpose_mul, hK, aux_sym_8766, Matrix.mul_assoc, Matrix.sub_mul, sub_eq_zero] using hC
      rw [star_trivial, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, show K * θ * (A * C * Aᵀ * K * A - A) =
        K * A * (t * (C * Aᵀ * K * A - 1)) by simp [Matrix.mul_sub, Matrix.mul_assoc, h, ← Matrix.mul_assoc θ A], ← Matrix.mul_assoc,
        ← Matrix.mul_assoc _ K, z0] at this
      simp at this)
    refine ⟨e1, ?_⟩
    have e2 : θ * (A * C * Aᵀ * K) = A * C * Aᵀ * K * θ * (A * C * Aᵀ * K) := by
      simp only [← Matrix.mul_assoc] at e1 ⊢
      rw [Matrix.mul_assoc _ θ A, h, ← Matrix.mul_assoc _ A t, e1]
    have aux_sym_7858 := congrArg transpose (congrArg (K * ·) e2)
    have s := eq_of_matrix_lem_578 p
    simp only [transpose_mul, hK, aux_sym_8766, transpose_transpose, Matrix.mul_assoc] at aux_sym_7858 s e2 ⊢
    rw [← Matrix.mul_assoc θᵀ, s, Matrix.mul_assoc, ← e2] at aux_sym_7858
    simpa only [← Matrix.mul_assoc, k, Matrix.one_mul] using congrArg (K' * ·) aux_sym_7858
  refine aux_sym_6693 (aux_sym_5093 K (A * C * Aᵀ * K)) fun M _ h g g' θ θ' t t' i m m' s p p' c c' w => ⟨C * Aᵀ * K * g * A, ?_⟩
  have := congrArg (· * A) (h g g' θ θ' i m m' s p' (key _ _ p c).2 (key _ _ p' c').2 w)
  simp only [Matrix.mul_assoc g, (key _ _ p c).1] at this
  simpa only [Matrix.mul_assoc] using this
theorem of_matrix_lem_194 {P : Matrix a a ℝ} {Q : Matrix b b ℝ} (p : P.PosDef) (p' : Q.PosDef) : (fromBlocks P 0 0 Q).PosDef :=
  .of_dotProduct_mulVec_pos (p.isHermitian.fromBlocks (by simp) p'.isHermitian) fun x z => by
    rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec, star_trivial, sumElim_dotProduct_sumElim]
    simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    by_cases h : x ∘ .inl = 0
    · have := p'.dotProduct_mulVec_pos (x := x ∘ .inr) fun h' => z (by rw [← Sum.elim_comp_inl_inr x, h, h']; simp)
      simpa [h] using this
    · exact add_pos_of_pos_of_nonneg (p.dotProduct_mulVec_pos h) (p'.posSemidef.dotProduct_mulVec_nonneg _)
end AuxNs1671.aux_sym_7646
