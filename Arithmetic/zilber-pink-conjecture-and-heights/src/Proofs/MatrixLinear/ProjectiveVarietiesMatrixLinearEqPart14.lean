import Proofs.MatrixLinear.SMvpolyPolyMvpoly

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.ProjectiveVarieties
open Matrix PureShimura MixedShimura.S AddSubgroup Kronecker
open MatrixLinearNs2372 (ConvexMeasureNs412)
variable {a b c d : Type} {q q' : ℚ}

theorem matrix_linear_eq_lem_3854 {P Q : ℕ → Prop} (h : ConvexMeasureNs412 P) (h' : ConvexMeasureNs412 Q) : ConvexMeasureNs412 fun M => P M ∧ Q M :=
  let ⟨m, p, h⟩ := h; let ⟨m', p', h'⟩ := h'
  ⟨m * m', Nat.mul_pos p p', fun M o e => ⟨h M o (dvd_of_mul_right_dvd e), h' M o (dvd_of_mul_left_dvd e)⟩⟩
theorem supp_le_lem_24 {P Q : ℕ → Prop} (h : ConvexMeasureNs412 P) (i : ∀ M, 0 < M → P M → Q M) : ConvexMeasureNs412 Q :=
  let ⟨m, p, h⟩ := h; ⟨m, p, fun M o e => i M o (h M o e)⟩
theorem abs_exists_lem_100 [Fintype a] {P : a → ℕ → Prop} (h : ∀ i, ConvexMeasureNs412 (P i)) : ConvexMeasureNs412 fun M => ∀ i, P i M := by
  choose m p h using h
  exact ⟨∏ i, m i, Finset.prod_pos fun i _ => p i, fun M o e i => h i M o ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans e)⟩
theorem matrix_exists_lem_252 {P : ℕ → Prop} (h : ConvexMeasureNs412 P) : ∃ M, 0 < M ∧ P M := let ⟨m, p, h⟩ := h; ⟨m, p, h m p dvd_rfl⟩

def ArtinGaloisNs846 (q : ℚ) (A : Matrix a b ℚ) : Prop := ∀ i j, A i j ∈ zmultiples q
theorem matrix_eq_lem_2654 {x y : ℚ} (h : x ∈ zmultiples q) (h' : y ∈ zmultiples q') : x * y ∈ zmultiples (q * q') := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, rfl⟩ := h'
  exact ⟨k * l, by simp only [zsmul_eq_mul]; push_cast; ring⟩
theorem matrix_linear_mem_lem_1378 {x : ℚ} (k : ℤ) (e : q = k * q') (h : x ∈ zmultiples q) : x ∈ zmultiples q' := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨l * k, by simp only [zsmul_eq_mul, e]; push_cast; ring⟩
section
variable {A A' : Matrix a b ℚ} {B : Matrix b c ℚ}
theorem ArtinGaloisNs846.mul [Fintype b] (h : ArtinGaloisNs846 q A) (h' : ArtinGaloisNs846 q' B) : ArtinGaloisNs846 (q * q') (A * B) := fun i j => sum_mem fun k _ => matrix_eq_lem_2654 (h i k) (h' k j)
theorem ArtinGaloisNs846.artin_galois_iff_lem_86 [Fintype b] (h : ArtinGaloisNs846 q A) (h' : ArtinGaloisNs846 1 B) : ArtinGaloisNs846 q (A * B) := by simpa using h.mul h'
theorem ArtinGaloisNs846.artin_galois_le_lem_818 [Fintype b] (h : ArtinGaloisNs846 1 A) (h' : ArtinGaloisNs846 q B) : ArtinGaloisNs846 q (A * B) := by simpa using h.mul h'
theorem ArtinGaloisNs846.add (h : ArtinGaloisNs846 q A) (h' : ArtinGaloisNs846 q A') : ArtinGaloisNs846 q (A + A') := fun i j => add_mem (h i j) (h' i j)
theorem ArtinGaloisNs846.core_arithmetic_prop_lem_12 (h : ArtinGaloisNs846 q A) (h' : ArtinGaloisNs846 q A') : ArtinGaloisNs846 q (A - A') := fun i j => sub_mem (h i j) (h' i j)
theorem ArtinGaloisNs846.mvpoly_poly_eq_lem_14 (h : ArtinGaloisNs846 q A) : ArtinGaloisNs846 q (-A) := fun i j => neg_mem (h i j)
theorem ArtinGaloisNs846.mvpoly_poly_eq_lem_4 (h : ArtinGaloisNs846 q A) : ArtinGaloisNs846 q Aᵀ := fun i j => h j i
theorem ArtinGaloisNs846.mono (h : ArtinGaloisNs846 q A) (k : ℤ) (e : q = k * q') : ArtinGaloisNs846 q' A := fun i j => matrix_linear_mem_lem_1378 k e (h i j)
theorem ArtinGaloisNs846.mvpoly_poly_eq_lem {N : ℕ} (h : ArtinGaloisNs846 N A) : ArtinGaloisNs846 1 A := h.mono N (by simp)
theorem ArtinGaloisNs846.matrix_linear_le_lem_2338 (h : ArtinGaloisNs846 q A) (t : ℚ) : ArtinGaloisNs846 (t * q) (t • A) := fun i j => matrix_eq_lem_2654 (mem_zmultiples t) (h i j)
theorem matrix_eq_lem_2054 : ArtinGaloisNs846 q (0 : Matrix a b ℚ) := fun _ _ => zero_mem _
theorem polynomial_rings_eq_lem_6602 (A : Matrix a b ℤ) : ArtinGaloisNs846 1 (A.map (Int.cast : ℤ → ℚ)) := fun i j => ⟨A i j, by simp⟩
theorem matrix_linear_le_lem_66 [DecidableEq a] : ArtinGaloisNs846 1 (1 : Matrix a a ℚ) := by simpa using polynomial_rings_eq_lem_6602 (1 : Matrix a a ℤ)
theorem ArtinGaloisNs846.lift (h : ArtinGaloisNs846 1 A) : ∃ Z : Matrix a b ℤ, Z.map (Int.cast : ℤ → ℚ) = A := by
  choose k e using h
  exact ⟨of k, Matrix.ext fun i j => by simpa using e i j⟩
theorem matrix_linear_eq_of_matrix_lem_1442 {N : ℕ} {Z : Matrix a b ℤ} (h : ∀ i j, (N : ℤ) ∣ Z i j) : ArtinGaloisNs846 N (Z.map (Int.cast : ℤ → ℚ)) := fun i j =>
  let ⟨k, e⟩ := h i j; ⟨k, by simp [e, mul_comm]⟩
theorem matrix_linear_prop_of_matrix_lem_290 [DecidableEq a] {N : ℕ} {Z : Matrix a a ℤ} (h : ∀ i j, (N : ℤ) ∣ (Z - 1) i j) :
    ArtinGaloisNs846 N (Z.map (Int.cast : ℤ → ℚ) - 1) := by
  simpa [Matrix.map_sub] using matrix_linear_eq_of_matrix_lem_1442 h
theorem ArtinGaloisNs846.core_arithmetic_eq_lem_17920 {B : Matrix a d ℚ} {C : Matrix c b ℚ} {E : Matrix c d ℚ} (h : ArtinGaloisNs846 q A) (h' : ArtinGaloisNs846 q B) (k : ArtinGaloisNs846 q C) (k' : ArtinGaloisNs846 q E) :
    ArtinGaloisNs846 q (fromBlocks A B C E) := by
  rintro (i | i) (j | j)
  exacts [h i j, h' i j, k i j, k' i j]
theorem ArtinGaloisNs846.tensorKronecker {E : Matrix c d ℚ} (h : ArtinGaloisNs846 q A) (h' : ArtinGaloisNs846 q' E) : ArtinGaloisNs846 (q * q') (A ⊗ₖ E) := fun i j => matrix_eq_lem_2654 (h i.1 j.1) (h' i.2 j.2)
end
variable [Fintype a] [Fintype b] [Fintype c] [Fintype d]
theorem matrix_linear_eq_of_matrix_lem_86 {f : Matrix a b ℚ → Matrix c d ℚ} (l : IsLinearMap ℚ f) {N : ℕ} (hN : 0 < N) : ConvexMeasureNs412 fun M => ∀ X, ArtinGaloisNs846 M X → ArtinGaloisNs846 N (f X) := by
  classical
  refine supp_le_lem_24 (abs_exists_lem_100 (P := fun (p : (a × b) × c × d) M => (M : ℚ) * f (single p.1.1 p.1.2 1) p.2.1 p.2.2 ∈ zmultiples (N : ℚ)) fun p => ?_)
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
theorem tot_deg_ne_zero_lem_2 {R : Type} [Field R] (G : Matrix a b R) : ∃ C : Matrix b a R, G * C * G = G := by
  classical
  obtain ⟨s, hs⟩ := (toLin' G).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨p, hp⟩ := (LinearMap.range (toLin' G)).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (s ∘ₗ p), toLin'.injective (LinearMap.ext fun v => ?_)⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hs (p (toLin' G v)))
  rw [show p (toLin' G v) = _ from LinearMap.congr_fun hp ⟨_, v, rfl⟩] at this
  rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
  exact (congrArg (fun u => toLin' G (s u)) (LinearMap.congr_fun hp ⟨_, v, rfl⟩)).trans this
variable [DecidableEq a] [DecidableEq b]
theorem matrix_eq_lem_2386 {R : Type} [Field R] (A : Matrix a b ℚ) : mvpolyPolyMvpolyDef_106 R Aᵀ = (mvpolyPolyMvpolyDef_106 R A)ᵀ := rfl
theorem matrix_eq_lem_618 {R : Type} [Field R] [CharZero R] {A B : Matrix c d ℚ} (h : mvpolyPolyMvpolyDef_106 R A = mvpolyPolyMvpolyDef_106 R B) : A = B :=
  Matrix.ext fun i j => Rat.cast_injective (α := R) (congrFun (congrFun h i) j)
theorem matrix_eq_lem_1912 {Q : Matrix a a ℝ} (p : Q.PosDef) : Qᵀ = Q := p.isHermitian
theorem matrix_mem_of_det_lem {K : Matrix a a ℚ} {θ : Matrix a a ℝ} (p : (mvpolyPolyMvpolyDef_106 ℝ K * θ).PosDef) : K⁻¹ * K = 1 := nonsing_inv_mul _ (Ne.isUnit fun e => by
  have := p.det_pos
  rw [det_mul, show (mvpolyPolyMvpolyDef_106 ℝ K).det = _ from ((Rat.castHom ℝ).map_det K).symm, e, map_zero, zero_mul] at this
  exact this.false)
theorem norm_integral_eq_of_measurable_lem {K x : Matrix a a ℚ} {θ : Matrix a a ℝ} (p : (mvpolyPolyMvpolyDef_106 ℝ K * θ).PosDef) (c : mvpolyPolyMvpolyDef_106 ℝ x * θ = θ * mvpolyPolyMvpolyDef_106 ℝ x) :
    x = 0 ∨ 0 < (K⁻¹ * xᵀ * K * x).trace := or_iff_not_imp_left.2 fun z => by
  have k : mvpolyPolyMvpolyDef_106 ℝ K⁻¹ * mvpolyPolyMvpolyDef_106 ℝ K = 1 := by rw [← matrix_eq_lem_2100, matrix_mem_of_det_lem p, matrix_eq_lem_1778]
  have i := mul_nonsing_inv _ p.det_pos.ne'.isUnit
  have := (p.inv.kronecker p).dotProduct_mulVec_pos (x := (mvpolyPolyMvpolyDef_106 ℝ x).vec) fun e =>
    z (Matrix.ext fun i j => by simpa [mvpolyPolyMvpolyDef_106] using congrFun e (j, i))
  rw [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, matrix_eq_lem_1912 p.inv, mul_assoc _ θ, ← c, mul_assoc, mul_assoc,
    show θ * (mvpolyPolyMvpolyDef_106 ℝ K * θ)⁻¹ = mvpolyPolyMvpolyDef_106 ℝ K⁻¹ by rw [← one_mul θ, ← k, mul_assoc, mul_assoc, k, one_mul, ← mul_assoc _ θ, i, mul_one],
    ← mul_assoc, ← mul_assoc, trace_mul_comm, ← matrix_eq_lem_2386, ← matrix_eq_lem_2100, ← matrix_eq_lem_2100, ← matrix_eq_lem_2100,
    show (mvpolyPolyMvpolyDef_106 ℝ _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at this
  simpa [mul_assoc] using this
theorem submoduleMatrixAbsDef (K e : Matrix a a ℚ) : ConvexMeasureNs412 fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ), g * g' = 1 → ArtinGaloisNs846 M (g - 1) → ArtinGaloisNs846 1 g' →
    gᵀ * K * g = K → (mvpolyPolyMvpolyDef_106 ℝ K * θ').PosDef → mvpolyPolyMvpolyDef_106 ℝ e * θ = θ * mvpolyPolyMvpolyDef_106 ℝ e → mvpolyPolyMvpolyDef_106 ℝ e * θ' = θ' * mvpolyPolyMvpolyDef_106 ℝ e → mvpolyPolyMvpolyDef_106 ℝ g * θ = θ' * mvpolyPolyMvpolyDef_106 ℝ g →
      g * e = e * g := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * (K⁻¹ * eᵀ * K * e).trace)
  obtain ⟨N, hN, l⟩ := matrix_exists_lem_252 (matrix_linear_eq_of_matrix_lem_86 (f := fun X => K⁻¹ * Xᵀ * K) ⟨by simp [mul_add, add_mul], by simp⟩ k.succ_pos)
  refine supp_le_lem_24 (matrix_linear_eq_of_matrix_lem_86 (f := fun X => X * e - e * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ hN)
    fun M _ h g g' θ θ' i m m' s p c c' t => ?_
  have i' := mul_eq_one_comm.1 i
  have d : ArtinGaloisNs846 N (g * e * g' - e) := by
    convert (h _ m).artin_galois_iff_lem_86 m' using 1
    linear_combination (norm := noncomm_ring) e * i
  have iR : mvpolyPolyMvpolyDef_106 ℝ g * mvpolyPolyMvpolyDef_106 ℝ g' = 1 := by rw [← matrix_eq_lem_2100, i, matrix_eq_lem_1778]
  have x : mvpolyPolyMvpolyDef_106 ℝ (g * e * g') * θ' = θ' * mvpolyPolyMvpolyDef_106 ℝ (g * e * g') := by
    have := mul_eq_one_comm.1 iR
    rw [matrix_eq_lem_2100, matrix_eq_lem_2100, ← mul_assoc, ← mul_assoc, ← t, mul_assoc _ θ, ← c, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [← mul_one θ', ← iR, ← mul_assoc θ', ← t, ← mul_assoc (mvpolyPolyMvpolyDef_106 ℝ g'), ← mul_assoc (mvpolyPolyMvpolyDef_106 ℝ g'), this, one_mul]
  have IsCoreArithmeticLePred110 : g' * K⁻¹ * g'ᵀ = K⁻¹ := (inv_eq_left_inv (by
    conv_lhs => enter [2]; rw [← s]
    rw [mul_assoc, ← mul_assoc g'ᵀ, ← mul_assoc g'ᵀ, ← transpose_mul, i, transpose_one, one_mul, mul_assoc, ← mul_assoc K⁻¹, matrix_mem_of_det_lem p,
      one_mul, i'])).symm
  have n : (K⁻¹ * (g * e * g')ᵀ * K * (g * e * g')).trace = (K⁻¹ * eᵀ * K * e).trace := by
    rw [← mul_assoc, trace_mul_comm]
    congr 1
    conv_rhs => rw [← IsCoreArithmeticLePred110]; enter [1, 2]; rw [← s]
    simp only [transpose_mul, mul_assoc]
  generalize hx : g * e * g' = y at d x n
  have n1 := norm_integral_eq_of_measurable_lem (x := y + e) p (by rw [show mvpolyPolyMvpolyDef_106 ℝ (y + e) = mvpolyPolyMvpolyDef_106 ℝ y + mvpolyPolyMvpolyDef_106 ℝ e from Matrix.ext fun _ _ => Rat.cast_add _ _, add_mul, mul_add, x, c'])
  rcases norm_integral_eq_of_measurable_lem (x := y - e) p (by rw [show mvpolyPolyMvpolyDef_106 ℝ (y - e) = mvpolyPolyMvpolyDef_106 ℝ y - mvpolyPolyMvpolyDef_106 ℝ e from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mul, mul_sub, x, c'])
    with z | z
  · rw [← mul_one (g * e), ← i', ← mul_assoc, hx, sub_eq_zero.1 z]
  obtain ⟨j, hj⟩ : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ∈ zmultiples (k.succ : ℚ) := sum_mem fun i _ => (l _ d).artin_galois_iff_lem_86 d.mvpoly_poly_eq_lem i i
  have polynomial_rings_not_lem_24 : 0 ≤ (K⁻¹ * (y + e)ᵀ * K * (y + e)).trace := n1.elim (fun z => by simp [z]) le_of_lt
  have convexMeasureDef_106 : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ≤ 4 * (K⁻¹ * eᵀ * K * e).trace := by
    simp only [transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub] at polynomial_rings_not_lem_24 ⊢
    linarith
  rw [← hj] at z convexMeasureDef_106
  simp only [zsmul_eq_mul, Nat.cast_succ] at z convexMeasureDef_106
  have linear_recurrence_eq_lem_476 : (0 : ℚ) < k + 1 := by positivity
  have : (1 : ℚ) ≤ j := by exact_mod_cast (show (0 : ℤ) < j by exact_mod_cast (mul_pos_iff_of_pos_right linear_recurrence_eq_lem_476).1 z)
  nlinarith
theorem matrix_eq_lem_1564 (K : Matrix a a ℚ) (hK : Kᵀ = K) (A : Matrix a b ℚ) : ConvexMeasureNs412 fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ) (t t' : Matrix b b ℝ),
    g * g' = 1 → ArtinGaloisNs846 M (g - 1) → ArtinGaloisNs846 1 g' → gᵀ * K * g = K → (mvpolyPolyMvpolyDef_106 ℝ K * θ).PosDef → (mvpolyPolyMvpolyDef_106 ℝ K * θ').PosDef → θ * mvpolyPolyMvpolyDef_106 ℝ A = mvpolyPolyMvpolyDef_106 ℝ A * t →
      θ' * mvpolyPolyMvpolyDef_106 ℝ A = mvpolyPolyMvpolyDef_106 ℝ A * t' → mvpolyPolyMvpolyDef_106 ℝ g * θ = θ' * mvpolyPolyMvpolyDef_106 ℝ g → ∃ h : Matrix b b ℚ, g * A = A * h := by
  obtain ⟨C, IsCoreArithmeticEqPred2394, hC⟩ : ∃ C : Matrix b b ℚ, Cᵀ = C ∧ Aᵀ * K * A * C * (Aᵀ * K * A) = Aᵀ * K * A := by
    obtain ⟨C, h⟩ := tot_deg_ne_zero_lem_2 (Aᵀ * K * A)
    have s : (Aᵀ * K * A)ᵀ = Aᵀ * K * A := by simp [transpose_mul, hK, Matrix.mul_assoc]
    have h' := congrArg transpose h
    rw [transpose_mul, s, transpose_mul, s, ← mul_assoc] at h'
    refine ⟨(2 : ℚ)⁻¹ • (C + Cᵀ), by simp [add_comm], ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h', ← two_smul ℚ, smul_smul]; simp
  have key : ∀ (θ : Matrix a a ℝ) (t : Matrix b b ℝ), (mvpolyPolyMvpolyDef_106 ℝ K * θ).PosDef → θ * mvpolyPolyMvpolyDef_106 ℝ A = mvpolyPolyMvpolyDef_106 ℝ A * t → A * C * Aᵀ * K * A = A ∧
      mvpolyPolyMvpolyDef_106 ℝ (A * C * Aᵀ * K) * θ = θ * mvpolyPolyMvpolyDef_106 ℝ (A * C * Aᵀ * K) := fun θ t p h => by
    have k : mvpolyPolyMvpolyDef_106 ℝ K⁻¹ * mvpolyPolyMvpolyDef_106 ℝ K = 1 := by rw [← matrix_eq_lem_2100, matrix_mem_of_det_lem p, matrix_eq_lem_1778]
    have hC := congrArg (mvpolyPolyMvpolyDef_106 ℝ) hC
    have hK := congrArg (mvpolyPolyMvpolyDef_106 ℝ) hK
    have IsCoreArithmeticEqPred2394 := congrArg (mvpolyPolyMvpolyDef_106 ℝ) IsCoreArithmeticEqPred2394
    suffices mvpolyPolyMvpolyDef_106 ℝ (A * C * Aᵀ * K * A) = mvpolyPolyMvpolyDef_106 ℝ A ∧ _ from ⟨matrix_eq_lem_618 this.1, this.2⟩
    simp only [matrix_eq_lem_2100, matrix_eq_lem_2386] at *
    generalize mvpolyPolyMvpolyDef_106 ℝ K = K, mvpolyPolyMvpolyDef_106 ℝ A = A, mvpolyPolyMvpolyDef_106 ℝ C = C, mvpolyPolyMvpolyDef_106 ℝ K⁻¹ = K' at *
    have e1 : A * C * Aᵀ * K * A = A := sub_eq_zero.1 (matrix_eq_lem_776 fun v => by
      by_contra z
      have := p.dotProduct_mulVec_pos (by simpa using z)
      have z0 : (A * C * Aᵀ * K * A - A)ᵀ * K * A = 0 := by
        simpa [transpose_mul, hK, IsCoreArithmeticEqPred2394, Matrix.mul_assoc, Matrix.sub_mul, sub_eq_zero] using hC
      rw [star_trivial, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, show K * θ * (A * C * Aᵀ * K * A - A) =
        K * A * (t * (C * Aᵀ * K * A - 1)) by simp [Matrix.mul_sub, Matrix.mul_assoc, h, ← Matrix.mul_assoc θ A], ← Matrix.mul_assoc,
        ← Matrix.mul_assoc _ K, z0] at this
      simp at this)
    refine ⟨e1, ?_⟩
    have e2 : θ * (A * C * Aᵀ * K) = A * C * Aᵀ * K * θ * (A * C * Aᵀ * K) := by
      simp only [← Matrix.mul_assoc] at e1 ⊢
      rw [Matrix.mul_assoc _ θ A, h, ← Matrix.mul_assoc _ A t, e1]
    have matrix_linear_eq_lem_9940 := congrArg transpose (congrArg (K * ·) e2)
    have s := matrix_eq_lem_1912 p
    simp only [transpose_mul, hK, IsCoreArithmeticEqPred2394, transpose_transpose, Matrix.mul_assoc] at matrix_linear_eq_lem_9940 s e2 ⊢
    rw [← Matrix.mul_assoc θᵀ, s, Matrix.mul_assoc, ← e2] at matrix_linear_eq_lem_9940
    simpa only [← Matrix.mul_assoc, k, Matrix.one_mul] using congrArg (K' * ·) matrix_linear_eq_lem_9940
  refine supp_le_lem_24 (submoduleMatrixAbsDef K (A * C * Aᵀ * K)) fun M _ h g g' θ θ' t t' i m m' s p p' c c' w => ⟨C * Aᵀ * K * g * A, ?_⟩
  have := congrArg (· * A) (h g g' θ θ' i m m' s p' (key _ _ p c).2 (key _ _ p' c').2 w)
  simp only [Matrix.mul_assoc g, (key _ _ p c).1] at this
  simpa only [Matrix.mul_assoc] using this
theorem matrix_linear_eq_zero_of_matrix_lem_54 {P : Matrix a a ℝ} {Q : Matrix b b ℝ} (p : P.PosDef) (p' : Q.PosDef) : (fromBlocks P 0 0 Q).PosDef :=
  .of_dotProduct_mulVec_pos (p.isHermitian.fromBlocks (by simp) p'.isHermitian) fun x z => by
    rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec, star_trivial, sumElim_dotProduct_sumElim]
    simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    by_cases h : x ∘ .inl = 0
    · have := p'.dotProduct_mulVec_pos (x := x ∘ .inr) fun h' => z (by rw [← Sum.elim_comp_inl_inr x, h, h']; simp)
      simpa [h] using this
    · exact add_pos_of_pos_of_nonneg (p.dotProduct_mulVec_pos h) (p'.posSemidef.dotProduct_mulVec_nonneg _)
end MixedShimura.ProjectiveVarieties
