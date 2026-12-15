import Proofs.CoreArithmetic.CoreArithmeticNs1734MatrixLinearIff
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmetic1662
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs408MvpolyPolyEq
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticEqPart5
import Proofs.MatrixLinear.MatrixLinearNs1452PolynomialRingsNs1928
import Proofs.CoreArithmetic.MatrixLinearNs2MatrixEq2098

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix Polynomial MatrixLinearNs1452
open ArtinGaloisNs1064 (ConvexMeasureNs1968)
section
variable {n : ℕ} {Lt : MatrixMatrixSumStruct n} {F : Type} [Field F] [CharZero F]
theorem linear_recurrence_mem_of_submodule_prod_lem {h : IsPolynomialRingsEqPred490 n F} (z : ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) (N : Submodule F (IsPolynomialRingsEqPred490 n F))
    (k : ∀ (i : ℤ) x, ad Lt F h *ᵥ x = (i : F) • x → x ∈ N) (x : IsPolynomialRingsEqPred490 n F) : x ∈ N := by
  obtain ⟨t, z⟩ := z
  refine CombinatoricsGraphNs408.submodule_abs_le_of_matrix_lem (L := Lt) (s := t) (O := {h}) (fun a m => ?_) (fun a m b m' => ?_) N
    (fun χ x w => k _ x (w h (Finset.mem_singleton_self h))) x
  · rw [Finset.mem_singleton.1 m, CombinatoricsGraphNs408.MatrixLinearNs2282, ← z, ← aeval_map_algebraMap F _ (∏ i ∈ t, (X - C i : ℤ[X])), Lagrange.nodal_eq,
      Polynomial.map_prod]
    simp
  · rw [Finset.mem_singleton.1 m, Finset.mem_singleton.1 m', L.matrix_linear_eq_zero_lem_986]
    simp
theorem matrix_linear_eq_of_matrix_abs_lem_2 {h : IsPolynomialRingsEqPred490 n F} (z : ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) {A B : CoreArithmeticNs1920 n F}
    (k : ∀ (i : ℤ) x, ad Lt F h *ᵥ x = (i : F) • x → A *ᵥ x = B *ᵥ x) : A = B :=
  mulVec_injective (funext (linear_recurrence_mem_of_submodule_prod_lem z (LinearMap.eqLocus A.mulVecLin B.mulVecLin) k))
theorem artin_galois_prop_lem_1174 (u : (matrix_linear_mem_lem_2370 Lt ℚ).det ≠ 0) {y : CoreArithmeticNs1920 n F} (a : Lie.MatrixLinearNs34 Lt y) {z : IsPolynomialRingsEqPred490 n F} (c : Commute y (ad Lt F z)) : y *ᵥ z = z :=
  sub_eq_zero.1 (MatrixLinearNs1444.matrix_sum_eq_zero_lem_8 (det_ne_zero_lem_172 u) (by rw [L.matrix_linear_eq_lem_7996, a.1.mul_right_cancel ((a.2 z).symm.trans c.eq), sub_self]))
theorem linear_recurrence_eq_zero_lem_70 {E y : CoreArithmeticNs1920 n F} (d : Fin n → ℤ) (h : (diagonal fun a => (d a : F)) * E - E * (diagonal fun a => (d a : F)) = (2 : F) • E)
    (A : ∀ x (k : ℤ), k < 0 → Commute x E → (diagonal fun a => (d a : F)) * x - x * (diagonal fun a => (d a : F)) = (k : F) • x → x = 0)
    (c : Commute y E) (a b) (lt : d a < d b) : y a b = 0 := by
  have h1 : ∀ a b, E a b = 0 ∨ d a = d b + 2 := fun a b => or_iff_not_imp_left.2 fun z => by
    have := congrFun (congrFun h a) b
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (E a b), ← sub_mul] at this
    exact_mod_cast eq_add_of_sub_eq' (mul_right_cancel₀ z this)
  have := A (.of fun i j => if d i - d j = d a - d b then y i j else 0) _ (sub_neg.2 lt) (Matrix.ext fun i j => by
    have e := congrFun (congrFun c.eq i) j
    simp only [Matrix.mul_apply, of_apply] at e ⊢
    by_cases f : d i - d j = d a - d b + 2
    · refine (Finset.sum_congr rfl fun l _ => ?_).trans (e.trans (Finset.sum_congr rfl fun l _ => ?_))
      · exact (h1 l j).elim (fun z => by simp [z]) fun z => by rw [if_pos (by omega)]
      · exact (h1 i l).elim (fun z => by simp [z]) fun z => by rw [if_pos (by omega)]
    · refine (Finset.sum_eq_zero fun l _ => ?_).trans (Finset.sum_eq_zero fun l _ => ?_).symm
      · exact (h1 l j).elim (fun z => by simp [z]) fun z => by rw [if_neg (by omega), zero_mul]
      · exact (h1 i l).elim (fun z => by simp [z]) fun z => by rw [if_neg (by omega), mul_zero]) (Matrix.ext fun i j => by
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply]
    split_ifs with f
    · rw [← f, Int.cast_sub, smul_eq_mul]
      ring
    · simp)
  simpa using congrFun (congrFun this a) b
theorem val_eq_lem_256 (A : Subring F) {m : ℕ} (h0 : m ≠ 0) (h : (m : F)⁻¹ ∈ A) : IsUnit (m : A) :=
  IsUnit.of_mul_eq_one ⟨_, h⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 h0)))
omit [CharZero F] in
theorem linear_recurrence_eq_lem_676 {F' : Type} [Field F'] (f : F →+* F') {g : CoreArithmeticNs1920 n F} (h : Lie.MatrixLinearNs34 Lt (g.map f)) : Lie.MatrixLinearNs34 Lt g := by
  have e : ∀ x, (ad Lt F x).map f = ad Lt F' (f ∘ x) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
  refine ⟨(isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 h.1).ne_zero ?_),
    fun x => Matrix.map_injective f.injective ?_⟩
  · exact (f.map_det g).symm.trans (by rw [z, map_zero])
  · simp only [Matrix.map_mul, e, show f ∘ (g *ᵥ x) = g.map f *ᵥ f ∘ x from funext (RingHom.map_mulVec f g _)]
    exact h.2 _
omit [CharZero F] in
theorem CoreArithmeticNs3092.map {F' : Type} [Field F'] (f : F →+* F') {g : CoreArithmeticNs1920 n F} (h : CoreArithmeticNs3092 g) : CoreArithmeticNs3092 (g.map f) := by
  refine (Separable.map (f := f) h).of_dvd (minpoly.dvd _ _ ?_)
  rw [show g.map f = f.mapMatrix g from rfl, ← map_aeval_eq_aeval_map (RingHom.ext fun a => (diagonal_map (map_zero f)).symm),
    minpoly.aeval, map_zero]
variable {l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {μ ν ρ : Fin l → ℤ} {O : ValuationSubring F} {ϖ : Fˣ} {g : CoreArithmeticNs1920 n F}
omit [CharZero F] in
theorem linear_recurrence_le_lem_40 (d : Fin n → F) : CoreArithmeticNs3732 H ν (diagonal d) := matrix_linear_iff_of_matrix_lem_60.2 (blockTriangular_diagonal d)
theorem matrix_linear_iff_lem_928 (σ : Std H) {A : Subring F} (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ ν) (h : g ∈ CoreArithmeticNs3786 H Λ A ρ) : CoreArithmeticNs3732 H ν g :=
  fun i j a => ((core_arithmetic_exists_lem_1322 σ F).matrix_linear_le_lem_968 (C := ⟨⟨{v | 0 ≤ v ⬝ᵥ ν}, fun {x y} (a : 0 ≤ x ⬝ᵥ ν) (b : 0 ≤ y ⬝ᵥ ν) =>
    show 0 ≤ (x + y) ⬝ᵥ ν by rw [add_dotProduct]; exact add_nonneg a b⟩,
    (zero_dotProduct ν).ge⟩) (fun i _ b => r i b.2) h).2 i j fun b => a.not_ge (sub_nonneg.1 (LE.le.trans_eq b (sub_dotProduct _ _ ν)))
theorem linear_recurrence_exists_lem_2 (δ : MatrixLinearNs2.CoreArithmeticNs654 H O.toSubring) (a : Lie.MatrixLinearNs34 H.L g) (deriv_norm_integral_le_lem : ¬ CoreArithmeticNs3092 g) : ∃ k ∈ G H ⊤ O.toSubring, ∃ ν, ∃ z ≠ 0,
    (∀ y, Commute y g → CoreArithmeticNs3732 H ν (k * y * k⁻¹)) ∧ (∀ i, (k *ᵥ z) i ≠ 0 → 0 < H.wt i ⬝ᵥ ν) ∧
    ∀ y, Lie.MatrixLinearNs34 H.L y → Commute y g → y *ᵥ z = z := by
  have σ := δ.submodule_eq_lem_354
  have u := (core_arithmetic_exists_lem_1322 σ ℚ).matrix_linear_mem_lem_2370.ne_zero
  obtain ⟨s, z, h, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -, -, -, -, prop_fld_68, prop_fld_1064, h_eq_hyp_8928⟩ := prod_exists_of_det_lem u a
  obtain ⟨_, -, nil⟩ := matrix_linear_eq_lem_4906 _ _ H σ
  obtain ⟨k, linear_recurrence_eq_lem_486, ν, linear_recurrence_eq_lem_500⟩ := nil ⊤ F h (eq_top_iff.2 fun x _ => linear_recurrence_mem_of_submodule_prod_lem mvpolyPolyDef_950 _ (fun i x b =>
    Submodule.mem_iSup_of_mem i (Module.End.mem_eigenspace_iff.2 b)) x)
  rw [matrix_linear_eq_lem_10742 two_ne_zero.isUnit] at linear_recurrence_eq_lem_486
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine ν
  obtain ⟨v, v1, t, t1, k₀, linear_recurrence_eq_lem_320, e⟩ := δ.matrix_exists_lem_156 (fun a b _ => r1 a b) linear_recurrence_eq_lem_486
  obtain ⟨-, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := polynomial_rings_mem_lem_516 σ linear_recurrence_eq_lem_486
  have hm := ((core_arithmetic_exists_lem_1322 σ F).matrix_linear_prop_lem_1686 linear_recurrence_eq_lem_486).2
  have f : CoreArithmeticNs3732 H ν (v * t) := (matrix_linear_iff_lem_928 σ r2 v1).mul (let ⟨d, b⟩ := matrix_linear_exists_lem_568 t1; b ▸ linear_recurrence_le_lem_40 d)
  have cont_eq_zero_lem : IsUnit (v * t) := isUnit_of_mul_isUnit_left (e ▸ core_arithmetic_mem_lem_664 σ linear_recurrence_eq_lem_486)
  have e0 : k₀ = (v * t)⁻¹ * k := by rw [e, ← Matrix.mul_assoc, (matrix_det_eq_zero_lem_8 cont_eq_zero_lem).2, Matrix.one_mul]
  have e1 : ad H.L F (k *ᵥ h) *ᵥ k *ᵥ z = (2 : F) • k *ᵥ z := by rw [← L.MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 hm, core_arithmetic_eq_lem_9840, mulVec_smul]
  have e2 : ∀ x, val_lt_lem_128 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_4728 (ad H.L F (k *ᵥ x)) = ad H.L F x := fun x => by
    rw [show val_lt_lem_128 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_4728 _ = k⁻¹ * _ * k from rfl, Matrix.mul_assoc, ← hm, ← Matrix.mul_assoc, core_arithmetic_le_lem_2850, Matrix.one_mul]
  refine ⟨k₀, linear_recurrence_eq_lem_320, ν, z, mt prop_fld_68 deriv_norm_integral_le_lem, fun y c => ?_, fun i b => ?_, fun y b c => artin_galois_prop_lem_1174 u b (prop_fld_1064 y c)⟩
  · rw [show k₀⁻¹ = k⁻¹ * (v * t) from inv_eq_left_inv (by rw [Matrix.mul_assoc, ← e, core_arithmetic_le_lem_2850]), e0, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ k, Matrix.mul_assoc _ _ k⁻¹]
    refine ((f.core_arithmetic_eq_lem_90 cont_eq_zero_lem).mul (linear_recurrence_eq_zero_lem_70 (E := ad H.L F (k *ᵥ z)) _ (by rw [← linear_recurrence_eq_lem_500, ← L.matrix_linear_eq_lem_4996, e1, L.matrix_linear_eq_zero_lem_1314]) (fun x c c0 b d => ?_)
      (L.MatrixLinearNs2814.matrix_linear_eq_lem_11628 hm core_arithmetic_le_lem_4728 z ▸ (prop_fld_1064 y c).map (val_lt_lem_128 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850)))).mul f
    have := h_eq_hyp_8928 (val_lt_lem_128 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_4728 x) c c0 (e2 z ▸ b.map _) (by
      rw [← e2 h, ← map_mul, ← map_mul, ← map_sub, linear_recurrence_eq_lem_500, d, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul])
    rw [← Matrix.one_mul x, ← Matrix.mul_one (1 * x), ← core_arithmetic_le_lem_4728, Matrix.mul_assoc k, ← Matrix.mul_assoc _ k, Matrix.mul_assoc k,
      show k⁻¹ * x * k = 0 from this, Matrix.mul_zero, Matrix.zero_mul]
  · rw [e0, ← mulVec_mulVec, mulVec, dotProduct] at b
    obtain ⟨j, -, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero b
    have := congrFun e1 j
    rw [linear_recurrence_eq_lem_500, mulVec_diagonal] at this
    have h2 : H.wt j ⬝ᵥ ν = 2 := by exact_mod_cast mul_right_cancel₀ (right_ne_zero_of_mul b) this
    have := mt (f.core_arithmetic_eq_lem_90 cont_eq_zero_lem i j) (left_ne_zero_of_mul b)
    omega
theorem abs_le_of_det_lem_2 (δ : MatrixLinearNs2.CoreArithmeticNs654 H O.toSubring) (h : ϖ.1 ∈ O.toSubring) (a : g ∈ G H Λ O.toSubring) (f : CoreArithmeticNs3732 H ν g) :
    H.tensorPower ν ϖ * g * H.tensorPower (-ν) ϖ ∈ G H Λ O.toSubring := δ.int
  (mul_mem (mul_mem (matrix_linear_ne_zero_lem_222 (MatrixLinearNs2.core_arithmetic_mem_lem_1110 _ _)) (tensor_liouville_le_lem_202 le_rfl le_top a)) (matrix_linear_ne_zero_lem_222 (MatrixLinearNs2.core_arithmetic_mem_lem_1110 _ _))) fun i j => by
    rw [PolynomialRingsNs1684.ArtinGaloisNs1828.tensorPower, PolynomialRingsNs1684.ArtinGaloisNs1828.tensorPower, mul_diagonal, diagonal_mul]
    by_cases b : H.wt i ⬝ᵥ ν < H.wt j ⬝ᵥ ν
    · rw [f i j b, mul_zero, zero_mul]
      exact zero_mem _
    · rw [mul_right_comm, ← Units.val_mul, ← _root_.zpow_add]
      exact mul_mem (MatrixLinearNs2.core_arithmetic_iff_lem_958 h (by rw [dotProduct_neg]; omega)) (matrix_linear_mem_lem_2114 δ.two a i j)
theorem core_arithmetic_le_lem_4974 {A : Subring F} [IsLocalRing A] (γ : MatrixLinearNs2206 H A) (δ : MatrixLinearNs2.CoreArithmeticNs654 H A) (h : ϖ.1 ∈ A)
    (hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ϖ⁻¹.1 * a.1 ∈ A) (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (ν) (hg : ConvexMeasureNs1968 H Λ A ϖ μ g) :
    ∃ μ', MatrixLinearNs1452.CoreArithmeticNs3204 H Λ μ μ' ∧ ∃ k ∈ G H Λ A, CoreArithmeticNs3732 H ν k ∧ ∃ k' ∈ G H Λ A, g = k * H.tensorPower μ' ϖ * k' := by
  obtain ⟨_, linear_recurrence_eq_lem_476, k', linear_recurrence_eq_lem_500, rfl⟩ := hg
  obtain ⟨k, linear_recurrence_eq_lem_486, rfl⟩ := MatrixLinearNs2.matrix_exists_lem_8 γ.two linear_recurrence_eq_lem_476
  obtain ⟨ρ, r1, r2, -⟩ := γ.submodule_eq_lem_354.refine ν
  obtain ⟨η, e1, e2, -⟩ := γ.submodule_eq_lem_354.refine (-μ)
  obtain ⟨u, u1, s, ⟨s1, w, s2, witt_subspace_eq_lem_2272⟩, y, core_arithmetic_le_lem_1694, v, v1, y2, rfl⟩ := γ.matrix_exists_lem_220 δ (fun a b _ => r1 a b) (fun a b _ => e1 a b) linear_recurrence_eq_lem_486
  obtain ⟨μ', hμ⟩ := MatrixLinearNs2.det_sum_exists_lem w μ
  obtain ⟨-, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := abs_iff_lem_44.1 (mul_mem (Submonoid.mem_comap.1 (γ.card_eq_lem_12 δ (IsLocalRing.residue A) (M := (MatrixLinearNs2890 H μ Λ A ϖ).comap A.subtype.mapMatrix)
    (fun i a b c d => Submonoid.mem_comap.2 (matrix_eq_lem_446 A.subtype γ.two i c ▸ core_arithmetic_mem_lem_1300 a b c.2 (by
      have := mul_mem (MatrixLinearNs2.core_arithmetic_iff_lem_958 h (sub_nonneg.2 (m i))) (hm c ((IsLocalRing.residue_eq_zero_iff c).1 d))
      rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_sub_one, sub_sub_cancel_left] at this)))
    (fun t a _ => core_arithmetic_le_lem_4542 (MatrixLinearNs2.matrix_linear_mem_lem_1398 γ.two (matrix_linear_ne_zero_lem_222 a))) core_arithmetic_le_lem_1694 y2)) (core_arithmetic_exists_lem_374 h e2 (MatrixLinearNs2.matrix_mem_lem_128 γ.two v1)))
  refine ⟨μ', ⟨_, witt_subspace_eq_lem_2272, hμ⟩, _, matrix_linear_le_lem_2096 (MatrixLinearNs2.matrix_mem_lem_128 γ.two u1), matrix_linear_iff_lem_928 γ.submodule_eq_lem_354 r2 (MatrixLinearNs2.matrix_mem_lem_128 γ.two u1), _,
    mul_mem (mul_mem (MatrixLinearNs2.matrix_linear_mem_lem_1398 γ.two s1) matrix_linear_mem_lem_1776) linear_recurrence_eq_lem_500, ?_⟩
  rw [mul_assoc (u * s), map_mul, map_mul, map_mul, mul_assoc (_ * A.subtype.mapMatrix s), matrix_linear_ne_zero_lem_38, ← mul_assoc, mul_assoc _ _ (H.tensorPower μ ϖ),
    (matrix_eq_lem_162 A.subtype s2).tensorPower hμ]
  simp only [mul_assoc]
theorem linear_recurrence_prop_lem_132 (γ : MatrixLinearNs2206 H O.toSubring) (δ : MatrixLinearNs2.CoreArithmeticNs654 H O.toSubring) (d : IsIdealExistsPred O ϖ) (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1)
    (w : ConvexMeasureNs1968 H Λ O.toSubring ϖ μ g) (f : CoreArithmeticNs3732 H ν g) : ConvexMeasureNs1968 H Λ O.toSubring ϖ μ (H.tensorPower ν ϖ * g * H.tensorPower (-ν) ϖ) := by
  obtain ⟨-, h, d⟩ := d
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨μ', c, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, k', linear_recurrence_eq_lem_320, rfl⟩ := core_arithmetic_le_lem_4974 γ δ h (fun a b => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (d.le b)
    exact (Units.inv_mul_cancel_left ϖ r.1).symm ▸ r.2) m ν w
  obtain ⟨s, s1, s2⟩ := γ.core_arithmetic_exists_lem_1286 c
  have f' := CoreArithmeticNs3732.mul (g := H.tensorPower (-μ') ϖ) (linear_recurrence_le_lem_40 _) ((linear_recurrence_eq_lem_500.core_arithmetic_eq_lem_90 (core_arithmetic_mem_lem_664 γ.submodule_eq_lem_354 linear_recurrence_eq_lem_486)).mul f)
  rw [← Matrix.mul_assoc k⁻¹, ← Matrix.mul_assoc k⁻¹, (polynomial_rings_mem_lem_516 γ.submodule_eq_lem_354 linear_recurrence_eq_lem_486).2.2, Matrix.one_mul, ← Matrix.mul_assoc, core_arithmetic_eq_lem_15172,
    Matrix.one_mul] at f'
  refine ⟨_, mul_mem (abs_le_of_det_lem_2 δ h linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500) s1, _, mul_mem (polynomial_rings_mem_lem_516 γ.submodule_eq_lem_354 s1).1 (abs_le_of_det_lem_2 δ h linear_recurrence_eq_lem_320 f'), ?_⟩
  rw [Matrix.mul_assoc _ s, s2]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc s, (polynomial_rings_mem_lem_516 γ.submodule_eq_lem_354 s1).2.1, Matrix.one_mul, ← Matrix.mul_assoc _ (H.tensorPower μ' ϖ) (H.tensorPower ν ϖ * _), core_arithmetic_eq_lem_15122,
    ← Matrix.mul_assoc _ (H.tensorPower ν ϖ), core_arithmetic_eq_lem_15122, neg_add_cancel_comm]
end
theorem Loc.S.polynomial_rings_exists_lem {p n : ℕ} {e : Loc p} {M : CoreArithmeticNs1920 n e.K} (s : e.S M) {w : IsPolynomialRingsEqPred490 n e.K} (h : M *ᵥ w = w) : w = 0 := funext fun i => by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => e.w.V.valuation (w k)) ⟨i, Finset.mem_univ i⟩
  by_contra h0
  have h2 : 0 < e.w.V.valuation (w k) := ((Valuation.pos_iff _).2 fun z => h0 (Subtype.ext z)).trans_le (hk i (Finset.mem_univ _))
  refine (congrArg (fun x : e.K => e.w.V.valuation x) (congrFun h k)).not_lt ?_
  rw [mulVec, dotProduct, AddSubmonoidClass.coe_finset_sum]
  exact Valuation.map_sum_lt _ h2.ne' fun l _ => (e.w.V.valuation.map_mul _ _).trans_lt
    ((mul_le_mul_right (hk l (Finset.mem_univ _)) _).trans_lt (mul_lt_of_lt_one_left h2 (e.core_arithmetic_le_lem_36.2 (s k l))))
def IsLinearRecurrenceExistsPred14 : Prop := IsMatrixLinearPropPred30 fun e _ => ∀ x b j : CoreArithmeticNs1920 e.s.N e.K, x ∈ G e.H ⊤ ⊤ → x.map e.σ = x → b.map e.σ = b → j.map e.σ = j →
  Commute b x → Commute j x → e.artinGaloisDef_1172 ⊤ e.μ b 1 → j ∈ G e.H ⊤ e.W.toSubring → ¬ CoreArithmeticNs3092 x → ∃ h : ℕ → CoreArithmeticNs1920 e.s.N e.K, ∀ i,
    (h i).map e.σ = h i ∧ e.artinGaloisDef_1172 ⊤ e.μ b (h i) ∧ e.CoreArithmeticNs2776 (h i) (j * h i) ∧
    ∀ i', i < i' → ∀ g ∈ G e.H ⊤ ⊤, g.map e.σ = g → Commute g x → ¬ e.CoreArithmeticNs2776 (h i) (g * h i')
theorem mvpoly_poly_tot_deg_exists_lem_2 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) : IsLinearRecurrenceExistsPred14 := fun s => by
  obtain ⟨c, c0, submoduleZmodDef_2⟩ := s.hH.1.submoduleZmodDef_2
  refine ⟨c, c0, fun p e sum_eq_lem_1098 hc x b j x1 core_arithmetic_le_lem_5742 polynomial_rings_eq_lem_4406 core_arithmetic_eq_lem_9840 polynomial_rings_eq_lem_3516 prop_fld_68 coreArithmeticDef_2134 mvpolyPolyDef_950 deriv_norm_integral_le_lem => ?_⟩
  subst sum_eq_lem_1098
  have σ := e.hH.1
  have val_iff_lem_160 := (coeff_nat_deg_sum_iff_lem.2 p e).1
  have hϖ : e.ϖ.1 ∈ e.W.toSubring := val_iff_lem_160.2.1
  let F := RingHom.eqLocusField e.σ.toRingHom (RingHom.id _)
  have up : ∀ y : CoreArithmeticNs1920 e.s.N e.K, y.map e.σ = y → ∃ y₀ : CoreArithmeticNs1920 e.s.N F, y = y₀.map F.subtype := fun y h =>
    ⟨.of fun i j => ⟨y i j, congrFun (congrFun h i) j⟩, rfl⟩
  have cm : ∀ {y y' : CoreArithmeticNs1920 e.s.N F}, Commute (y.map F.subtype) (y'.map F.subtype) → Commute y y' := fun h =>
    Matrix.map_injective F.subtype.injective (Matrix.map_mul.trans (h.eq.trans Matrix.map_mul.symm))
  have u : e.v.ν (c.factorial : ℂ)⁻¹ ≤ 1 := by
    rw [map_inv₀, e.nu_2 (e.v.hp.1.coprime_iff_not_dvd.2 (mt e.v.hp.1.dvd_factorial.1 hc.not_ge)).symm, inv_one]
  obtain ⟨γ, δ⟩ := submoduleZmodDef_2 c le_rfl _ (val_eq_lem_256 e.W.toSubring c.factorial_ne_zero ((e.matrixDetDef_36 _).2 u))
  obtain ⟨x, rfl⟩ := up x core_arithmetic_le_lem_5742
  obtain ⟨k₀, linear_recurrence_eq_lem_476, ν, z, z0, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := linear_recurrence_exists_lem_2 (O := e.W.comap F.subtype) (submoduleZmodDef_2 c le_rfl _ (val_eq_lem_256
    (e.W.comap F.subtype).toSubring c.factorial_ne_zero
    ((e.matrixDetDef_36 _).2 u))).2 (linear_recurrence_eq_lem_676 _ ((core_arithmetic_exists_lem_1322 σ _).matrix_linear_prop_lem_1686 x1)) (mt (CoreArithmeticNs3092.map _) deriv_norm_integral_le_lem)
  have linear_recurrence_eq_lem_486 : k₀.map F.subtype ∈ G e.H ⊤ e.W.toSubring := core_arithmetic_mem_lem_442 two_ne_zero.isUnit _ (fun _ h => h) linear_recurrence_eq_lem_476
  have linear_recurrence_eq_lem_500 : (k₀.map F.subtype).map e.σ = k₀.map F.subtype := Matrix.ext fun i j => (k₀ i j).2
  have witt_subspace_eq_lem_336 : ∀ (i : ℕ) y, y.map e.σ = y → Commute y (x.map F.subtype) →
      CoreArithmeticNs3732 e.H ((i : ℤ) • ν) (k₀.map F.subtype * y * (k₀.map F.subtype)⁻¹) := fun i y a b => by
    obtain ⟨y, rfl⟩ := up y a
    rw [← map_inv' (core_arithmetic_mem_lem_664 σ linear_recurrence_eq_lem_476), ← Matrix.map_mul, ← Matrix.map_mul]
    refine fun a a' f => (p1 y (cm b)).map _ a a' ?_
    rw [dotProduct_smul, dotProduct_smul] at f
    exact lt_of_mul_lt_mul_left f i.cast_nonneg
  have core_arithmetic_exists_lem_182 : ∀ i, (k₀.map F.subtype *ᵥ F.subtype ∘ z) i ≠ 0 → 0 < e.H.wt i ⬝ᵥ ν := fun i a => p2 i fun f => a
    ((RingHom.map_mulVec _ _ _ i).symm.trans (by rw [f, map_zero]))
  generalize k₀.map F.subtype = k at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  obtain ⟨i0, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := polynomial_rings_mem_lem_516 σ linear_recurrence_eq_lem_486
  have core_arithmetic_iff_lem_206 : ∀ ν, k⁻¹ * e.H.tensorPower (-ν) e.ϖ * (e.H.tensorPower ν e.ϖ * k) = 1 := fun ν => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k, core_arithmetic_eq_lem_15172, Matrix.one_mul, core_arithmetic_le_lem_2850]
  have hσ : ∀ ν, (k⁻¹ * e.H.tensorPower ν e.ϖ).map e.σ = k⁻¹ * e.H.tensorPower ν e.ϖ := fun ν => Matrix.map_mul.trans (congrArg₂ _
    ((map_inv' (core_arithmetic_mem_lem_664 σ linear_recurrence_eq_lem_486) e.σ.toRingHom).trans (congrArg _ linear_recurrence_eq_lem_500)) ((convex_measure_eq_of_matrix_lem_154 e.σ.toRingHom ν e.ϖ).trans
      (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))))
  refine ⟨fun i => k⁻¹ * e.H.tensorPower (-((i : ℤ) • ν)) e.ϖ, fun i => ⟨hσ _, ⟨mul_mem (tensor_liouville_le_lem_202 le_rfl le_top i0) (matrix_linear_ne_zero_lem_222 (MatrixLinearNs2.core_arithmetic_mem_lem_1110 _ _)), ?_⟩,
    ⟨_, abs_le_of_det_lem_2 δ hϖ (mul_mem (mul_mem linear_recurrence_eq_lem_486 mvpolyPolyDef_950) i0) (witt_subspace_eq_lem_336 i j core_arithmetic_eq_lem_9840 prop_fld_68), ?_⟩, fun i' lt g g1 g2 coreArithmeticDef_2204 ⟨r, r1, r2⟩ => z0 ?_⟩⟩
  · obtain ⟨-, a, a1, a', a2, f⟩ := coreArithmeticDef_2134
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at f
    have := linear_recurrence_prop_lem_132 (μ := e.μ) γ δ val_iff_lem_160 (fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
      ⟨_, mul_mem linear_recurrence_eq_lem_486 a1, _, mul_mem a2 i0, by rw [f]; simp only [Matrix.mul_assoc]⟩ (witt_subspace_eq_lem_336 i b polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516)
    rw [hσ, inv_eq_right_inv (core_arithmetic_iff_lem_206 _)]
    simpa only [Matrix.mul_assoc] using this
  · rw [← Matrix.one_mul (j * _), ← core_arithmetic_iff_lem_206 ((i : ℤ) • ν)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨g, rfl⟩ := up g g2
    have h1 : g.map F.subtype *ᵥ F.subtype ∘ z = F.subtype ∘ z := funext fun a => (RingHom.map_mulVec _ _ _ a).symm.trans
      (by rw [core_arithmetic_ne_zero_lem_70 g (linear_recurrence_eq_lem_676 _ ((core_arithmetic_exists_lem_1322 σ _).matrix_linear_prop_lem_1686 g1)) (cm coreArithmeticDef_2204)]; rfl)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
    let d : Fin e.s.N → e.K := fun a => if 0 < e.H.wt a ⬝ᵥ ν then (e.ϖ ^ ((m + 1) * e.H.wt a ⬝ᵥ ν)).1 else 0
    have h2 : diagonal d *ᵥ (e.H.tensorPower ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z =
        (e.H.tensorPower (((i + m + 1 : ℕ) : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z := funext fun a => by
      simp only [← mulVec_mulVec, PolynomialRingsNs1684.ArtinGaloisNs1828.tensorPower, mulVec_diagonal, d]
      split_ifs with f
      · rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, dotProduct_smul, dotProduct_smul]
        congr 3
        push_cast
        simp only [smul_eq_mul]
        ring
      · rw [not_not.1 (mt (core_arithmetic_exists_lem_182 a) f), mul_zero, mul_zero, mul_zero]
    have h3 := Loc.S.polynomial_rings_exists_lem (Loc.S.mul (matrix_linear_mem_lem_2114 δ.two r1) (g' := diagonal d) fun a a' => by
      rw [diagonal_apply]
      simp only [d]
      split_ifs with f f'
      · rw [Units.val_zpow_eq_zpow_val, e.hϖ]
        refine lt_of_eq_of_lt (congrArg e.v.ν (map_zpow₀ e.K.subtype _ _)) ?_
        rw [map_zpow₀, map_natCast]
        exact zpow_lt_one₀ (e.v.ν.pos (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)) (e.core_arithmetic_le_lem_36.1 e.w.lt) (by positivity)
      all_goals simp) (w := (e.H.tensorPower ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z) (by
      rw [← mulVec_mulVec, h2, mulVec_mulVec, ← Matrix.one_mul r, ← mul_eq_one_comm.1 (core_arithmetic_iff_lem_206 ((i : ℤ) • ν)), Matrix.mul_assoc _ _ r,
        ← r2, Matrix.mul_assoc, Matrix.mul_assoc (g.map _), core_arithmetic_iff_lem_206, Matrix.mul_one, ← mulVec_mulVec, h1])
    suffices F.subtype ∘ z = 0 from funext fun a => F.subtype.injective (congrFun this a)
    rw [← one_mulVec (_ ∘ z), ← core_arithmetic_iff_lem_206 ((i : ℤ) • ν), ← mulVec_mulVec, h3, mulVec_zero]

end PureShimura.CoreArithmeticNs1734
