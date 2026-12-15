import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
variable {n m r : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

abbrev LinearRecurrenceNs94 := ℂ ≃+* ℂ
def val_lt_lem_128 : LinearRecurrenceNs94 := starRingAut
theorem poly_ideal_mem_lem_2 (a : ℂ) : val_lt_lem_128 a = star a := rfl
variable (L) in
def B : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ := LinearMap.mk₂ ℂ (fun x y => ad L ℂ x *ᵥ y) (fun x y z => by rw [matrix_linear_eq_lem_7480, add_mulVec])
  (fun c x y => by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]) (fun _ _ _ => mulVec_add _ _ _) fun _ _ _ => mulVec_smul _ _ _
def S (σ : LinearRecurrenceNs94) : IsPolynomialRingsEqPred490 n ℂ →ₛₗ[σ.toRingHom] IsPolynomialRingsEqPred490 n ℂ :=
  ⟨⟨fun x => σ ∘ x, fun _ _ => funext fun _ => map_add σ _ _⟩, fun _ _ => funext fun _ => map_mul σ _ _⟩
def ArtinGaloisNs846 (E : IntermediateField ℚ ℂ) (x : IsPolynomialRingsEqPred490 n ℂ) : Prop := ∀ k, x k ∈ E
def CoreArithmeticNs226 (E : IntermediateField ℚ ℂ) (σ ρ : LinearRecurrenceNs94) : Prop := ∀ a ∈ E, star a = a → σ a = ρ a
section
variable (σ ρ : LinearRecurrenceNs94) (x y z : IsPolynomialRingsEqPred490 n ℂ)
theorem artin_galois_eq_lem_5694 : B L x y = ad L ℂ x *ᵥ y := rfl
theorem det_sum_eq_of_matrix_lem : B L x y = -B L y x := matrix_eq_lem_1910 x y
theorem deriv_mem_lem_10 : B L x x = 0 := matrix_linear_eq_zero_lem_986 x
theorem IsDerivExistsPred14 : B L x (B L y z) = B L (B L x y) z + B L y (B L x z) := matrix_linear_eq_lem_128 x y z
theorem artin_galois_eq_lem_8172 (c : ℂ) : S σ (c • x) = σ c • S σ x := funext fun _ => map_mul σ _ _
theorem matrix_eq_lem_1498 : S σ (B L x y) = B L (S σ x) (S σ y) := funext fun i =>
  show σ ((ad L ℂ x *ᵥ y) i) = (ad L ℂ (σ ∘ x) *ᵥ σ ∘ y) i by simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem artin_galois_eq_of_matrix_lem_80 (M : Matrix (Fin m) (Fin n) ℂ) : S σ (M *ᵥ x) = M.map σ *ᵥ S σ x := funext fun i =>
  show σ ((M *ᵥ x) i) = (M.map σ *ᵥ σ ∘ x) i by simp [mulVec, dotProduct]
theorem artin_galois_eq_lem_6302 : S σ (S ρ x) = S (ρ.trans σ) x := rfl
theorem artin_galois_eq_lem_2466 : S σ.symm (S σ x) = x := funext fun _ => σ.symm_apply_apply _
theorem artin_galois_eq_lem_2548 : S σ (S σ.symm x) = x := funext fun _ => σ.apply_symm_apply _
theorem artin_galois_eq_lem_6038 : S val_lt_lem_128 (S val_lt_lem_128 x) = x := funext fun _ => star_star _
theorem artin_galois_eq_lem_4612 (y : IsPolynomialRingsEqPred490 n ℝ) : S val_lt_lem_128 (mvpoly_poly_eq_lem_10 y) = mvpoly_poly_eq_lem_10 y := funext fun _ => conj_ofReal _
theorem inj_eq_lem_266 (u v : IsPolynomialRingsEqPred490 n ℝ) : mvpoly_poly_eq_lem_10 (ad L ℝ u *ᵥ v) = B L (mvpoly_poly_eq_lem_10 u) (mvpoly_poly_eq_lem_10 v) := by rw [artin_galois_eq_lem_5694, matrix_eq_lem_400, matrix_linear_eq_of_matrix_lem_1158]
theorem inj_ne_zero_lem_10 : Function.Injective (mvpoly_poly_eq_lem_10 (n := n)) := fun _ _ e => funext fun i => ofReal_injective (congrFun e i)
variable {σ ρ x y z}
theorem artin_galois_exists_lem_728 (h : x ≠ 0) : S σ x ≠ 0 := fun e => h (by rw [← artin_galois_eq_lem_2466 σ x, e, map_zero])
theorem log_le_lem (h : S val_lt_lem_128 x = x) : ∃ y, mvpoly_poly_eq_lem_10 y = x := ⟨fun i => (x i).re, funext fun i => conj_eq_iff_re.1 (congrFun h i)⟩
theorem ArtinGaloisNs846.congr (h : ArtinGaloisNs846 E x) (a : ∀ a ∈ E, ρ a = σ a) : S ρ x = S σ x := funext fun k => a _ (h k)
theorem ArtinGaloisNs846.conj (h : ArtinGaloisNs846 E x) (a : ∀ a ∈ E, ρ a = star (σ a)) : S ρ x = S val_lt_lem_128 (S σ x) := funext fun k => a _ (h k)
theorem ArtinGaloisNs846.matrix_linear_eq_lem_2540 (h : ArtinGaloisNs846 E x) (cm : CombinatoricsGraphNs366 E) (σ : LinearRecurrenceNs94) : S val_lt_lem_128 (S σ x) = S σ (S val_lt_lem_128 x) := funext fun k => (cm.2.2 σ _ (h k)).2.symm
theorem ArtinGaloisNs846.add (h : ArtinGaloisNs846 E x) (h' : ArtinGaloisNs846 E y) : ArtinGaloisNs846 E (x + y) := fun k => add_mem (h k) (h' k)
theorem ArtinGaloisNs846.smul {c : ℂ} (a : c ∈ E) (h : ArtinGaloisNs846 E x) : ArtinGaloisNs846 E (c • x) := fun k => mul_mem a (h k)
theorem ArtinGaloisNs846.matrix_linear_le_of_matrix_lem_2 (h : ArtinGaloisNs846 E x) (h' : ArtinGaloisNs846 E y) : ArtinGaloisNs846 E (B L x y) := fun i =>
  show ∑ k, ad L ℂ x i k * y k ∈ E from sum_mem fun k _ => mul_mem (by
    rw [ad, Matrix.sum_apply]
    exact sum_mem fun l _ => mul_mem (h l) (intCast_mem E _)) (h' k)
theorem artin_galois_ne_zero_lem_696 {J : IsPolynomialRingsEqPred490 n ℝ} {μ : ℤ} (h : B L (mvpoly_poly_eq_lem_10 J) x = (I * μ) • x) : B L (mvpoly_poly_eq_lem_10 J) (S val_lt_lem_128 x) = (I * (-μ : ℤ)) • S val_lt_lem_128 x := by
  rw [← artin_galois_eq_lem_4612 J, ← matrix_eq_lem_1498, h, artin_galois_eq_lem_8172, poly_ideal_mem_lem_2]; simp
theorem artin_galois_prop_lem_1150 {μ ν : ℤ} (h : (I * μ) • x = (I * ν) • x) (d : x ≠ 0) : μ = ν :=
  Int.cast_injective (mul_left_cancel₀ I_ne_zero (smul_left_injective ℂ d h))
theorem submodule_mem_lem_62 (cm : CombinatoricsGraphNs366 E) {a : ℂ} (h : a ∈ E) : star a ∈ E := (cm.2.2 val_lt_lem_128 a h).1
theorem CoreArithmeticNs226.symm (h : CoreArithmeticNs226 E σ ρ) : CoreArithmeticNs226 E ρ σ := fun u v w => (h u v w).symm
theorem CoreArithmeticNs226.IsCoreArithmeticEqPred2 (cm : CombinatoricsGraphNs366 E) (h : CoreArithmeticNs226 E σ ρ) : (∀ a ∈ E, ρ a = σ a) ∨ ∀ a ∈ E, ρ a = star (σ a) := by
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := cm.2.1
  obtain ⟨d, d1, d2, d3⟩ : ∃ d ∈ E, d ≠ 0 ∧ star d = -d := ⟨b - star b, sub_mem mvpoly_poly_eq_lem_1986 (submodule_mem_lem_62 cm mvpoly_poly_eq_lem_1986),
    fun e => polynomial_rings_eq_lem_4406 (conj_eq_iff_im.1 (sub_eq_zero.1 e).symm), by simp⟩
  have k := h (d * d) (mul_mem d1 d1) (by simp [d3])
  have u : ∀ a ∈ E, σ a + star (σ a) = ρ a + ρ (star a) ∧ σ d * (σ a - star (σ a)) = ρ d * (ρ a - ρ (star a)) := fun a m => by
    rw [← (cm.2.2 σ a m).2, ← map_add, ← map_add, ← map_sub, ← map_sub, ← map_mul, ← map_mul]
    exact ⟨h _ (add_mem m (submodule_mem_lem_62 cm m)) (by simp [add_comm]), h _ (mul_mem d1 (sub_mem m (submodule_mem_lem_62 cm m))) (by
      rw [star_mul', d3, star_sub, star_star]; ring)⟩
  have z : (2 : ℂ) * ρ d ≠ 0 := mul_ne_zero two_ne_zero ((map_ne_zero ρ).2 d2)
  rw [map_mul, map_mul] at k
  refine (mul_self_eq_mul_self_iff.1 k).imp (fun e a m => mul_left_cancel₀ z ?_) fun e a m => mul_left_cancel₀ z ?_
  · linear_combination -(ρ d * (u a m).1) - (u a m).2 + (σ a - star (σ a)) * e
  · linear_combination -(ρ d * (u a m).1) - (u a m).2 + (σ a - star (σ a)) * e
end

theorem norm_lt_of_prime_lem (cm : CombinatoricsGraphNs366 E) : ∃ θ ∈ E, IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : LinearRecurrenceNs94, σ θ = ρ θ → CoreArithmeticNs226 E σ ρ) ∧
    ∃ T : Finset LinearRecurrenceNs94, (∀ ρ : LinearRecurrenceNs94, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ := by
  have := cm.1
  let K : IntermediateField ℚ ℂ := E ⊓ (val_lt_lem_128.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField
    fun q => map_ratCast val_lt_lem_128 q
  have : FiniteDimensional ℚ K := .of_injective (IntermediateField.inclusion (inf_le_left : K ≤ E)).toLinearMap
    (IntermediateField.inclusion_injective inf_le_left)
  obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ K
  have al : IsAlgebraic ℤ (t : ℂ) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).algebraMap (A := ℂ))
  obtain ⟨N, MatrixLinearNs996, hN⟩ := al.exists_integral_multiple
  have t2 : star (t : ℂ) = t := t.2.2
  refine ⟨N • t, zsmul_mem t.2.1 N, hN, by rw [star_zsmul, t2], fun σ ρ e a a1 a2 => ?_, ?_⟩
  · rw [map_zsmul, map_zsmul] at e
    have : K ≤ (σ.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun q =>
        (map_ratCast σ q).trans (map_ratCast ρ q).symm := by
      rw [← IntermediateField.lift_top ℚ K, ← ht, IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
      exact smul_right_injective ℂ MatrixLinearNs996 e
    exact this ⟨a1, a2⟩
  · obtain ⟨p, p1, p2⟩ := hN
    generalize N • (t : ℂ) = θ at *
    have f : (Set.range fun σ : LinearRecurrenceNs94 => σ θ).Finite := (p.rootSet_finite ℂ).subset (by
      rintro _ ⟨σ, rfl⟩
      exact (Polynomial.mem_rootSet_of_ne p1.ne_zero).2 ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom θ p).trans
        ((congrArg _ p2).trans (map_zero _))))
    obtain ⟨s, hs⟩ := (Set.surjOn_image (fun σ : LinearRecurrenceNs94 => σ θ) Set.univ).exists_bijOn_subset
    have g := (f.subset (Set.image_subset_range _ s)).of_finite_image hs.2.injOn
    exact ⟨g.toFinset, fun ρ => (hs.2.surjOn ⟨ρ, trivial, rfl⟩).imp fun σ a => ⟨g.mem_toFinset.2 a.1, a.2⟩,
      fun σ a ρ b => hs.2.injOn (g.mem_toFinset.1 a) (g.mem_toFinset.1 b)⟩

section
variable {V W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} {e f : Fin r → IsPolynomialRingsEqPred490 n ℂ} {c : Fin r → ℂ} {x y : IsPolynomialRingsEqPred490 n ℂ} {σ ρ : LinearRecurrenceNs94}
variable (L V W) in
def mvpoly_poly_eq_lem_4 : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ) := ⨅ v ∈ V, W.comap ((B L).flip v)
theorem submodule_iff_lem_90 : x ∈ mvpoly_poly_eq_lem_4 L V W ↔ ∀ v ∈ V, B L x v ∈ W := by simp [mvpoly_poly_eq_lem_4, Submodule.mem_iInf]
theorem abs_mem_lem_152 (h : W ≤ V) : Lie.Sub L (mvpoly_poly_eq_lem_4 L V W) := fun x a y b => submodule_iff_lem_90.2 fun v m => by
  rw [show B L (matrix_linear_le_of_matrix_lem_2 L ℂ x y) v = _ from eq_sub_of_add_eq (IsDerivExistsPred14 x y v).symm]
  exact sub_mem (submodule_iff_lem_90.1 a _ (h (submodule_iff_lem_90.1 b v m))) (submodule_iff_lem_90.1 b _ (h (submodule_iff_lem_90.1 a v m)))
theorem deriv_sum_eq_of_coeff_lem (s : Lie.Sub L V) (h : ∀ v ∈ V, ∀ w ∈ W, B L v w ∈ W) (x : IsPolynomialRingsEqPred490 n ℂ) : Lie.Sub L (V ⊓ W.comap (B L x)) :=
  fun u a v b => ⟨s u a.1 v b.1, show B L x (B L u v) ∈ W by
    rw [IsDerivExistsPred14, det_sum_eq_of_matrix_lem]; exact add_mem (neg_mem (h v b.1 _ a.2)) (h u a.1 _ b.2)⟩
theorem artin_galois_mem_lem_276 (s : Lie.Sub L V) (σ : LinearRecurrenceNs94) : Lie.Sub L (V.comap (S σ)) := fun u a v b =>
  show S σ (B L u v) ∈ V by rw [matrix_eq_lem_1498]; exact s _ a _ b
theorem artin_galois_prop_lem_1438 {g : IsPolynomialRingsEqPred490 m ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ} (h : ∀ u v, g (B L' u v) = B L (g u) (g v)) (s : Lie.Sub L V) :
    Lie.Sub L' (V.comap g) := fun u a v b => show g (B L' u v) ∈ V by rw [h]; exact s _ a _ b
variable (L e f) in
def CoreArithmeticNs2152 : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ) := sInf {W | Lie.Sub L W ∧ ∀ i, e i ∈ W ∧ f i ∈ W}
theorem matrix_linear_mem_lem_2038 : Lie.Sub L (CoreArithmeticNs2152 L e f) := fun x a y b => Submodule.mem_sInf.2 fun W h =>
  h.1 x (Submodule.mem_sInf.1 a W h) y (Submodule.mem_sInf.1 b W h)
theorem artin_galois_mem_lem_134 (a : x ∈ CoreArithmeticNs2152 L e f) (b : y ∈ CoreArithmeticNs2152 L e f) : B L x y ∈ CoreArithmeticNs2152 L e f := matrix_linear_mem_lem_2038 x a y b
theorem submodule_mem_lem_332 (i : Fin r) : e i ∈ CoreArithmeticNs2152 L e f := Submodule.mem_sInf.2 fun _ h => (h.2 i).1
theorem submodule_le_lem_174 (i : Fin r) : f i ∈ CoreArithmeticNs2152 L e f := Submodule.mem_sInf.2 fun _ h => (h.2 i).2
theorem core_arithmetic_prop_lem_1694 (s : Lie.Sub L W) (h : ∀ i, e i ∈ W ∧ f i ∈ W) : CoreArithmeticNs2152 L e f ≤ W := sInf_le ⟨s, h⟩
theorem matrix_linear_exists_lem_546 (h : ∀ v ∈ CoreArithmeticNs2152 L e f, ∀ w ∈ W, B L v w ∈ W) (a : ∀ i, B L x (e i) ∈ W ∧ B L x (f i) ∈ W) : x ∈ mvpoly_poly_eq_lem_4 L (CoreArithmeticNs2152 L e f) W :=
  submodule_iff_lem_90.2 fun _ m => (core_arithmetic_prop_lem_1694 (deriv_sum_eq_of_coeff_lem matrix_linear_mem_lem_2038 h x) (fun i => ⟨⟨submodule_mem_lem_332 i, (a i).1⟩, submodule_le_lem_174 i, (a i).2⟩) m).2
theorem submodule_mem_lem_256 (s : Lie.Sub L W) (h : ∀ i, S σ (e i) ∈ W ∧ S σ (f i) ∈ W) (a : x ∈ CoreArithmeticNs2152 L e f) : S σ x ∈ W := core_arithmetic_prop_lem_1694 (artin_galois_mem_lem_276 s σ) h a
theorem matrix_linear_iff_lem_1272 : ∀ v ∈ V, ∀ w ∈ (⊥ : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)), B L v w ∈ (⊥ : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)) := fun v _ w z => by
  rw [show w = 0 from z, map_zero]; exact zero_mem _

variable (L E A e f c) in
structure CoreArithmeticNs1322 : Prop where
  two : ∀ i, A i i = 2
  e0 : ∀ i, e i ≠ 0
  polynomial_rings_mem_lem_312 : ∀ i, ArtinGaloisNs846 E (e i)
  supp_coeff_eq_lem_2 : ∀ i, ArtinGaloisNs846 E (f i)
  polynomial_rings_eq_lem_2330 : ∀ i, S val_lt_lem_128 (e i) = c i • f i
  he : ∀ i j, B L (B L (e j) (f j)) (e i) = (A i j : ℂ) • e i
  coreArithmeticDef_570 : ∀ i j, i ≠ j → B L (e i) (f j) = 0
variable (L E e f) in
def SchemesCurvesStruct258 : Prop := ∀ σ : LinearRecurrenceNs94, CoreArithmeticNs226 E σ (.refl ℂ) ∨ ∀ i j, B L (S σ (e i)) (e j) = 0 ∧ B L (S σ (e i)) (f j) = 0
namespace CoreArithmeticNs1322
variable (t : CoreArithmeticNs1322 L E A e f c) (i j : Fin r)
include t
theorem coeff_eq_lem_2 : c i ≠ 0 := left_ne_zero_of_smul (t.polynomial_rings_eq_lem_2330 i ▸ artin_galois_exists_lem_728 (t.e0 i))
theorem linear_recurrence_eq_lem_96 : f i ≠ 0 := right_ne_zero_of_smul (t.polynomial_rings_eq_lem_2330 i ▸ artin_galois_exists_lem_728 (t.e0 i))
theorem artinGaloisDef_18 : B L (B L (e i) (f i)) (e i) = (2 : ℂ) • e i := by rw [t.he, t.two]; simp
theorem tensorLiouvilleDef_12 : B L (e i) (f i) ≠ 0 := fun z => smul_ne_zero two_ne_zero (t.e0 i) ((t.artinGaloisDef_18 i).symm.trans (by rw [z]; simp))
theorem sumDef : star (c i) = c i := by
  have a : star (c i) • S val_lt_lem_128 (f i) = e i := by rw [← poly_ideal_mem_lem_2, ← artin_galois_eq_lem_8172, ← t.polynomial_rings_eq_lem_2330, artin_galois_eq_lem_6038]
  have b : star (c i) • S val_lt_lem_128 (B L (e i) (f i)) = -c i • B L (e i) (f i) := by
    rw [matrix_eq_lem_1498, ← map_smul, a, t.polynomial_rings_eq_lem_2330, map_smul, LinearMap.smul_apply, det_sum_eq_of_matrix_lem, smul_neg, neg_smul]
  have d := congrArg (fun v => star (c i) • B L (e i) (S val_lt_lem_128 v)) (t.artinGaloisDef_18 i)
  have k := IsDerivExistsPred14 (L := L) (B L (e i) (f i)) (e i) (f i)
  rw [deriv_mem_lem_10, t.artinGaloisDef_18, map_smul, LinearMap.smul_apply] at k
  beta_reduce at d
  rw [matrix_eq_lem_1498, ← map_smul, ← LinearMap.smul_apply, ← map_smul, b, artin_galois_eq_lem_8172, t.polynomial_rings_eq_lem_2330, map_ofNat] at d
  simp only [map_smul, LinearMap.smul_apply] at d
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (t.coeff_eq_lem_2 i)) (smul_left_injective ℂ (t.tensorLiouvilleDef_12 i) (by
    beta_reduce; linear_combination (norm := module) (c i * c i) • k - d))
theorem sf : S val_lt_lem_128 (f i) = (c i)⁻¹ • e i := by
  rw [eq_inv_smul_iff₀ (t.coeff_eq_lem_2 i), ← t.sumDef, ← poly_ideal_mem_lem_2, ← artin_galois_eq_lem_8172, ← t.polynomial_rings_eq_lem_2330, artin_galois_eq_lem_6038]
theorem mvpolyPolyDef_12 : S val_lt_lem_128 (B L (e i) (f i)) = -B L (e i) (f i) := by
  rw [matrix_eq_lem_1498, t.polynomial_rings_eq_lem_2330, t.sf, map_smul, map_smul, LinearMap.smul_apply, inv_smul_smul₀ (t.coeff_eq_lem_2 i), det_sum_eq_of_matrix_lem]
theorem coreArithmeticDef_20 : B L (B L (e j) (f j)) (f i) = -(A i j : ℂ) • f i := by
  have d := congrArg (S val_lt_lem_128) (t.he i j)
  rw [matrix_eq_lem_1498, t.mvpolyPolyDef_12, artin_galois_eq_lem_8172, t.polynomial_rings_eq_lem_2330, map_intCast, map_smul, map_neg, LinearMap.neg_apply, smul_comm] at d
  rw [neg_smul, ← smul_right_injective _ (t.coeff_eq_lem_2 i) d, neg_neg]
theorem complexAnalyticDef_2 : B L (B L (e i) (f i)) (B L (e j) (f j)) = 0 := by rw [IsDerivExistsPred14, t.he, t.coreArithmeticDef_20]; simp
theorem IsSumEqPred54 (cm : CombinatoricsGraphNs366 E) : c i ∈ E := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 (t.linear_recurrence_eq_lem_96 i)
  rw [(eq_div_iff a).2 (congrFun (t.polynomial_rings_eq_lem_2330 i) k).symm]
  exact div_mem (submodule_mem_lem_62 cm (t.polynomial_rings_mem_lem_312 i k)) (t.supp_coeff_eq_lem_2 i k)
theorem PolynomialRingsNs90 (σ : LinearRecurrenceNs94) : S σ (f i) = (σ (c i))⁻¹ • S (val_lt_lem_128.trans σ) (e i) := by
  rw [← artin_galois_eq_lem_6302, t.polynomial_rings_eq_lem_2330, artin_galois_eq_lem_8172, inv_smul_smul₀ ((map_ne_zero σ).2 (t.coeff_eq_lem_2 i))]
theorem submodule_mem_lem_180 (a : x ∈ CoreArithmeticNs2152 L e f) : S val_lt_lem_128 x ∈ CoreArithmeticNs2152 L e f := submodule_mem_lem_256 matrix_linear_mem_lem_2038 (fun i =>
  ⟨by rw [t.polynomial_rings_eq_lem_2330]; exact Submodule.smul_mem _ _ (submodule_le_lem_174 i), by rw [t.sf]; exact Submodule.smul_mem _ _ (submodule_mem_lem_332 i)⟩) a
theorem artin_galois_mem_lem_938 (cm : CombinatoricsGraphNs366 E) (p : CoreArithmeticNs226 E σ (.refl ℂ)) (a : x ∈ CoreArithmeticNs2152 L e f) : S σ x ∈ CoreArithmeticNs2152 L e f := by
  have : ∀ v ∈ CoreArithmeticNs2152 L e f, ArtinGaloisNs846 E v → S σ v ∈ CoreArithmeticNs2152 L e f := fun v a b => (CoreArithmeticNs226.IsCoreArithmeticEqPred2 cm p.symm).elim
    (fun k => by rw [b.congr k]; exact a) fun k => by rw [b.conj k]; exact t.submodule_mem_lem_180 a
  exact submodule_mem_lem_256 matrix_linear_mem_lem_2038 (fun i => ⟨this _ (submodule_mem_lem_332 i) (t.polynomial_rings_mem_lem_312 i), this _ (submodule_le_lem_174 i) (t.supp_coeff_eq_lem_2 i)⟩) a
theorem polynomialRingsDef_124 (F : SchemesCurvesStruct258 L E e f) (p : ¬ CoreArithmeticNs226 E σ ρ) (a : x ∈ CoreArithmeticNs2152 L e f) (b : y ∈ CoreArithmeticNs2152 L e f) : B L (S σ x) (S ρ y) = 0 := by
  have k : ∀ τ : LinearRecurrenceNs94, CoreArithmeticNs226 E τ (σ.trans ρ.symm) → ∀ i, S τ (e i) ∈ mvpoly_poly_eq_lem_4 L (CoreArithmeticNs2152 L e f) ⊥ := fun τ q i =>
    matrix_linear_exists_lem_546 matrix_linear_iff_lem_1272 ((F τ).resolve_left (fun s => p fun u v w =>
      ρ.symm_apply_eq.1 ((q u v w).symm.trans (s u v w))) i)
  have := submodule_iff_lem_90.1 (submodule_mem_lem_256 (σ := σ.trans ρ.symm) (abs_mem_lem_152 bot_le) (fun i => ⟨k _ (fun _ _ _ => rfl) i, by
    rw [t.PolynomialRingsNs90]; exact Submodule.smul_mem _ _ (k _ (fun u _ w => (congrArg (σ.trans ρ.symm) w :)) i)⟩) a) y b
  rw [← artin_galois_eq_lem_2548 ρ (S σ x), ← matrix_eq_lem_1498, artin_galois_eq_lem_6302, show B L _ y = 0 from this, map_zero]
theorem mk' (cm : CombinatoricsGraphNs366 E) (matrix_linear_le_lem_378 : CombinatoricsGraphAlgNs A ∧ 0 < r) (F : SchemesCurvesStruct258 L E e f) {J : IsPolynomialRingsEqPred490 n ℝ} {μ : LinearRecurrenceNs94 → Fin r → ℤ}
    (h : ∀ σ i, B L (mvpoly_poly_eq_lem_10 J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ CoreArithmeticNs2152 L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : MatrixLinearNs946 L J E A ⊤, P.Full ∧ P.μ = μ := by
  have submoduleDef_184 : ∀ x, x ∈ core_arithmetic_le_lem (⊤ : MatrixLinearNs1520 n) := fun x => convex_measure_iff_lem_52.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, matrix_linear_le_lem_378, fun i => ⟨t.e0 i, fun k => ⟨t.polynomial_rings_mem_lem_312 i k, t.supp_coeff_eq_lem_2 i k⟩, t.polynomial_rings_eq_lem_2330 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.coreArithmeticDef_570 i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => submoduleDef_184 _, fun _ _ => submoduleDef_184 _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => submodule_mem_lem_256 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.PolynomialRingsNs90]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W abelianHeightsDef_260 complexAnalyticDef_38 σ i j => (F σ).elim
    (fun p => core_arithmetic_prop_lem_1694 abelianHeightsDef_260 complexAnalyticDef_38 (artin_galois_mem_lem_134 (t.artin_galois_mem_lem_938 cm p (submodule_mem_lem_332 i)) (submodule_mem_lem_332 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : CoreArithmeticNs226 E σ (.refl ℂ)
  · rcases CoreArithmeticNs226.IsCoreArithmeticEqPred2 cm p.symm with k | k
    · rw [((t.polynomial_rings_mem_lem_312 i).matrix_linear_le_of_matrix_lem_2 (t.supp_coeff_eq_lem_2 i)).congr k]; exact t.complexAnalyticDef_2 i j
    · rw [((t.polynomial_rings_mem_lem_312 i).matrix_linear_le_of_matrix_lem_2 (t.supp_coeff_eq_lem_2 i)).conj k, show S val_lt_lem_128 (S (.refl ℂ) (B L (e i) (f i))) = _ from t.mvpolyPolyDef_12 i, map_neg, LinearMap.neg_apply, t.complexAnalyticDef_2, neg_zero]
  · exact t.polynomialRingsDef_124 F p (artin_galois_mem_lem_134 (submodule_mem_lem_332 i) (submodule_le_lem_174 i)) (artin_galois_mem_lem_134 (submodule_mem_lem_332 j) (submodule_le_lem_174 j))
end CoreArithmeticNs1322
end

variable {J : IsPolynomialRingsEqPred490 n ℝ} {U : MatrixLinearNs1520 n} (P : MatrixLinearNs946 L J E A U) {σ ρ : LinearRecurrenceNs94}
theorem det_eq_lem_342 : CoreArithmeticNs1322 L E A P.e P.f P.c := ⟨P.matrix_linear_le_lem_378.1.two, fun i => (P.mem i).1, fun i k => ((P.mem i).2.1 k).1,
  fun i k => ((P.mem i).2.1 k).2, fun i => (P.mem i).2.2, fun i j => (P.rel i j).1.trans (Int.cast_smul_eq_zsmul ℂ _ _).symm,
  fun i j => (P.rel i j).2⟩
theorem matrix_linear_eq_lem_5466 (σ : LinearRecurrenceNs94) (i : Fin r) : B L (mvpoly_poly_eq_lem_10 J) (S σ (P.e i)) = (I * P.μ σ i) • S σ (P.e i) := P.matrix_linear_eq_lem_5466 σ i
theorem polynomial_rings_eq_lem_2986 (h : ∀ a ∈ E, ρ a = σ a) : P.μ ρ = P.μ σ := funext fun i => artin_galois_prop_lem_1150
  (by rw [← matrix_linear_eq_lem_5466, ((det_eq_lem_342 P).polynomial_rings_mem_lem_312 i).congr h, matrix_linear_eq_lem_5466]) (artin_galois_exists_lem_728 (σ := ρ) ((det_eq_lem_342 P).e0 i))
theorem artin_galois_eq_lem_8808 (h : ∀ a ∈ E, ρ a = star (σ a)) : P.μ ρ = -P.μ σ := funext fun i => artin_galois_prop_lem_1150
  (by rw [← matrix_linear_eq_lem_5466, ((det_eq_lem_342 P).polynomial_rings_mem_lem_312 i).conj h, artin_galois_ne_zero_lem_696 (matrix_linear_eq_lem_5466 P σ i)]; rfl) (artin_galois_exists_lem_728 (σ := ρ) ((det_eq_lem_342 P).e0 i))
theorem artin_galois_eq_lem_6832 (cm : CombinatoricsGraphNs366 E) (σ : LinearRecurrenceNs94) (i : Fin r) : B L (mvpoly_poly_eq_lem_10 J) (S σ (P.f i)) = -(I * P.μ σ i) • S σ (P.f i) := by
  rw [(det_eq_lem_342 P).PolynomialRingsNs90, map_smul, matrix_linear_eq_lem_5466, artin_galois_eq_lem_8808 P (σ := σ) fun a m => (cm.2.2 σ a m).2, smul_comm]; simp
theorem gen {W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (s : Lie.Sub L W) (h : ∀ σ i, S σ (P.e i) ∈ W) : core_arithmetic_le_lem U ≤ W := P.gen.2 ⟨s, h⟩
theorem submodule_le_lem_98 : CoreArithmeticNs2152 L P.e P.f ≤ core_arithmetic_le_lem U := core_arithmetic_prop_lem_1694 P.gen.1.1 fun i => ⟨P.gen.1.2 (.refl ℂ) i,
  show S (.refl ℂ) _ ∈ _ from (det_eq_lem_342 P).PolynomialRingsNs90 i _ ▸ Submodule.smul_mem _ _ (P.gen.1.2 _ i)⟩
theorem polyIdealPrimeDef {x y : IsPolynomialRingsEqPred490 n ℂ} (a : x ∈ core_arithmetic_le_lem U) (b : y ∈ CoreArithmeticNs2152 L P.e P.f) : B L x y ∈ CoreArithmeticNs2152 L P.e P.f := by
  have k : ∀ σ i j, B L (S σ (P.e i)) (P.e j) ∈ CoreArithmeticNs2152 L P.e P.f := P.polyIdealPrimeDef _ matrix_linear_mem_lem_2038 fun i => ⟨submodule_mem_lem_332 i, submodule_le_lem_174 i⟩
  refine submodule_iff_lem_90.1 (gen P (abs_mem_lem_152 le_rfl) (fun σ i => matrix_linear_exists_lem_546 matrix_linear_mem_lem_2038 fun j => ⟨k σ i j, ?_⟩) a) y b
  have := (det_eq_lem_342 P).submodule_mem_lem_180 (k (σ.trans val_lt_lem_128) i j)
  rwa [matrix_eq_lem_1498, ← artin_galois_eq_lem_6302 val_lt_lem_128 σ, artin_galois_eq_lem_6038, (det_eq_lem_342 P).polynomial_rings_eq_lem_2330, map_smul, Submodule.smul_mem_iff _ ((det_eq_lem_342 P).coeff_eq_lem_2 j)] at this

end PureShimura.LT.A
