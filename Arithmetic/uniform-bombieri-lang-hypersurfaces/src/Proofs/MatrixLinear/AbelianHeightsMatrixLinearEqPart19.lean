module
public import Proofs.MatrixLinear.MatrixLinearNs88SubmoduleAbsMem
public import Proofs.MatrixLinear.MatrixLinearNs8CardSumLt
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Arithmetic2.MatrixLinearNs88 TensorProduct

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {S : Type} [CommRing S] [Algebra B S] {G : MvPolynomial ι B}
    {n : ℕ} (hG : G.IsHomogeneous n) (r : S) (x : ι → S) :
    aeval (fun a => r * x a) G = r ^ n * aeval x G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, hG.degree_eq_sum_deg_support hd]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

def mvpolyPolyDef_1100 (y : ι → K) (c a : ι) : artin_galois_eq_lem_7100 B y c := ⟨y a / y c, submodule_abs_mem_lem_46 y a c⟩

theorem matrix_linear_prop_of_mvpoly_poly_lem_74 {y : ι → K} (c : ι) {G : MvPolynomial ι B} {n : ℕ} (hG : G.IsHomogeneous n) :
    ((aeval (mvpolyPolyDef_1100 (B := B) y c) G : artin_galois_eq_lem_7100 B y c) : K) = (y c)⁻¹ ^ n * aeval y G := by
  have h := MvPolynomial.comp_aeval_apply (f := mvpolyPolyDef_1100 (B := B) y c) (artin_galois_eq_lem_7100 B y c).val G
  simp only [Subalgebra.coe_val] at h
  rw [h, ← matrix_linear_eq_of_mvpoly_poly_lem_186 hG]
  congr 2
  funext a
  simp [mvpolyPolyDef_1100, div_eq_inv_mul]

def mvpolyPolyDef_538 (y : ι → K) (c : ι) : MvPolynomial ι B →ₐ[B] LaurentPolynomial (artin_galois_eq_lem_7100 B y c) :=
  aeval fun a => LaurentPolynomial.C (mvpolyPolyDef_1100 y c a) * LaurentPolynomial.T 1

theorem poly_eq_of_mvpoly_lem_52 {y : ι → K} (c : ι) {G : MvPolynomial ι B} {n : ℕ} (hG : G.IsHomogeneous n) :
    mvpolyPolyDef_538 y c G = LaurentPolynomial.T n * LaurentPolynomial.C (aeval (mvpolyPolyDef_1100 (B := B) y c) G) := by
  have h : (fun a => LaurentPolynomial.C (mvpolyPolyDef_1100 (B := B) y c a) * LaurentPolynomial.T 1) =
      fun a => LaurentPolynomial.T 1 * algebraMap (artin_galois_eq_lem_7100 B y c) (LaurentPolynomial (artin_galois_eq_lem_7100 B y c))
        (mvpolyPolyDef_1100 y c a) := by
    funext a
    rw [mul_comm, LaurentPolynomial.C_eq_algebraMap]
  rw [mvpolyPolyDef_538, h, matrix_linear_eq_of_mvpoly_poly_lem_186 hG, LaurentPolynomial.T_pow, mul_one,
    show (fun a => algebraMap (artin_galois_eq_lem_7100 B y c) (LaurentPolynomial (artin_galois_eq_lem_7100 B y c)) (mvpolyPolyDef_1100 y c a)) =
      algebraMap (artin_galois_eq_lem_7100 B y c) (LaurentPolynomial (artin_galois_eq_lem_7100 B y c)) ∘ mvpolyPolyDef_1100 y c from rfl,
    aeval_algebraMap_apply, LaurentPolynomial.C_eq_algebraMap]

theorem matrix_linear_prop_of_mvpoly_poly_lem_384 {y : ι → K} (hg : IsMvpolyPolyIdealEqZeroPred10 B y) (c : ι) {G : MvPolynomial ι B}
    (hG : G ∈ RingHom.ker (aeval (R := B) y)) : mvpolyPolyDef_538 y c G = 0 := by
  rw [RingHom.mem_ker] at hG
  rw [← sum_homogeneousComponent G, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [poly_eq_of_mvpoly_lem_52 c (homogeneousComponent_isHomogeneous n G)]
  have h0 : aeval (mvpolyPolyDef_1100 (B := B) y c) (homogeneousComponent n G) = 0 := by
    apply Subtype.ext
    rw [matrix_linear_prop_of_mvpoly_poly_lem_74 c (homogeneousComponent_isHomogeneous n G), hg G hG n, mul_zero]
    rfl
  rw [h0, map_zero, mul_zero]

theorem poly_eq_of_mvpoly_lem_54 {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) (G : MvPolynomial ι B) :
    LaurentPolynomial.eval₂ (artin_galois_eq_lem_7100 B y c).val.toRingHom (Units.mk0 (y c) (hy c)) (mvpolyPolyDef_538 y c G) = aeval y G := by
  have h : (LaurentPolynomial.eval₂ (artin_galois_eq_lem_7100 B y c).val.toRingHom (Units.mk0 (y c) (hy c))).comp
      (mvpolyPolyDef_538 y c).toRingHom = (aeval (R := B) y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) fun a => ?_
    · simp [mvpolyPolyDef_538, LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvpolyPolyDef_538,
        aeval_X, LaurentPolynomial.eval₂_C_mul_T, zpow_one, Units.val_mk0]
      simp [mvpolyPolyDef_1100, div_mul_cancel₀ _ (hy c)]
  exact congrArg (fun f => f G) h

def mvpolyPolyDef_986 {y : ι → K} (hg : IsMvpolyPolyIdealEqZeroPred10 B y) (c : ι) :
    MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y) →ₐ[B] LaurentPolynomial (artin_galois_eq_lem_7100 B y c) :=
  Ideal.Quotient.liftₐ _ (mvpolyPolyDef_538 y c) fun _ hG => matrix_linear_prop_of_mvpoly_poly_lem_384 hg c hG

theorem ideal_eq_of_mvpoly_poly_lem_48 {y : ι → K} (hg : IsMvpolyPolyIdealEqZeroPred10 B y) (c : ι) (G : MvPolynomial ι B) :
    mvpolyPolyDef_986 hg c (Ideal.Quotient.mk _ G) = mvpolyPolyDef_538 y c G := rfl

theorem inj_prop_lem_28 {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : IsMvpolyPolyIdealEqZeroPred10 B y) (c : ι) :
    Function.Injective (mvpolyPolyDef_986 hg c) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [ideal_eq_of_mvpoly_poly_lem_48] at ha
  rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, ← poly_eq_of_mvpoly_lem_54 hy c, ha, map_zero]

theorem matrix_linear_prop_lem_2084 {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : IsMvpolyPolyIdealEqZeroPred10 B y) (c : ι) :
    letI := (mvpolyPolyDef_986 hg c).toRingHom.toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c))
      (LaurentPolynomial (artin_galois_eq_lem_7100 B y c)) := by
  let := (mvpolyPolyDef_986 hg c).toRingHom.toAlgebra
  have hX : algebraMap _ (LaurentPolynomial (artin_galois_eq_lem_7100 B y c)) (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)) =
      LaurentPolynomial.T 1 := by
    change mvpolyPolyDef_538 y c (X c) = _
    have h1 : mvpolyPolyDef_1100 (B := B) y c c = 1 := Subtype.ext (div_self (hy c))
    rw [mvpolyPolyDef_538, aeval_X, h1, map_one, one_mul]
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · rintro ⟨_, k, rfl⟩
    rw [map_pow, hX]
    exact (LaurentPolynomial.isUnit_T 1).pow k
  · induction z using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨⟨a, s⟩, hs⟩ := hp
      obtain ⟨⟨a', s'⟩, hs'⟩ := hq
      refine ⟨⟨a * s' + a' * s, s * s'⟩, ?_⟩
      simp only [Submonoid.coe_mul, map_mul, map_add] at hs hs' ⊢
      rw [← hs, ← hs']
      ring
    | C_mul_T n t =>
      obtain ⟨N, hN⟩ := matrix_linear_le_lem_2384 hy t.2
      obtain ⟨G, hG, h_le_hyp_1668⟩ := coeff_deg_iff_of_mvpoly_poly_lem.1 (hN (N + n.toNat) (by omega))
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, ((N + n.toNat : ℕ) - n).toNat, rfl⟩⟩, ?_⟩
      change _ * algebraMap _ _ (_ ^ _) = mvpolyPolyDef_538 y c G
      rw [map_pow, hX, LaurentPolynomial.T_pow, mul_one, poly_eq_of_mvpoly_lem_52 c hG]
      have ht : aeval (mvpolyPolyDef_1100 (B := B) y c) G = t := by
        apply Subtype.ext
        rw [matrix_linear_prop_of_mvpoly_poly_lem_74 c hG, h_le_hyp_1668, mul_comm, mul_assoc, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero _ (hy c)), mul_one]
      rw [ht, mul_assoc, ← LaurentPolynomial.T_add, mul_comm]
      congr 2
      omega
  · rw [inj_prop_lem_28 hy hg c hab]

theorem ideal_prop_lem_74 {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : IsMvpolyPolyIdealEqZeroPred10 B y) (c : ι)
    (hs : Algebra.Smooth B (artin_galois_eq_lem_7100 B y c)) :
    Module.Flat B (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c))) := by
  classical
  let := (mvpolyPolyDef_986 hg c).toRingHom.toAlgebra
  have := matrix_linear_prop_lem_2084 hy hg c
  have : IsScalarTower B (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y))
      (LaurentPolynomial (artin_galois_eq_lem_7100 B y c)) :=
    IsScalarTower.of_algebraMap_eq fun r => ((mvpolyPolyDef_986 hg c).commutes r).symm
  have : Module.Flat B (LaurentPolynomial (artin_galois_eq_lem_7100 B y c)) :=
    Module.Flat.of_linearEquiv ((AddMonoidAlgebra.coeffLinearEquiv B).trans (finsuppLequivDFinsupp B))
  exact Module.Flat.of_linearEquiv ((IsLocalization.algEquiv
    (Submonoid.powers (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)))
    (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)))
    (LaurentPolynomial (artin_galois_eq_lem_7100 B y c))).restrictScalars B).toLinearEquiv


theorem MatrixLinearStruct312 (h : MatrixLinearNs8.MvpolyPolyIdealStruct190) [IsNoetherianRing B] [Fintype ι] [LinearOrder ι]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : IsMvpolyPolyIdealEqZeroPred10 B y) (hs : ∀ c, Algebra.Smooth B (artin_galois_eq_lem_7100 B y c)) :
    ∃ n₀ : ℕ, ∀ (B' : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ ≤ m →
      MatrixLinearNs8.WittSubspaceVanishingNs2 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B'))
      (MatrixLinearNs8.mvpolyPolySubmoduleDef_4 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B')) q m := by
  obtain ⟨n₀, hn₀⟩ := h B ι (RingHom.ker (aeval (R := B) y))
    (fun G hG m => by
      rw [RingHom.mem_ker] at hG ⊢
      exact hg G hG m)
    fun c => ideal_prop_lem_74 hy hg c (hs c)
  exact ⟨n₀, fun B' _ _ q m hm => hn₀ B' Unit q m hm⟩

abbrev IsSubmoduleLePred10 (y : ι → K) : Submodule B K := LinearMap.range (aeval (R := B) y).toLinearMap

theorem matrix_linear_le_lem_2390 (y : ι → K) (m : ℕ) : abs_exists_lem_108 B y m ≤ IsSubmoduleLePred10 (B := B) y := by
  intro s hs
  obtain ⟨G, -, rfl⟩ := coeff_deg_iff_of_mvpoly_poly_lem.1 hs
  exact ⟨G, rfl⟩

theorem matrix_linear_mem_of_mvpoly_poly_lem_2 {y : ι → K} (I : Ideal B) {H : MvPolynomial ι B} {m : ℕ}
    (hH : H.IsHomogeneous m) (hI : ∀ d, H.coeff d ∈ I) : aeval y H ∈ I • abs_exists_lem_108 B y m := by
  classical
  rw [H.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have h : monomial d (H.coeff d) = H.coeff d • monomial d (1 : B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul]
  refine Submodule.smul_mem_smul (hI d) (coeff_deg_iff_of_mvpoly_poly_lem.2 ⟨_, isHomogeneous_monomial _ ?_, rfl⟩)
  rw [Finsupp.degree_eq_weight_one]
  exact hH (mem_support_iff.mp hd)

theorem matrix_linear_prop_of_ideal_lem_56 {y : ι → K} (I : Ideal B) {v : K}
    (core_arithmetic_eq_lem_15176 : v ∈ I • IsSubmoduleLePred10 (B := B) y) : ∃ H : MvPolynomial ι B, (∀ d, H.coeff d ∈ I) ∧ aeval y H = v := by
  refine Submodule.smul_induction_on core_arithmetic_eq_lem_15176 (fun r hr s hs => ?_) (fun x z hx hz => ?_)
  · obtain ⟨H, rfl⟩ := hs
    refine ⟨C r * H, fun d => ?_, ?_⟩
    · rw [coeff_C_mul]
      exact I.mul_mem_right _ hr
    · rw [map_mul, aeval_C, Algebra.smul_def]
      rfl
  · obtain ⟨H, hH, rfl⟩ := hx
    obtain ⟨H', h_lt_hyp_1960, rfl⟩ := hz
    exact ⟨H + H', fun d => by simpa using I.add_mem (hH d) (h_lt_hyp_1960 d), map_add _ _ _⟩

theorem matrix_linear_prop_of_mvpoly_poly_lem_148 {y : ι → K} (hg : IsMvpolyPolyIdealEqZeroPred10 B y) (I : Ideal B)
    {G : MvPolynomial ι B} {m : ℕ} (hG : G.IsHomogeneous m) (core_arithmetic_eq_lem_15176 : aeval y G ∈ I • IsSubmoduleLePred10 (B := B) y) :
    aeval y G ∈ I • abs_exists_lem_108 B y m := by
  classical
  obtain ⟨H, hH, hHG⟩ := matrix_linear_prop_of_ideal_lem_56 I core_arithmetic_eq_lem_15176
  have h0 := hg (G - H) (by rw [map_sub, hHG, sub_self]) m
  rw [map_sub, homogeneousComponent_eq_self hG, map_sub, sub_eq_zero] at h0
  rw [h0]
  refine matrix_linear_mem_of_mvpoly_poly_lem_2 I (homogeneousComponent_isHomogeneous m H) fun d => ?_
  rw [coeff_homogeneousComponent]
  split_ifs
  · exact hH d
  · exact I.zero_mem

theorem matrix_linear_mem_of_ideal_lem_14 {y : ι → K} (I : Ideal B) {m n : ℕ} {s w : K} (hs : s ∈ abs_exists_lem_108 B y n)
    (hw : w ∈ I • abs_exists_lem_108 B y m) : s * w ∈ I • abs_exists_lem_108 B y (n + m) := by
  refine Submodule.smul_induction_on hw (fun r hr u hu => ?_) (fun x z hx hz => ?_)
  · rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr (matrix_linear_mem_lem_2338 hs hu)
  · rw [mul_add]
    exact add_mem hx hz

theorem submodule_mem_of_ideal_lem_2 {y : ι → K} (I : Ideal B) {n : ℕ} {w : K} (hw : w ∈ I • abs_exists_lem_108 B y n) (c : ι) :
    w / y c ^ n ∈ I • (artin_galois_eq_lem_7100 B y c).toSubmodule := by
  refine Submodule.smul_induction_on hw (fun r hr u hu => ?_) (fun x z hx hz => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (matrix_linear_mem_lem_1736 hu c)
  · rw [add_div]
    exact add_mem hx hz

section h_step_hyp_11318

variable (y : ι → K) (I : Ideal B)

def mvpolyPolyDef_934 : MvPolynomial ι B →ₗ[B]
    (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)) ⊗[B] (Unit →₀ B ⧸ I) :=
  (TensorProduct.mk B _ (Unit →₀ B ⧸ I)).flip (Finsupp.single () 1) ∘ₗ
    (Ideal.Quotient.mkₐ B (RingHom.ker (aeval (R := B) y))).toLinearMap

theorem ideal_eq_of_mvpoly_poly_lem_60 (G : MvPolynomial ι B) :
    mvpolyPolyDef_934 y I G = Ideal.Quotient.mk _ G ⊗ₜ Finsupp.single () 1 := rfl

theorem matrix_linear_eq_of_mvpoly_poly_lem_422 (c : ι) (G : MvPolynomial ι B) :
    MatrixLinearNs8.mvpolyPolyMvpolyDef_116 _ _ c (mvpolyPolyDef_934 y I G) = mvpolyPolyDef_934 y I (X c * G) := by
  simp [MatrixLinearNs8.mvpolyPolyMvpolyDef_116, ideal_eq_of_mvpoly_poly_lem_60]

theorem matrix_linear_eq_of_mvpoly_poly_lem_356 (c : ι) (k : ℕ) (G : MvPolynomial ι B) :
    (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 _ _ c ^ k) (mvpolyPolyDef_934 y I G) = mvpolyPolyDef_934 y I (X c ^ k * G) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, matrix_linear_eq_of_mvpoly_poly_lem_422, ih, pow_succ, mul_assoc]

theorem matrix_linear_eq_of_mvpoly_poly_lem_574 (l : List ι) (G : MvPolynomial ι B) :
    (l.map (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 _ _)).prod (mvpolyPolyDef_934 y I G) = mvpolyPolyDef_934 y I ((l.map X).prod * G) := by
  induction l generalizing G with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, matrix_linear_eq_of_mvpoly_poly_lem_422,
      List.map_cons, List.prod_cons, mul_assoc]

theorem prod_mem_of_mvpoly_poly_lem_22 [LinearOrder ι] (J : Finset ι) (G : MvPolynomial ι B) :
    MatrixLinearNs8.IsSubmoduleLePred14 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 _ _) J (mvpolyPolyDef_934 y I G) =
      mvpolyPolyDef_934 y I ((∏ j ∈ J, X j) * G) := by
  have matrix_eq_zero_lem_168 : ((J.sort (· ≤ ·)).map X).prod = ∏ j ∈ J, (X j : MvPolynomial ι B) :=
    ((Finset.sort_perm_toList J _).map X).prod_eq.trans (Finset.prod_map_toList J X)
  rw [MatrixLinearNs8.IsSubmoduleLePred14, matrix_linear_eq_of_mvpoly_poly_lem_574, matrix_eq_zero_lem_168]

theorem prod_mem_of_mvpoly_poly_lem_6 [LinearOrder ι] (J : Finset ι) (k : ℕ) (G : MvPolynomial ι B) :
    (MatrixLinearNs8.IsSubmoduleLePred14 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 _ _) J ^ k) (mvpolyPolyDef_934 y I G) =
      mvpolyPolyDef_934 y I ((∏ j ∈ J, X j) ^ k * G) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, prod_mem_of_mvpoly_poly_lem_22, ih, pow_succ, mul_assoc]

theorem matrix_linear_iff_of_mvpoly_poly_lem_18 (G : MvPolynomial ι B) :
    mvpolyPolyDef_934 y I G = 0 ↔ aeval y G ∈ I • IsSubmoduleLePred10 (B := B) y := by
  let A := MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)
  let u : (Unit →₀ B ⧸ I) ≃ₗ[B] B ⧸ I :=
    LinearEquiv.ofLinearMap (Finsupp.lapply ()) (Finsupp.lsingle ()) (by ext; simp) (by ext; simp)
  let e := (LinearEquiv.lTensor A u).trans (tensorQuotEquivQuotSMul A I)
  have he : e (mvpolyPolyDef_934 y I G) = Submodule.Quotient.mk (Ideal.Quotient.mk _ G) := by
    have h1 : u (Finsupp.single () 1) = Ideal.Quotient.mk I 1 := by simp [u]
    rw [LinearEquiv.trans_apply, ideal_eq_of_mvpoly_poly_lem_60, LinearEquiv.lTensor_tmul, h1, tensorQuotEquivQuotSMul_tmul_mk,
      one_smul]
  let κ := (Ideal.kerLiftAlg (aeval (R := B) y)).toLinearMap
  have hr : LinearMap.range κ = IsSubmoduleLePred10 (B := B) y := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, rfl⟩
    · rintro _ ⟨G, rfl⟩
      exact ⟨Ideal.Quotient.mk _ G, rfl⟩
  rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, ← hr, LinearMap.range_eq_map,
    ← Submodule.map_smul'']
  constructor
  · intro h
    exact Submodule.mem_map_of_mem h
  · rintro ⟨a, ha, hae⟩
    have h2 : Ideal.kerLiftAlg (aeval (R := B) y) a = Ideal.kerLiftAlg (aeval (R := B) y) (Ideal.Quotient.mk _ G) := by
      rw [Ideal.kerLiftAlg_mk]
      exact hae
    rwa [Ideal.kerLiftAlg_injective _ h2] at ha

theorem matrix_linear_mem_of_mvpoly_poly_lem_58 {G : MvPolynomial ι B} {m : ℕ} (hG : G.IsHomogeneous m) :
    mvpolyPolyDef_934 y I G ∈ MatrixLinearNs8.mvpolyPolySubmoduleDef_4 _ _ m :=
  ⟨⟨G, hG⟩ ⊗ₜ Finsupp.single () 1, rfl⟩

theorem matrix_linear_prop_lem_1212 {m : ℕ} {z : _}
    (hz : z ∈ MatrixLinearNs8.mvpolyPolySubmoduleDef_4 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I) m) :
    ∃ G : MvPolynomial ι B, G.IsHomogeneous m ∧ mvpolyPolyDef_934 y I G = z := by
  obtain ⟨w, rfl⟩ := hz
  induction w using TensorProduct.inductionOn with
  | tmul g p =>
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (p ())
    have hp : p = r • Finsupp.single () 1 := by
      ext
      simp [← hr, Algebra.smul_def]
    refine ⟨r • (g : MvPolynomial ι B), (homogeneousSubmodule ι B m).smul_mem r g.2, ?_⟩
    rw [hp, LinearMap.rTensor_tmul, tmul_smul, map_smul]
    rfl
  | add x z hx hz =>
    obtain ⟨G, hG, h_ne_zero_hyp_1812⟩ := hx
    obtain ⟨G', hG', h_step_hyp_8710⟩ := hz
    exact ⟨G + G', hG.add hG', by rw [map_add, h_ne_zero_hyp_1812, h_step_hyp_8710, map_add]⟩

end h_step_hyp_11318

theorem matrix_linear_prop_of_ideal_lem_50 [Fintype ι] [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hg : IsMvpolyPolyIdealEqZeroPred10 B y) (I : Ideal B) {m : ℕ}
    (h : MatrixLinearNs8.WittSubspaceVanishingNs2 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I))
      (MatrixLinearNs8.mvpolyPolySubmoduleDef_4 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I)) 0 m) : IsIdealSubmoduleIdealMemPred B y I m := by
  intro b hb hc
  obtain ⟨G, hG, rfl⟩ := coeff_deg_iff_of_mvpoly_poly_lem.1 hb
  obtain ⟨N', b', -, hb'⟩ := h 0 (fun _ => mvpolyPolyDef_934 y I G)
    (fun J _ => by simpa using matrix_linear_mem_of_mvpoly_poly_lem_58 y I hG) fun J matrix_eq_zero_lem_168 => by
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 matrix_eq_zero_lem_168
      obtain ⟨N, hN⟩ := matrix_linear_le_of_ideal_submodule_lem hy I (hc j)
      refine ⟨N, ?_⟩
      simp only [MatrixLinearNs8.IsCardSumLtPred2, Finset.sum_singleton, Finset.filter_singleton, lt_irrefl, ite_false,
        Finset.card_empty, pow_zero, one_smul, Module.End.one_apply]
      rw [prod_mem_of_mvpoly_poly_lem_6, matrix_linear_iff_of_mvpoly_poly_lem_18, Finset.prod_singleton, map_mul, map_pow, aeval_X]
      have h1 := hN (m + N) (by omega)
      rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (hy j)), mul_comm] at h1
      exact Submodule.smul_mono le_rfl (matrix_linear_le_lem_2390 y _) h1
  have h0 := hb' ∅ Finset.card_empty
  simp only [MatrixLinearNs8.IsCardSumLtPred2, Finset.sum_empty] at h0
  rw [prod_mem_of_mvpoly_poly_lem_6, Finset.prod_empty, one_pow, one_mul, matrix_linear_iff_of_mvpoly_poly_lem_18] at h0
  exact matrix_linear_prop_of_mvpoly_poly_lem_148 hg I hG h0

theorem matrix_linear_exists_of_ideal_submodule_lem_2 {y : ι → K} (hy : ∀ a, y a ≠ 0) (I : Ideal B) {m N : ℕ} {t : ι → K}
    (h_eq_hyp_1154 : ∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c').toSubmodule)
    (a a' : ι) :
    ∃ N', (y a * y a') ^ N' * (y a ^ N * (t a' * y a' ^ (m + N)) - y a' ^ N * (t a * y a ^ (m + N))) ∈
      I • IsSubmoduleLePred10 (B := B) y := by
  obtain ⟨N₁, h₁⟩ := submodule_mem_of_ideal_lem_16 hy I (h_eq_hyp_1154 a a')
  obtain ⟨N₂, h₂⟩ := matrix_linear_le_of_ideal_submodule_lem hy I h₁
  refine ⟨N₁ + N₂, ?_⟩
  have h₃ := Submodule.neg_mem _
    (matrix_linear_mem_of_ideal_lem_14 I (submodule_mem_lem_34 y a' (N₂ + N)) (h₂ (N₁ + m + N₁ + N₂ + N) (by omega)))
  convert Submodule.smul_mono le_rfl (matrix_linear_le_lem_2390 y _) h₃ using 1
  have := hy a
  have := hy a'
  rw [div_pow, div_pow]
  field_simp
  ring

theorem matrix_linear_prop_of_mvpoly_poly_lem_180 [LinearOrder ι] {y : ι → K} (I : Ideal B) {N : ℕ} {G : ι → MvPolynomial ι B}
    {z : Finset ι → (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)) ⊗[B] (Unit →₀ B ⧸ I)}
    (hz : ∀ a, z {a} = mvpolyPolyDef_934 y I (G a)) {a a' : ι} (hlt : a < a') :
    MatrixLinearNs8.IsCardSumLtPred2 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 _ _) N z {a, a'} = mvpolyPolyDef_934 y I (X a ^ N * G a' - X a' ^ N * G a) := by
  have e₁ : ({a, a'} : Finset ι).erase a = {a'} := Finset.erase_insert (by simpa using hlt.ne)
  have e₂ : ({a, a'} : Finset ι).erase a' = {a} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (by simpa using hlt.ne')
  rw [MatrixLinearNs8.IsCardSumLtPred2, Finset.sum_pair hlt.ne, e₁, e₂, hz, hz, matrix_linear_eq_of_mvpoly_poly_lem_356,
    matrix_linear_eq_of_mvpoly_poly_lem_356, map_sub]
  simp [Finset.filter_insert, Finset.filter_singleton, hlt, hlt.not_gt, sub_eq_add_neg]

theorem matrix_linear_prop_of_ideal_lem_22 [Fintype ι] [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hg : IsMvpolyPolyIdealEqZeroPred10 B y) (I : Ideal B) {m : ℕ}
    (h : MatrixLinearNs8.WittSubspaceVanishingNs2 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I))
      (MatrixLinearNs8.mvpolyPolySubmoduleDef_4 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I)) 1 m) : IsSubmoduleIdealExistsPred B y I m := by
  classical
  intro t ht h_eq_hyp_1154
  obtain ⟨N, hN⟩ : ∃ N, ∀ c, t c * y c ^ (m + N) ∈ abs_exists_lem_108 B y (m + N) := by
    choose N hN using fun c => matrix_linear_le_lem_2384 hy (ht c)
    exact ⟨∑ c, N c, fun c => hN c _ (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)) (Nat.le_add_left _ _))⟩
  choose G hG h_tendsto_hyp_40 using fun c => coeff_deg_iff_of_mvpoly_poly_lem.1 (hN c)
  let z : Finset ι → _ := fun J => if J.card = 1 then mvpolyPolyDef_934 y I (∑ a ∈ J, G a) else 0
  have hz : ∀ a, z {a} = mvpolyPolyDef_934 y I (G a) := fun a => by simp [z]
  have h_step_hyp_18170 : ∀ a a', a < a' → ∃ N', (MatrixLinearNs8.IsSubmoduleLePred14 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 _ _) {a, a'} ^ N')
      (MatrixLinearNs8.IsCardSumLtPred2 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 _ _) N z {a, a'}) = 0 := by
    intro a a' hlt
    obtain ⟨N', hN'⟩ := matrix_linear_exists_of_ideal_submodule_lem_2 (N := N) hy I h_eq_hyp_1154 a a'
    refine ⟨N', ?_⟩
    rw [matrix_linear_prop_of_mvpoly_poly_lem_180 I hz hlt, prod_mem_of_mvpoly_poly_lem_6, matrix_linear_iff_of_mvpoly_poly_lem_18]
    simpa [Finset.prod_pair hlt.ne, h_tendsto_hyp_40] using hN'
  obtain ⟨N', b', h_step_hyp_48460, hb'⟩ := h N z (fun J matrix_eq_zero_lem_168 => by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 matrix_eq_zero_lem_168
      rw [hz, one_mul]
      exact matrix_linear_mem_of_mvpoly_poly_lem_58 y I (hG a)) fun J matrix_eq_zero_lem_168 => by
    obtain ⟨a, a', coeff_ne_zero_of_val_lem, rfl⟩ := Finset.card_eq_two.1 matrix_eq_zero_lem_168
    rcases coeff_ne_zero_of_val_lem.lt_or_gt with hlt | hlt
    · exact h_step_hyp_18170 a a' hlt
    · rw [Finset.pair_comm]
      exact h_step_hyp_18170 a' a hlt
  obtain ⟨G₀, hG₀, h_step_hyp_45310⟩ := matrix_linear_prop_lem_1212 y I
    (by simpa using h_step_hyp_48460 ∅ (by simp))
  refine ⟨aeval y G₀, coeff_deg_iff_of_mvpoly_poly_lem.2 ⟨G₀, hG₀, rfl⟩, fun c => ?_⟩
  have h₁ := hb' {c} (Finset.card_singleton c)
  rw [hz, prod_mem_of_mvpoly_poly_lem_6, MatrixLinearNs8.IsCardSumLtPred2, Finset.sum_singleton, Finset.erase_singleton, ← h_step_hyp_45310,
    matrix_linear_eq_of_mvpoly_poly_lem_356] at h₁
  simp only [Finset.filter_singleton, lt_irrefl, ite_false, Finset.card_empty, pow_zero, one_smul,
    Finset.prod_singleton] at h₁
  rw [← sub_eq_zero, ← map_sub, matrix_linear_iff_of_mvpoly_poly_lem_18] at h₁
  have hd : (X c ^ N' * G c - X c ^ (N + N') * G₀).IsHomogeneous (m + N + N') := by
    refine IsHomogeneous.sub ?_ ?_
    · convert (isHomogeneous_X_pow c N').mul (hG c) using 1
      ring
    · convert (isHomogeneous_X_pow c (N + N')).mul hG₀ using 1
      ring
  have h₂ := Submodule.neg_mem _ (submodule_mem_of_ideal_lem_2 I (matrix_linear_prop_of_mvpoly_poly_lem_148 hg I hd h₁) c)
  convert h₂ using 1
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, h_tendsto_hyp_40]
  have := hy c
  field_simp
  ring

end Arithmetic2.AbelianHeights
