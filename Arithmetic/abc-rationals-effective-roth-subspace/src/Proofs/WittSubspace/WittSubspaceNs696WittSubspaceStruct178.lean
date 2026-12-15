import Proofs.WittSubspace.WittSubspaceNs696WittMatrix12
import Proofs.WittSubspace.WittSubspaceNs696WittSumMem622
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

abbrev WittSubspaceStruct178 (K : Type) [Field K] (m N : ℕ) : Type := CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1

abbrev WittSubspaceStruct8 (K : Type) [Field K] (m N : ℕ) : Type := CoreArithmeticNs16 (WittSubspaceStruct178 K m N) fun _ : Fin N => m + 1

def wittSubspaceDef_138 (m N : ℕ) : ConvexMeasureNs106 fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

def primeDef_248 (p : ℕ) {ι : Type} {dep : ι → ℕ} (J : CombinatoricsGraphNs4 dep) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) J

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_subspace_eq_lem_756 {ι : Type} {m : ℕ} (a : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    (primeDef_248 p a : ℝ) = deg_ne_lem p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [primeDef_248, deg_ne_lem]
  | add a b ha hb =>
    have h1 : primeDef_248 p (a + b) = primeDef_248 p a + primeDef_248 p b := map_add _ _ _
    have h2 : deg_ne_lem p 1 (a + b) = deg_ne_lem p 1 a + deg_ne_lem p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [primeDef_248, deg_ne_lem, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
        one_mul, val_iff_lem_160]
    push_cast
    field_simp
    ring

theorem witt_teichmuller_eq_lem_12 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (c : B) (J : CombinatoricsGraphNs4 dep) :
    ev K dep (fun l => WittVector.teichmuller p (C c : CoreArithmeticNs16 B dep) * threeSiteGhzOrWittVar p dep B l) (monomial J 1) =
      C (c ^ primeDef_248 p J) * monomial J 1 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [primeDef_248]
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : CoreArithmeticNs16 K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have h : (monomial (a + b) 1 : CoreArithmeticNs16 B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have hw : primeDef_248 p (a + b) = primeDef_248 p a + primeDef_248 p b := map_add _ _ _
    rw [hK, h, map_mul, ha, hb, hw, pow_add, map_mul]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial]
    simp only [map_pow, ideal_eq_lem_354]
    rw [WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, WittSubspaceNs882.witt_coeff_le_lem_6]
    simp only [primeDef_248, Finsupp.weight_single, smul_eq_mul, map_pow]
    ring

theorem witt_sum_eq_of_matrix_lem {N m : ℕ} {S : Type} [CommRing S] [Algebra K S]
    (MatrixLinearNs730 : Matrix (Fin N) (Fin N) (WittVector p K)) (x : ArtinGaloisNs1088 p (Fin N) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (ArtinGaloisNs1088.map (ev K (fun _ : Fin N => m + 1) x : (CoreArithmeticNs16 K fun _ : Fin N => m + 1) →+* S)
          (wittMatrixDef_12 p K m N MatrixLinearNs730) i) =
      WittVector.truncate (m + 1) (∑ j, WittVector.map (algebraMap K S) (MatrixLinearNs730 i j) * x j) := by
  have hC : ∀ c : WittVector p K,
      WittVector.map (ev K (fun _ : Fin N => m + 1) x : (CoreArithmeticNs16 K fun _ : Fin N => m + 1) →+* S)
        (WittVector.map (C : K →+* CoreArithmeticNs16 K fun _ : Fin N => m + 1) c) = WittVector.map (algebraMap K
            S) c := by
    intro c
    ext n
    simp only [WittVector.map_coeff, RingHom.coe_coe]
    exact (ev K (fun _ : Fin N => m + 1) x).commutes _
  simp only [ArtinGaloisNs1088.map, wittMatrixDef_12, map_sum, map_mul, hC]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact witt_eq_lem_228 (K := K) (dep := fun _ : Fin N => m + 1) x j

theorem witt_eq_lem_24 {N m : ℕ} {S : Type} [CommRing S] [Algebra K S] (e : Fin N → ℕ)
    (W : ArtinGaloisNs1088 p (Fin (N + 1)) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (ArtinGaloisNs1088.map (ev K (fun _ : Fin (N + 1) => m + 1) W : (CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1) →+* S)
          (submoduleDef_178 p K m N e) i) =
      WittVector.truncate (m + 1) (W 0 ^ e i * W i.succ) := by
  simp only [ArtinGaloisNs1088.map, submoduleDef_178, map_mul, map_pow]
  congr 1
  · exact congrArg (· ^ e i) (witt_eq_lem_228 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W 0)
  · exact witt_eq_lem_228 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W i.succ

end

theorem witt_subspace_lt_lem_20 : IsWittMatrixDetNeZeroPred18 := by
  intro p _ K _ _ N r₁ m c MatrixLinearNs730 e P σ diff_det_eq_of_matrix_lem_6 he hQ I hI
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  set R := (m + 1) * r₁ with hR
  set k := ⌈σ * (p : ℝ) ^ m⌉₊
  set t : WittSubspaceStruct178 K m N := X (wittSubspaceDef_138 m N) with ht
  set Q : WittSubspaceStruct178 K m N := ev K _ (submoduleDef_178 p K m N e) (ev K _ (wittMatrixDef_12 p K m N MatrixLinearNs730) P) with h_step_hyp_55996
  have hQa : Q ∈ Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (wittSubspaceDef_138 m N) k}) := by
    rw [mem_ideal_span_monomial_image]
    rw [IsSubmoduleAbsLePred8, mem_restrictSupport_iff] at hQ
    intro a ha
    refine ⟨_, rfl, Finsupp.single_le_iff.2 (Nat.ceil_le.2 ?_)⟩
    have h := hQ (Finset.mem_coe.2 ha)
    exact (le_div_iff₀ hp).1 h
  set ι₀ : WittSubspaceStruct178 K m N →ₐ[K] WittSubspaceStruct8 K m N := IsScalarTower.toAlgHom K _ _
  have h_step_hyp_30694 : ∀ b, ι₀ b = C b := fun b => rfl
  set submoduleDef_44 : WittVector p (WittSubspaceStruct8 K m N) :=
    WittVector.map (ι₀ : WittSubspaceStruct178 K m N →+* WittSubspaceStruct8 K m N) (threeSiteGhzOrWittVar p (fun _ : Fin (N + 1) => m + 1) K
        0) with h_mem_hyp_1296
  set norm_le_lem_508 : Fin N → WittVector p (WittSubspaceStruct8 K m N) := fun j =>
    WittVector.map (ι₀ : WittSubspaceStruct178 K m N →+* WittSubspaceStruct8 K m N) (threeSiteGhzOrWittVar p (fun _ : Fin (N + 1) => m + 1) K
        j.succ)
  set τ : WittVector p (WittSubspaceStruct8 K m N) := WittVector.teichmuller p (ι₀ t) with hτ
  set CoreArithmeticNs782 : Matrix (Fin N) (Fin N) (WittVector p (WittSubspaceStruct8 K m N)) :=
    MatrixLinearNs730.map (WittVector.map (algebraMap K (WittSubspaceStruct8 K m N)))
  set ε : ArtinGaloisNs1088 p (Fin N) (WittSubspaceStruct8 K m N) := threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) (WittSubspaceStruct178 K m N)
  set ε' : Fin N → WittVector p (WittSubspaceStruct8 K m N) := Matrix.mulVec CoreArithmeticNs782⁻¹ ε with hε'
  set Y : Fin N → WittVector p (WittSubspaceStruct8 K m N) := fun j =>
    norm_le_lem_508 j + τ ^ ((m + 1) * (r₁ - e j)) * wittTeichmullerCoeffDef_2 p (m + 1) submoduleDef_44 ^ e j * ε' j with hY
  set W : ArtinGaloisNs1088 p (Fin (N + 1)) (WittSubspaceStruct8 K m N) := Fin.cons submoduleDef_44 Y
  set η : ArtinGaloisNs1088 p (Fin N) (WittSubspaceStruct8 K m N) := fun l =>
    WittVector.teichmuller p (C (t ^ R) : WittSubspaceStruct8 K m N) * threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) (WittSubspaceStruct178 K
        m N) l with hη
  set prop_fld_264 : ArtinGaloisNs1088 p (Fin N) (WittSubspaceStruct8 K m N) :=
    ArtinGaloisNs1088.map (ev K (fun _ : Fin N => m + 1) (ArtinGaloisNs1088.map (ι₀ : WittSubspaceStruct178 K m N →+* WittSubspaceStruct8 K m N) (submoduleDef_178 p K
        m N e)) :
      (CoreArithmeticNs16 K fun _ : Fin N => m + 1) →+* WittSubspaceStruct8 K m N) (wittMatrixDef_12 p K m N MatrixLinearNs730) with h_abs_hyp_52
  have h_coeff_hyp_10 : submoduleDef_44.coeff 0 = ι₀ t := by
    rw [h_mem_hyp_1296, WittVector.map_coeff, ht]
    exact congrArg _ (WittSubspaceNs882.witt_coeff_le_lem_6 (p := p) (K := K) (wittSubspaceDef_138 m N))
  have h_eq_hyp_2502 : WittVector.truncate (m + 1) submoduleDef_44 * WittVector.truncate (m + 1) (wittTeichmullerCoeffDef_2 p (m + 1)
      submoduleDef_44) =
      WittVector.truncate (m + 1) τ ^ (m + 1) := by
    rw [← map_mul, ← map_pow, WittSubspaceNs882.witt_coeff_iff_lem_8]
    intro j hj
    rw [witt_teichmuller_coeff_eq_zero_lem_8 p _ (m + 1) submoduleDef_44 j hj, h_coeff_hyp_10, hτ]
  have hunit : IsUnit CoreArithmeticNs782.det := by
    have h : CoreArithmeticNs782.det = WittVector.map (algebraMap K (WittSubspaceStruct8 K m N)) MatrixLinearNs730.det := (RingHom.map_det _
        MatrixLinearNs730).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ diff_det_eq_of_matrix_lem_6).map _
  have hinv : ∀ i, ∑ j, CoreArithmeticNs782 i j * ε' j = ε i := by
    intro i
    have h : Matrix.mulVec CoreArithmeticNs782 ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have h_abs_hyp_36 : ∀ j, WittVector.truncate (m + 1) (submoduleDef_44 ^ e j * Y j) =
      WittVector.truncate (m + 1) (submoduleDef_44 ^ e j * norm_le_lem_508 j) +
        WittVector.truncate (m + 1) (τ ^ R) * WittVector.truncate (m + 1) (ε' j) := by
    intro j
    have h_step_hyp_24194 : R = (m + 1) * e j + (m + 1) * (r₁ - e j) := by
      rw [hR, ← mul_add, Nat.add_sub_cancel' (he j)]
    have h_mem_hyp_616 : WittVector.truncate (m + 1) τ ^ R =
        (WittVector.truncate (m + 1) submoduleDef_44 * WittVector.truncate (m + 1) (wittTeichmullerCoeffDef_2 p (m + 1)
            submoduleDef_44)) ^ e j *
          WittVector.truncate (m + 1) τ ^ ((m + 1) * (r₁ - e j)) := by
      rw [h_eq_hyp_2502, ← pow_mul, ← pow_add, ← h_step_hyp_24194]
    simp only [hY, mul_add, map_add, map_mul, map_pow]
    rw [h_mem_hyp_616]
    ring
  have h_mem_hyp_616 : WittVector.teichmuller p (C (t ^ R) : WittSubspaceStruct8 K m N) = τ ^ R := by
    have h : (C (t ^ R) : WittSubspaceStruct8 K m N) = ι₀ t ^ R := by rw [h_step_hyp_30694, map_pow]
    rw [h, map_pow]
  have matrix_linear_exists_lem_288 : ∀ i, WittVector.truncate (m + 1)
      (ArtinGaloisNs1088.map (ev K (fun _ : Fin N => m + 1)
        (ArtinGaloisNs1088.map (ev K (fun _ : Fin (N + 1) => m + 1) W : WittSubspaceStruct178 K m N →+* WittSubspaceStruct8 K m N) (submoduleDef_178 p
            K m N e)) :
          (CoreArithmeticNs16 K fun _ : Fin N => m + 1) →+* WittSubspaceStruct8 K m N) (wittMatrixDef_12 p K m N MatrixLinearNs730) i) =
      WittVector.truncate (m + 1) ((prop_fld_264 + η) i) := by
    intro i
    have hz : WittVector.truncate (m + 1) (prop_fld_264 i) =
        ∑ j, WittVector.truncate (m + 1) (CoreArithmeticNs782 i j) * WittVector.truncate (m + 1) (submoduleDef_44 ^ e j * norm_le_lem_508
            j) := by
      rw [h_abs_hyp_52, witt_sum_eq_of_matrix_lem, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      simp only [ArtinGaloisNs1088.map, submoduleDef_178, map_mul, map_pow]
      rfl
    have val_fld_128 : η i = τ ^ R * ε i := by rw [hη, h_mem_hyp_616]
    calc _ = ∑ j, WittVector.truncate (m + 1) (CoreArithmeticNs782 i j) * WittVector.truncate (m + 1) (submoduleDef_44 ^ e j * Y
           j) := by
          rw [witt_sum_eq_of_matrix_lem, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, witt_eq_lem_24]
          rfl
      _ = ∑ j, (WittVector.truncate (m + 1) (CoreArithmeticNs782 i j) * WittVector.truncate (m + 1) (submoduleDef_44 ^ e j * norm_le_lem_508
          j) +
            WittVector.truncate (m + 1) (τ ^ R) *
              (WittVector.truncate (m + 1) (CoreArithmeticNs782 i j) * WittVector.truncate (m + 1) (ε' j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h_abs_hyp_36 j]
          ring
      _ = WittVector.truncate (m + 1) ((prop_fld_264 + η) i) := by
          rw [Pi.add_apply, map_add, hz, val_fld_128, map_mul, ← hinv i, map_sum, Finset.sum_add_distrib,
              Finset.mul_sum]
          simp only [map_mul]
  have hG : ev K (fun _ : Fin (N + 1) => m + 1) W Q = ev K (fun _ : Fin N => m + 1) (prop_fld_264 + η) P := by
    rw [h_step_hyp_55996, witt_eq_lem_238, witt_eq_lem_238]
    exact DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 matrix_linear_exists_lem_288) P
  have hgen : ev K (fun _ : Fin (N + 1) => m + 1) W (monomial (Finsupp.single (wittSubspaceDef_138 m N) k) 1) =
      C (monomial (Finsupp.single (wittSubspaceDef_138 m N) k) 1) := by
    rw [← X_pow_eq_monomial, map_pow, map_pow, ideal_eq_lem_354]
    congr 1
  have h_step_hyp_61138 : ev K (fun _ : Fin N => m + 1) (prop_fld_264 + η) P ∈
      Ideal.map (C : WittSubspaceStruct178 K m N →+* WittSubspaceStruct8 K m N)
        (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (wittSubspaceDef_138 m N) k})) := by
    have h_le_hyp_7042 : ev K (fun _ : Fin (N + 1) => m + 1) W Q ∈
        Ideal.map (C : WittSubspaceStruct178 K m N →+* WittSubspaceStruct8 K m N)
          (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (wittSubspaceDef_138 m N) k})) := by
      have hQs : Q ∈ Ideal.span {(monomial (Finsupp.single (wittSubspaceDef_138 m N) k) 1 : WittSubspaceStruct178 K m N)} := by
        rw [← Set.image_singleton (f := fun s => monomial s (1 : K))]
        exact hQa
      obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 hQs
      rw [show Q = f * monomial (Finsupp.single (wittSubspaceDef_138 m N) k) 1 from hf.symm, map_mul, hgen]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl, rfl⟩))
    exact hG ▸ h_le_hyp_7042
  have h_step_hyp_51498 : ∀ J, ev K (fun _ : Fin N => m + 1) prop_fld_264 (D p K J P) =
      ι₀ (ev K _ (submoduleDef_178 p K m N e) (ev K _ (wittMatrixDef_12 p K m N MatrixLinearNs730) (D p K J P))) := by
    intro J
    rw [witt_eq_lem_238 ι₀ (submoduleDef_178 p K m N e), witt_eq_lem_238]
  have h_le_hyp_6342 : ∀ J, ev K (fun _ : Fin N => m + 1) prop_fld_264 (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (submoduleDef_178 p K m N e) (ev K _ (wittMatrixDef_12 p K m N MatrixLinearNs730) (D p K J P)) *
        (t ^ R) ^ primeDef_248 p J) := by
    intro J
    rw [h_step_hyp_51498, hη, witt_teichmuller_eq_lem_12, h_step_hyp_30694, ← mul_assoc, ← map_mul, C_mul_monomial,
        mul_one]
  have h_step_hyp_40776 : (ev K (fun _ : Fin N => m + 1) (prop_fld_264 + η) P).coeff I =
      ev K _ (submoduleDef_178 p K m N e) (ev K _ (wittMatrixDef_12 p K m N MatrixLinearNs730) (D p K I P)) * (t ^
          R) ^ primeDef_248 p I := by
    rw [deriv_sum_eq_of_mvpoly_poly_lem_4 prop_fld_264 η P (Finset.subset_insert I _), coeff_sum]
    simp only [h_le_hyp_6342, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, if_true]
  have h_lt_hyp_1592 := MvPolynomial.mem_map_C_iff.1 h_step_hyp_61138 I
  rw [h_step_hyp_40776, mem_ideal_span_monomial_image] at h_lt_hyp_1592
  rw [IsSubmoduleAbsLePred8, mem_restrictSupport_iff]
  intro a ha
  have hmem : a + Finsupp.single (wittSubspaceDef_138 m N) (R * primeDef_248 p I) ∈
      (ev K _ (submoduleDef_178 p K m N e) (ev K _ (wittMatrixDef_12 p K m N MatrixLinearNs730) (D p K I P)) *
        (t ^ R) ^ primeDef_248 p I).support := by
    rw [mem_support_iff, ← pow_mul, ht, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
    exact mem_support_iff.1 ha
  obtain ⟨s, hs, hle⟩ := h_lt_hyp_1592 _ hmem
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have hk' : k ≤ a (wittSubspaceDef_138 m N) + R * primeDef_248 p I := by
    simpa using Finsupp.single_le_iff.1 hle
  have h1 : σ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have h2 : (k : ℝ) ≤ a (wittSubspaceDef_138 m N) + ((m : ℝ) + 1) * r₁ * (deg_ne_lem p 1 I * (p : ℝ) ^ m) := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    rw [Nat.cast_add, Nat.cast_mul, witt_subspace_eq_lem_756, hR] at h
    push_cast at h
    linarith
  have IsPolyCoeffNatDegLePred6 : ((m : ℝ) + 1) * r₁ * deg_ne_lem p 1 I ≤ (m + 1) * (r₁ + 1) * c := by
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * r₁ := by positivity
    calc ((m : ℝ) + 1) * r₁ * deg_ne_lem p 1 I ≤ ((m : ℝ) + 1) * r₁ * c := mul_le_mul_of_nonneg_left hI h0
      _ ≤ _ := by nlinarith
  change _ ≤ (a (wittSubspaceDef_138 m N) : ℝ) / (p : ℝ) ^ m
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right IsPolyCoeffNatDegLePred6 hp.le]

end ExplicitBounds.WittSubspaceNs696
