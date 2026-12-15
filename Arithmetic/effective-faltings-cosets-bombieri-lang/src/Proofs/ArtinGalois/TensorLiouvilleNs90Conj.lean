module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.TensorLiouville.TensorLiouvilleNs90PolynomialRingsEq
public import Proofs.TensorLiouville.TensorLiouvilleNs90MatrixLinearEq
public import Proofs.ArtinGalois.TensorLiouvilleNs90ArtinGaloisNe
public import Proofs.MatrixLinear.TensorLiouvilleNs90SumEq2138
public import Proofs.CoreArithmetic.TensorLiouvilleNs90MvpolyPolySum

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.TensorLiouvilleNs90
open MvPolynomial

section
variable (S : MatrixLinearNs708) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

def conj (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a))
    (D : Derivation S.E L L) : Derivation S.E L L where
  toFun x := s (D (s.symm x))
  map_add' x y := by simp
  map_smul' c x := by
    have hc : s.symm (algebraMap S.E L c) = algebraMap S.E L (σ.symm c) := by
      apply s.injective
      rw [hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    simp only [Algebra.smul_def, map_mul, hc, RingHom.id_apply]
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, hs, RingEquiv.apply_symm_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      RingEquiv.apply_symm_apply]

theorem matrix_linear_eq_of_poly_lem (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a))
    (D : Derivation S.E L L) (x : L) : conj S s σ hs D x = s (D (s.symm x)) := rfl

theorem surj_prop_lem_38 (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a)) :
    Function.Surjective (conj S s σ hs) := by
  have hs' : ∀ a, s.symm (algebraMap S.E L a) = algebraMap S.E L (σ.symm a) := fun a => by
    apply s.injective
    rw [hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  intro D
  refine ⟨conj S s.symm σ.symm hs' D, ?_⟩
  ext x
  simp [matrix_linear_eq_of_poly_lem]

theorem artin_galois_eq_lem_4148 (D : Derivation S.E L L) (P : S.G.CoreArithmeticNs62 L) (a : Fin S.ω.g) :
    S.artinGaloisDef_1510 D P a = ∑ l, aeval (P.contMatrixMatrixDef S.homogeneous) (S.ω.c a (P.artin_galois_eq_lem_7100 S.homogeneous) l) *
      D (P.contMatrixMatrixDef S.homogeneous l) := by
  simp only [MatrixLinearNs708.artinGaloisDef_1510]
  rw [S.G.zmod_eq_lem_400 S.homogeneous a _ (P.polynomial_rings_prop_lem_968 S.homogeneous).2 (P.polynomial_rings_prop_lem_968 S.homogeneous).1]
  rfl

theorem artin_galois_eq_lem_9202 (D D' : Derivation S.E L L) (P : S.G.CoreArithmeticNs62 L) :
    S.artinGaloisDef_1510 (D + D') P = S.artinGaloisDef_1510 D P + S.artinGaloisDef_1510 D' P := by
  funext a
  simp only [artin_galois_eq_lem_4148, Pi.add_apply, Derivation.coe_add, mul_add, Finset.sum_add_distrib]

theorem artin_galois_eq_lem_9604 (c : L) (D : Derivation S.E L L) (P : S.G.CoreArithmeticNs62 L) :
    S.artinGaloisDef_1510 (c • D) P = c • S.artinGaloisDef_1510 D P := by
  funext a
  simp only [artin_galois_eq_lem_4148, Pi.smul_apply, Derivation.coe_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

def artinGaloisDef_1266 (P : S.G.CoreArithmeticNs62 L) : Derivation S.E L L →ₗ[L] (Fin S.ω.g → L) where
  toFun D := S.artinGaloisDef_1510 D P
  map_add' D D' := artin_galois_eq_lem_9202 S D D' P
  map_smul' c D := artin_galois_eq_lem_9604 S c D P

theorem artin_galois_eq_lem_7784 (s : L ≃ₐ[S.k] L) (σ : S.E ≃+* S.E)
    (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a)) (D : Derivation S.E L L) (Q : S.G.CoreArithmeticNs62 L)
    (a : Fin S.ω.g) :
    S.artinGaloisDef_1510 (conj S s.toRingEquiv σ hs D) (S.G.map S.homogeneous (s : L →ₐ[S.k] L) Q) a =
      s (S.artinGaloisDef_1510 D Q a) := by
  simp only [MatrixLinearNs708.artinGaloisDef_1510]
  exact S.G.abelian_heights_eq_lem_336 S.homogeneous (s : L →ₐ[S.k] L) a _ _ (fun t => by
    simp [matrix_linear_eq_of_poly_lem]) Q

end

theorem abs_iff_lem_130 {E : Type} [Field E] (σ : E ≃+* E) (j : ℕ) (a : E) : (σ ^ j) a = σ^[j] a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => rw [pow_succ, Function.iterate_succ_apply, ← ih]; rfl

theorem artin_galois_iff_lem_390 (S : MatrixLinearNs708) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (P : S.G.CoreArithmeticNs62 K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E))
    (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.abelianHeightsDef_224 P ↔ S.arithmeticAction τ p ∈ S.abelianHeightsDef_224 P) {σ : S.E ≃ₐ[S.k] S.E} (hσ : σ ∈ Γ)
    (b : S.G.CoreArithmeticNs62 S.E) : b ∈ S.artinGaloisDef_1462 P ↔ S.arithmeticAction σ b ∈ S.artinGaloisDef_1462 P := by
  have hinv : ∀ τ ∈ Γ, ∀ b, b ∈ S.artinGaloisDef_1462 P → S.arithmeticAction τ b ∈ S.artinGaloisDef_1462 P := by
    intro τ hτ b hb
    rw [S.artin_galois_iff_lem_514] at hb ⊢
    intro p hp
    have h1 : S.arithmeticAction τ (S.arithmeticAction τ⁻¹ p) = p := by
      rw [← Module.End.mul_apply, ← S.core_arithmetic_eq_lem_24950, mul_inv_cancel, S.core_arithmetic_eq_lem_248, Module.End.one_apply]
    have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
    rw [← h1, ← map_add]
    exact (hΓ τ hτ _).1 h2
  refine ⟨hinv σ hσ b, fun h => ?_⟩
  have := hinv σ⁻¹ (inv_mem hσ) _ h
  rwa [← Module.End.mul_apply, ← S.core_arithmetic_eq_lem_24950, inv_mul_cancel, S.core_arithmetic_eq_lem_248, Module.End.one_apply] at this

theorem artin_galois_eq_lem_7288 : TensorLiouvilleNs90 := by
  intro h_step_hyp_6276 hSub h_step_hyp_43276 h_step_hyp_57458 h_eq_hyp_6574 h_step_hyp_9386 S K _ _ _ _ P hP
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  obtain ⟨F₀, hF₀, h_step_hyp_7222, -⟩ := h_step_hyp_6276 S K P
  obtain ⟨m, p, e, lam, -, hN, val_fld_4140⟩ := S.lin_indep_submodule_sum_iff_lem P
  set C : Set S.E := Set.range fun poly_prop_of_coeff_lem_4 : Fin p × Fin S.ω.g => lam poly_prop_of_coeff_lem_4.1 poly_prop_of_coeff_lem_4.2 with hC
  haveI : Finite C := Set.finite_range _ |>.to_subtype
  haveI : FiniteDimensional S.k (IntermediateField.adjoin S.k C) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨F₀ ⊔ IntermediateField.adjoin S.k C, inferInstance, ?_⟩
  intro σ hσ Φ hΦ A hA h_step_hyp_29028
  have h_le_hyp_18 : ∀ x ∈ F₀ ⊔ IntermediateField.adjoin S.k C, σ x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ
  have h_le_hyp_11494 : σ ∈ F₀.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => h_le_hyp_18 x (le_sup_left (a := F₀) hx)
  have h_step_hyp_56994 : ∀ b a, σ (lam b a) = lam b a := fun b a =>
    h_le_hyp_18 _ (le_sup_right (a := F₀) (IntermediateField.subset_adjoin S.k C ⟨(b, a), rfl⟩))
  have hstab := artin_galois_iff_lem_390 S P _ h_step_hyp_7222 h_le_hyp_11494
  obtain ⟨Ψ, hn, h0, hΨ⟩ := mvpoly_poly_sum_exists_lem_16 (S.arithmeticAction σ) (S.artinGaloisDef_1462 P) hstab hΦ
  obtain ⟨𝒰, h_step_hyp_6970, h_step_hyp_19770⟩ := mvpoly_poly_abs_ne_zero_lem_26 S P hA.2
  obtain ⟨L, _, _, _, _, g, γ, hgs, hg, hγ, hloc, h_ne_zero_hyp_1246⟩ := h_eq_hyp_6574 S (S.G.CoreArithmeticNs62 S.E) 𝒰
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap S.E L).injective
  obtain ⟨s, hsg, h_abs_hyp_12⟩ := h_ne_zero_hyp_1246 σ
  have h_le_hyp_566 : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a) := by
    intro a
    have := hsg (algebraMap S.E _ a)
    rw [AlgHom.commutes] at this
    have h2 : (fun i => σ ((algebraMap S.E (S.G.CoreArithmeticNs62 S.E → S.E)) a i)) = algebraMap S.E _ (σ a) := by
      funext i
      simp
    rw [this, h2, AlgHom.commutes]
  have hz := fun t {q} {e} (hq : MvPolynomial.IsHomogeneous q e) => tensor_liouville_prop_of_mvpoly_poly_lem S 𝒰 g hg γ hγ t hq
  set ξ := γ id with hξ
  have h_step_hyp_44974 : P.Specialises S.E ξ := by
    intro q e hq h0
    rw [hz id hq]
    filter_upwards [h_step_hyp_6970] with t ht
    exact hA.1 ht q e hq h0
  have h_step_hyp_12890 : ξ.Specialises S.E P := by
    intro q e hq h0
    by_contra coeff_ne_zero_of_val_lem
    rw [hz id hq] at h0
    obtain ⟨t, h1, h2⟩ := (h0.and (h_step_hyp_19770 q e hq coeff_ne_zero_of_val_lem)).exists
    exact h2 h1
  have h_cont_eq_hyp : ∀ B ∈ 𝒰, S.IsMvpolyPolyEqZeroPred46 (A ∩ B) P := by
    intro B hB q e hq h0
    refine h_step_hyp_12890 q e hq ((hz id hq).2 ?_)
    filter_upwards [Filter.inter_mem h_step_hyp_6970 hB] with t ht
    exact h0 t ht
  have polynomial_rings_eq_lem_148 : ∀ (u : S.G.CoreArithmeticNs62 S.E → S.G.CoreArithmeticNs62 S.E) (X : Set (S.G.CoreArithmeticNs62 S.E)), (∀ᶠ t in (𝒰 : Filter _), u t ∈ X) →
      S.IsMvpolyPolyEqZeroPred46 X (γ u) := by
    intro u X hu q e hq h0
    rw [hz u hq]
    filter_upwards [hu] with t ht using h0 _ ht
  obtain ⟨f, h_mem_hyp_2098⟩ := MatrixLinearNs708.CoreArithmeticNs18.matrix_linear_eq_of_mvpoly_poly_lem_40 S hP h_step_hyp_44974 h_step_hyp_12890
  let h_step_hyp_4148 : ℕ → S.G.CoreArithmeticNs62 L := fun i => γ fun t => (S.arithmeticAction σ ^ i) t
  have h_lt_hyp_1032 : h_step_hyp_4148 0 = ξ := by
    simp only [h_step_hyp_4148, pow_zero, Module.End.one_apply]
    rfl
  have h_step_hyp_56530 : ∀ i, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (h_step_hyp_4148 i) = h_step_hyp_4148 (i + 1) := by
    intro i
    simp only [h_step_hyp_4148]
    rw [h_abs_hyp_12]
    congr 1
    funext t
    rw [pow_succ', Module.End.mul_apply]
  have h_step_hyp_14332 : ∀ b (v : Fin S.ω.g → S.E), (∃ D, S.artinGaloisDef_1510 D P = fun a => algebraMap S.E K (v a)) →
      ∑ a, lam b a * v a = 0 := by
    intro b v core_arithmetic_eq_lem_15176
    have h1 := (hN v).1 core_arithmetic_eq_lem_15176
    have := (val_fld_4140 S.E v).2 (by simpa using h1) b
    simpa [smul_eq_mul] using this
  have hrel : ∀ (D : Derivation S.E L L) b, ∑ i ∈ Finset.range (Ψ.natDegree + 1),
      (Ψ.coeff i : L) * ∑ a, lam b a • S.artinGaloisDef_1510 D (h_step_hyp_4148 i) a = 0 := by
    intro D b
    have h_step_hyp_48136 : S.IsMvpolyPolyEqZeroPred46 (S.artinGaloisDef_1462 P : Set _) (γ fun t => Polynomial.aeval (S.arithmeticAction σ) Ψ t) :=
      polynomial_rings_eq_lem_148 _ _ (by filter_upwards [h_step_hyp_6970] with t ht using hΨ t (h_step_hyp_29028 t ht))
    have matrix_linear_ne_zero_lem_686 := h_step_hyp_43276 S K L P _ hP h_step_hyp_48136 (lam b) (h_step_hyp_14332 b) D
    have hsum : (γ fun t => Polynomial.aeval (S.arithmeticAction σ) Ψ t) =
        ∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • h_step_hyp_4148 i := by
      have : (fun t => Polynomial.aeval (S.arithmeticAction σ) Ψ t) =
          ∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • fun t => (S.arithmeticAction σ ^ i) t := by
        funext t
        simp [Polynomial.aeval_eq_sum_range, Finset.sum_apply, LinearMap.sum_apply]
      rw [this, map_sum]
      simp only [map_zsmul, h_step_hyp_4148]
    rw [hsum] at matrix_linear_ne_zero_lem_686
    have core_arithmetic_eq_lem_15176 : ∀ a, S.artinGaloisDef_1510 D (∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • h_step_hyp_4148 i) a =
        ∑ i ∈ Finset.range (Ψ.natDegree + 1), (Ψ.coeff i : L) * S.artinGaloisDef_1510 D (h_step_hyp_4148 i) a := by
      intro a
      simp only [MatrixLinearNs708.artinGaloisDef_1510, map_sum, map_zsmul, zsmul_eq_mul]
    simp only [core_arithmetic_eq_lem_15176, Finset.smul_sum, Finset.mul_sum] at matrix_linear_ne_zero_lem_686 ⊢
    rw [Finset.sum_comm] at matrix_linear_ne_zero_lem_686
    rw [← matrix_linear_ne_zero_lem_686]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [Algebra.smul_def]
    ring
  let W : Derivation S.E L L →ₗ[L] (Fin Ψ.natDegree × Fin p → L) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.artinGaloisDef_1510 D (h_step_hyp_4148 ib.1) a
      map_add' := fun D D' => by
        funext ib
        simp only [artin_galois_eq_lem_9202, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [artin_galois_eq_lem_9604, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  set zmodDef_400 : L ≃+* L := s.toRingEquiv with h_lt_hyp_96
  set σR : S.E ≃+* S.E := σ.toRingEquiv with h_step_hyp_18358
  have h_step_hyp_28262 : ∀ a, zmodDef_400 (algebraMap S.E L a) = algebraMap S.E L (σR a) := h_le_hyp_566
  have h_step_hyp_1960 : ∀ b a (x : L), s (lam b a • x) = lam b a • s x := by
    intro b a x
    rw [Algebra.smul_def, map_mul, h_le_hyp_566, h_step_hyp_56994, ← Algebra.smul_def]
  have hvs : ∀ D i a, s (S.artinGaloisDef_1510 D (h_step_hyp_4148 i) a) = S.artinGaloisDef_1510 (conj S zmodDef_400 σR h_step_hyp_28262 D) (h_step_hyp_4148 (i + 1)) a := by
    intro D i a
    rw [← h_step_hyp_56530, artin_galois_eq_lem_7784 S s σR h_le_hyp_566]
  have core_arithmetic_exists_lem_630 : ∀ D, (fun ib => s (W D ib)) =
      ((polyMatrixCoeffDef_2 Ψ p).map (algebraMap ℚ L)).mulVec (W (conj S zmodDef_400 σR h_step_hyp_28262 D)) := by
    intro D
    funext ib
    rw [nat_deg_eq_of_poly_lem]
    simp only [W, LinearMap.coe_mk, AddHom.coe_mk, map_sum, h_step_hyp_1960, hvs]
    split_ifs with h
    · rfl
    · have hi : (ib.1 : ℕ) + 1 = Ψ.natDegree := by omega
      have hr := hrel (conj S zmodDef_400 σR h_step_hyp_28262 D) ib.2
      rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun i => (Ψ.coeff i : L) *
        ∑ a, lam ib.2 a • S.artinGaloisDef_1510 (conj S zmodDef_400 σR h_step_hyp_28262 D) (h_step_hyp_4148 i) a), Polynomial.coeff_natDegree] at hr
      have hlead : (Ψ.leadingCoeff : L) ≠ 0 := by
        have : Ψ ≠ 0 := by
          rintro rfl
          simp at hn
        exact_mod_cast Polynomial.leadingCoeff_ne_zero.2 this
      rw [hi, eq_div_iff hlead]
      linear_combination hr
  have hT : ∀ v ∈ LinearMap.range W, ∃ u ∈ LinearMap.range W,
      (fun i => zmodDef_400 (v i)) = ((polyMatrixCoeffDef_2 Ψ p).map (algebraMap ℚ L)).mulVec u := by
    rintro v ⟨D, rfl⟩
    exact ⟨W (conj S zmodDef_400 σR h_step_hyp_28262 D), ⟨_, rfl⟩, core_arithmetic_exists_lem_630 D⟩
  have h_step_hyp_56746 : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ σR^[j] a = a := fun a => artin_galois_ne_zero_lem_62 σ a
  have hE := h_step_hyp_9386 S.E σR (fun a => by
    obtain ⟨j, hj, h⟩ := h_step_hyp_56746 a
    exact ⟨j, hj, by rw [abs_iff_lem_130]; exact h⟩) (Fin Ψ.natDegree × Fin p) (polyMatrixCoeffDef_2 Ψ p)
    (matrix_eq_of_poly_coeff_lem p h0)
  obtain ⟨j, hj, h_step_hyp_26426⟩ := tensor_liouville_prop_of_submodule_matrix_lem σR (polyMatrixCoeffDef_2 Ψ p) hE 𝒰 g hgs hg zmodDef_400 hsg
  obtain ⟨Y, h_le_hyp_11368, h_mem_hyp_2592⟩ := h_step_hyp_57458 S L Ψ.natDegree p (fun i => h_step_hyp_4148 i) lam
  have h_mem_hyp_3508 : ∀ y ∈ Y, zmodDef_400^[j] y = y := by
    intro y hy
    rw [← abs_iff_lem_130]
    refine h_le_hyp_11368 (zmodDef_400 ^ j) (fun D => ?_) y hy
    obtain ⟨D', hD'⟩ := h_step_hyp_26426 _ hT (W D) ⟨D, rfl⟩
    refine ⟨D', ?_⟩
    funext i
    rw [abs_iff_lem_130]
    exact (congrFun hD' i).symm
  have h_step_hyp_9594 : ∀ (D : Derivation S.E L L) (v : Fin p → S.E),
      (∀ b, ∑ a, lam b a • S.artinGaloisDef_1510 D ξ a = algebraMap S.E L (v b)) → ∀ b, v b = 0 := by
    intro D v core_arithmetic_eq_lem_15176 b
    obtain ⟨u', hu'⟩ := sum_eq_lem_2022 lam v (S.artinGaloisDef_1510 D ξ) core_arithmetic_eq_lem_15176
    have hk : ∀ b, ∑ a, lam b a • (fun a => S.artinGaloisDef_1510 D ξ a - algebraMap S.E L (u' a)) a = 0 := by
      intro b
      have h1 : ∑ a, lam b a • algebraMap S.E L (u' a) = algebraMap S.E L (v b) := by
        rw [← hu' b, map_sum]
        simp only [Algebra.smul_def, map_mul]
      simp only [smul_sub, Finset.sum_sub_distrib, core_arithmetic_eq_lem_15176 b, h1, sub_self]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 ((val_fld_4140 L _).1 hk)
    have matrix_linear_eq_zero_lem_1192 : ∀ i, ∃ h_step_hyp_49134 : Derivation S.E L L, S.artinGaloisDef_1510 h_step_hyp_49134 ξ = fun a => algebraMap S.E L (e i a) := by
      intro i
      rw [← h_mem_hyp_2098]
      exact (S.matrix_linear_eq_lem_11296 f P (e i)).2 ((hN (e i)).2 (Submodule.subset_span ⟨i, rfl⟩))
    choose h_step_hyp_49134 h_le_hyp_12454 using matrix_linear_eq_zero_lem_1192
    have hconst : S.artinGaloisDef_1510 (D - ∑ i, c i • h_step_hyp_49134 i) (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
        fun a => algebraMap S.E L (u' a) := by
      rw [h_mem_hyp_2098]
      change artinGaloisDef_1266 S ξ (D - ∑ i, c i • h_step_hyp_49134 i) = _
      rw [map_sub, map_sum]
      simp only [map_smul]
      change S.artinGaloisDef_1510 D ξ - ∑ i, c i • S.artinGaloisDef_1510 (h_step_hyp_49134 i) ξ = _
      simp only [h_le_hyp_12454]
      rw [hc]
      funext a
      simp
    have h_eq_hyp_8940 := (hN u').1 ((S.matrix_linear_eq_lem_11296 f P u').1 ⟨_, hconst⟩)
    have := (val_fld_4140 S.E u').2 (by simpa using h_eq_hyp_8940) b
    rw [← hu' b]
    simpa [smul_eq_mul] using this
  have hpos : 0 < Ψ.natDegree := hn
  let i0 : Fin Ψ.natDegree := ⟨0, hpos⟩
  have hμ : ∀ b, ∀ v : Fin Ψ.natDegree × Fin p → S.E, (∃ D, W D = fun i => algebraMap S.E L (v i)) →
      ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i * v i = 0 := by
    rintro b v ⟨D, hD⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine h_step_hyp_9594 D (fun b' => v (i0, b')) (fun b' => ?_) b
    have := congrFun hD (i0, b')
    change ∑ a, lam b' a • S.artinGaloisDef_1510 D (h_step_hyp_4148 0) a = _ at this
    rwa [h_lt_hyp_1032] at this
  choose CoreArithmeticNs1070 tb yb halg hrep using fun b => h_mem_hyp_2592 _ (hμ b)
  have hw0 : ∀ b D, ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i • W D i =
      ∑ a, lam b a • S.artinGaloisDef_1510 D ξ a := by
    intro b D
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change ∑ a, lam b a • S.artinGaloisDef_1510 D (h_step_hyp_4148 0) a = _
    rw [h_lt_hyp_1032]
  have hr : ∀ b D, ∑ a, lam b a • S.artinGaloisDef_1510 D ξ a = ∑ k, tb b k * D (yb b k) :=
    fun b D => (hw0 b D).symm.trans (hrep b D)
  let Z : Finset L := Finset.univ.biUnion fun b => Finset.univ.image (tb b) ∪ Finset.univ.image (yb b)
  obtain ⟨J, matrix_eq_zero_lem_168, h_step_hyp_62782⟩ := artin_galois_ne_zero_lem_44 σR h_step_hyp_56746 zmodDef_400 h_step_hyp_28262 Y hj h_mem_hyp_3508 Z (by
    intro z hz
    simp only [Z, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨b, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ := hz
    · exact (halg b k).1
    · exact (halg b k).2)
  have ht : ∀ b k, zmodDef_400^[J] (tb b k) = tb b k := fun b k => h_step_hyp_62782 _ (Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have hy : ∀ b k, zmodDef_400^[J] (yb b k) = yb b k := fun b k => h_step_hyp_62782 _ (Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have h_step_hyp_28920 : ∀ (J : ℕ) (D : Derivation S.E L L) a,
      S.artinGaloisDef_1510 ((conj S zmodDef_400 σR h_step_hyp_28262)^[J] D) (h_step_hyp_4148 J) a = zmodDef_400^[J] (S.artinGaloisDef_1510 D ξ a) := by
    intro J
    induction J with
    | zero => intro D a; simp [h_lt_hyp_1032]
    | succ J ih =>
      intro D a
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← hvs]
      rfl
  have h_step_hyp_62568 : ∀ (J : ℕ) (D : Derivation S.E L L) x,
      ((conj S zmodDef_400 σR h_step_hyp_28262)^[J] D) (zmodDef_400^[J] x) = zmodDef_400^[J] (D x) := by
    intro J
    induction J with
    | zero => intro D x; rfl
    | succ J ih =>
      intro D x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', matrix_linear_eq_of_poly_lem,
        RingEquiv.symm_apply_apply, ih]
  have h_step_hyp_32796 : ∀ (J : ℕ) b a (x : L), zmodDef_400^[J] (lam b a • x) = lam b a • zmodDef_400^[J] x := by
    intro J b a
    induction J with
    | zero => intro x; rfl
    | succ J ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact h_step_hyp_1960 b a _
  have hfin : ∀ b (D' : Derivation S.E L L),
      ∑ a, lam b a • S.artinGaloisDef_1510 D' (h_step_hyp_4148 J) a = ∑ a, lam b a • S.artinGaloisDef_1510 D' ξ a := by
    intro b D'
    obtain ⟨D, rfl⟩ := (surj_prop_lem_38 S zmodDef_400 σR h_step_hyp_28262).iterate J D'
    have e1 : ∑ a, lam b a • S.artinGaloisDef_1510 ((conj S zmodDef_400 σR h_step_hyp_28262)^[J] D) (h_step_hyp_4148 J) a =
        (zmodDef_400 ^ J) (∑ a, lam b a • S.artinGaloisDef_1510 D ξ a) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [h_step_hyp_28920, abs_iff_lem_130, h_step_hyp_32796]
    rw [e1, hr b D, hr b, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, abs_iff_lem_130, abs_iff_lem_130, ht, ← h_step_hyp_62568, hy]
  set δ := γ fun t => (S.arithmeticAction σ ^ J) t - t with hδ
  have prop_fld_1140 : δ = h_step_hyp_4148 J - ξ := by
    rw [hδ, ← map_sub]
    rfl
  have h_mvpoly_poly_ne_zero_hyp_20 : S.CoreArithmeticNs3258 P δ := by
    intro h_step_hyp_60558 h_norm_lt_hyp_6 D
    obtain ⟨c, hc⟩ := sum_eq_lem_2138 lam h_step_hyp_60558 (fun v core_arithmetic_eq_lem_15176 => h_norm_lt_hyp_6 v ((hN v).2 (by
      have := (val_fld_4140 S.E v).1 (fun b => by simpa [smul_eq_mul] using core_arithmetic_eq_lem_15176 b)
      simpa using this)))
    have hsub : ∀ a, S.artinGaloisDef_1510 D (h_step_hyp_4148 J - ξ) a = S.artinGaloisDef_1510 D (h_step_hyp_4148 J) a - S.artinGaloisDef_1510 D ξ a := fun a => by
      simp only [MatrixLinearNs708.artinGaloisDef_1510, map_sub]
    have key : ∀ Z : Fin S.ω.g → L, ∑ a, (∑ b, c b • lam b) a • Z a = ∑ b, c b • ∑ a, lam b a • Z a := by
      intro Z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    rw [prop_fld_1140, hc, key]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [hsub, smul_sub, Finset.sum_sub_distrib, hfin b D, sub_self, smul_zero]
  have h_supp_subset_hyp_16 := hSub S K L P δ hP h_mvpoly_poly_ne_zero_hyp_20
  obtain ⟨t₀, ht₀⟩ := (hloc fun t => (S.arithmeticAction σ ^ J) t - t).exists
  refine ⟨J, (S.arithmeticAction σ ^ J) t₀ - t₀, matrix_eq_zero_lem_168, fun t ht => hA.1 ht.1, ?_⟩
  intro q e hq h0
  exact h_cont_eq_hyp _ (hloc fun t => (S.arithmeticAction σ ^ J) t - t) q e hq fun x hx => h0 x ⟨hx.1, h_supp_subset_hyp_16 _ hx.2 _ ht₀⟩

end Corollaries.LogCotangent.TensorLiouvilleNs90
