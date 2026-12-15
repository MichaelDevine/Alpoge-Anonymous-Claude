import Proofs.LinearRecurrence.MatrixLinearNs1090LinearRecurrenceNs94
import Proofs.MatrixLinear.MatrixLinearNs1814Abs232
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1090.MatrixLinearNs1814
open Matrix Finset PureShimura.L Module
open scoped ComplexOrder

variable {n : ℕ} {L : MatrixMatrixSumStruct n}
theorem matrix_linear_le_lem_32 (z u : IsPolynomialRingsEqPred490 n ℂ) : star (ad L ℂ z *ᵥ u) = ad L ℂ (star z) *ᵥ star u := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem matrix_linear_eq_lem_7354 (y : IsPolynomialRingsEqPred490 n ℝ) : star (mvpoly_poly_eq_lem_10 y) = mvpoly_poly_eq_lem_10 y := funext fun i => Complex.conj_ofReal (y i)
theorem mvpolyPolyDef_720 (y : IsPolynomialRingsEqPred490 n ℂ) (w : IsPolynomialRingsEqPred490 n ℂ) : matrixDef_210 L y *ᵥ w = w + (2 : ℂ) • ad L ℂ y *ᵥ ad L ℂ y *ᵥ w := by
  rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, sq, mulVec_mulVec]
theorem matrix_linear_eq_lem_5480 (y : IsPolynomialRingsEqPred490 n ℝ) (w : IsPolynomialRingsEqPred490 n ℂ) : star (matrixDef_210 L (mvpoly_poly_eq_lem_10 y) *ᵥ w) = matrixDef_210 L (mvpoly_poly_eq_lem_10 y) *ᵥ star w := by
  rw [mvpolyPolyDef_720, mvpolyPolyDef_720, star_add, star_smul, matrix_linear_le_lem_32, matrix_linear_le_lem_32, matrix_linear_eq_lem_7354, star_ofNat]
variable (L) in
def CoreArithmeticNs3758 : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] End ℂ (IsPolynomialRingsEqPred490 n ℂ) := toLin'.toLinearMap ∘ₗ matrixDef_478 L ℂ
theorem matrix_linear_le_of_matrix_lem_2 (x v : IsPolynomialRingsEqPred490 n ℂ) : CoreArithmeticNs3758 L x v = ad L ℂ x *ᵥ v := rfl
theorem submodule_le_lem_38 {U : MatrixLinearNs1520 n} {W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (h : ∀ x ∈ U, mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) ∈ W) : core_arithmetic_le_lem U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem cen {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {c : IsPolynomialRingsEqPred490 D.n ℂ} : CoreArithmeticNs966 (CoreArithmeticNs3758 D.L) (core_arithmetic_le_lem U) c ↔ c ∈ core_arithmetic_le_lem (D.cen U) := by
  refine ⟨fun h => convex_measure_iff_lem_52.2 fun φ => matrix_linear_iff_lem_1120.2 fun x a => funext fun i => ?_, fun h => submodule_le_lem_38 (W := LinearMap.ker ((CoreArithmeticNs3758 D.L).flip c))
    fun x a => submodule_le_lem_38 (W := LinearMap.ker (CoreArithmeticNs3758 D.L (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)))) (fun z b => ?_) h⟩
  · have := congrArg φ (congrFun (h _ (Submodule.subset_span ⟨x, a, rfl⟩)) i)
    rw [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_400, matrix_eq_lem_2154] at this
    simpa [submoduleMatrixMatrixDef_2, mulVec, dotProduct, ← Rat.smul_def] using this
  · rw [LinearMap.mem_ker, matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, matrix_linear_eq_lem_6016, matrix_linear_iff_lem_1120.1 b x a]
    exact funext fun _ => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]

theorem sum_eq_lem_20 (o : IsContNormAbsExistsPred) {𝔥 : Set (CoreArithmeticNs1920 n ℂ)} {U : MatrixLinearNs1520 n} {V : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (i : ∀ x ∈ 𝔥, ∃ a ∈ V, x = ad L ℂ a)
    (H : ∀ T P, MatrixLinearNs1280 L T P → (∀ x ∈ 𝔥, FilteredRingGrading P x) → MatrixLinearProductsNs P U) (h : IsPolynomialRingsEqPred490 n ℂ) (submoduleDef_184 : ⨆ t : ℝ, End.eigenspace (CoreArithmeticNs3758 L h) t = ⊤)
    (v : V ≤ CoreArithmeticNs3504 (CoreArithmeticNs3758 L h)) : ∀ a ∈ core_arithmetic_le_lem U, a ∈ CoreArithmeticNs3504 (CoreArithmeticNs3758 L h) ∧ (a ∈ CoreArithmeticNs3504 (CoreArithmeticNs3758 L (-h)) → CoreArithmeticNs3758 L h a = 0) := by
  obtain ⟨T, P, t, g, m, t0, e⟩ := o n L (ad L ℂ h) (fun x => (matrix_linear_eq_lem_4996 h x).symm) submoduleDef_184
  have matrix_linear_le_lem_2338 : ∀ a, ∑ k ∈ T, P k *ᵥ a = a := fun a => by rw [← sum_mulVec, g.sum, one_mulVec]
  have ev : ∀ k a, ad L ℂ h *ᵥ P k *ᵥ a = (t k : ℂ) • P k *ᵥ a := fun k a => by rw [mulVec_mulVec, e, smul_mulVec]
  have MatrixLinearNs2128 : ∀ k a, P k *ᵥ ad L ℂ h *ᵥ a = (t k : ℂ) • P k *ᵥ a := fun k a => by
    rw [← matrix_linear_le_lem_2338 a, mulVec_sum, mulVec_sum, mulVec_sum, smul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [ev, mulVec_smul]
    by_cases q : k = l
    · rw [q]
    · rw [mulVec_mulVec, g.matrix_linear_eq_lem_5210 k l q, zero_mulVec, smul_zero, smul_zero]
  have kl : ∀ k (s : ℝ) a, ad L ℂ h *ᵥ a = (s : ℂ) • a → (k ∈ T → t k ≠ s) → P k *ᵥ a = 0 := fun k s a q z => by
    by_cases c : k ∈ T
    · have := MatrixLinearNs2128 k a
      rw [q, mulVec_smul, ← sub_eq_zero, ← sub_smul] at this
      exact (smul_eq_zero.1 this).resolve_left fun w => z c (Complex.ofReal_injective (sub_eq_zero.1 w)).symm
    · rw [g.off k c, zero_mulVec]
  have matrix_linear_eq_lem_8260 : ∀ k < 0, CoreArithmeticNs3504 (CoreArithmeticNs3758 L h) ≤ LinearMap.ker (P k).mulVecLin := fun k linear_recurrence_eq_lem_476 => Submodule.span_le.2 fun a ⟨s, s0, q⟩ =>
    kl k s a q fun c => ((m (Or.inr c) (Or.inl rfl) linear_recurrence_eq_lem_476).trans_le (t0.trans_le s0)).ne
  have mvpolyPolyIdealDef_138 : ∀ k > 0, CoreArithmeticNs3504 (CoreArithmeticNs3758 L (-h)) ≤ LinearMap.ker (P k).mulVecLin := fun k linear_recurrence_eq_lem_476 => Submodule.span_le.2 fun a ⟨s, s0, q⟩ =>
    kl k (-s) a (by rw [Complex.ofReal_neg, neg_smul, ← q, matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_11984, neg_mulVec, neg_neg])
      fun c => (((neg_nonpos.2 s0).trans t0.ge).trans_lt (m (Or.inl rfl) (Or.inr c) linear_recurrence_eq_lem_476)).ne'
  have core_arithmetic_eq_lem_16174 := H T P g fun x hx k l kl => by
    obtain ⟨a, b, rfl⟩ := i x hx
    rw [← matrix_linear_le_lem_2338 a, sum_mem_lem_2116, mul_sum, sum_mul]
    refine sum_eq_zero fun j _ => ?_
    by_cases q : l = j + k
    · rw [show P j *ᵥ a = 0 from matrix_linear_eq_lem_8260 j (by omega) (v b), sum_eq_zero_lem_176, mul_zero, zero_mul]
    · exact g.matrix_linear_le_of_matrix_lem_2 j k l a q
  intro a ha
  have z : ∀ k < 0, P k *ᵥ a = 0 := fun k linear_recurrence_eq_lem_476 => submodule_le_lem_38 (W := LinearMap.ker (P k).mulVecLin) (fun x b =>
    (congrArg (P k *ᵥ ·) (funext fun i => Complex.ofReal_ratCast (x i))).trans (core_arithmetic_eq_lem_16174 x b k linear_recurrence_eq_lem_476)) ha
  refine ⟨matrix_linear_le_lem_2338 a ▸ Submodule.sum_mem _ fun k c => ?_, fun w => ?_⟩
  · rcases lt_or_ge k 0 with q | q
    · rw [z k q]; exact zero_mem _
    · exact Submodule.subset_span ⟨t k, t0.ge.trans (m.monotoneOn (Or.inl rfl) (Or.inr c) q), ev k a⟩
  · rw [matrix_linear_le_of_matrix_lem_2, ← matrix_linear_le_lem_2338 a, mulVec_sum]
    refine sum_eq_zero fun k _ => ?_
    rcases lt_trichotomy k 0 with q | rfl | q
    · rw [z k q, mulVec_zero]
    · rw [ev, t0, Complex.ofReal_zero, zero_smul]
    · rw [show P k *ᵥ a = 0 from mvpolyPolyIdealDef_138 k q w, mulVec_zero]

theorem matrix_linear_eq_lem_12878 : IsLinearRecurrenceEqPred142 := fun o D y hy 𝔥 h1 h2 => by
  have h := matrix_linear_mem_lem_2604 hy
  have i : ∀ x ∈ 𝔥, ∃ a ∈ Submodule.span ℂ {a | ad D.L ℂ a ∈ 𝔥}, x = ad D.L ℂ a := fun x m => by
    obtain ⟨a, rfl⟩ := matrix_linear_exists_of_matrix_lem_38 h fun a => ((h1 x m).1 a).symm
    exact ⟨a, Submodule.subset_span m, rfl⟩
  have sp : ∀ (W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)) w, (∀ x ∈ 𝔥, x *ᵥ w ∈ W) → ∀ a ∈ Submodule.span ℂ {a | ad D.L ℂ a ∈ 𝔥}, CoreArithmeticNs3758 D.L a w ∈ W :=
    fun W w k => Submodule.span_le (p := W.comap ((CoreArithmeticNs3758 D.L).flip w)) |>.2 fun a m => k _ m
  obtain ⟨Q, q, e⟩ : ∃ Q : CoreArithmeticNs1920 D.n ℂ, Q.PosDef ∧ Q = -(matrix_linear_mem_lem_2370 D.L ℂ * matrixDef_210 D.L (mvpoly_poly_eq_lem_10 y)) := ⟨_, artin_galois_lt_lem_414 h.2, by
    rw [matrixDef_210, matrix_linear_mem_lem_940, matrix_eq_lem_400]
    ext a b
    simp [sq, Matrix.mul_apply, Matrix.one_apply, apply_ite]⟩
  have ay : ∀ a ∈ core_arithmetic_le_lem (D.submoduleDef_14 y), ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ a ∈ core_arithmetic_le_lem (D.submoduleDef_14 y) :=
    submodule_le_lem_38 (W := (core_arithmetic_le_lem (D.submoduleDef_14 y)).comap (CoreArithmeticNs3758 D.L (mvpoly_poly_eq_lem_10 y))) fun x b => by
      rw [Submodule.mem_comap, matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158]
      exact convex_measure_iff_lem_52.2 fun φ => matrix_linear_iff_lem_1258.1 ((abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 hy)).2.2 x b) (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)
  obtain ⟨σ, hσ⟩ : ∃ σ : IsPolynomialRingsEqPred490 D.n ℂ →ₛₗ[starRingEnd ℂ] IsPolynomialRingsEqPred490 D.n ℂ, ∀ a, σ a = -(matrixDef_210 D.L (mvpoly_poly_eq_lem_10 y) *ᵥ star a) :=
    ⟨⟨⟨fun a => -(matrixDef_210 D.L (mvpoly_poly_eq_lem_10 y) *ᵥ star a), fun a b => by rw [star_add, mulVec_add, neg_add]⟩, fun c a => by
      simp only [star_smul, mulVec_smul, smul_neg, starRingEnd_apply]⟩, fun _ => rfl⟩
  obtain ⟨A, B⟩ := polynomial_rings_exists_of_irred_inj_lem (σ := σ)
    { inner := fun u v => star u ⬝ᵥ Q *ᵥ v
      conj_inner_symm := fun u v => by
        rw [star_dotProduct v, starRingEnd_apply, star_star, star_mulVec, q.1.eq, ← dotProduct_mulVec]
      re_inner_nonneg := fun u => q.posSemidef.re_dotProduct_nonneg u
      add_left := fun u v w => by rw [star_add, add_dotProduct]
      smul_left := fun u v c => by rw [star_smul, smul_dotProduct]; rfl
      definite := fun u z => by_contra fun k => (q.dotProduct_mulVec_pos k).ne' z }
    ⟨matrix_eq_lem_1910, fun a b => LinearMap.ext fun v => by
      simp only [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_4996, LinearMap.sub_apply, End.mul_apply, sub_mulVec, mulVec_mulVec], toLin'.injective.comp (matrix_inj_exists_lem h), fun d k => by
        obtain ⟨δ, rfl⟩ := toLin'.surjective d
        obtain ⟨a, rfl⟩ := matrix_linear_exists_of_matrix_lem_38 (δ := δ) h fun x => toLin'.injective (by rw [map_sub, toLin'_mul, toLin'_mul]; exact k x)
        exact ⟨a, rfl⟩, fun a m c k => sp ⊥ c (fun x b => (h1 x b).2 c (cen.1 k)) a m, sum_eq_lem_20 o i h2⟩
    (fun a u v => by
      show star (ad D.L ℂ (σ a) *ᵥ u) ⬝ᵥ Q *ᵥ v = star u ⬝ᵥ Q *ᵥ ad D.L ℂ a *ᵥ v
      rw [matrix_linear_le_lem_32, hσ, star_neg, matrix_linear_eq_lem_5480, star_star, e, matrix_linear_eq_lem_11984, neg_mulVec, neg_mulVec, neg_mulVec, neg_dotProduct_neg, ← mulVec_mulVec,
        ← mulVec_mulVec, matrix_eq_lem_1636, (matrix_linear_eq_lem_8440 (matrix_linear_eq_lem_2648 h)).matrix_linear_le_of_matrix_lem_2, dotProduct_neg])
    (submodule_le_lem_38 (W := (core_arithmetic_le_lem (D.submoduleDef_14 y)).comap σ) fun x b => by
      have m : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) ∈ core_arithmetic_le_lem (D.submoduleDef_14 y) := Submodule.subset_span ⟨x, b, rfl⟩
      rw [Submodule.mem_comap, hσ, matrix_linear_eq_lem_7354, mvpolyPolyDef_720]
      exact neg_mem (add_mem m (Submodule.smul_mem _ _ (ay _ (ay _ m)))))
  refine ⟨fun a k => cen.1 (A a (sp ⊥ a k)), fun W k => (B W fun a m w b => sp W w (fun x c => k x c w b) a m).imp fun W' c =>
    ⟨c.1, fun x m w b => ?_⟩⟩
  obtain ⟨a, d, rfl⟩ := i x m
  exact c.2 a d w b

end PureShimura.MatrixLinearNs1090.MatrixLinearNs1814
