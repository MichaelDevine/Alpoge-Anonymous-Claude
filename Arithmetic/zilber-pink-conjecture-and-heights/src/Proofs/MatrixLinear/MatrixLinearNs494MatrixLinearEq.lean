import Proofs.WittSubspace.MixedShimuraPolynomialRingsNs1390
import Proofs.MatrixLinear.AbAbs232
import Proofs.PolynomialRings.PolynomialRingsNs1260CombinatoricsGraphLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.MatrixLinearNs494
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.MatrixLinearNs1216.Ab
open PureShimura.WittSubspaceNs26 (submodule_iff_lem_134)
open MixedShimura (IsSumExistsPred54)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n l : ℕ} {D : PolynomialRingsNs280} {G : Type} [Group G] {ρ : Bool → G →* D.core_arithmetic_eq_of_matrix_lem_476 3} {𝒯 : Set (Bool → IsPolynomialRingsEqPred490 D.n ℝ)} {Λ : Set (CoreArithmeticNs1920 D.n ℤ)}
  {U V W : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {v w : CoreArithmeticNs1920 D.n ℤ}

theorem matrix_linear_eq_lem_10708 {E : Type} [AddCommGroup E] [Module ℚ E] (B : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] E) (a M : CoreArithmeticNs1920 n ℚ) :
    ∑ i, ∑ j, (a * M * aᵀ) i j • B (Pi.single i 1) (Pi.single j 1) = ∑ k, ∑ l, M k l • B (a *ᵥ Pi.single k 1) (a *ᵥ Pi.single l 1) := by
  have e : ∀ k, a *ᵥ Pi.single k 1 = ∑ i, a i k • (Pi.single i 1 : IsPolynomialRingsEqPred490 n ℚ) := fun k => by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have s : ∀ f : Fin n → Fin n → Fin n → Fin n → E, ∑ i, ∑ j, ∑ l, ∑ k, f i j l k = ∑ k, ∑ l, ∑ j, ∑ i, f i j l k := fun f =>
    calc _ = ∑ p : (Fin n × Fin n) × Fin n × Fin n, f p.1.1 p.1.2 p.2.1 p.2.2 := by simp only [Fintype.sum_prod_type]
      _ = _ := by simp only [Fintype.sum_prod_type_right]
  simp only [e, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, mul_apply, transpose_apply,
    Finset.sum_mul, Finset.sum_smul]
  rw [s]
  simp only [mul_comm, mul_left_comm, mul_assoc]
theorem matrix_linear_eq_lem_1686 (α : D.core_arithmetic_eq_of_matrix_lem_476 3) (h : IsSumExistsPred54 D y v w) : IsSumExistsPred54 D (arithmeticAction α.1 y) (α.1.1 * v * α.1⁻¹.1) (α.1.1 * w * α.1⁻¹.1) := by
  obtain ⟨V, N, p, q, t, pr, e⟩ := h
  have artinGaloisDef_260 := PolynomialRingsNs1260.polynomial_rings_eq_lem_90 α
  refine ⟨_, N, _, q, (PolynomialRingsNs1260.complex_analytic_eq_lem_634 α t.1).2.2 t, matrix_linear_eq_lem_64 artinGaloisDef_260 pr, ?_⟩
  have m : ∀ u : CoreArithmeticNs1920 D.n ℤ, (α.1.1 * u * α.1⁻¹.1).map (Int.cast : ℤ → ℚ) = artinGaloisDef_1108 ℚ α.1 * u.map Int.cast * artinGaloisDef_1108 ℚ α.1⁻¹ := fun u =>
    (Matrix.map_mul (f := Int.castRingHom ℚ)).trans (congrArg (· * _) (Matrix.map_mul (f := Int.castRingHom ℚ)))
  have i := (matrix_linear_eq_lem_8980 (R := ℚ) α.1).2
  have u := (det_ne_zero_lem_14 (R := ℚ) D.mem).isUnit
  have k : artinGaloisDef_1108 ℚ α.1⁻¹ * (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ = (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ * (artinGaloisDef_1108 ℚ α.1)ᵀ := by
    linear_combination (norm := noncomm_ring) -(matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ * det_ne_zero_lem_166 (R := ℚ) artinGaloisDef_260 * artinGaloisDef_1108 ℚ α.1⁻¹ * (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ -
      nonsing_inv_mul _ u * artinGaloisDef_1108 ℚ α.1⁻¹ * (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ + (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ * (artinGaloisDef_1108 ℚ α.1)ᵀ * matrix_linear_mem_lem_2370 D.L ℚ * (matrix_linear_eq_lem_8980 (R := ℚ) α.1).1 * (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ +
      (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ * (artinGaloisDef_1108 ℚ α.1)ᵀ * mul_nonsing_inv _ u
  rw [m, m, m, e, mul_assoc _ (artinGaloisDef_1108 ℚ α.1⁻¹), k, ← mul_assoc, mul_assoc _ (p.map _), mul_smul_comm, smul_mul_assoc]
  generalize v.map (Int.cast : ℤ → ℚ) = z
  refine congrArg _ (Eq.trans ?_ (matrix_linear_eq_lem_10708 (LinearMap.mk₂ ℚ (fun a b => ⁅matrixDef_478 D.L ℚ a, ⁅matrixDef_478 D.L ℚ b, artinGaloisDef_1108 ℚ α.1 * z * artinGaloisDef_1108 ℚ α.1⁻¹⁆⁆)
    (by simp) (by simp) (by simp) (by simp)) _ _).symm)
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
  change _ = ⁅ad D.L ℚ _, ⁅ad D.L ℚ _, _⁆⁆
  have j : ∀ A, artinGaloisDef_1108 ℚ α.1⁻¹ * (artinGaloisDef_1108 ℚ α.1 * A) = A := fun A => by rw [← mul_assoc, i, one_mul]
  simp only [matrix_linear_eq_lem_7176 artinGaloisDef_260, Ring.lie_def, mul_sub, sub_mul, mul_assoc, j]

def MatrixLinearOneNs2 (C : Set (CoreArithmeticNs1920 n ℤ)) (l : ℕ) (P : CoreArithmeticNs1920 n ℤ → Prop) : Prop :=
  (∀ w, P w) ∨ ∃ K : Submodule (ZMod l) (CoreArithmeticNs1920 n (ZMod l)), (∃ w ∈ C, matrix_linear_exists_lem_470 l w ∉ K) ∧ ∀ w, matrix_linear_exists_lem_470 l w ∉ K → P w
theorem artin_galois_exists_lem_6 {ι : Type} [Fintype ι] {C : Set (CoreArithmeticNs1920 n ℤ)} {P : ι → CoreArithmeticNs1920 n ℤ → Prop} (hl : l.Prime) (c : Fintype.card ι < l)
    (h : ∀ i, MatrixLinearOneNs2 C l (P i)) : ∃ w ∈ Submodule.span ℤ C, ∀ i, P i w := by
  classical
  have := Fact.mk hl
  choose K a b using fun i : {i // ¬ ∀ w, P i w} => (h i).resolve_left i.2
  obtain ⟨u, -, m⟩ := Set.exists_of_ssubset (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ
    (fun i => (K i).comap (Submodule.span (ZMod l) (matrix_linear_exists_lem_470 l '' C)).subtype) (fun i e => (a i).elim fun w k =>
      k.2 (Submodule.eq_top_iff'.1 e ⟨_, Submodule.subset_span ⟨w, k.1, rfl⟩⟩)) (by
        rw [ENat.card_eq_coe_fintype_card, ZMod.card]
        exact_mod_cast (Fintype.card_subtype_le _).trans_lt c))
  obtain ⟨w, k, e⟩ : ∃ w ∈ Submodule.span ℤ C, matrix_linear_exists_lem_470 l w = u.1 := Submodule.span_induction
    (p := fun u _ => ∃ w ∈ Submodule.span ℤ C, matrix_linear_exists_lem_470 l w = u) (by rintro _ ⟨w, k, e⟩; exact ⟨w, Submodule.subset_span k, e⟩)
    ⟨0, zero_mem _, by ext; simp⟩ (fun _ _ _ _ ⟨w, k, e⟩ ⟨w', k', e'⟩ => ⟨_, add_mem k k', by rw [← e, ← e']; ext; simp⟩)
    (fun s _ _ ⟨w, k, e⟩ => ⟨_, Submodule.smul_mem _ (s.cast : ℤ) k, by
      rw [← e]; ext; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, ZMod.intCast_cast, ZMod.cast_id', id]⟩) u.2
  exact ⟨w, k, fun i => by_contra fun q => q (b ⟨i, fun z => q (z w)⟩ w fun z => m
    (Set.mem_biUnion (Finset.mem_univ (⟨i, fun z => q (z w)⟩ : {i // ¬ ∀ w, P i w})) (show u.1 ∈ _ from e ▸ z)))⟩
theorem abs_eq_lem_962 {C : Set (CoreArithmeticNs1920 n ℤ)} {P : CoreArithmeticNs1920 n ℤ → Prop} {q : Prop} (h : q → MatrixLinearOneNs2 C l P) : MatrixLinearOneNs2 C l fun w => q → P w := by
  by_cases k : q
  exacts [Or.imp (fun a w _ => a w) (fun ⟨K, a, b⟩ => ⟨K, a, fun w m _ => b w m⟩) (h k), .inl fun _ a => absurd a k]
theorem abs_prop_lem_50 (α : D.core_arithmetic_eq_of_matrix_lem_476 3) {P P' : CoreArithmeticNs1920 D.n ℤ → Prop} (k : ∀ w, P (α.1.1 * w * α.1⁻¹.1) → P' w)
    (h : MatrixLinearOneNs2 {w | IsSumExistsPred54 D (arithmeticAction α.1 y) (α.1.1 * v * α.1⁻¹.1) w} l P) : MatrixLinearOneNs2 {w | IsSumExistsPred54 D y v w} l P' := by
  refine h.imp (fun a w => k w (a _)) fun ⟨K, ⟨w, a, b⟩, c⟩ => ⟨K.comap (LinearMap.mulRight _ (matrix_linear_exists_lem_470 l α.1⁻¹.1) ∘ₗ
    LinearMap.mulLeft _ (matrix_linear_exists_lem_470 l α.1.1)), ⟨α.1⁻¹.1 * w * α.1.1, ?_, fun m => b ?_⟩, fun w m => k w (c _ (by rwa [PolynomialRingsNs1260.matrix_eq_lem_990, PolynomialRingsNs1260.matrix_eq_lem_990]))⟩
  · have := matrix_linear_eq_lem_1686 α⁻¹ a
    rw [Subgroup.coe_inv, PolynomialRingsNs1260.matrix_linear_eq_lem_4446, inv_inv] at this
    simpa only [Set.mem_ofPred_eq, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] using this
  · have : matrix_linear_exists_lem_470 l α.1.1 * matrix_linear_exists_lem_470 l (α.1⁻¹.1 * w * α.1.1) * matrix_linear_exists_lem_470 l α.1⁻¹.1 ∈ K := m
    simpa only [← PolynomialRingsNs1260.matrix_eq_lem_990, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] using this

def MatrixLinearNs2072 (Λ : Set (CoreArithmeticNs1920 D.n ℤ)) (a : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∀ z : CoreArithmeticNs1920 D.n ℝ, (∀ u ∈ submoduleDef_294 Λ, Commute u z) → complexAnalyticDef_62 a a z = 0
theorem matrix_linear_iff_lem_452 {z : CoreArithmeticNs1920 D.n ℝ} (h : ∀ u ∈ Λ, Commute (submoduleDef_244 u) z) : ∀ u ∈ submoduleDef_294 Λ, Commute u z := fun u m =>
  sub_eq_zero.1 (matrix_linear_mem_of_submodule_lem_68 (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z) ⊥ (fun u k => sub_eq_zero.2 (h u k)) u m)
theorem matrix_linear_iff_lem_810 (Λ : Set (CoreArithmeticNs1920 D.n ℤ)) : ∃ W : MatrixLinearNs1520 D.n, ∀ a, a ∈ matrixLinearDef_666 W ↔ MatrixLinearNs2072 Λ a := by
  have f : ∀ (φ : ℝ →ₗ[ℚ] ℚ) (A : CoreArithmeticNs1920 D.n ℝ) (z : CoreArithmeticNs1920 D.n ℚ), (A * submoduleMatrixMatrixDef_2 z).map φ = A.map φ * z ∧ (submoduleMatrixMatrixDef_2 z * A).map φ = z * A.map φ :=
    fun φ A z => by
      constructor <;> ext <;> simp only [submoduleMatrixMatrixDef_2, mul_apply, map_apply, map_sum] <;> refine Finset.sum_congr rfl fun k _ => ?_
      · rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
      · rw [← Rat.smul_def, map_smul, smul_eq_mul]
  have t : ∀ u : CoreArithmeticNs1920 D.n ℤ, submoduleDef_244 u = submoduleMatrixMatrixDef_2 (u.map Int.cast) := fun u => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  refine ⟨⨅ (z : CoreArithmeticNs1920 D.n ℚ) (_ : ∀ u ∈ Λ, Commute (u.map Int.cast) z),
    LinearMap.eqLocus (LinearMap.mulRight ℚ z ∘ₗ matrixDef_478 D.L ℚ) (LinearMap.mulLeft ℚ z ∘ₗ matrixDef_478 D.L ℚ), fun a => ⟨fun m z c => ?_, fun h => ?_⟩⟩
  · refine sub_eq_zero.2 ((submodule_iff_lem_198 (W := LinearMap.eqLocus (LinearMap.mulRight ℝ z ∘ₗ matrixDef_478 D.L ℝ) (LinearMap.mulLeft ℝ z ∘ₗ matrixDef_478 D.L ℝ))).2
      (fun b k => ?_) m)
    change ad D.L ℝ _ * z = z * ad D.L ℝ _
    rw [matrix_eq_lem_2154]
    refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 k (z.map φ)) fun u q =>
      (f φ z _).2.symm.trans ((congrArg (·.map φ) (t u ▸ (c _ (submodule_mem_lem_328 q)).eq)).trans (f φ z _).1)
    rw [map_sub, sub_eq_zero]
    exact congrFun₂ ((f φ z _).2.trans (Eq.trans this (f φ z _).1.symm)) i j
  · refine matrix_linear_iff_lem_1258.2 fun φ => (Submodule.mem_iInf _).2 fun z => (Submodule.mem_iInf _).2 fun c => ?_
    have e : (ad D.L ℝ a).map φ = ad D.L ℚ (φ ∘ a) := by
      ext; simp [ad, Matrix.sum_apply, mul_comm (a _), ← zsmul_eq_mul, mul_comm (φ _)]
    have := congrArg (·.map φ) (sub_eq_zero.1 (h (submoduleMatrixMatrixDef_2 z) (matrix_linear_iff_lem_452 fun u q => by
      rw [t]; exact (matrix_eq_lem_2850 _ _).symm.trans ((congrArg submoduleMatrixMatrixDef_2 (c u q).eq).trans (matrix_eq_lem_2850 _ _)))))
    exact show ad D.L ℚ (φ ∘ a) * z = z * ad D.L ℚ (φ ∘ a) from e ▸ (f φ _ z).1.symm.trans (Eq.trans this (f φ _ z).2)
theorem MatrixLinearNs2072.ad (st : Stab (complexAnalyticDef_62 y y) Λ) (h : MatrixLinearNs2072 Λ x) : MatrixLinearNs2072 Λ (ad D.L ℝ y *ᵥ x) := fun z c => by
  have a := h z c
  have b := h (complexAnalyticDef_62 y y z) fun u m => by
    have p := (c u m).eq
    have q := (c _ (st u m)).eq
    rw [core_arithmetic_eq_lem_20202] at q ⊢
    change _ * _ = _ * _
    linear_combination (norm := noncomm_ring) PureShimura.ad D.L ℝ y * p - p * PureShimura.ad D.L ℝ y - q
  simp only [core_arithmetic_eq_lem_20202, matrix_linear_eq_lem_4996] at a b ⊢
  linear_combination (norm := noncomm_ring) PureShimura.ad D.L ℝ y * a - a * PureShimura.ad D.L ℝ y - b
def ArtinGaloisNs842 (𝒯 : Set (Bool → IsPolynomialRingsEqPred490 D.n ℝ)) (v : CoreArithmeticNs1920 D.n ℤ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∃ V W, D.CoreArithmeticNs236 V y ∧ V ≠ ⊥ ∧ V ≤ W ∧ matrixLinearDef_666 W ⊓ D.pp y ≤ matrixLinearDef_666 V ∧
  (∀ t ∈ 𝒯, D.ArtinGaloisNs1668 W (t false)) ∧ ∀ a ∈ matrixLinearDef_666 V, complexAnalyticDef_62 a a (submoduleDef_244 v) = 0
theorem sumDef (lv : F.CanonicalHeights) (F : ConvexMeasureNs1988 ρ 𝒯) {s} (hs : s ∈ 𝒯) (i : MatrixLinearNs92 (ρ false) (ρ false) Λ) (st : Stab (complexAnalyticDef_62 (s false) (s false)) Λ)
    (t : D.CoreArithmeticNs236 V (s false)) (e : ∀ a ∈ D.pp (s false), a ∈ matrixLinearDef_666 V ↔ MatrixLinearNs2072 Λ a) (b : MatrixLinearNs2072 Λ x) (ne : ad D.L ℝ (s false) *ᵥ x ≠ 0)
    (z : ∀ a ∈ matrixLinearDef_666 V, complexAnalyticDef_62 a a (submoduleDef_244 v) = 0) : ArtinGaloisNs842 𝒯 v (s false) := by
  obtain ⟨W, m⟩ := matrix_linear_iff_lem_810 Λ
  have artin_galois_le_lem_2234 : D.Sub W := fun a p a' p' => matrix_linear_iff_lem_854.1 ((m _).2 fun z c => by
    have u := (m _).1 (submodule_iff_lem_144 p) z c
    have u' := (m _).1 (submodule_iff_lem_144 p') z c
    rw [← matrix_linear_eq_lem_6016]
    simp only [core_arithmetic_eq_lem_20202, matrix_linear_eq_lem_4996] at u u' ⊢
    linear_combination (norm := noncomm_ring) ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 a) * u' + u * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 a') - ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 a') * u - u' * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 a))
  have k := @matrix_linear_mem_lem_2658 _ _ _ _ _ lv F W fun γ a p => matrix_linear_iff_lem_854.1 (by
    rw [WittSubspaceNs26.matrix_eq_lem_522, WittSubspaceNs26.matrix_linear_eq_lem_8040]
    refine (m _).2 fun z c => ?_
    have g := polynomial_rings_eq_lem (ρ false γ)
    have g' := IsSubmoduleAbsExistsPred2 (ρ false γ)
    have := (m _).1 (submodule_iff_lem_144 p) (submoduleDef_244 (ρ false γ)⁻¹.1.1 * z * submoduleDef_244 (ρ false γ).1.1) fun u q => by
      have := (c _ (matrix_linear_mem_lem_2478 (i γ) u q)).eq
      change _ * _ = _ * _
      generalize submoduleDef_244 (ρ false γ).1.1 = A, submoduleDef_244 (ρ false γ)⁻¹.1.1 = B at *
      linear_combination (norm := noncomm_ring) B * this * A - g' * u * B * z * A + B * z * A * u * g'
    rw [core_arithmetic_eq_lem_20202] at this ⊢
    rw [matrix_linear_eq_lem_1678 lv]
    generalize submoduleDef_244 (ρ false γ).1.1 = A, submoduleDef_244 (ρ false γ)⁻¹.1.1 = B, ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 a) = X at *
    linear_combination (norm := noncomm_ring) A * this * B - A * X * B * z * g + g * z * A * X * B)
  refine ⟨V, W, t, fun h0 => ne ?_, t.2 W artin_galois_le_lem_2234 fun a p => (m a).2 ((e a p.2).1 p.1), fun a p => (e a p.2).2 ((m a).1 p.1),
    fun τ hτ => ⟨(F.mem τ hτ).1 _, artin_galois_le_lem_2234, fun a p => ?_⟩, z⟩
  · refine (submodule_iff_lem_198 (U := V) (W := ⊥)).2 (fun w k => ?_) ((e _ ⟨_, rfl⟩).2 (b.ad st))
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · rw [← sub_add_cancel (τ false) (s false), matrix_linear_eq_lem_7480, add_mulVec]
    exact add_mem (k hτ hs (submodule_iff_lem_144 p)) ((m _).2 (((m _).1 (submodule_iff_lem_144 p)).ad st))

end PureShimura.MatrixLinearNs1216.MatrixLinearNs494
