import Proofs.MatrixLinear.AAbsPred2
import Proofs.MatrixLinear.TopSubmoduleMatrixAbs

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
variable {n m r : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {E E' : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : IsPolynomialRingsEqPred490 m ℝ}

theorem artin_galois_exists_lem_988 (h : J ∈ matrix_linear_nonempty_lem_12 L') {x : IsPolynomialRingsEqPred490 m ℂ} (z : ∀ y, B L' x y = 0) : x = 0 :=
  matrix_linear_eq_zero_lem_210 h (ext_iff_mulVec.2 fun y => (z y).trans (zero_mulVec y).symm)
theorem matrix_linear_iff_of_submodule_lem_24 (h : J ∈ matrix_linear_nonempty_lem_12 L') (P : MatrixLinearNs946 L' J E' A ⊤) (t : CoreArithmeticNs1322 L' E A P.e P.f P.c) (cm : CombinatoricsGraphNs366 E) : ∃ π : IsPolynomialRingsEqPred490 m ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 m ℂ,
    (∀ x, π x ∈ CoreArithmeticNs2152 L' P.e P.f) ∧ (∀ w ∈ CoreArithmeticNs2152 L' P.e P.f, π w = w) ∧ (∀ x y, B L' (π x) (π y) = B L' x (π y)) ∧
      (∀ x y, π (B L' x y) = B L' (π x) (π y)) ∧ ∀ σ, CoreArithmeticNs226 E σ (.refl ℂ) → ∀ x, π (S σ x) = S σ (π x) := by
  have i : ∀ x, ∀ w ∈ CoreArithmeticNs2152 L' P.e P.f, B L' x w ∈ CoreArithmeticNs2152 L' P.e P.f := fun x w => polyIdealPrimeDef P (convex_measure_iff_lem_52.2 fun _ => trivial)
  choose u u1 core_arithmetic_eq_lem_20322 using fun j => matrix_linear_exists_lem_22 h (fun _ => t.submodule_mem_lem_180) (i _) matrix_linear_mem_lem_2038 (i (Pi.single j 1))
  obtain ⟨π, p1, p2⟩ : ∃ π : IsPolynomialRingsEqPred490 m ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 m ℂ, (∀ x, π x ∈ CoreArithmeticNs2152 L' P.e P.f) ∧ ∀ x, ∀ w ∈ CoreArithmeticNs2152 L' P.e P.f, B L' (π x) w = B L' x w :=
    ⟨Fintype.linearCombination ℂ u, fun x => show ∑ j, x j • u j ∈ _ from sum_mem fun j _ => Submodule.smul_mem _ _ (u1 j), fun x w a => LinearMap.congr_fun
      (f := (B L').flip w ∘ₗ Fintype.linearCombination ℂ u) (g := (B L').flip w) ((Pi.basisFun ℂ _).ext fun j => by
        have := core_arithmetic_eq_lem_20322 j w a
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
        simpa using this.symm) x⟩
  have ch : ∀ x, ∀ v ∈ CoreArithmeticNs2152 L' P.e P.f, (∀ w ∈ CoreArithmeticNs2152 L' P.e P.f, B L' v w = B L' x w) → π x = v := fun x v a b =>
    sub_eq_zero.1 (artin_galois_exists_lem_988 h fun y => by
      rw [det_sum_eq_of_matrix_lem, ← p2 y _ (sub_mem (p1 x) a), det_sum_eq_of_matrix_lem, map_sub, LinearMap.sub_apply, p2 x _ (p1 y), b _ (p1 y), sub_self, neg_neg])
  refine ⟨π, p1, fun w a => ch w w a fun _ _ => rfl, fun x y => p2 x _ (p1 y), fun x y => ch _ _ (i _ _ (p1 y)) fun w a => ?_,
    fun σ p x => ch _ _ (t.artin_galois_mem_lem_938 cm p (p1 x)) fun w a => ?_⟩
  · rw [eq_sub_of_add_eq (IsDerivExistsPred14 x y w).symm, eq_sub_of_add_eq (IsDerivExistsPred14 (π x) (π y) w).symm, p2 x w a, p2 y w a, p2 x _ (i y w a),
      p2 y _ (i x w a)]
  · rw [← artin_galois_eq_lem_2548 σ w, ← matrix_eq_lem_1498, ← matrix_eq_lem_1498, p2 _ _ (t.artin_galois_mem_lem_938 cm (fun u v w => σ.symm_apply_eq.2 (p u v w).symm) a)]

theorem finrank_submodule_matrix_exists_lem {Θ : Matrix (Fin m) (Fin n) ℂ} {Ω : CoreArithmeticNs1920 n ℤ} {θ : ℂ} (h : ∀ x, Θ *ᵥ coreArithmeticDef_2886 Ω *ᵥ x = θ • Θ *ᵥ x) (h_le_hyp_7984 : θ ∈ E)
    (s : Finset ℂ) (a : ∀ z ∈ s, z ∈ E) : ∃ Q : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ, (∀ v, ArtinGaloisNs846 E v → ArtinGaloisNs846 E (Q v)) ∧
      ∀ (σ : LinearRecurrenceNs94) v, Θ *ᵥ S σ (Q v) = (∏ z ∈ s, (θ - σ z) / (σ θ - σ z)) • Θ *ᵥ S σ v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.id, fun _ => id, by simp⟩
  | insert z s d ih =>
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := ih fun y b => a y (Finset.mem_insert_of_mem b)
    have b := a z (Finset.mem_insert_self _ _)
    refine ⟨(θ - z)⁻¹ • ((coreArithmeticDef_2886 Ω).mulVecLin ∘ₗ Q + -z • Q), fun v c => (((witt_subspace_eq_lem_336 v c).coreArithmeticDef_2886 Ω).add ((witt_subspace_eq_lem_336 v c).smul (neg_mem b))).smul
      (inv_mem (sub_mem h_le_hyp_7984 b)), fun σ v => ?_⟩
    change Θ *ᵥ S σ ((θ - z)⁻¹ • (coreArithmeticDef_2886 Ω *ᵥ Q v + -z • Q v)) = _
    rw [artin_galois_eq_lem_8172, map_add, artin_galois_eq_lem_8172, matrix_eq_lem_1344, mulVec_smul, mulVec_add, mulVec_smul, h, core_arithmetic_exists_lem_182, Finset.prod_insert d, map_inv₀, map_sub, map_neg,
      div_eq_mul_inv (θ - σ z)]
    module

theorem artin_galois_prop_of_submodule_lem_20 (π : IsPolynomialRingsEqPred490 m ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 m ℂ) {θ : ℂ} (i : IsIntegral ℤ θ) {Λ : Submodule ℤ (IsPolynomialRingsEqPred490 m ℂ)}
    (le : ∀ N : AddSubgroup (IsPolynomialRingsEqPred490 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (IsAbsPropPred2 x) ∈ N) → ∀ v ∈ Λ, v ∈ N) : Λ.FG := by
  obtain ⟨F, PolynomialRingsNs1186, MatrixLinearNs1124⟩ : ∃ F : Fin m → Submodule ℤ (IsPolynomialRingsEqPred490 m ℂ), (∀ j, (F j).FG) ∧ ∀ j, ∀ a ∈ Algebra.adjoin ℤ {θ},
      a • π (Pi.single j 1) ∈ F j := ⟨_, fun j => i.fg_adjoin_singleton.map
    ((LinearMap.toSpanSingleton ℂ _ (π (Pi.single j 1))).restrictScalars ℤ), fun j a u => ⟨a, u, rfl⟩⟩
  refine isNoetherian_submodule.1 (isNoetherian_of_fg_of_noetherian _ (Submodule.fg_iSup F PolynomialRingsNs1186)) Λ fun v u =>
    (le (iSup F).toAddSubgroup (fun k x => ?_) v u :)
  rw [pi_eq_sum_univ' (IsAbsPropPred2 x), map_sum, Finset.smul_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, smul_smul]
  exact Submodule.mem_iSup_of_mem j (MatrixLinearNs1124 j _ (mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton ℤ θ) k) (intCast_mem _ (x j))))
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 {π : IsPolynomialRingsEqPred490 m ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 m ℂ} (p : ∀ x y, π (B L' x y) = B L' (π x) (π y)) {θ : ℂ} (i : IsIntegral ℤ θ) :
    ∃ (n : ℕ) (L : MatrixMatrixSumStruct n) (Θ : Matrix (Fin m) (Fin n) ℂ) (φ : Matrix (Fin n) (Fin m) ℤ) (Ω : CoreArithmeticNs1920 n ℤ),
      (Function.Injective fun x => Θ *ᵥ IsAbsPropPred2 x) ∧ (∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y)) ∧ (∀ x, Θ *ᵥ coreArithmeticDef_2886 φ *ᵥ x = π x) ∧
      (∀ x, Θ *ᵥ coreArithmeticDef_2886 Ω *ᵥ x = θ • Θ *ᵥ x) ∧ ∀ N : AddSubgroup (IsPolynomialRingsEqPred490 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (IsAbsPropPred2 x) ∈ N) →
        ∀ j, Θ *ᵥ Pi.single j 1 ∈ N := by
  obtain ⟨Λ, le, g⟩ : ∃ Λ : Submodule ℤ (IsPolynomialRingsEqPred490 m ℂ), (∀ N : AddSubgroup (IsPolynomialRingsEqPred490 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (IsAbsPropPred2 x) ∈ N) →
      ∀ v ∈ Λ, v ∈ N) ∧ ∀ (k : ℕ) x, θ ^ k • π (IsAbsPropPred2 x) ∈ Λ := by
    refine ⟨.span ℤ (Set.range fun q : ℕ × IsPolynomialRingsEqPred490 m ℤ => θ ^ q.1 • π (IsAbsPropPred2 q.2)), fun N a v u => ?_,
      fun k x => Submodule.subset_span ⟨(k, x), rfl⟩⟩
    induction u using Submodule.span_induction with
    | mem x b => obtain ⟨q, rfl⟩ := b; exact a _ _
    | zero => exact zero_mem _
    | add _ _ _ _ b c => exact add_mem b c
    | smul _ _ _ b => exact zsmul_mem b _
  have cl : ∀ ψ : IsPolynomialRingsEqPred490 m ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 m ℂ, (∀ (k : ℕ) x, ψ (θ ^ k • π (IsAbsPropPred2 x)) ∈ Λ) → ∀ v ∈ Λ, ψ v ∈ Λ := fun ψ a v u =>
    AddSubgroup.mem_comap.1 (le (Λ.toAddSubgroup.comap ψ.toAddMonoidHom) (fun k x => AddSubgroup.mem_comap.2 (a k x)) v u)
  have fg := artin_galois_prop_of_submodule_lem_20 π i le
  have c1 := fun (k : ℕ) x => cl (B L' (θ ^ k • π (IsAbsPropPred2 x))) fun l y => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, ← p, ← matrix_eq_lem_230]; exact g _ _
  have c2 := cl (θ • .id) fun k x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_succ']; exact g _ _
  obtain ⟨n, L, Θ, a, b, c⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem (L' := L') fg fun x u y v => by
    simpa only [LinearMap.flip_apply] using cl ((B L').flip y) (fun k x => by rw [LinearMap.flip_apply]; exact c1 k x y v) x u
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (matrix_eq_zero_lem_264 j)⟩
  obtain ⟨φ, hφ⟩ := matrixDef π fun j => (b _).1 (by simpa only [pow_zero, one_smul, matrix_eq_zero_lem_264] using g 0 (Pi.single j 1))
  obtain ⟨Ω, h_step_hyp_61992⟩ := matrixDef (θ • Θ.mulVecLin) fun j => (b _).1 (by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, mulVecLin_apply] using c2 _ (d j))
  exact ⟨n, L, Θ, φ, Ω, a, c, hφ, h_step_hyp_61992, fun N e j => le N e _ (d j)⟩

theorem mvpoly_poly_coeff_eq_lem_76 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) : Top.IsSubmoduleMatrixAbsExistsPred10 := fun m L' J h E' r A P E _ cm le => by
  classical
  have t : CoreArithmeticNs1322 L' E A P.e P.f P.c := { det_eq_lem_342 P with polynomial_rings_mem_lem_312 := fun i k => le ((det_eq_lem_342 P).polynomial_rings_mem_lem_312 i k), supp_coeff_eq_lem_2 := fun i k => le ((det_eq_lem_342 P).supp_coeff_eq_lem_2 i k) }
  obtain ⟨π, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := matrix_linear_iff_of_submodule_lem_24 h P t cm
  obtain ⟨θ, h_le_hyp_7984, core_arithmetic_exists_lem_50, h_step_hyp_47404, h_step_hyp_20378, T, T1, MatrixLinearNs352⟩ := norm_lt_of_prime_lem cm
  obtain ⟨n, L, Θ, φ, Ω, inj, hm, hφ, h_step_hyp_61992, ind⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_le_lem_512 core_arithmetic_exists_lem_50
  have ex : ∀ u v, (∀ σ, Θ *ᵥ S σ u = Θ *ᵥ S σ v) → u = v := fun u v a =>
    sub_eq_zero.1 (finrank_exists_of_card_abs_lem a2 inj _ fun σ => by rw [map_sub, mulVec_sub, a, sub_self])
  have core_arithmetic_eq_zero_lem_780 := finrank_exists_of_card_abs_lem a2 inj
  have h_step_hyp_30912 : ∀ v, π (Θ *ᵥ v) = Θ *ᵥ v := fun v => p2 _
    (matrix_linear_mem_of_submodule_matrix_lem_24 (ind (CoreArithmeticNs2152 L' P.e P.f).toAddSubgroup fun k x => Submodule.smul_mem _ _ (p1 _)) v)
  have fx : ∀ σ : LinearRecurrenceNs94, σ θ = θ → ∀ i j, σ (Θ i j) = Θ i j := fun σ a i j => by
    have := ind ((S σ).toAddMonoidHom.eqLocus (.id _)) (fun k x => show S σ _ = θ ^ k • π (IsAbsPropPred2 x) by
      rw [artin_galois_eq_lem_8172, map_pow, a, ← core_arithmetic_iff_lem_736 σ (h_step_hyp_20378 _ _ a), matrix_linear_eq_lem_7798]) j
    rw [mulVec_single_one] at this
    exact congrFun this i
  have fx' : ∀ σ : LinearRecurrenceNs94, σ θ = θ → ∀ v, S σ (Θ *ᵥ v) = Θ *ᵥ S σ v := fun σ a v =>
    (artin_galois_eq_of_matrix_lem_80 σ v Θ).trans (congrArg (· *ᵥ _) (Matrix.ext (fx σ a)))
  have pl : ∀ σ ρ : LinearRecurrenceNs94, σ θ = ρ θ → ∀ i j, σ (Θ i j) = ρ (Θ i j) := fun σ ρ a i j =>
    ρ.symm_apply_eq.1 (fx (σ.trans ρ.symm) (ρ.symm_apply_eq.2 a) i j)
  have h_step_hyp_30392 : ∀ σ x, Θ *ᵥ S σ (coreArithmeticDef_2886 φ *ᵥ x) = π (S σ x) := fun σ x => by rw [matrix_eq_lem_1344, hφ]
  have polynomialRingsDef_984 : ∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y) := fun σ x y => by rw [matrix_eq_lem_1498, hm]
  have h_le_hyp_2194 : ∀ σ x y, Θ *ᵥ S σ (B L (coreArithmeticDef_2886 φ *ᵥ x) y) = B L' (S σ x) (Θ *ᵥ S σ y) := fun σ x y => by
    rw [polynomialRingsDef_984, h_step_hyp_30392, ← h_step_hyp_30912, core_arithmetic_ne_zero_lem_70]
  obtain ⟨ι, h_step_hyp_53702, ι2⟩ : ∃ ι : IsPolynomialRingsEqPred490 m ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ, (∀ x, ArtinGaloisNs846 E x → ArtinGaloisNs846 E (ι x)) ∧
      ∀ (σ : LinearRecurrenceNs94) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0 := by
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := finrank_submodule_matrix_exists_lem h_step_hyp_61992 h_le_hyp_7984 ((T.image fun τ => τ θ).erase θ) fun z a => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase a)
      exact (cm.2.2 τ θ h_le_hyp_7984).1
    refine ⟨Q ∘ₗ (coreArithmeticDef_2886 φ).mulVecLin, fun x a => witt_subspace_eq_lem_336 _ (a.coreArithmeticDef_2886 φ), fun σ x => (core_arithmetic_exists_lem_182 σ (coreArithmeticDef_2886 φ *ᵥ x)).trans ?_⟩
    rw [h_step_hyp_30392]
    split_ifs with a
    · rw [Finset.prod_eq_one fun z b => by
        rw [a]; exact div_self (sub_ne_zero.2 (a.symm.trans_ne (σ.injective.ne (Finset.ne_of_mem_erase b).symm))), one_smul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun b => a (σ.symm_apply_eq.1 b).symm, Finset.mem_image.2 (T1 σ.symm)⟩)
        (by simp), zero_smul]
  have ιB : ∀ x y, ι (B L' x y) = B L (ι x) (ι y) := fun x y => ex _ _ fun σ => by
    rw [polynomialRingsDef_984, ι2, ι2, ι2]
    split_ifs
    exacts [by rw [matrix_eq_lem_1498, matrix_linear_le_lem_512], by simp]
  have t' : CoreArithmeticNs1322 L E A (ι ∘ P.e) (ι ∘ P.f) P.c := ⟨t.two, fun i z => t.e0 i (by
      have := ι2 (.refl ℂ) (P.e i)
      rw [show ι _ = 0 from z, map_zero, mulVec_zero, if_pos (RingEquiv.refl_apply _ θ)] at this
      exact (this.trans (p2 _ (submodule_mem_lem_332 i))).symm), fun i => h_step_hyp_53702 _ (t.polynomial_rings_mem_lem_312 i), fun i => h_step_hyp_53702 _ (t.supp_coeff_eq_lem_2 i), fun i => ex _ _ fun σ => by
      simp only [Function.comp, ← map_smul, ← t.polynomial_rings_eq_lem_2330, artin_galois_eq_lem_6302, ι2, RingEquiv.trans_apply, poly_ideal_mem_lem_2, h_step_hyp_47404],
    fun i j => by simp only [Function.comp, ← ιB, t.he, map_smul], fun i j d => by simp only [Function.comp, ← ιB, t.coreArithmeticDef_570 i j d, map_zero]⟩
  have F : ∀ σ, ¬ CoreArithmeticNs226 E σ (.refl ℂ) → ∀ x y, B L (S σ (ι x)) (ι y) = 0 := fun σ p x y => core_arithmetic_eq_zero_lem_780 _ fun ρ => by
    rw [polynomialRingsDef_984, artin_galois_eq_lem_6302, ι2, ι2]
    split_ifs with a b
    exacts [(p (h_step_hyp_20378 _ _ (ρ.injective (a.trans b.symm)))).elim, map_zero _, by simp, by simp]
  have IsMatrixLinearEqPred1230 : ∀ (σ : LinearRecurrenceNs94) v, Θ.map σ *ᵥ v = S σ (Θ *ᵥ S σ.symm v) := fun σ v => by rw [artin_galois_eq_of_matrix_lem_80, artin_galois_eq_lem_2548]
  refine ⟨n, L, φ, ⟨?_, fun x => ext_iff_mulVec.2 fun y => inj ?_⟩, matrix_linear_mem_of_matrix_lem_78 T (Θ := fun σ => Θ.map σ) h
    (fun σ => pl (σ.trans val_lt_lem_128) σ ((cm.2.2 σ θ h_le_hyp_7984).2.symm.trans (congrArg σ h_step_hyp_47404))) (fun σ x y => by rw [IsMatrixLinearEqPred1230, IsMatrixLinearEqPred1230, IsMatrixLinearEqPred1230, polynomialRingsDef_984, matrix_eq_lem_1498])
    (fun σ y => by rw [IsMatrixLinearEqPred1230, IsMatrixLinearEqPred1230, matrix_linear_eq_lem_2534, h_le_hyp_2194, matrix_eq_lem_1498, artin_galois_eq_lem_2548 σ (mvpoly_poly_eq_lem_10 J)]) (fun x a => core_arithmetic_eq_zero_lem_780 x fun ρ => ?_) fun x a => core_arithmetic_eq_zero_lem_780 x fun σ => artin_galois_exists_lem_988 h fun y => ?_,
    ?_, t'.mk' cm P.matrix_linear_le_lem_378 (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ _, F σ p _ _⟩) (fun σ i => ex _ _ fun ρ => ?_)
      fun W s a v _ => ?_⟩
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero φ.mulVecLin).2 fun x (z : φ *ᵥ x = 0) => ?_)).trans
      (Module.finrank_fin_fun ℤ)
    have a : π (IsAbsPropPred2 x) = 0 := by
      rw [← hφ, ← matrix_eq_lem_372, z, show IsAbsPropPred2 0 = (0 : IsPolynomialRingsEqPred490 n ℂ) from funext fun _ => Int.cast_zero, mulVec_zero]
    have b := artin_galois_exists_lem_988 h fun y => (gen P (deriv_sum_eq_of_coeff_lem (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) matrix_linear_iff_lem_1272
      (IsAbsPropPred2 x)) (fun σ i => ⟨trivial, show B L' (IsAbsPropPred2 x) (S σ (P.e i)) = 0 by
        rw [← matrix_linear_eq_lem_7798 σ x, ← matrix_eq_lem_1498, ← p2 _ (submodule_mem_lem_332 i), ← core_arithmetic_ne_zero_lem_70, a, map_zero, LinearMap.zero_apply, map_zero]⟩) (convex_measure_iff_lem_52.2 fun _ => trivial : y ∈ core_arithmetic_le_lem ⊤)).2
    exact funext fun i => Int.cast_eq_zero.1 (congrFun b i)
  · simp only [← mulVec_mulVec, matrix_eq_lem_230, matrix_eq_lem_372 φ, hm, hφ, matrix_linear_le_lem_512]
  · obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have := a σ b
    rw [show Θ.map σ = Θ.map ρ.symm from Matrix.ext (pl _ _ c), IsMatrixLinearEqPred1230] at this
    exact by_contra fun d => artin_galois_exists_lem_728 d this
  · rw [det_sum_eq_of_matrix_lem, ← artin_galois_eq_lem_2548 σ y, ← h_le_hyp_2194, det_sum_eq_of_matrix_lem, a, neg_zero, map_zero, mulVec_zero, neg_zero]
  · have c : ∀ z, Commute (Ω.map (Int.cast : ℤ → ℚ)) (ad L ℚ z) := fun z => ext_iff_mulVec.2 fun y => convex_measure_eq_lem_6694 (ex _ _ fun σ => by
      simp only [← mulVec_mulVec, matrix_eq_lem_2240, matrix_eq_lem_2252, matrix_eq_lem_1344, h_step_hyp_61992, polynomialRingsDef_984, map_smul])
    rw [← (Pi.basisFun ℚ _).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := ind (AddSubgroup.map (AddMonoidHom.mk' (fun y => Θ *ᵥ coeff_deg_sum_mem_lem y) fun x y =>
      (congrArg _ (funext fun _ => Rat.cast_add _ _)).trans (mulVec_add _ _ _)) (Submodule.span ℚ _).toAddSubgroup) (fun k x =>
      ⟨_, Submodule.subset_span (s := {v | ∃ (ω : CoreArithmeticNs1920 n ℚ) (x : IsPolynomialRingsEqPred490 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
        v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ⟨_, submoduleDef_248 x, fun z => (c z).pow_left k, rfl⟩, show Θ *ᵥ coeff_deg_sum_mem_lem _ = _ by
        induction k with
        | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul, matrix_eq_lem_2252, hφ]; exact congrArg π (funext fun _ => Rat.cast_intCast _)
        | succ k ih => rw [pow_succ', ← mulVec_mulVec, matrix_eq_lem_2252, h_step_hyp_61992, ih, pow_succ', mul_smul]⟩) j
    rwa [Pi.basisFun_apply, ← convex_measure_eq_lem_6694 (ex _ _ fun σ => by rw [matrix_linear_eq_lem_1762, matrix_linear_eq_lem_1762, matrix_mem_lem_142]; exact y2 : coeff_deg_sum_mem_lem y = coeff_deg_sum_mem_lem (Pi.single j 1))]
  · rw [matrix_linear_eq_lem_2534, h_le_hyp_2194, artin_galois_eq_lem_8172, mulVec_smul, artin_galois_eq_lem_6302, Function.comp, ι2]
    split_ifs
    exacts [by rw [← core_arithmetic_ne_zero_lem_70, ← matrix_linear_le_lem_512, ← artin_galois_eq_lem_6302, ← matrix_eq_lem_1498, matrix_linear_eq_lem_5466, artin_galois_eq_lem_8172, map_smul], by simp]
  · rw [ex v (∑ τ ∈ T, S τ (ι (Θ *ᵥ S τ.symm v))) fun ρ => ?_]
    · exact sum_mem fun τ _ => a τ _ (core_arithmetic_prop_lem_1694 (artin_galois_prop_lem_1438 ιB matrix_linear_mem_lem_2038) (fun i => ⟨submodule_mem_lem_332 i, submodule_le_lem_174 i⟩) (Set.mem_of_eq_of_mem (h_step_hyp_30912 _).symm (p1 _)))
    obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have d : (σ.trans ρ) θ = θ := ρ.eq_symm_apply.1 c
    rw [map_sum, mulVec_sum, Finset.sum_eq_single_of_mem σ b fun τ u w => by
      rw [artin_galois_eq_lem_6302, ι2, if_neg fun e => w (MatrixLinearNs352 τ u σ b (ρ.injective (e.trans d.symm)))], artin_galois_eq_lem_6302, ι2, if_pos d, fx' _ d, h_step_hyp_30912, ← artin_galois_eq_lem_6302, artin_galois_eq_lem_2548]

end PureShimura.LT.A
