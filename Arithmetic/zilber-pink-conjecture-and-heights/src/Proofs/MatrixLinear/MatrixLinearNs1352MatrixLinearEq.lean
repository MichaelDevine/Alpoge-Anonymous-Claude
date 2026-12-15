import Proofs.SchemesCurves.MatrixLinearNs1352PolynomialRingsMem
import Proofs.CoreArithmetic.MatrixLinearNs1352CoreArithmeticEqPart2
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.MatrixLinearNs1352
open Matrix MvPowerSeries CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs1734.MatrixLinearNs1352
open W.MatrixLinearNs852 (mono matrix_linear_eq_lem_8390 IsCoreArithmeticExistsPred22 mvpoly_poly_eq_lem_20)

theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β] : ∃ K : ℕ, ∀ (B : ℝ) (M : Matrix ρ (Option α) ℂ)
    (M' : Matrix ρ β ℂ) (x : α → ℂ), 1 ≤ B → (∀ i j, ArtinGaloisNs2100 B (M i j)) → (∀ i j, ArtinGaloisNs2100 B (M' i j)) →
    (∀ u, (∃ c, M *ᵥ u = M' *ᵥ c) ↔ ∀ i, u (some i) = u none * x i) → ∀ i, ArtinGaloisNs2100 (K * B) (x i) := by
  obtain ⟨K, h⟩ := proj ρ (Option α) β
  set r := Fintype.card (Option α)
  refine ⟨r * (K + r), fun B M M' x WittSubspaceNs1172 a b c i => ?_⟩
  obtain ⟨L, l1, sqrtNormIntegralDef⟩ := h B M M' WittSubspaceNs1172 a b
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := IsCoreArithmeticExistsPred22 (j := none) (matrix_linear_eq_lem_8390 _ _ L _ r (by positivity) l1
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le) (fun o => o.elim 1 x)
    (congrFun ((sqrtNormIntegralDef _).1 ((c _).2 fun i => (one_mul _).symm)))) one_ne_zero
  refine card_eq_lem_560 ⟨_, v0, v2 none, (c v).1 ((sqrtNormIntegralDef v).2 (funext v1)) i ▸ v2 _⟩ ?_
  have abelianHeightsDef_526 : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left WittSubspaceNs1172 (mul_nonneg abelianHeightsDef_526 abelianHeightsDef_526)]

section
variable {A : Type} [CommRing A]
theorem ideal_submodule_abs_exists_lem_2 (D : MatrixLinearRingNs4 A) {I : Ideal A} (k : ℕ) {f : A} (h : f ∈ I ^ (k + 1)) : D f ∈ I ^ k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rw [convex_measure_eq_lem_918]
    exact add_mem (matrix_linear_mem_lem_1880 ha (ih hb)) (Ideal.mul_mem_right _ _ hb)
theorem sum_eq_lem_1824 {κ : Type} [Fintype κ] (c : κ → A) (d : κ → MatrixLinearRingNs4 A) : ∃ D : MatrixLinearRingNs4 A, ∀ f, D f = ∑ j, c j * d j f :=
  ⟨∑ j, c j • d j, fun f => (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := A) (M := A)) (fun j => c j • d j) _) f).trans (Finset.sum_apply _ _ _)⟩
theorem coeff_deg_iff_lem {σ : Type} [Fintype σ] {k : ℕ} {f : MvPowerSeries σ A} : f ∈ IsIdealCoeffSumIffPred σ A ^ k ↔ ∀ ν : σ →₀ ℕ, ν.degree < k → coeff ν f = 0 := by
  have := submodule_iff_lem_6 (σ := σ) (⊥ : Ideal A) k f
  rw [Ideal.map_bot, bot_sup_eq] at this
  refine this.trans (forall_congr' fun ν => ?_)
  by_cases h : ν.degree < k
  · rw [← Ideal.zero_eq_bot, zero_pow (by omega), Ideal.zero_eq_bot, Ideal.mem_bot, imp_iff_right h]
  · simp [h, Nat.sub_eq_zero_of_le (not_lt.1 h)]
end

variable (s : PolynomialRingsNs1658) {d : ℕ}
def coreArithmeticDef_830 (W : IsPolynomialRingsEqPred490 s.s.N (MatrixLinearNs1250 d ℂ)) (a : IsPolynomialRingsEqPred490 s.s.N ℂ) (c : Fin d → MatrixLinearNs1250 d ℂ) : Prop := ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 →
  (ex s.H (-W) *ᵥ (C ∘ a)) i - ∑ j, c j * matrix_eq_lem_36 j (W i) ∈ IsIdealCoeffSumIffPred (Fin d) ℂ ^ 3
theorem matrix_linear_eq_zero_lem_1086 : ArtinGaloisNs636 s.H s.μ ℂ := (schemes_curves_eq_lem_1142 s).map (algebraMap ℚ ℂ)
variable {s} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l} {q : CoreArithmeticNs1920 s.s.N ℂ} {W Z : IsPolynomialRingsEqPred490 s.s.N (MatrixLinearNs1250 d ℂ)} {a b : IsPolynomialRingsEqPred490 s.s.N ℂ} {c : Fin d → MatrixLinearNs1250 d ℂ}
theorem core_arithmetic_prop_of_prime_zmod_lem_10 {A B : Type} [CommRing A] [CommRing B] {u : IsPolynomialRingsEqPred490 s.s.N A} {v : IsPolynomialRingsEqPred490 s.s.N B} (h : AbelianHeightsNs112 s.H s.μ Λ u)
    (e : ∀ i, u i = 0 → v i = 0) : AbelianHeightsNs112 s.H s.μ Λ v := fun i z => h i (mt (e i) z)
theorem matrix_linear_iff_lem_360 {A : Type} [CommRing A] {u : IsPolynomialRingsEqPred490 s.s.N A} (h : AbelianHeightsNs112 s.H s.μ Λ u) : AbelianHeightsNs112 s.H s.μ ⊤ u := fun i z => ⟨(h i z).1, trivial⟩

theorem matrix_linear_iff_lem_1018 (hq : Lie.MatrixLinearNs34 s.H.L q) (hW : AbelianHeightsNs112 s.H s.μ ⊤ W) (IsConvexMeasureExistsPred82 : AbelianHeightsNs112 s.H s.μ ⊤ Z)
    (f : CoreArithmeticNs3732 s.H s.μ (ex s.H (-Z) * q.map C * ex s.H W)) : coreArithmeticDef_830 s W a c ↔ coreArithmeticDef_830 s Z (q *ᵥ a) c := by
  have G : ArtinGaloisNs636 s.H s.μ (MatrixLinearNs1250 d ℂ) := (matrix_linear_eq_zero_lem_1086 s).map C
  have h_step_hyp_61738 : AbelianHeightsNs112 s.H s.μ ⊤ (-Z) := core_arithmetic_prop_of_prime_zmod_lem_10 IsConvexMeasureExistsPred82 fun i => neg_eq_zero.2
  have h_norm_hyp_138 : AbelianHeightsNs112 s.H s.μ ⊤ (-W) := core_arithmetic_prop_of_prime_zmod_lem_10 hW fun i => neg_eq_zero.2
  obtain ⟨k, hk⟩ : ∃ k, k = ex s.H (-Z) * q.map C * ex s.H W := ⟨_, rfl⟩
  have abelian_heights_le_lem_112 : IsArtinGaloisNeZeroPred6 s.H ⊤ k := hk ▸ linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 (G.linear_recurrence_eq_lem_116 h_step_hyp_61738) (polynomial_rings_prop_lem_392 (g := q) (Λ := ⊤) ⟨hq, fun _ _ _ => trivial⟩ C)) (G.linear_recurrence_eq_lem_116 hW)
  rw [← hk] at f
  have h1 : ∀ j i, s.H.wt i ⬝ᵥ s.μ = -1 → (k *ᵥ (matrix_eq_lem_36 j ∘ W)) i = matrix_eq_lem_36 j (Z i) := fun j i w => by
    have l1 : AbelianHeightsNs112 s.H s.μ ⊤ (matrix_eq_lem_36 j ∘ (-Z)) := core_arithmetic_prop_of_prime_zmod_lem_10 h_step_hyp_61738 fun i e => (congrArg (matrix_eq_lem_36 j) e).trans (map_zero _)
    have e : k.map (matrix_eq_lem_36 j) = ad s.H.L _ (k *ᵥ (matrix_eq_lem_36 j ∘ W) + matrix_eq_lem_36 j ∘ (-Z)) * k := by
      rw [L.matrix_linear_eq_lem_7480, add_mul, ← abelian_heights_le_lem_112.1.2, hk, matrix_eq_zero_lem_228, matrix_eq_zero_lem_228, polynomial_rings_exists_lem_76 G _ h_step_hyp_61738 l1, polynomial_rings_exists_lem_76 G _ hW (core_arithmetic_prop_of_prime_zmod_lem_10 hW fun i e =>
        (congrArg (matrix_eq_lem_36 j) e).trans (map_zero _)), show (q.map C).map (matrix_eq_lem_36 j) = 0 from Matrix.ext fun _ _ => deriv_prime_eq_zero_lem_2 j _,
        (G.linear_recurrence_eq_lem_116 h_step_hyp_61738).1.2, G.combinatorics_graph_eq_lem_158 h_step_hyp_61738 l1]
      noncomm_ring
    have := G.schemesCurvesDef_666 (matrix_linear_iff_of_matrix_lem_60.1 (linear_recurrence_eq_of_det_lem_2 f (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112).isRegular (e ▸ show CoreArithmeticNs3732 s.H s.μ (k.map (matrix_eq_lem_36 j)) from fun a b h => (congrArg (matrix_eq_lem_36 j) (f a b h)).trans (map_zero _)))) i
    refine eq_of_add_neg_eq_zero ((congrArg _ (map_neg (matrix_eq_lem_36 j) (Z i)).symm).trans (by_contra fun z => ?_))
    have : 0 ≤ s.H.wt i ⬝ᵥ s.μ := this z
    omega
  have h2 : ∀ {g : CoreArithmeticNs1920 _ (MatrixLinearNs1250 d ℂ)} {v}, CoreArithmeticNs3732 s.H s.μ g → (∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → v i ∈ IsIdealCoeffSumIffPred (Fin d) ℂ ^ 3) →
      ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (g *ᵥ v) i ∈ IsIdealCoeffSumIffPred (Fin d) ℂ ^ 3 := fun f h i w => core_arithmetic_mem_lem_602 _ _ fun j z => h j (by
    have := not_lt.1 (mt (f i j) z)
    have := abs_le.1 (G.w j)
    omega)
  let v := ex s.H (-W) *ᵥ (C ∘ a) - ∑ j, c j • (matrix_eq_lem_36 j ∘ W)
  have h3 : ∀ i, v i = (ex s.H (-W) *ᵥ (C ∘ a)) i - ∑ j, c j * matrix_eq_lem_36 j (W i) := fun i => by simp [v]
  have h4 : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (k *ᵥ v) i = (ex s.H (-Z) *ᵥ (C ∘ (q *ᵥ a))) i - ∑ j, c j * matrix_eq_lem_36 j (Z i) := fun i w => by
    have := G.core_arithmetic_eq_lem_22888 h_norm_hyp_138
    rw [neg_neg] at this
    rw [mulVec_sub, mulVec_sum, Pi.sub_apply, Finset.sum_apply]
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, h1 _ i w]
    rw [mulVec_mulVec, hk, mul_assoc, this, mul_one, ← mulVec_mulVec, linear_recurrence_eq_lem_50]
  refine ⟨fun h i w => h4 i w ▸ h2 f (fun i w => (h3 i).symm ▸ h i w) i w, fun h i w => ?_⟩
  have := h2 (det_eq_lem f (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112)) (fun i w => (h4 i w).symm ▸ h i w) i w
  rwa [mulVec_mulVec, nonsing_inv_mul _ (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112), one_mulVec, h3] at this

section
variable (hd : matrixDef_2 s Λ = d) (IsConvexMeasureExistsPred82 : AbelianHeightsNs112 s.H s.μ Λ Z)
  (inj : Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec)
include hd IsConvexMeasureExistsPred82 inj

theorem artin_galois_le_of_submodule_sum_lem {v : IsPolynomialRingsEqPred490 s.s.N (MatrixLinearNs1250 d ℂ)} (h : AbelianHeightsNs112 s.H s.μ Λ v) : ∃ c : Fin d → MatrixLinearNs1250 d ℂ, ∀ i, v i = ∑ j, c j * matrix_eq_lem_36 j (Z i) := by
  have e := (Finite.equivFinOfCardEq hd).symm
  have sj : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ → ∃ a, (e a).1 = i := fun i w =>
    (e.surjective ⟨i, w⟩).imp fun _ => congrArg Subtype.val
  have z : ∀ i, ¬ (s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ) → Z i = 0 := fun i h => by_contra fun y => h (IsConvexMeasureExistsPred82 i y)
  have u : IsUnit (of fun a j => matrix_eq_lem_36 j (Z (e a).1)).det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
      show constantCoeff.mapMatrix (of fun a j => matrix_eq_lem_36 j (Z (e a).1)) = of fun a j => coeff (Finsupp.single j 1) (Z (e a).1) from
        Matrix.ext fun a j => show constantCoeff (pderiv j (Z (e a).1)) = _ by simpa using coeff_pderiv (i := j) (Z (e a).1) 0]
    refine fun x y l => inj (funext fun i => ?_)
    by_cases w : s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ
    · obtain ⟨a, rfl⟩ := sj i w
      exact congrFun l a
    · simp [mulVec, dotProduct, z i w]
  obtain ⟨c, hc⟩ : ∃ c, (of fun a j => matrix_eq_lem_36 j (Z (e a).1)) *ᵥ c = fun a => v (e a).1 :=
    ⟨(of fun a j => matrix_eq_lem_36 j (Z (e a).1))⁻¹ *ᵥ fun a => v (e a).1, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩
  refine ⟨c, fun i => ?_⟩
  by_cases w : s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ
  · obtain ⟨a, rfl⟩ := sj i w
    rw [← show _ = v (e a).1 from congrFun hc a]
    simp only [mulVec, dotProduct, of_apply, mul_comm]
  · simp only [z i w, show v i = 0 from by_contra fun y => w (h i y), map_zero, mul_zero, Finset.sum_const_zero]

theorem polynomial_rings_le_lem_78 (CoreArithmeticNs3124 : ∀ i, constantCoeff (Z i) = 0) {i} (h : (ex s.H (-Z) *ᵥ (C ∘ b)) i ∈ IsIdealCoeffSumIffPred (Fin d) ℂ ^ 3) {Y : IsPolynomialRingsEqPred490 s.s.N ℂ}
    (hY : AbelianHeightsNs112 s.H s.μ Λ Y) : (ex s.H Y *ᵥ b) i = 0 := by
  have G : ArtinGaloisNs636 s.H s.μ (MatrixLinearNs1250 d ℂ) := (matrix_linear_eq_zero_lem_1086 s).map C
  have val_fld_2586 : AbelianHeightsNs112 s.H s.μ Λ (C ∘ Y : IsPolynomialRingsEqPred490 _ (MatrixLinearNs1250 d ℂ)) := core_arithmetic_prop_of_prime_zmod_lem_10 hY fun i e => (congrArg C e).trans (map_zero _)
  obtain ⟨c, hc⟩ := artin_galois_le_of_submodule_sum_lem hd IsConvexMeasureExistsPred82 inj (v := -(C ∘ Y)) (core_arithmetic_prop_of_prime_zmod_lem_10 val_fld_2586 fun i => neg_eq_zero.2)
  obtain ⟨D, hD⟩ := sum_eq_lem_1824 c matrix_eq_lem_36
  have e : D ∘ (-Z) = C ∘ Y := funext fun i => (map_neg D _).trans (by rw [hD, ← hc]; exact neg_neg _)
  have st : ∀ b : IsPolynomialRingsEqPred490 _ ℂ, D ((ex s.H (-Z) *ᵥ (C ∘ b)) i) = (ex s.H (-Z) *ᵥ (C ∘ (ad s.H.L ℂ Y *ᵥ b))) i := fun b => by
    have := congrFun (cont_has_deriv_eventually_lem D (ex s.H (-Z)) (C ∘ b)) i
    rwa [polynomial_rings_exists_lem_76 G D (Z := -Z) (core_arithmetic_prop_of_prime_zmod_lem_10 IsConvexMeasureExistsPred82 fun i => neg_eq_zero.2) (e ▸ val_fld_2586), e, show D ∘ C ∘ b = 0 from funext fun j => by simp [hD, deriv_prime_eq_zero_lem_2],
      mulVec_zero, add_zero, ← mulVec_mulVec, matrix_sum_eq_lem_132, linear_recurrence_eq_lem_50] at this
  have c0 : ∀ (b : IsPolynomialRingsEqPred490 _ ℂ) k, (ex s.H (-Z) *ᵥ (C ∘ b)) i ∈ IsIdealCoeffSumIffPred (Fin d) ℂ ^ (k + 1) → b i = 0 := fun b k h => by
    have := congrFun (linear_recurrence_eq_lem_50 constantCoeff (ex s.H (-Z)) (C ∘ b)) i
    rw [G.linear_recurrence_eq_lem_504, show constantCoeff ∘ (-Z) = 0 from funext fun j => by simp [CoreArithmeticNs3124],
      show ex s.H (0 : IsPolynomialRingsEqPred490 _ ℂ) = 1 by simp [ex, L.sum_eq_zero_lem_176], one_mulVec] at this
    exact (constantCoeff_C _).symm.trans (this.trans (coeff_deg_iff_lem.1 h 0 (by simp)))
  have h1 := ideal_submodule_abs_exists_lem_2 D _ h
  rw [st] at h1
  have h2 := ideal_submodule_abs_exists_lem_2 D _ h1
  rw [st] at h2
  simp only [ex, sq, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, Pi.add_apply, Pi.smul_apply, c0 _ _ h, c0 _ _ h1,
    c0 _ 0 h2, smul_zero, add_zero]

theorem complex_analytic_iff_lem_8 (CoreArithmeticNs3124 : ∀ i, constantCoeff (Z i) = 0) : MatrixLinearNs1736 s Λ b ↔ ∃ c, coreArithmeticDef_830 s Z b c := by
  classical
  refine ⟨fun h => ?_, fun ⟨c, h⟩ Y hY i w => not_imp_comm.1 fun z => polynomial_rings_le_lem_78 hd IsConvexMeasureExistsPred82 inj CoreArithmeticNs3124 ?_ (core_arithmetic_prop_of_prime_zmod_lem_10 hY fun i => neg_eq_zero.2)⟩
  · refine (artin_galois_le_of_submodule_sum_lem hd IsConvexMeasureExistsPred82 inj (v := fun i => if s.H.wt i ⬝ᵥ s.μ = -1 then (ex s.H (-Z) *ᵥ (C ∘ b)) i else 0) fun i z => ?_).imp
      fun c hc i w => by rw [← hc, if_pos w, sub_self]; exact zero_mem _
    obtain ⟨w, z⟩ := ite_ne_right_iff.1 z
    refine ⟨w, by_contra fun y => z ?_⟩
    let U : IsPolynomialRingsEqPred490 s.s.N (MvPolynomial (Fin s.s.N) ℂ) := fun a => if s.H.wt a ⬝ᵥ s.μ = -1 ∧ s.H.wt a ∈ Λ then .X a else 0
    have ev : ∀ {T : Type} [CommRing T] (τ : MvPolynomial (Fin s.s.N) ℂ →+* T), τ ((ex s.H (-U) *ᵥ (MvPolynomial.C ∘ b)) i) =
        (ex s.H (-(τ ∘ U)) *ᵥ (τ ∘ MvPolynomial.C ∘ b)) i := fun τ => by
      have := congrFun (linear_recurrence_eq_lem_50 τ (ex s.H (-U)) (MvPolynomial.C ∘ b)) i
      rw [((matrix_linear_eq_zero_lem_1086 s).map MvPolynomial.C).linear_recurrence_eq_lem_504, show τ ∘ (-U) = -(τ ∘ U) from funext fun j => map_neg τ _] at this
      exact this.symm
    have P0 : (ex s.H (-U) *ᵥ (MvPolynomial.C ∘ b)) i = 0 := MvPolynomial.funext fun x => by
      rw [ev, map_zero, show MvPolynomial.eval x ∘ MvPolynomial.C ∘ b = b from funext fun j => MvPolynomial.eval_C _]
      exact by_contra fun z => y (h _ (fun a e => by_contra fun n => e (by simp [U, n])) i w z)
    have := ev (MvPolynomial.eval₂Hom C Z)
    rw [P0, map_zero, show MvPolynomial.eval₂Hom C Z ∘ MvPolynomial.C ∘ b = C ∘ b from funext fun j =>
      MvPolynomial.eval₂Hom_C _ _ _, show MvPolynomial.eval₂Hom C Z ∘ U = Z from funext fun a => by
        simp only [U, Function.comp_apply]
        split_ifs with n
        · exact MvPolynomial.eval₂Hom_X' _ _ _
        · exact (map_zero _).trans (by_contra fun e => n (IsConvexMeasureExistsPred82 a (Ne.symm e)))] at this
    exact this.symm
  · simpa [show Z i = 0 from by_contra fun y => z (IsConvexMeasureExistsPred82 i y).2] using h i w
end

variable (d) in
abbrev PolynomialRingsNs64 := {ν : Fin d →₀ ℕ // ν.degree < 3}
instance : Fintype (PolynomialRingsNs64 d) := (Finsupp.finite_of_degree_lt 3).fintype
variable (s d) in
abbrev CoreArithmeticNs1732 := {i // s.H.wt i ⬝ᵥ s.μ = -1} × PolynomialRingsNs64 d
variable (W) in
def M₁ : Matrix (CoreArithmeticNs1732 s d) (Fin s.s.N) ℂ := of fun z a => coeff z.2.1 (ex s.H (-W) z.1.1 a)
variable (W) in
def M₂ : Matrix (CoreArithmeticNs1732 s d) (Fin d × PolynomialRingsNs64 d) ℂ := of fun z y => coeff z.2.1 (monomial y.2.1 1 * matrix_eq_lem_36 y.1 (W z.1.1))
def poly_coeff_mem_of_mvpoly_lem (c : Fin d × PolynomialRingsNs64 d → ℂ) (j : Fin d) : MatrixLinearNs1250 d ℂ := ∑ ν : PolynomialRingsNs64 d, C (c (j, ν)) * monomial ν.1 1
theorem coeff_iff_lem_6 {c} : coreArithmeticDef_830 s W a (poly_coeff_mem_of_mvpoly_lem c) ↔ M₁ W *ᵥ a = M₂ W *ᵥ c := by
  simp only [coreArithmeticDef_830, coeff_deg_iff_lem, funext_iff, Prod.forall, Subtype.forall, map_sub, sub_eq_zero, M₁, M₂, poly_coeff_mem_of_mvpoly_lem, mulVec, dotProduct, of_apply,
    map_sum, Function.comp_apply, coeff_mul_C, Finset.sum_mul, mul_assoc, coeff_C_mul, Fintype.sum_prod_type, mul_comm (c _)]
theorem coeff_exists_lem_82 (c : Fin d → MatrixLinearNs1250 d ℂ) : ∃ c', ∀ (W : IsPolynomialRingsEqPred490 s.s.N _) a, coreArithmeticDef_830 s W a c → coreArithmeticDef_830 s W a (poly_coeff_mem_of_mvpoly_lem c') := by
  refine ⟨fun y => coeff y.2.1 (c y.1), fun W a h i w => ?_⟩
  have := add_mem (h i w) (sum_mem (t := Finset.univ) fun j _ => Ideal.mul_mem_right (matrix_eq_lem_36 j (W i)) _
    (show c j - poly_coeff_mem_of_mvpoly_lem (fun y => coeff y.2.1 (c y.1)) j ∈ _ from coeff_deg_iff_lem.2 fun ν e => by
      rw [map_sub, poly_coeff_mem_of_mvpoly_lem, map_sum, Finset.sum_eq_single ⟨ν, e⟩ (fun ν' _ n => by
        rw [coeff_C_mul, coeff_monomial_ne fun e => n (Subtype.ext e.symm), mul_zero]) (by simp), coeff_C_mul,
        coeff_monomial_same, mul_one, sub_self]))
  simpa only [sub_mul, Finset.sum_sub_distrib, sub_add_sub_cancel] using this

variable (s d) in
theorem small : ∃ c : ℕ, ∀ (X : ℝ) (W : IsPolynomialRingsEqPred490 s.s.N (MatrixLinearNs1250 d ℂ)), 2 ≤ X → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → ArtinGaloisNs2100 X ((W i).coeff ν)) →
    (∀ i j, ArtinGaloisNs2100 (X ^ c) (M₁ W i j)) ∧ ∀ i j, ArtinGaloisNs2100 (X ^ c) (M₂ W i j) := by
  let ι := {z : ℝ × IsPolynomialRingsEqPred490 s.s.N (MatrixLinearNs1250 d ℂ) // 2 ≤ z.1 ∧ ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → ArtinGaloisNs2100 z.1 ((z.2 i).coeff ν)}
  have hX : ∀ i : ι, 2 ≤ i.1.1 := fun i => i.2.1
  have a : LinearRecurrenceNs162 (matrixLinearDef_1426 (Fin d) (ArtinGaloisNs1316 hX) (3 + 1)) fun i => i.1.2 := fun a ν e =>
    ⟨1, fun i => by rw [pow_one]; exact i.2.2 a ν (Nat.le_of_lt_succ e)⟩
  have b := LinearRecurrenceNs162.ad (H := s.H) (v := fun i : ι => -i.1.2) fun x => neg_mem (matrix_linear_mem_lem_510 (Nat.le_succ 3) (a x))
  have e : CoreArithmeticNs3780 (matrixLinearDef_1426 (Fin d) (ArtinGaloisNs1316 hX) 3) fun i => ex s.H (-i.1.2) := fun x y => by
    simp only [ex, sq]
    exact add_mem (add_mem (schemes_curves_eq_lem_1850 x y) (b x y)) (mul_mem (schemes_curves_mem_lem_420 hX (b := fun _ => Ring.inverse 2) (ofNat_mem _ 2)
      (funext fun _ => (mul_comm _ _).trans ((matrix_linear_eq_zero_lem_1086 s).map C).IsCoreArithmeticEqPred2)) (b.mul b x y))
  obtain ⟨c, hc⟩ := deriv_norm_eventually_lem hX (fun (z : CoreArithmeticNs1732 s d × (Fin s.s.N ⊕ Fin d × PolynomialRingsNs64 d)) i => z.2.elim (M₁ i.1.2 z.1) (M₂ i.1.2 z.1)) (by
    rintro ⟨z, y | y⟩
    · exact e _ _ _ z.2.2
    · exact mul_mem (matrix_linear_mem_lem_2276 y.2.1 (one_mem _)) (deriv_deg_mem_lem y.1 (a z.1.1)) _ z.2.2)
  exact ⟨c, fun X W h h' => ⟨fun i j => hc (i, .inl j) ⟨(X, W), h, h'⟩, fun i j => hc (i, .inr j) ⟨(X, W), h, h'⟩⟩⟩

theorem core_arithmetic_eq_lem_19974 : IsInjCoeffExistsPred2 := fun s hs => by
  choose c hc using small s
  choose K hK using fun d => proj (CoreArithmeticNs1732 s d) (Fin s.s.N) (Fin d × PolynomialRingsNs64 d)
  choose K' hK' using fun d => matrix_linear_eq_of_mvpoly_poly_lem_8 (CoreArithmeticNs1732 s d ⊕ CoreArithmeticNs1732 s d) (Fin s.s.N) (Fin d × PolynomialRingsNs64 d)
  obtain ⟨n, hn⟩ := Finite.exists_le fun d : Fin (s.s.N + 1) => c d + K d + K' d
  refine ⟨n, fun X Λ q W Z PolynomialRingsNs1210 hq hW IsConvexMeasureExistsPred82 h0 inj f hW' => ?_⟩
  have n1 : c (matrixDef_2 s Λ) + K (matrixDef_2 s Λ) + K' (matrixDef_2 s Λ) ≤ n :=
    hn ⟨matrixDef_2 s Λ, Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans (Nat.card_fin _).le)⟩
  have PolynomialRingsNs1846 : 1 ≤ X := by linarith
  have IsMvpolyPolyCardExistsPred10 : ∀ k : ℕ, c (matrixDef_2 s Λ) + k ≤ n → k * X ^ c (matrixDef_2 s Λ) ≤ X ^ n := fun k h => by
    linarith [tensorPower PolynomialRingsNs1210 k (c (matrixDef_2 s Λ)), pow_le_pow_right₀ PolynomialRingsNs1846 h]
  have t1 := fun a c => matrix_linear_iff_lem_1018 (a := a) (c := c) hq hW (matrix_linear_iff_lem_360 IsConvexMeasureExistsPred82) f
  have t2 := fun b => complex_analytic_iff_lem_8 (b := b) rfl IsConvexMeasureExistsPred82 inj fun i => (h0 i).2
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := hc _ X W PolynomialRingsNs1210 hW'
  refine ⟨?_, fun e hZ' i j => ?_⟩
  · obtain ⟨L, l1, sqrtNormIntegralDef⟩ := hK _ _ _ _ (one_le_pow₀ PolynomialRingsNs1846) abelianHeightsDef_260 complexAnalyticDef_38
    refine ⟨L, fun i j => matrix_linear_eq_lem_3742 (mono (l1 i j) (IsMvpolyPolyCardExistsPred10 _ (by omega))) (by positivity), fun a => ?_⟩
    simp only [← sqrtNormIntegralDef, ← coeff_iff_lem_6, t2, ← t1]
    exact ⟨fun ⟨c, h⟩ => (coeff_exists_lem_82 c).imp fun _ e => e _ _ h, fun ⟨c, h⟩ => ⟨_, h⟩⟩
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hc _ X Z PolynomialRingsNs1210 hZ'
  have q0 : ArtinGaloisNs2100 (X ^ c (matrixDef_2 s Λ)) 0 := matrix_linear_eq_lem_3742 mvpoly_poly_eq_lem_20 (by positivity)
  refine card_eq_lem_560 (hK' _ _ (of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)))
    (fromRows (M₂ W) (M₂ Z)) (fun i => q i j) (one_le_pow₀ PolynomialRingsNs1846) ?_ ?_ (fun u => ?_) i) (IsMvpolyPolyCardExistsPred10 _ (by omega))
  · rintro (r | r) (_ | a)
    exacts [abelianHeightsDef_260 _ _, q0, q0, matrix_linear_mem_lem_1776 _ _]
  · rintro (r | r) a
    exacts [complexAnalyticDef_38 _ _, matrix_linear_ne_zero_lem_38 _ _]
  have m : of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)) *ᵥ u =
      Sum.elim (M₁ W *ᵥ Pi.single j (u none)) (M₁ Z *ᵥ (u ∘ some)) := funext (by
    clear * -
    rintro (r | r) <;> simp only [mulVec, dotProduct, Fintype.sum_option, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, of_apply] <;>
      simp)
  have m' : (∀ i, u (some i) = u none * q i j) ↔ u ∘ some = q *ᵥ Pi.single j (u none) := by
    simp [funext_iff, mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [m, m', fromRows_mulVec, Sum.elim_eq_iff, ← coeff_iff_lem_6]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine sub_eq_zero.1 (hs _ fun Y hY i w => polynomial_rings_le_lem_78 rfl IsConvexMeasureExistsPred82 inj (fun i => (h0 i).2) ?_ (e ▸ hY))
    have := sub_mem (h2 i w) ((t1 _ _).1 h1 i w)
    rwa [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← mulVec_sub, show C ∘ u ∘ some - C ∘ (q *ᵥ Pi.single j (u none)) =
      C ∘ (u ∘ some - q *ᵥ Pi.single j (u none)) from funext fun a => (map_sub _ _ _).symm] at this
  · intro h
    obtain ⟨c, h1⟩ := (t2 (u ∘ some)).1 fun _ _ _ _ _ => e ▸ trivial
    exact (coeff_exists_lem_82 c).imp fun _ e => ⟨e _ _ ((t1 _ _).2 (h ▸ h1)), e _ _ h1⟩

end PureShimura.CoreArithmeticNs1968.MatrixLinearNs1352
