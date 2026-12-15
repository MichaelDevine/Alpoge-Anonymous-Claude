import Proofs.ArtinGalois.PolynomialRingsNs2102CoreArithmeticInj
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.ArtinGalois.OptimalSubvarietiesCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs2102.CoreArithmeticNs2896
open PureShimura PureShimura.PolynomialRingsNs280 MvPolynomial
open CombinatoricsGraphNs1064 (idealIdealDef IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (schemesCurvesDef_654 polynomial_rings_mem_lem_578 core_arithmetic_eq_lem_24950 matrix_eq_lem_372 mvpoly_poly_coeff_le_lem_62 CoreArithmeticNs3660 artin_galois_lt_of_sum_lem)
open AbelianHeightsNs16 (CoreArithmeticNs1810)
variable {D : PolynomialRingsNs280} {M N w : ℕ} {Γ : Subgroup (matrixLinearDef_768 D.n)} {α β γ δ : matrixLinearDef_768 D.n} {μ : Type} {u : IsPolynomialRingsEqPred490 D.n ℝ → Fin N → μ → ℂ}
  {o q q' : Fin N}

theorem poly_tot_deg_mem_of_mvpoly_lem {ι : Type} {e : ℕ} {P : MvPolynomial ι ℂ} {x : ι → ℂ} {a : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = s ^ e * a) :
    eval x (homogeneousComponent e P) = a := by
  have q := congrArg (·.coeff e) (Polynomial.eq_of_infinite_eval_eq
    (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i P))) (Polynomial.monomial e a)
    ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
      rw [Set.mem_setOf, Polynomial.eval_monomial, mul_comm, ← h s s0, Polynomial.eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans (congrArg _ (sum_homogeneousComponent P)))
      rw [Polynomial.eval_monomial, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (homogeneousComponent_isHomogeneous i P), mul_comm]))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at q
  split_ifs at q with m
  · exact q
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using m), map_zero, q]

theorem core_arithmetic_eq_lem_15990 {κ ν ι : Type} (Ψ : MvPolynomial (κ ⊕ Option ν) ℂ) (f : κ → ι) (T : MvPolynomial ι ℂ) (t : ν → ℂ) (z : ι → ℂ) :
    eval z (aeval (Sum.elim (fun i => X (f i)) fun o => o.elim T fun a => C (t a)) Ψ) = ev Ψ (z ∘ f) (eval z T) t := by
  unfold ev
  induction Ψ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => simp only [map_mul, u]; rcases i with i | _ | i <;> simp

theorem submodule_eq_lem_418 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (a : IsMatrixLinearEqPred634 D.L D.y₀ β) (h : CombinatoricsGraphNs820 D w u α o q) (h' : CombinatoricsGraphNs820 D w u β q q') : CombinatoricsGraphNs820 D w u (α * β) o q' := fun y m => by
  rw [core_arithmetic_eq_lem_24950, h _ (polynomial_rings_mem_lem_578 a m), h' y m, matrix_eq_lem_372, (schemesCurvesDef_654 cn a m).2.1, smul_smul, mul_pow]

theorem polynomial_rings_eq_of_inj_lem_14 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (a : IsMatrixLinearEqPred634 D.L D.y₀ β) (i : Function.Injective (u D.y₀)) (h : CombinatoricsGraphNs820 D w u β o q) (h' : CombinatoricsGraphNs820 D w u β o q') :
    q = q' :=
  i (smul_right_injective _ (pow_ne_zero w (schemesCurvesDef_654 cn a mvpoly_poly_coeff_le_lem_62).1) ((h _ mvpoly_poly_coeff_le_lem_62).symm.trans (h' _ mvpoly_poly_coeff_le_lem_62)))

theorem polynomial_rings_eq_lem_5788 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) {φ : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (l : CoreArithmeticNs1810 D Γ w φ) (d : δ ∈ Γ) (e : δ * β = α * γ) (a : IsMatrixLinearEqPred634 D.L D.y₀ α)
    (b : IsMatrixLinearEqPred634 D.L D.y₀ β) (c : IsMatrixLinearEqPred634 D.L D.y₀ γ) {y : IsPolynomialRingsEqPred490 D.n ℝ} (m : y ∈ D.X) :
    idealIdealDef D α w φ (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ w * idealIdealDef D β w φ y := by
  have j := (schemesCurvesDef_654 cn b m).2.1 (IsAbsPropPred2 D δ)
  have a0 := (schemesCurvesDef_654 cn a (polynomial_rings_mem_lem_578 c m)).1
  have matrix_linear_eq_lem_4104 := (schemesCurvesDef_654 cn b m).1
  rw [← matrix_eq_lem_372, e, matrix_eq_lem_372, (schemesCurvesDef_654 cn c m).2.1] at j
  rw [idealIdealDef, idealIdealDef, ← core_arithmetic_eq_lem_24950, ← e, core_arithmetic_eq_lem_24950, l δ d _ (polynomial_rings_mem_lem_578 b m), eq_div_of_mul_eq matrix_linear_eq_lem_4104 j.symm, div_pow, mul_pow]
  field_simp

theorem polynomial_rings_mem_lem_220 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (lv : F.CanonicalHeights) (IsNormLePred22 : ConvexMeasureNs1758 D M w u Γ o) (a : α ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (b : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (h : CombinatoricsGraphNs820 D w u α o q)
    (h' : CombinatoricsGraphNs820 D w u β o q) : α * β⁻¹ ∈ Γ := by
  have d := mul_mem a (inv_mem b)
  have i := IsNormLePred22.2.1 _ mvpoly_poly_coeff_le_lem_62
  have B := (((lv D M).1 _).1 b).1
  obtain ⟨e, he⟩ := IsNormLePred22.1.2 _ d
  obtain ⟨f, hf⟩ := IsNormLePred22.1.2 _ b
  have v := submodule_eq_lem_418 cn B (he o) (hf _)
  rw [inv_mul_cancel_right] at v
  have := he o
  rw [f.injective ((polynomial_rings_eq_of_inj_lem_14 cn (((lv D M).1 _).1 a).1 i v h).trans (polynomial_rings_eq_of_inj_lem_14 cn B i h' (hf o)))] at this
  exact (IsNormLePred22.2.2.2.1 _ d).2 this

theorem IsMvpolyPolyAbsEventuallyPred [Fintype μ] (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (lv : F.CanonicalHeights) {k j i : ℕ} (IsNormLePred22 : ConvexMeasureNs1758 D M (k * j) u Γ o) {χ φ : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
    (c : D.ArtinGaloisNs1316 M (k * 1) χ) (m : φ ∈ D.IsNormAbsExistsPred8) (l : CoreArithmeticNs1810 D Γ (k * (j + 1) * i) φ) (t : μ → ℂ) : ∃ U : _ → Fin N → Fin 2 → ℂ,
      PolynomialRingsNs1658 D M (k * ((j + 1) * (i + 1))) U ∧ ∀ y ∈ D.X, U y o 1 = χ y ^ (j + 1) * φ y ∧
        ∀ q, U y q 0 = χ y ^ ((j + 1) * i + 1) * t ⬝ᵥ u y q := by
  have artinGaloisDef_260 : ∀ {γ}, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M → IsMatrixLinearEqPred634 D.L D.y₀ γ := fun h => (((lv D M).1 _).1 h).1
  choose ρ r1 r2 using IsNormLePred22.2.2.2.2
  refine ⟨fun y q => ![χ y ^ ((j + 1) * i + 1) * t ⬝ᵥ u y q, χ y ^ (j + 1) * idealIdealDef D (ρ q) (k * (j + 1) * i) φ y],
    ⟨fun q => Fin.forall_fin_two.2 ⟨(CoreArithmeticNs3660 D).mul_mem ((CoreArithmeticNs3660 D).pow_mem c.1 _) (artin_galois_lt_of_sum_lem _ fun a => (CoreArithmeticNs3660 D).smul_mem (IsNormLePred22.1.1 q a) (t a)),
      (CoreArithmeticNs3660 D).mul_mem ((CoreArithmeticNs3660 D).pow_mem c.1 _) (((h_step_hyp_5834 D).2.2 _ _ _ (artinGaloisDef_260 (r1 q))).1 m)⟩, fun γ g => ?_⟩, fun y hy => ⟨?_, fun _ => rfl⟩⟩
  · obtain ⟨e, he⟩ := IsNormLePred22.1.2 γ g
    refine ⟨e, fun q y hy => ?_⟩
    have c2 : χ (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ (k * 1) * χ y := c.2 γ g y hy
    simp only [c2, he q y hy, polynomial_rings_eq_lem_5788 cn l (polynomial_rings_mem_lem_220 cn lv IsNormLePred22 (mul_mem (r1 q) g) (r1 _) (submodule_eq_lem_418 cn (artinGaloisDef_260 g) (r2 q) (he q)) (r2 _))
      (inv_mul_cancel_right _ _) (artinGaloisDef_260 (r1 q)) (artinGaloisDef_260 (r1 _)) (artinGaloisDef_260 g) hy, dotProduct_smul, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    congr 1
    · ring
    · congr 1; ring
  · show _ * idealIdealDef D _ _ _ _ = _
    rw [idealIdealDef, l _ ((IsNormLePred22.2.2.2.1 _ (r1 o)).2 (r2 o)) y hy, mul_div_cancel_left₀ _ (pow_ne_zero _ (schemesCurvesDef_654 cn (artinGaloisDef_260 (r1 o)) hy).1)]

theorem core_arithmetic_prop_lem_12 {κ : Type} [Fintype μ] {𝒯 : Finset (Finset κ)} (p : {p // {p} ∈ 𝒯}) (j i : ℕ) (t : μ → ℂ)
    (Q : MvPolynomial (κ ⊕ Option (Fin 2)) ℂ) : ∃ P : MvPolynomial ({p // {p} ∈ 𝒯} × (κ ⊕ μ)) ℂ, ∀ (x : κ → ℂ) v (s a : ℂ),
      a = x p ^ ((j + 1) * i + 1) * t ⬝ᵥ v →
        eval (s • artinGaloisDef_98 𝒯 j x v) P = ev Q ((s * x p ^ j) • x) ((s * x p ^ j) ^ ((j + 1) * (i + 1)) * a) ![1, 0] := by
  refine ⟨aeval (Sum.elim (fun i => X (p, .inl i)) fun o => o.elim ((∑ a, C (t a) * X (p, .inr a)) * X (p, .inl p) ^ ((j + 1) * i + j))
    fun a => C (![1, 0] a)) Q, fun x v s a e => ?_⟩
  have e1 : (s • artinGaloisDef_98 𝒯 j x v) ∘ (fun i => (p, .inl i)) = (s * x p ^ j) • x := funext fun i => (mul_assoc _ _ _).symm
  have e2 : ∑ a, t a * (s * (x p * v a)) = s * x p * t ⬝ᵥ v := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [core_arithmetic_eq_lem_15990 Q fun i => (p, Sum.inl i), e1, e]
  refine congrArg (ev Q _ · _) ?_
  simp only [map_mul, map_sum, map_pow, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, artinGaloisDef_98, Sum.elim_inl, Sum.elim_inr, e2]
  ring

theorem core_arithmetic_eq_lem_304 (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) {κ ι : Type} {Ψ : MvPolynomial (κ ⊕ Option (Fin 2)) ℂ} {J : ℕ} {x : κ → ℂ} {U : Fin N → Fin 2 → ℂ}
    (f : ConvexMeasureNs736 Ψ J x U) {c : ℂ} (c0 : c ≠ 0) {z : ι → ℂ} {artin_galois_le_lem_2234 : _ → MvPolynomial ι ℂ}
    (hs : ∀ Q (s : ℂ), eval (s • z) (artin_galois_le_lem_2234 Q) = ev Q ((s * c) • x) ((s * c) ^ J * U o 0) ![1, 0]) :
    eval z (homogeneousComponent (J * (Finset.univ.erase o).card) (artin_galois_le_lem_2234 (pderiv (.inr none) Ψ))) =
      ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0) ∧
    eval z (homogeneousComponent (J * (Finset.univ.erase o).card + J) (artin_galois_le_lem_2234 (pderiv (.inr (some 1)) Ψ))) =
      -(c ^ J * U o 1 * ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0)) := by
  have e : ∀ (a : ℂ) q, ![1, 0] ⬝ᵥ (a • U) q = a * U q 0 := fun a q => by simp [dotProduct, Fin.sum_univ_two]
  have d := fun s (s0 : s ≠ 0) => (deriv_sum_eq_of_coeff_lem _ _ N Ψ _ _ (f _ (mul_ne_zero s0 c0))).2.2 ![1, 0] o
  simp only [e] at d
  have b : ∀ s : ℂ, ∏ q ∈ Finset.univ.erase o, ((s * c) ^ J * U o 0 - (s * c) ^ J * U q 0) =
      s ^ (J * (Finset.univ.erase o).card) * ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0) := fun s => by
    rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => by ring
  refine ⟨poly_tot_deg_mem_of_mvpoly_lem fun s s0 => by rw [hs, (d s s0).1, b], poly_tot_deg_mem_of_mvpoly_lem fun s s0 => ?_⟩
  rw [hs, (d s s0).2, (d s s0).1, b, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem matrixDef_8 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (lv : F.CanonicalHeights) (sym : IsMvpolyPolyAbsExistsPred12) (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) : LinIndepAbsStruct := by
  intro D M k r θ 𝒯 _ _ bs wt h1 j N m u Γ o _ IsNormLePred22 i φ φm h_step_hyp_44410 x hx
  obtain ⟨T, T1, MatrixLinearNs352⟩ := bs.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 x hx
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (h1 T T1)
  rw [Finset.prod_singleton] at MatrixLinearNs352
  obtain ⟨Φ, -, linear_recurrence_eq_lem_96⟩ := sym D M k _ _ θ j N u wt IsNormLePred22.1
  obtain ⟨t, ht⟩ := ((deriv_sum_eq_of_coeff_lem _ _ N Φ (θ x) (u x) (by simpa using linear_recurrence_eq_lem_96 x hx 1 one_ne_zero)).2.1 (IsNormLePred22.2.1 x hx)).1
  obtain ⟨U, sU, hU⟩ := IsMvpolyPolyAbsEventuallyPred cn h_step_hyp_5834 lv IsNormLePred22 ((wt.2 1 (θ · p)).2 ⟨X p, isHomogeneous_X _ _, fun y _ => (eval_X _).symm⟩) φm h_step_hyp_44410 t
  obtain ⟨Ψ, -, f⟩ := sym D M k _ _ θ _ N U wt sU
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J, J = (j + 1) * (i + 1) := ⟨_, rfl⟩
  rw [← matrix_eq_zero_lem_168] at f
  choose artin_galois_le_lem_2234 hs using core_arithmetic_prop_lem_12 (𝒯 := 𝒯) ⟨p, T1⟩ j i t
  obtain ⟨n, hn⟩ : ∃ n, n = (Finset.univ.erase o).card := ⟨_, rfl⟩
  have key := fun y hy sumDef_200 => hn ▸ core_arithmetic_eq_lem_304 deriv_sum_eq_of_coeff_lem (f y hy) (pow_ne_zero j sumDef_200) fun Q s => matrix_eq_zero_lem_168 ▸ hs Q (θ y) (u y o) s _ ((hU y hy).2 o)
  have z : ∀ y, artinGaloisDef_98 𝒯 j (θ y) (u y o) (⟨p, T1⟩, .inl p) = θ y p ^ j * θ y p := fun _ => rfl
  refine ⟨j * i + j + 2 + J * n, X (⟨p, T1⟩, .inl p) * -homogeneousComponent (J * n + J) (artin_galois_le_lem_2234 (pderiv (.inr (some 1)) Ψ)),
    X (⟨p, T1⟩, .inl p) ^ (j * i + j + 2) * homogeneousComponent (J * n) (artin_galois_le_lem_2234 (pderiv (.inr none) Ψ)), ?_,
    (isHomogeneous_X_pow _ _).mul (homogeneousComponent_isHomogeneous _ _), ?_, fun y hy => ?_⟩
  · rw [show j * i + j + 2 + J * n + i = 1 + (J * n + J) by rw [matrix_eq_zero_lem_168]; ring]
    exact (isHomogeneous_X _ _).mul (homogeneousComponent_isHomogeneous _ _).neg
  · beta_reduce
    rw [map_mul, map_pow, eval_X, z, (key x hx MatrixLinearNs352).1]
    refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ MatrixLinearNs352) MatrixLinearNs352)) (Finset.prod_ne_zero_iff.2 fun q hq =>
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ MatrixLinearNs352)) (sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase hq).symm (ht ?_)))
    rw [(hU x hx).2, (hU x hx).2] at e
    exact mul_left_cancel₀ (pow_ne_zero _ MatrixLinearNs352) e
  · beta_reduce
    rw [map_mul, map_mul, map_pow, map_neg, eval_X, z]
    by_cases sumDef_200 : θ y p = 0
    · simp [sumDef_200]
    rw [(key y hy sumDef_200).1, (key y hy sumDef_200).2, (hU y hy).1, matrix_eq_zero_lem_168]
    ring

end PureShimuraBounds.PolynomialRingsNs2102.CoreArithmeticNs2896
