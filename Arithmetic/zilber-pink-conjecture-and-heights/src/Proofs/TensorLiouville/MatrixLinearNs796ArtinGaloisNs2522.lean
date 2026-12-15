import Proofs.TensorLiouville.MatrixLinearNs796LinePolynomialRings562
import Proofs.ArtinGalois.MatrixLinearNs796CoreArithmeticEq
import Proofs.ArtinGalois.OptimalSubvarietiesCoreArithmeticEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open Matrix Complex MatrixLinearNs2372 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type}

abbrev ArtinGaloisNs2522 (g M : ℕ) := MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ
def ArtinGaloisNs2104 (τ : ArtinGaloisNs1088 g) (c₀ : MatrixLinearNs1568 g M) (𝒟 : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → ArtinGaloisNs2522 g M) (W : MatrixLinearNs1568 g M → ArtinGaloisNs2522 g M) : Prop :=
  ∀ c₁ z v, MatrixLinearSizeNs M τ c₁ z ≠ 0 → (∀ c, derivDef_10 M τ c₁ z v c =
    ∑ b, aeval (core_arithmetic_eq_lem_13294 (hasDerivDef_8 M) (artin_galois_eq_lem_56 M c₀ τ) 0 fun e => MatrixLinearSizeNs M τ e z / MatrixLinearSizeNs M τ c₁ z) (𝒟 c₁ c b) * derivDef_10 M τ c₀ 0 v b) ∧
    deriv_eq_lem_18 M τ c₁ z v - deriv_eq_lem_18 M τ c₀ 0 v = aeval (core_arithmetic_eq_lem_13294 (hasDerivDef_8 M) (artin_galois_eq_lem_56 M c₀ τ) (derivDef_10 M τ c₀ 0 v) fun e => MatrixLinearSizeNs M τ e z / MatrixLinearSizeNs M τ c₁ z) (W c₁)
theorem prod_eq_of_sum_lem_34 {ι : Type} [Fintype ι] (a : ι → ℂ) (e : ι → ℤ) (h : ∑ o, e o = 0) {n : ℂ} (hn : n ≠ 0) :
    ∏ o, (a o / n) ^ e o = ∏ o, a o ^ e o := by
  classical
  have : ∀ t : Finset ι, ∏ o ∈ t, n ^ e o = n ^ ∑ o ∈ t, e o := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hn, ih]
  simp only [div_zpow, Finset.prod_div_distrib, this, h, zpow_zero, div_one]
theorem sum_eq_lem_18 {ι A : Type} [Fintype ι] [CommRing A] (e : ι → ℤ) (h : ∑ o, e o = 0) (a : ι → A) (b : A) :
    ∑ o, (e o : A) * (a o - b) = ∑ o, (e o : A) * a o := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Int.cast_sum, h, Int.cast_zero, zero_mul, sub_zero]
theorem tensor_liouville_eq_lem_160 {𝒰 : Ultrafilter ℕ} (a : ℕ → ℂ) : absSumAbsDef 𝒰 a⁻¹ = (absSumAbsDef 𝒰 a)⁻¹ := rfl
theorem abs_ne_zero_lem_168 {𝒰 : Ultrafilter ℕ} (x : ℕ → ℂ) (n : ℤ) : absSumAbsDef 𝒰 (x ^ n) = absSumAbsDef 𝒰 x ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, tensor_liouville_eq_lem_160, map_pow]
theorem tensor_liouville_ne_zero_lem_26 {𝒰 : Ultrafilter ℕ} {a : ℕ → ℂ} (h : ∀ m, a m ≠ 0) : absSumAbsDef 𝒰 a ≠ 0 := fun e =>
  let ⟨m, hm⟩ := (Germ.coe_eq.1 e).exists
  h m hm
theorem sum_eq_lem_368 {𝒰 : Ultrafilter ℕ} {ι : Type} [Fintype ι] (a b : ι → ℕ → ℂ) :
    absSumAbsDef 𝒰 (fun m => ∑ i, a i m * b i m) = ∑ i, absSumAbsDef 𝒰 (a i) * absSumAbsDef 𝒰 (b i) := by
  simp only [← map_mul, ← map_sum]
  exact congrArg _ (funext fun m => (Finset.sum_apply m _ fun i => a i * b i).symm)
theorem sum_eq_lem_978 {𝒰 : Ultrafilter ℕ} {ι : Type} [Fintype ι] (e : ι → ℤ) (b : ι → ℕ → ℂ) :
    absSumAbsDef 𝒰 (fun m => ∑ i, e i * b i m) = ∑ i, e i * absSumAbsDef 𝒰 (b i) :=
  (sum_eq_lem_368 (fun i => (e i : ℕ → ℂ)) b).trans (by simp only [map_intCast])
theorem tensor_liouville_eq_of_mvpoly_poly_lem_6 {𝒰 : Ultrafilter ℕ} {C : Type} (ζ : ℕ → ℂ) (u p q : ℕ → C → ℂ) (P : MvPolynomial (Option (Fin 4 × C)) ℚ) :
    absSumAbsDef 𝒰 (fun m => aeval (core_arithmetic_eq_lem_13294 (ζ m) (u m) (p m) (q m)) P) =
      aeval (core_arithmetic_eq_lem_13294 (absSumAbsDef 𝒰 ζ) (fun c => absSumAbsDef 𝒰 (u · c)) (fun c => absSumAbsDef 𝒰 (p · c)) fun c => absSumAbsDef 𝒰 (q · c)) P := by
  rw [← artin_galois_eq_lem_7654 (absSumAbsDef 𝒰) tensor_liouville_eq_lem_160, ← tensor_liouville_eq_of_mvpoly_poly_lem_8]
  exact congrArg _ (funext fun m => congrArg (aeval · P) (artin_galois_eq_lem_7654 (fun a : ℕ → ℂ => a m) (fun _ => rfl) ζ
    (fun c m => u m c) (fun c m => p m c) fun c m => q m c).symm)
theorem tensor_liouville_mem_lem_38 {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
    {δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)} {C : Type} {ζ : ℂ} {u p : ℕ → C → ℂ}
    {q : ℂ → ℕ → C → ℂ} (a : δ (absSumAbsDef 𝒰 fun _ => ζ) = 0) (b : ∀ c, δ (absSumAbsDef 𝒰 (u · c)) = 0 ∧ δ (absSumAbsDef 𝒰 (u · c))⁻¹ = 0)
    (c : ∀ c, δ (absSumAbsDef 𝒰 (p · c)) = 0) (d : ∀ c, (fun s m => q s m c) ∈ SchemesCurvesNs116 δ) (i) :
    (fun s m => core_arithmetic_eq_lem_13294 ζ (u m) (p m) (q s m) i) ∈ SchemesCurvesNs116 δ := by
  rcases i with _ | ⟨i, e⟩
  · exact (artin_galois_eq_zero_lem_262 a :)
  · fin_cases i
    exacts [(artin_galois_eq_zero_lem_262 (b e).1 :), (artin_galois_eq_zero_lem_262 (a := (u · e)⁻¹) (b e).2 :), (artin_galois_eq_zero_lem_262 (c e) :), d e]

variable {S : ArtinGaloisNs1188} [Fintype X]
structure PolynomialRingsNs1332 (D : ArtinGaloisNs2300 S (complexAnalyticDef_96 r) (MatrixLinearNs1568 g M) X) (T : ℕ → ArtinGaloisNs1088 (g + r)) (𝒟 : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → ArtinGaloisNs2522 g M) : Prop where
  mem : ∀ m, T m ∈ absDef_574 g r
  ne : ∀ m o, OptimalSubvarieties.co M (T m) (o, D.c₀ o) ≠ 0
  x : ∀ o c m, (D.x o c m : ℂ) = mvpolyPolySuppDef_90 D.c₀ D.e (T m) (.inl (o, c))
  l : ∀ χ m, (D.l χ m : ℂ) = mvpolyPolySuppDef_90 D.c₀ D.e (T m) (.inr χ)
  sum : ∀ χ, ∑ o, D.e χ o = 0
  ζ : ∀ m, (D.ζ m : ℂ) = hasDerivDef_8 M
  u : ∀ c m, (D.u c m : ℂ) = artin_galois_eq_lem_56 M (D.c₀ none) (tau_2 (T m)) c
  A : ∀ m o w b, derivDef_10 M (tau_2 (T m)) (D.c₀ none) 0 w b = ∑ c, D.A o b c m * derivDef_10 M (tau_2 (T m)) (D.c₀ o) (coeff_exists_lem_24 (T m) o) w c
  idealSubmoduleDef : ∀ m, ArtinGaloisNs2104 (tau_2 (T m)) (D.c₀ none) 𝒟 D.W
  IsAbelianHeightsLePred24 : matrixLinearDef_1192 S D.ζ ∈ D.k₀ ∧ ∀ c, matrixLinearDef_1192 S (D.u c) ∈ D.k₀
def coreArithmeticDef_830 {D : ArtinGaloisNs2300 S (complexAnalyticDef_96 r) (MatrixLinearNs1568 g M) X} (T : ℕ → ArtinGaloisNs1088 (g + r)) (δ : D.PolynomialRingsNs448) (Δ : ℕ → ArtinGaloisNs1088 (g + r)) : Prop :=
  (∀ m, (Δ m).IsSymm ∧ tau_2 (Δ m) = 0) ∧ ∀ j j' : tensorLiouvilleDef_74 g r M, (∀ m, OptimalSubvarieties.co M (T m) j' ≠ 0) →
    (fun s m => OptimalSubvarieties.co M (abs_ne_zero_of_mvpoly_poly_lem_22 (T m) (Δ m) 0 s) j / OptimalSubvarieties.co M (abs_ne_zero_of_mvpoly_poly_lem_22 (T m) (Δ m) 0 s) j') ∈ SchemesCurvesNs116 δ
def IsHasDerivEventuallyPred2 (g M : ℕ) : Prop := ∀ r (𝒰 : Ultrafilter ℕ) (T : ℕ → ArtinGaloisNs1088 (g + r)) (h_step_hyp_11046 : ℕ → tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)), (∀ m, T m ∈ absDef_574 g r) →
  (∀ j, δ (fun m => IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M (T m)) j : ℕ → ℂ) = (fun m => h_step_hyp_11046 m j : ℕ → ℂ)) →
  (∀ c c' m, h_step_hyp_11046 m ((none, c), (none, c')) = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ Δ : ArtinGaloisNs1088 (g + r), Δ.IsSymm ∧ tau_2 Δ = 0 ∧
    ∀ j, OptimalSubvarieties.co M (T m) j.2 ≠ 0 → HasDerivAt (fun s : ℂ => IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M (T m + s • Δ)) j) (h_step_hyp_11046 m j) 0
theorem combinatorics_graph_le_lem_808 {z : PolynomialRingsNs1248 S} {f : ℕ → ℂ} (h : ∀ m, (z m : ℂ) = f m) : matrixLinearDef_1192 S z = absSumAbsDef S.𝒰 f := congrArg (absSumAbsDef S.𝒰) (funext h)
def matrixDef_200 (M : ℕ) (T Δ : ArtinGaloisNs1088 (g + r)) (c : MatrixLinearNs1568 g M) (o : complexAnalyticDef_96 r) (a s : ℂ) : ℂ :=
  CoreArithmeticNs2332 M (tau_2 T) c (coeff_exists_lem_24 T o) (coeff_exists_lem_24 Δ o) s + 2 * Real.pi * I * (core_arithmetic_eq_lem_166 Δ o + 2 * s * a)
theorem has_deriv_eq_lem_46 {T Δ : ArtinGaloisNs1088 (g + r)} {S : ArtinGaloisNs1088 r} (hT : T ∈ absDef_574 g r) (hΔ : Δ.IsSymm ∧ tau_2 Δ = 0) (hS : S.IsSymm) {s : ℂ}
    {o : complexAnalyticDef_96 r} {c : MatrixLinearNs1568 g M} (h : MatrixLinearSizeNs M (tau_2 T) c (coeff_exists_lem_24 T o + s • coeff_exists_lem_24 Δ o) ≠ 0) :
    HasDerivAt (fun s => OptimalSubvarieties.co M (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) (o, c)) (OptimalSubvarieties.co M (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) (o, c) * matrixDef_200 M T Δ c o (primeDef S o) s) s := by
  simp only [fun s => (diff_eq_lem_36 (M := M) hT hΔ.1 hΔ.2 hS s).2]
  exact has_deriv_eq_lem_58 hT.2 _ _ h _ _ _
theorem tensor_liouville_eq_lem_966 {T Δ : ArtinGaloisNs1088 (g + r)} {S : ArtinGaloisNs1088 r} (hT : T ∈ absDef_574 g r) (hΔ : Δ.IsSymm ∧ tau_2 Δ = 0) (hS : S.IsSymm) (s : ℂ)
    (o : complexAnalyticDef_96 r) (c c' : MatrixLinearNs1568 g M) : OptimalSubvarieties.co M (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) (o, c) / OptimalSubvarieties.co M (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) (o, c') =
      MatrixLinearSizeNs M (tau_2 T) c (coeff_exists_lem_24 T o + s • coeff_exists_lem_24 Δ o) / MatrixLinearSizeNs M (tau_2 T) c' (coeff_exists_lem_24 T o + s • coeff_exists_lem_24 Δ o) := by
  rw [(diff_eq_lem_36 hT hΔ.1 hΔ.2 hS s).2, (diff_eq_lem_36 hT hΔ.1 hΔ.2 hS s).2, mul_div_mul_right _ _ (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _)]

namespace PolynomialRingsNs1332
variable {D : ArtinGaloisNs2300 S (complexAnalyticDef_96 r) (MatrixLinearNs1568 g M) X} {T : ℕ → ArtinGaloisNs1088 (g + r)} {𝒟 : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → ArtinGaloisNs2522 g M} (L : PolynomialRingsNs1332 D T 𝒟)
include L
theorem tensor_liouville_iff_lem_34 {m o} {c : MatrixLinearNs1568 g M} : MatrixLinearSizeNs M (tau_2 (T m)) c (coeff_exists_lem_24 (T m) o) ≠ 0 ↔ OptimalSubvarieties.co M (T m) (o, c) ≠ 0 := by
  rw [complex_analytic_eq_lem_226 (L.mem m).1, mul_ne_zero_iff_right (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _)]
theorem artin_galois_ne_lem {m o} {c : MatrixLinearNs1568 g M} : D.x o c m ≠ 0 ↔ OptimalSubvarieties.co M (T m) (o, c) ≠ 0 := by
  rw [← div_ne_zero_iff.trans (and_iff_left (L.ne m o)), ← show _ = _ / _ from L.x o c m]
  exact ZeroMemClass.coe_eq_zero.not.symm
theorem cardProdDef (o c c' m) : ((D.x o c' m / D.x o c m : S.k m) : ℂ) = OptimalSubvarieties.co M (T m) (o, c') / OptimalSubvarieties.co M (T m) (o, c) :=
  (map_div₀ (algebraMap (S.k m) ℂ) _ _).trans
    ((congrArg₂ (· / ·) (L.x o c' m) (L.x o c m)).trans (div_div_div_cancel_right₀ (L.ne m o) _ _))
theorem tensor_liouville_eq_lem_748 (o c c' m) : ((D.x o c' m / D.x o c m : S.k m) : ℂ) =
    MatrixLinearSizeNs M (tau_2 (T m)) c' (coeff_exists_lem_24 (T m) o) / MatrixLinearSizeNs M (tau_2 (T m)) c (coeff_exists_lem_24 (T m) o) := by
  rw [L.cardProdDef, complex_analytic_eq_lem_226 (L.mem m).1, complex_analytic_eq_lem_226 (L.mem m).1, mul_div_mul_right _ _ (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _)]
theorem mvpoly_poly_eq_lem (o) : D.x o (D.c₀ o) = 1 := funext fun m => Subtype.ext ((L.x o _ m).trans (div_self (L.ne m o)))
theorem core_arithmetic_le_lem_94 (o c) : D.x o c / D.x o (D.c₀ o) = D.x o c := by rw [L.mvpoly_poly_eq_lem, div_one]
theorem submoduleMvpolyPolyDef (tan : IsHasDerivEventuallyPred2 g M) (δ : D.PolynomialRingsNs448) : ∃ Δ, coreArithmeticDef_830 T δ Δ := by
  have h1 : ∀ j : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M, ∃ d : ℕ → ℂ, δ (absSumAbsDef S.𝒰 fun m => IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M (T m)) j) = absSumAbsDef S.𝒰 d ∧
      (j.1.1 = none → j.2.1 = none → d = 0) := fun j => by
    by_cases h : j.1.1 = none ∧ j.2.1 = none
    · obtain ⟨⟨o, c⟩, o', c'⟩ := j
      obtain ⟨rfl, rfl⟩ : o = none ∧ o' = none := h
      refine ⟨0, (ArtinGaloisNs2300.IsNormNormLePred δ ?_).trans (map_zero _).symm, fun _ _ => rfl⟩
      rw [← combinatorics_graph_le_lem_808 (z := D.u c / D.u c') fun m => ?_, artin_galois_eq_lem_10302]
      · exact div_mem (L.IsAbelianHeightsLePred24.2 c) (L.IsAbelianHeightsLePred24.2 c')
      · have := L.ne m none
        rw [IsMvpolyPolyCoeffNeZeroPred, matrix_linear_eq_lem_7618 (L.mem m).1, matrix_linear_eq_lem_7618 (L.mem m).1]
        rw [matrix_linear_eq_lem_7618 (L.mem m).1] at this
        exact (map_div₀ (algebraMap (S.k m) ℂ) _ _).trans
          ((congrArg₂ (· / ·) (L.u c m) (L.u c' m)).trans (div_div_div_cancel_right₀ this _ _))
    · obtain ⟨d, hd⟩ := Quot.exists_rep (δ (absSumAbsDef S.𝒰 fun m => IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M (T m)) j))
      exact ⟨d, hd.symm, fun a b => absurd ⟨a, b⟩ h⟩
  choose d h1 h2 using h1
  obtain ⟨Δ, a, b⟩ := artin_galois_eventually_lem_126 (P := fun Δ : ArtinGaloisNs1088 (g + r) => Δ.IsSymm ∧ tau_2 Δ = 0)
    ((tan r S.𝒰 T (fun m j => d j m) (δ.restrictScalars ℤ) L.mem h1 fun c c' m => congrFun (h2 _ rfl rfl) m).mono
      fun m ⟨Δ, p, q, t⟩ => ⟨Δ, ⟨p, q⟩, t⟩)
  refine ⟨Δ, a, fun j j' hj => ⟨d (j, j'), ?_, b.mono fun m hm => ?_⟩⟩
  · simp only [tensor_liouville_eq_zero_lem_40]
    exact h1 (j, j')
  · simp only [tensor_liouville_eq_lem_626]
    exact hm (j, j') (hj m)
variable {δ : D.PolynomialRingsNs448} {Δ : ℕ → ArtinGaloisNs1088 (g + r)} (G : coreArithmeticDef_830 T δ Δ)
include G
theorem tensor_liouville_mem_lem_22 (o) {c₁ : MatrixLinearNs1568 g M} (h : ∀ m, OptimalSubvarieties.co M (T m) (o, c₁) ≠ 0) (c) : (fun s m =>
    MatrixLinearSizeNs M (tau_2 (T m)) c (coeff_exists_lem_24 (T m) o + s • coeff_exists_lem_24 (Δ m) o) / MatrixLinearSizeNs M (tau_2 (T m)) c₁ (coeff_exists_lem_24 (T m) o + s • coeff_exists_lem_24 (Δ m) o)) ∈ SchemesCurvesNs116 δ := by
  simpa only [fun m => tensor_liouville_eq_lem_966 (M := M) (L.mem m) (G.1 m) isSymm_zero] using G.2 (o, c) (o, c₁) h
theorem mvpoly_poly_tot_deg_le_lem (o) {c₁ : MatrixLinearNs1568 g M} (h : ∀ m, OptimalSubvarieties.co M (T m) (o, c₁) ≠ 0) (c) : δ (matrixLinearDef_1192 S (D.x o c / D.x o c₁)) =
    absSumAbsDef S.𝒰 fun m => derivDef_10 M (tau_2 (T m)) c₁ (coeff_exists_lem_24 (T m) o) (coeff_exists_lem_24 (Δ m) o) c := by
  have := tensor_liouville_eq_of_has_deriv_lem (L.tensor_liouville_mem_lem_22 G o h c) (.of_forall fun m => has_deriv_eq_lem_86 (L.mem m).2 _ _ (s := 0)
    (by rw [zero_smul, add_zero]; exact L.tensor_liouville_iff_lem_34.2 (h m)) c)
  simp only [zero_smul, add_zero] at this
  exact (congrArg δ (combinatorics_graph_le_lem_808 (L.tensor_liouville_eq_lem_748 o c₁ c))).trans this
theorem tensor_liouville_eq_lem_586 (o c) : δ (matrixLinearDef_1192 S (D.x o c)) = absSumAbsDef S.𝒰 fun m => derivDef_10 M (tau_2 (T m)) (D.c₀ o) (coeff_exists_lem_24 (T m) o) (coeff_exists_lem_24 (Δ m) o) c := by
  rw [← L.mvpoly_poly_tot_deg_le_lem G o (L.ne · o), L.core_arithmetic_le_lem_94]
theorem artinGaloisDef_26 (o b) : D.towerBound δ o b = absSumAbsDef S.𝒰 fun m => derivDef_10 M (tau_2 (T m)) (D.c₀ none) 0 (coeff_exists_lem_24 (Δ m) o) b := by
  simp only [ArtinGaloisNs2300.towerBound, L.tensor_liouville_eq_lem_586 G, fun m => L.A m o]
  exact (sum_eq_lem_368 (fun c m => (D.A o b c m : ℂ)) _).symm
theorem mvpolyPolySumDef_2 (o) {c : MatrixLinearNs1568 g M} (h : ∀ m, OptimalSubvarieties.co M (T m) (o, c) ≠ 0) : D.MatrixLinearNs258 δ o c = absSumAbsDef S.𝒰 fun m =>
    deriv_eq_lem_18 M (tau_2 (T m)) c (coeff_exists_lem_24 (T m) o) (coeff_exists_lem_24 (Δ m) o) - deriv_eq_lem_18 M (tau_2 (T m)) (D.c₀ none) 0 (coeff_exists_lem_24 (Δ m) o) := by
  rw [funext fun m => (L.idealSubmoduleDef m c _ (coeff_exists_lem_24 (Δ m) o) (L.tensor_liouville_iff_lem_34.2 (h m))).2, tensor_liouville_eq_of_mvpoly_poly_lem_6, ArtinGaloisNs2300.MatrixLinearNs258, combinatorics_graph_le_lem_808 L.ζ, funext (L.artinGaloisDef_26 G o),
    funext fun e => combinatorics_graph_le_lem_808 (L.u e), funext fun e => combinatorics_graph_le_lem_808 (z := D.x o e / D.x o c) (L.tensor_liouville_eq_lem_748 o c e)]
theorem mvpolyPolyDef_950 (o c) : δ (matrixLinearDef_1192 S (D.x o c)) = ∑ b, aeval (core_arithmetic_eq_lem_13294 (matrixLinearDef_1192 S D.ζ) (fun e => matrixLinearDef_1192 S (D.u e)) (fun _ => 0)
    fun e => matrixLinearDef_1192 S (D.x o e)) (𝒟 (D.c₀ o) c b) * D.towerBound δ o b := by
  rw [L.tensor_liouville_eq_lem_586 G, funext fun m => (L.idealSubmoduleDef m _ _ (coeff_exists_lem_24 (Δ m) o) (L.tensor_liouville_iff_lem_34.2 (L.ne m o))).1 c, sum_eq_lem_368]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tensor_liouville_eq_of_mvpoly_poly_lem_6, L.artinGaloisDef_26 G, combinatorics_graph_le_lem_808 L.ζ, funext fun e => combinatorics_graph_le_lem_808 (L.u e),
    funext fun e => (congrArg (matrixLinearDef_1192 S) (L.core_arithmetic_le_lem_94 o e)).symm.trans (combinatorics_graph_le_lem_808 (L.tensor_liouville_eq_lem_748 o _ e))]
  rfl
theorem tensor_liouville_mem_lem_44 (o) (p : ℕ → MatrixLinearNs1568 g M → ℂ) (hp : ∀ c, δ (absSumAbsDef S.𝒰 (p · c)) = 0) (i) : (fun s m =>
    core_arithmetic_eq_lem_13294 (hasDerivDef_8 M) (artin_galois_eq_lem_56 M (D.c₀ none) (tau_2 (T m))) (p m) (fun e => MatrixLinearSizeNs M (tau_2 (T m)) e (coeff_exists_lem_24 (T m) o + s • coeff_exists_lem_24 (Δ m) o) /
      MatrixLinearSizeNs M (tau_2 (T m)) (D.c₀ o) (coeff_exists_lem_24 (T m) o + s • coeff_exists_lem_24 (Δ m) o)) i) ∈ SchemesCurvesNs116 δ := by
  have a : absSumAbsDef S.𝒰 (fun _ => hasDerivDef_8 M) ∈ D.k₀ := by rw [← combinatorics_graph_le_lem_808 L.ζ]; exact L.IsAbelianHeightsLePred24.1
  have b : ∀ e, absSumAbsDef S.𝒰 (fun m => artin_galois_eq_lem_56 M (D.c₀ none) (tau_2 (T m)) e) ∈ D.k₀ := fun e => by
    rw [← combinatorics_graph_le_lem_808 (L.u e)]; exact L.IsAbelianHeightsLePred24.2 e
  exact tensor_liouville_mem_lem_38 (ArtinGaloisNs2300.IsNormNormLePred δ a) (fun e => ⟨ArtinGaloisNs2300.IsNormNormLePred δ (b e), ArtinGaloisNs2300.IsNormNormLePred δ (inv_mem (b e))⟩) hp (L.tensor_liouville_mem_lem_22 G o (L.ne · o)) i
theorem core_arithmetic_eq_lem_9840 (h0 : ∀ o b, δ (D.towerBound δ o b) = 0) (o) {c : MatrixLinearNs1568 g M} (h : ∀ m, OptimalSubvarieties.co M (T m) (o, c) ≠ 0) :
    δ (D.matrixDef_2 δ (D.x o c)) = D.MatrixLinearNs258 δ o c - D.MatrixLinearNs258 δ o (D.c₀ o) := by
  have t := mul_mem (L.tensor_liouville_mem_lem_22 G o h (D.c₀ o)) (sum_mem (t := Finset.univ) fun b _ => mul_mem
    (tensor_liouville_mem_of_mvpoly_poly_lem_2 (L.tensor_liouville_mem_lem_44 G o 0 fun _ => map_zero δ) (𝒟 (D.c₀ o) c b)) (artin_galois_eq_zero_lem_262 (L.artinGaloisDef_26 G o b ▸ h0 o b)))
  have z : ∀ m {c : MatrixLinearNs1568 g M}, OptimalSubvarieties.co M (T m) (o, c) ≠ 0 → MatrixLinearSizeNs M (tau_2 (T m)) c (coeff_exists_lem_24 (T m) o + (0 : ℂ) • coeff_exists_lem_24 (Δ m) o) ≠ 0 :=
    fun m c h => by rw [zero_smul, add_zero]; exact L.tensor_liouville_iff_lem_34.2 h
  have := tensor_liouville_eq_of_has_deriv_lem t (.of_forall fun m => ((has_deriv_deriv_eq_lem_16 (L.mem m).2 _ _ (z m (h m))).sub
    (has_deriv_deriv_eq_lem_16 (L.mem m).2 _ _ (z m (L.ne m o)))).congr_of_eventuallyEq (by
      filter_upwards [abelian_heights_eventually_lem_10 (L.mem m).2 _ (coeff_exists_lem_24 (Δ m) o) (L.tensor_liouville_iff_lem_34.2 (h m)),
        abelian_heights_eventually_lem_10 (L.mem m).2 _ (coeff_exists_lem_24 (Δ m) o) (L.tensor_liouville_iff_lem_34.2 (L.ne m o))] with s a b
      refine Eq.trans ?_ (tensor_liouville_eq_lem_34 (L.mem m).2 _ _ b a)
      simp only [Pi.mul_apply, Finset.sum_apply, inv_div]
      exact congrArg (_ * ·) ((L.idealSubmoduleDef m _ _ _ b).1 c).symm))
  rw [L.mvpolyPolySumDef_2 G o h, L.mvpolyPolySumDef_2 G o (L.ne · o), ← map_sub, ArtinGaloisNs2300.matrixDef_2, L.tensor_liouville_eq_lem_586 G, ← L.core_arithmetic_le_lem_94 o c,
    combinatorics_graph_le_lem_808 (z := D.x o c / D.x o (D.c₀ o)) (L.tensor_liouville_eq_lem_748 o _ c), ← tensor_liouville_eq_lem_160, ← map_mul]
  refine (congrArg δ (congrArg _ (funext fun m => ?_))).trans (this.trans (congrArg _ (funext fun m => ?_)))
  · simp only [Pi.mul_apply, Finset.sum_apply, Pi.inv_apply, inv_div, zero_smul, add_zero]
    exact congrArg (_ * ·) ((L.idealSubmoduleDef m _ _ _ (L.tensor_liouville_iff_lem_34.2 (L.ne m o))).1 c)
  · simp only [Pi.sub_apply, zero_smul, add_zero]
    exact (sub_sub_sub_cancel_right _ _ _).symm
theorem matrixDef_2 (χ) : D.matrixDef_2 δ (D.l χ) = ∑ o, D.e χ o * absSumAbsDef S.𝒰 fun m =>
    matrixDef_200 M (T m) (Δ m) (D.c₀ o) o 0 0 - matrixDef_200 M (T m) (Δ m) (D.c₀ none) none 0 0 := by
  have e : matrixLinearDef_1192 S (D.l χ) = 1 * ∏ o, absSumAbsDef S.𝒰
      (fun m => OptimalSubvarieties.co M (T m) (o, D.c₀ o) / OptimalSubvarieties.co M (T m) (none, D.c₀ none)) ^ D.e χ o := by
    simp only [one_mul, ← abs_ne_zero_lem_168, ← map_prod]
    exact combinatorics_graph_le_lem_808 fun m => (L.l χ m).trans ((prod_eq_of_sum_lem_34 _ _ (L.sum χ) (L.ne m none)).symm.trans (by rw [Finset.prod_apply]; rfl))
  have n : ∀ o, absSumAbsDef S.𝒰 (fun m => OptimalSubvarieties.co M (T m) (o, D.c₀ o) / OptimalSubvarieties.co M (T m) (none, D.c₀ none)) ≠ 0 := fun o =>
    tensor_liouville_ne_zero_lem_26 fun m => div_ne_zero (L.ne m o) (L.ne m none)
  rw [ArtinGaloisNs2300.matrixDef_2, e, primeDef_174 δ _ _ _ n one_ne_zero, δ.map_one_eq_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun o _ => congrArg (_ * ·) ?_
  have a : ∀ m o, HasDerivAt (fun s => OptimalSubvarieties.co M (abs_ne_zero_of_mvpoly_poly_lem_22 (T m) (Δ m) 0 s) (o, D.c₀ o)) _ 0 := fun m o =>
    has_deriv_eq_lem_46 (L.mem m) (G.1 m) isSymm_zero (by rw [zero_smul, add_zero]; exact L.tensor_liouville_iff_lem_34.2 (L.ne m o))
  have := tensor_liouville_eq_of_has_deriv_lem (G.2 (o, D.c₀ o) (none, D.c₀ none) (L.ne · none))
    (.of_forall fun m => (a m o).div (a m none) (by rw [tensor_liouville_eq_zero_lem_40]; exact L.ne m none))
  simp only [tensor_liouville_eq_zero_lem_40] at this
  rw [this, inv_mul_eq_iff_eq_mul₀ (n o), ← map_mul]
  refine congrArg _ (funext fun m => ?_)
  have := L.ne m none
  simp only [Pi.mul_apply, matrixDef_200, mul_zero, zero_mul]
  field_simp
end PolynomialRingsNs1332

end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
