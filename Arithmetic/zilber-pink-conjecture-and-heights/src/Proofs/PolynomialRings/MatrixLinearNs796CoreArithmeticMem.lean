import Proofs.TensorLiouville.MatrixLinearNs796ArtinGaloisNs2522
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open Matrix Complex MatrixLinearNs2372 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type} [Fintype X]

theorem core_arithmetic_mem_lem_388 {e w w' a b c : ℂ} (h : a - b = w) (h' : w' = w) : e * w' + e * (b + c) = e * (a + c) := by
  rw [h', ← h]; ring
abbrev MatrixLinearNs1620 (g r M : ℕ) (X : Type) := (complexAnalyticDef_96 r × Bool × Option (Fin 4 × MatrixLinearNs1568 g M)) ⊕ X ⊕ X ⊕ X
section
variable (c₀ : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) (e : X → complexAnalyticDef_96 r → ℤ)
def IsNormLePred22 (T Δ : ArtinGaloisNs1088 (g + r)) (S : ArtinGaloisNs1088 r) (s : ℂ) : MatrixLinearNs1620 g r M X → ℂ :=
  Sum.elim (fun p => core_arithmetic_eq_lem_13294 (hasDerivDef_8 M) (artin_galois_eq_lem_56 M (c₀ none) (tau_2 T)) (cond p.2.1 (derivDef_10 M (tau_2 T) (c₀ none) 0 (coeff_exists_lem_24 Δ p.1)) 0)
      (fun c => MatrixLinearSizeNs M (tau_2 T) c (coeff_exists_lem_24 T p.1 + s • coeff_exists_lem_24 Δ p.1) / MatrixLinearSizeNs M (tau_2 T) (c₀ p.1) (coeff_exists_lem_24 T p.1 + s • coeff_exists_lem_24 Δ p.1)) p.2.2)
    (Sum.elim (fun χ => mvpolyPolySuppDef_90 c₀ e (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) (.inr χ)) (Sum.elim (fun χ => ∑ o, e χ o * matrixDef_200 M T Δ (c₀ o) o (primeDef S o) s)
      fun χ => ∑ o, e χ o * (deriv_eq_lem_18 M (tau_2 T) (c₀ none) 0 (coeff_exists_lem_24 Δ o) + 2 * Real.pi * I * (2 * primeDef S o))))
def IsMatrixLinearLePred (𝒟 : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → ArtinGaloisNs2522 g M) (W : MatrixLinearNs1568 g M → ArtinGaloisNs2522 g M) : MatrixLinearNs1620 g r M X → MvPolynomial (MatrixLinearNs1620 g r M X) ℚ :=
  Sum.elim (fun p => p.2.2.elim 0 fun i => ![0, 0, 0, ∑ b, MvPolynomial.rename (fun j => .inl (p.1, false, j))
      (𝒟 (c₀ p.1) i.2 b) * MvPolynomial.X (.inl (p.1, true, some (2, b)))] i.1)
    (Sum.elim (fun χ => MvPolynomial.X (.inr (.inl χ)) * MvPolynomial.X (.inr (.inr (.inl χ))))
      (Sum.elim (fun χ => ∑ o, e χ o * MvPolynomial.rename (fun j => .inl (o, true, j)) (W (c₀ o)) +
        MvPolynomial.X (.inr (.inr (.inr χ)))) fun _ => 0))
def core_arithmetic_iff_lem_206 : tensorLiouvilleDef_74 g r M ⊕ X → MatrixLinearNs1620 g r M X := Sum.elim (fun p => .inl (p.1, true, some (3, p.2))) fun χ => .inr (.inl χ)
variable {T Δ : ArtinGaloisNs1088 (g + r)} {S : ArtinGaloisNs1088 r} (hT : T ∈ absDef_574 g r) (hΔ : Δ.IsSymm ∧ tau_2 Δ = 0) (hS : S.IsSymm)
include hT hΔ hS
omit [Fintype X] in
theorem has_deriv_abs_ne_zero_lem (s : ℂ) : IsNormLePred22 c₀ e T Δ S s ∘ core_arithmetic_iff_lem_206 = mvpolyPolySuppDef_90 c₀ e (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) := by
  funext j
  rcases j with ⟨o, c⟩ | χ
  · exact (tensor_liouville_eq_lem_966 hT hΔ hS s o c _).symm
  · rfl
omit [Fintype X] hΔ hS in
theorem has_deriv_prop_lem_10 {s : ℂ} {o : complexAnalyticDef_96 r} {c : MatrixLinearNs1568 g M} (h : MatrixLinearSizeNs M (tau_2 T) c (coeff_exists_lem_24 T o + s • coeff_exists_lem_24 Δ o) ≠ 0) (a : ℂ) :
    HasDerivAt (matrixDef_200 M T Δ c o a) (deriv_eq_lem_18 M (tau_2 T) c (coeff_exists_lem_24 T o + s • coeff_exists_lem_24 Δ o) (coeff_exists_lem_24 Δ o) + 2 * Real.pi * I * (2 * a)) s :=
  (has_deriv_deriv_eq_lem_16 hT.2 _ _ h).add ((((((hasDerivAt_id s).const_mul 2).mul_const a).const_add _).const_mul _).congr_deriv
    (by rw [mul_one]))
omit [Fintype X] in
theorem has_deriv_sum_eq_lem {s : ℂ} (h : ∀ o, MatrixLinearSizeNs M (tau_2 T) (c₀ o) (coeff_exists_lem_24 T o + s • coeff_exists_lem_24 Δ o) ≠ 0) (χ : X) :
    HasDerivAt (fun s => mvpolyPolySuppDef_90 c₀ e (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) (.inr χ))
      (mvpolyPolySuppDef_90 c₀ e (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) (.inr χ) * ∑ o, e χ o * matrixDef_200 M T Δ (c₀ o) o (primeDef S o) s) s :=
  has_deriv_sum_prod_mem_lem Finset.univ (fun o s => OptimalSubvarieties.co M (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) (o, c₀ o)) (e χ) _
    (fun o => by rw [(diff_eq_lem_36 hT hΔ.1 hΔ.2 hS s).2]; exact mul_ne_zero (h o) (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _)) fun o => has_deriv_eq_lem_46 hT hΔ hS (h o)
omit [Fintype X] in
theorem has_deriv_eq_lem_8 {𝒟 W} (idealSubmoduleDef : ArtinGaloisNs2104 (tau_2 T) (c₀ none) 𝒟 W) {s : ℂ} (h : ∀ o, MatrixLinearSizeNs M (tau_2 T) (c₀ o) (coeff_exists_lem_24 T o + s • coeff_exists_lem_24 Δ o) ≠ 0) (j) :
    HasDerivAt (fun s => IsNormLePred22 c₀ e T Δ S s j) (aeval (IsNormLePred22 c₀ e T Δ S s) (IsMatrixLinearLePred c₀ e 𝒟 W j)) s := by
  have z := (map_zero (aeval (R := ℚ) (IsNormLePred22 c₀ e T Δ S s))).symm
  rcases j with ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ
  · exact (hasDerivAt_const s _).congr_deriv z
  · fin_cases i
    iterate 3 exact (hasDerivAt_const s _).congr_deriv z
    refine (has_deriv_eq_lem_86 hT.2 _ _ (h o) c).congr_deriv (((idealSubmoduleDef _ _ _ (h o)).1 c).trans ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun b _ => ?_)).symm)
    rw [map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
    rfl
  · refine (has_deriv_sum_eq_lem c₀ e hT hΔ hS h χ).congr_deriv ((map_mul _ _ _).trans ?_).symm
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  · refine (HasDerivAt.fun_sum fun o _ => (has_deriv_prop_lem_10 hT (h o) _).const_mul _).congr_deriv ((map_add _ _ _).trans ?_).symm
    rw [MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_mul, map_intCast, MvPolynomial.aeval_rename]
    exact core_arithmetic_mem_lem_388 (idealSubmoduleDef _ _ (coeff_exists_lem_24 Δ o) (h o)).2 (congrArg (fun x => aeval x (W (c₀ o))) (funext fun _ => rfl))
  · exact (hasDerivAt_const s _).congr_deriv z
end

variable {S : ArtinGaloisNs1188} {D : ArtinGaloisNs2300 S (complexAnalyticDef_96 r) (MatrixLinearNs1568 g M) X} {T : ℕ → ArtinGaloisNs1088 (g + r)} {𝒟 : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → ArtinGaloisNs2522 g M}
  {δ : D.PolynomialRingsNs448} {Δ : ℕ → ArtinGaloisNs1088 (g + r)}
theorem PolynomialRingsNs1332.mvpoly_poly_tot_deg_le_lem_20 (L : PolynomialRingsNs1332 D T 𝒟) (G : coreArithmeticDef_830 T δ Δ) (h1 : ∀ o b, δ (D.towerBound δ o b) = 0) (h2 : ∀ χ, δ (D.absDef_14 δ χ) = 0) :
    ∃ Z : ℕ → ArtinGaloisNs1088 r, (∀ m, (Z m).IsSymm) ∧ ∀ j, (fun s m => IsNormLePred22 D.c₀ D.e (T m) (Δ m) (Z m) s j) ∈ SchemesCurvesNs116 δ := by
  have k : ∀ o, ∃ a : ℕ → ℂ, (o = none → a = 0) ∧
      δ (absSumAbsDef S.𝒰 fun m => matrixDef_200 M (T m) (Δ m) (D.c₀ o) o 0 0 - matrixDef_200 M (T m) (Δ m) (D.c₀ none) none 0 0) = absSumAbsDef S.𝒰 fun m =>
        deriv_eq_lem_18 M (tau_2 (T m)) (D.c₀ o) (coeff_exists_lem_24 (T m) o) (coeff_exists_lem_24 (Δ m) o) + 2 * Real.pi * I * (2 * a m) -
          deriv_eq_lem_18 M (tau_2 (T m)) (D.c₀ none) (coeff_exists_lem_24 (T m) none) (coeff_exists_lem_24 (Δ m) none) := fun o => by
    by_cases e : o = none
    · subst e
      refine ⟨0, fun _ => rfl, ?_⟩
      simp only [Pi.zero_apply, mul_zero, add_zero, sub_self]
      exact map_zero δ
    · obtain ⟨κ, hκ⟩ := Quot.exists_rep
        (δ (absSumAbsDef S.𝒰 fun m => matrixDef_200 M (T m) (Δ m) (D.c₀ o) o 0 0 - matrixDef_200 M (T m) (Δ m) (D.c₀ none) none 0 0))
      refine ⟨fun m => (2 * Real.pi * I)⁻¹ * (κ m - deriv_eq_lem_18 M (tau_2 (T m)) (D.c₀ o) (coeff_exists_lem_24 (T m) o) (coeff_exists_lem_24 (Δ m) o) +
        deriv_eq_lem_18 M (tau_2 (T m)) (D.c₀ none) (coeff_exists_lem_24 (T m) none) (coeff_exists_lem_24 (Δ m) none)) / 2, fun h => absurd h e,
        hκ.symm.trans (congrArg (absSumAbsDef S.𝒰) (funext fun m => ?_))⟩
      rw [mul_div_cancel₀ _ two_ne_zero, mul_inv_cancel_left₀ two_pi_I_ne_zero]
      ring
  choose a a0 ha using k
  choose Z IsConvexMeasureExistsPred82 hq using fun m => tensor_liouville_eq_lem_182 (a · m) (congrFun (a0 none rfl) m)
  have z : ∀ m o, MatrixLinearSizeNs M (tau_2 (T m)) (D.c₀ o) (coeff_exists_lem_24 (T m) o + (0 : ℂ) • coeff_exists_lem_24 (Δ m) o) ≠ 0 :=
    fun m o => by rw [zero_smul, add_zero]; exact L.tensor_liouville_iff_lem_34.2 (L.ne m o)
  have artinGaloisDef_144 : ∀ χ, absSumAbsDef S.𝒰 (fun m => ∑ o, D.e χ o * matrixDef_200 M (T m) (Δ m) (D.c₀ o) o (primeDef (Z m) o) 0) = D.matrixDef_2 δ (D.l χ) := fun χ => by
    rw [L.matrixDef_2 G, ← sum_eq_lem_978]
    refine congrArg _ (funext fun m => ?_)
    rw [sum_eq_lem_18 _ (L.sum χ)]
    simp only [matrixDef_200, mul_zero, zero_mul]
  have PolynomialRingsNs1186 : ∀ χ, δ (D.matrixDef_2 δ (D.l χ)) = absSumAbsDef S.𝒰 fun m => ∑ o, D.e χ o *
      (deriv_eq_lem_18 M (tau_2 (T m)) (D.c₀ o) (coeff_exists_lem_24 (T m) o) (coeff_exists_lem_24 (Δ m) o) + 2 * Real.pi * I * (2 * primeDef (Z m) o)) := fun χ => by
    rw [L.matrixDef_2 G, map_sum]
    simp only [ArtinGaloisNs2300.sumDef_530, ha, hq]
    rw [← sum_eq_lem_978]
    exact congrArg _ (funext fun m => sum_eq_lem_18 _ (L.sum χ) _ _)
  refine ⟨Z, IsConvexMeasureExistsPred82, ?_⟩
  rintro (⟨o, b, i⟩ | χ | χ | χ)
  · refine L.tensor_liouville_mem_lem_44 G o (fun m => cond b (derivDef_10 M (tau_2 (T m)) (D.c₀ none) 0 (coeff_exists_lem_24 (Δ m) o)) 0) (fun c => ?_) i
    cases b
    · exact map_zero δ
    · exact (congrArg δ (L.artinGaloisDef_26 G o c)).symm.trans (h1 o c)
  · have e : matrixLinearDef_1192 S (D.l χ) = absSumAbsDef S.𝒰 fun m => mvpolyPolySuppDef_90 D.c₀ D.e (abs_ne_zero_of_mvpoly_poly_lem_22 (T m) (Δ m) (Z m) 0) (.inr χ) :=
      combinatorics_graph_le_lem_808 fun m => by rw [tensor_liouville_eq_zero_lem_40]; exact L.l χ m
    have n : matrixLinearDef_1192 S (D.l χ) ≠ 0 := (combinatorics_graph_le_lem_808 (L.l χ)).trans_ne
      (tensor_liouville_ne_zero_lem_26 fun m => Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (L.ne m o))
    refine ⟨_, (congrArg δ e).symm.trans ?_, .of_forall fun m => has_deriv_sum_eq_lem _ _ (L.mem m) (G.1 m) (IsConvexMeasureExistsPred82 m) (z m) χ⟩
    refine Eq.trans ?_ (map_mul (absSumAbsDef S.𝒰) _ _).symm
    rw [← e, artinGaloisDef_144, ArtinGaloisNs2300.matrixDef_2, mul_inv_cancel_left₀ n]
  · refine ⟨_, (congrArg δ (artinGaloisDef_144 χ)).trans (PolynomialRingsNs1186 χ), .of_forall fun m =>
      (HasDerivAt.fun_sum fun o _ => (has_deriv_prop_lem_10 (L.mem m) (z m o) _).const_mul _).congr_deriv ?_⟩
    simp only [zero_smul, add_zero]
  · suffices e : absSumAbsDef S.𝒰 (fun m => ∑ o, D.e χ o * (deriv_eq_lem_18 M (tau_2 (T m)) (D.c₀ none) 0 (coeff_exists_lem_24 (Δ m) o) +
        2 * Real.pi * I * (2 * primeDef (Z m) o))) = D.absDef_14 δ χ from
      ⟨0, ((congrArg δ e).trans (h2 χ)).trans (map_zero _).symm, .of_forall fun m => hasDerivAt_const _ _⟩
    rw [ArtinGaloisNs2300.absDef_14, PolynomialRingsNs1186]
    simp only [fun o => L.mvpolyPolySumDef_2 G o (L.ne · o)]
    rw [← sum_eq_lem_978, ← map_sub]
    refine congrArg _ (funext fun m => ?_)
    rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by ring

theorem PolynomialRingsNs1332.cont_has_deriv_mem_of_compact_lem (L : PolynomialRingsNs1332 D T 𝒟) (G : coreArithmeticDef_830 T δ Δ) (flow : IsMvpolyPolyHasDerivEventuallyPred) (K : Subfield ℂ) (hK : ∀ a ∈ K, absSumAbsDef S.𝒰 (fun _ => a) ∈ D.k₀)
    (h1 : ∀ o b, δ (D.towerBound δ o b) = 0) (h2 : ∀ χ, δ (D.absDef_14 δ χ) = 0) : ∃ Z : ℕ → ArtinGaloisNs1088 r, (∀ m, (Z m).IsSymm) ∧
      (∀ j, (fun s m => mvpolyPolySuppDef_90 D.c₀ D.e (abs_ne_zero_of_mvpoly_poly_lem_22 (T m) (Δ m) (Z m) s) j) ∈ SchemesCurvesNs116 δ) ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ),
        ∀ f : MvPolynomial (tensorLiouvilleDef_74 g r M ⊕ X) K, (∀ m, aeval (mvpolyPolySuppDef_90 D.c₀ D.e (T m)) f = 0) →
          ∀ᶠ s in 𝓝 (0 : ℂ), aeval (mvpolyPolySuppDef_90 D.c₀ D.e (abs_ne_zero_of_mvpoly_poly_lem_22 (T m) (Δ m) (Z m) s)) f = 0 := by
  obtain ⟨Z, IsConvexMeasureExistsPred82, tr⟩ := L.mvpoly_poly_tot_deg_le_lem_20 G h1 h2
  have ci := fun m => has_deriv_abs_ne_zero_lem D.c₀ D.e (L.mem m) (G.1 m) (IsConvexMeasureExistsPred82 m)
  have IsPolynomialRingsIffPred48 : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (IsNormLePred22 D.c₀ D.e (T m) (Δ m) (Z m)) (fun j =>
      aeval (IsNormLePred22 D.c₀ D.e (T m) (Δ m) (Z m) s) (MvPolynomial.map (algebraMap ℚ K) (IsMatrixLinearLePred D.c₀ D.e 𝒟 D.W j))) s := fun m =>
    (eventually_all.2 fun o => abelian_heights_eventually_lem_10 (L.mem m).2 _ (coeff_exists_lem_24 (Δ m) o) (L.tensor_liouville_iff_lem_34.2 (L.ne m o))).mono fun s hs =>
      hasDerivAt_pi.2 fun j => (has_deriv_eq_lem_8 _ _ (L.mem m) (G.1 m) (IsConvexMeasureExistsPred82 m) (L.idealSubmoduleDef m) hs j).congr_deriv
        (MvPolynomial.aeval_map_algebraMap K _ _).symm
  refine ⟨Z, IsConvexMeasureExistsPred82, fun j => ?_, (flow S.𝒰 K _ (fun m => IsNormLePred22 D.c₀ D.e (T m) (Δ m) (Z m) 0) _ (δ.restrictScalars ℤ)
    {f | ∀ m, aeval (IsNormLePred22 D.c₀ D.e (T m) (Δ m) (Z m) 0) f = 0} (fun a ha => ArtinGaloisNs2300.IsNormNormLePred δ (hK a ha))
    (fun j => tensor_liouville_eq_of_has_deriv_lem (tr j) (.of_forall fun m => hasDerivAt_pi.1 (IsPolynomialRingsIffPred48 m).self_of_nhds j)) fun _ h => h).mono
      fun m hm f hf => ?_⟩
  · simp only [← ci]
    exact tr (core_arithmetic_iff_lem_206 j)
  · refine (hm _ (analyticAt_iff_eventually_differentiableAt.2 ((IsPolynomialRingsIffPred48 m).mono fun s h => h.differentiableAt)) rfl (IsPolynomialRingsIffPred48 m)
      (MvPolynomial.rename core_arithmetic_iff_lem_206 f) fun m => ?_).mono fun s h => ?_
    · rw [MvPolynomial.aeval_rename, ci, tensor_liouville_eq_zero_lem_40, hf]
    · rwa [MvPolynomial.aeval_rename, ci] at h

end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
