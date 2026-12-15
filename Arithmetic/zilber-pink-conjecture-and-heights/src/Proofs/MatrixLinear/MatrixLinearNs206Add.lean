import Proofs.PolynomialRings.MatrixLinearNs206ArtinGaloisNs1868

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace ArtinGaloisNs298.MatrixLinearNs206
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties Filter Topology
open MvPolynomial (aeval)
open CoreArithmeticNs1418 (ContainsSpecialLinear absDef_436)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 CombinatoricsGraphNs978 MatrixLinearSizeNs derivDef_10 deriv_eq_lem_18)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open ArtinGaloisNs298.H (PolynomialRingsNs1400 mvpoly_poly_eq_lem_10)

theorem ArtinGaloisNs1868.add {ι : Type} {y : ℂ → ι → ℂ} {Y : ℕ} {h h' : ℂ → ℂ} (a : ArtinGaloisNs1868 y Y h) (b : ArtinGaloisNs1868 y Y h') :
    ArtinGaloisNs1868 y (Y + 1) fun s => h s + h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, MatrixLinearNs1270.mono (MatrixLinearNs1270.add p q) (Nat.le_succ _) (by rw [pow_succ, mul_two]), fun s => by rw [map_add, e, e']⟩

section
variable {g r M N : ℕ} {k : AlgClosureLoc10} {X α : Type} [Fintype X] [Fintype α] {D : CoreArithmeticNs2664 g r M k X α} {δ : D.matrixLinearDef_1086 → k} {Δ : ArtinGaloisNs1088 (g + r)}

theorem CoreArithmeticNs2664.ConvexMeasureSitesNs2.sum_eq_lem_2008 (ok : D.ConvexMeasureSitesNs2 N) (t : D.MatrixLinearNs1736 δ Δ) (φ : D.Φ → k) (c : MatrixLinearNs774 M D.T) (χ : X) : (D.absDef_14 δ φ c χ : ℂ) = φ (c, χ) -
    ∑ o, D.e χ o * (deriv_eq_lem_18 M (tau_2 D.T) (c.1 o) (coeff_exists_lem_24 D.T o) (coeff_exists_lem_24 Δ o) - deriv_eq_lem_18 M (tau_2 D.T) (D.c₀.1 none) 0 (coeff_exists_lem_24 Δ o)) := by
  refine congrArg ((φ (c, χ) : ℂ) - ·) ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun o _ => ?_))
  rw [map_mul, map_intCast, (ok.idealSubmoduleDef _ _ (coeff_exists_lem_24 Δ o) (ok.tensor_liouville_iff_lem_34 c o)).2, ← funext (ok.matrix_sum_eq_lem_172 t o), ← funext (ok.polynomial_rings_eq_lem_5546 c o),
    ← ok.polynomial_rings_eq_lem_3804, ← MvPolynomial.aeval_algebraMap_apply]
  rfl

theorem CoreArithmeticNs2664.ConvexMeasureSitesNs2.matrix_linear_eq_lem_4168 (ok : D.ConvexMeasureSitesNs2 N) (δ : D.matrixLinearDef_1086 → k) (c : MatrixLinearNs774 M D.T) (χ : X) :
    (D.x (c, .inr χ) : ℂ) * D.artin_galois_prop_of_ideal_lem_22 δ (c, χ) = δ (c, .inr χ) := mul_inv_cancel_left₀ (ok.artin_galois_ne_lem c χ) _

theorem CoreArithmeticNs2664.ConvexMeasureSitesNs2.polynomial_rings_eq_zero_of_mvpoly_poly_lem (ok : D.ConvexMeasureSitesNs2 N) (t : D.MatrixLinearNs1736 δ Δ) (h : ∀ j, (δ (D.c₀, j) : ℂ) = 0) : δ = 0 := by
  have z0 : ∀ o, coeff_exists_lem_24 D.T o + (0 : ℂ) • coeff_exists_lem_24 Δ o = coeff_exists_lem_24 D.T o := fun o => by rw [zero_smul, add_zero]
  have a : ∀ o b, derivDef_10 M (tau_2 D.T) (D.c₀.1 o) (coeff_exists_lem_24 D.T o) (coeff_exists_lem_24 Δ o) b = 0 := fun o b => ((t.2.2 D.c₀).1 (o, b)).symm.trans (h _)
  funext ⟨c, j⟩
  refine Subtype.ext (show (δ (c, j) : ℂ) = 0 from ?_)
  rcases j with ⟨o, b⟩ | χ
  · rw [(t.2.2 c).1, (ok.idealSubmoduleDef _ _ (coeff_exists_lem_24 Δ o) (ok.tensor_liouville_iff_lem_34 c o)).1]
    simp only [ok.A o, a, mul_zero, Finset.sum_const_zero]
  · have b := (mul_eq_zero.1 ((ok.matrix_linear_eq_lem_4168 δ D.c₀ χ).trans (h _))).resolve_left (ok.artin_galois_ne_lem _ χ)
    rw [(t.2.2 _).2] at b
    rw [← ok.matrix_linear_eq_lem_4168, (t.2.2 c).2, Eq.trans (Finset.sum_congr rfl fun o _ => ?_) b, mul_zero]
    have := tensor_liouville_eq_lem_34 (τ := tau_2 D.T) ok.mem.2 _ _ ((z0 o).symm ▸ ok.tensor_liouville_iff_lem_34 D.c₀ o) ((z0 o).symm ▸ ok.tensor_liouville_iff_lem_34 c o)
    rw [z0, a, mul_zero] at this
    rw [matrixDef_200, matrixDef_200, sub_eq_zero.1 this.symm]
end

theorem polynomial_rings_eq_lem_1062 (flow : MvpolyPolyHasDerivStruct) : IsPolynomialRingsEqPred1350 := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ Z Y δ Δ φ IsConvexMeasureExistsPred82 st t hκ' hφ
  have τ : tau_2 D.T ∈ absDef_314 g := ok.mem.2
  have abs_lt_lem_418 : 65536 ≤ N := ok.matrix_linear_mem_of_mvpoly_poly_lem_134
  have h_mem_hyp_3274 := ok.card_le_lem_590.2.2
  have hY : ∀ {a}, a ≤ 99 * N → a ≤ Y := fun l => (polynomial_rings_le_lem_86 ok.matrix_linear_mem_of_mvpoly_poly_lem_134 l).trans (IsConvexMeasureExistsPred82.trans ((CoreArithmeticNs1418.core_arithmetic_le_lem_5336 4 Z).trans st.le))
  obtain ⟨S, s1, s2⟩ := polynomial_rings_mem_lem_296 g r M k X α γ D N κ ok hκ δ Δ φ t (Set.subset_union_left.trans hκ')
    (matrix_linear_iff_lem_1184.2 (matrix_linear_le_lem_2098 (IsConvexMeasureExistsPred82.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 4 Z)) (matrix_linear_iff_lem_1184.1 hφ)))
  have hΔ : Δ.IsSymm ∧ tau_2 Δ = 0 := ⟨t.1, t.2.1⟩
  have z0 : ∀ o, coeff_exists_lem_24 D.T o + (0 : ℂ) • coeff_exists_lem_24 Δ o = coeff_exists_lem_24 D.T o := fun o => by rw [zero_smul, add_zero]
  have n0 : ∀ o, MatrixLinearSizeNs M (tau_2 D.T) (D.c₀.1 o) (coeff_exists_lem_24 D.T o + (0 : ℂ) • coeff_exists_lem_24 Δ o) ≠ 0 := fun o => (z0 o).symm ▸ ok.tensor_liouville_iff_lem_34 D.c₀ o
  have ci := has_deriv_abs_ne_zero_lem D.c₀.1 D.e ok.mem hΔ s1
  let y : ℂ → α ⊕ MatrixLinearNs1620 g r M X → ℂ := fun s => Sum.elim (mvpoly_poly_eq_lem_10 D.a) (IsNormLePred22 D.c₀.1 D.e D.T Δ S s)
  have linear_recurrence_eq_lem_96 : ∀ χ, ∑ o, D.e χ o * matrixDef_200 M D.T Δ (D.c₀.1 o) o (primeDef S o) 0 = D.artin_galois_prop_of_ideal_lem_22 δ (D.c₀, χ) := fun χ => by
    simp only [(t.2.2 _).2, matrixDef_200, mul_zero, zero_mul]
  have derivDef_58 : ∀ j, y 0 (.inr (core_arithmetic_iff_lem_206 j)) = D.x (D.c₀, j) ∧ HasDerivAt (y · (.inr (core_arithmetic_iff_lem_206 j))) (δ (D.c₀, j)) 0 := fun j => by
    have a : mvpolyPolySuppDef_90 D.c₀.1 D.e (abs_ne_zero_of_mvpoly_poly_lem_22 D.T Δ S 0) j = D.x (D.c₀, j) := by rw [tensor_liouville_eq_zero_lem_40, ok.x]
    refine ⟨(congrFun (ci 0) j).trans a, ?_⟩
    rcases j with ⟨o, b⟩ | χ
    · exact (has_deriv_eq_lem_86 τ _ _ (n0 o) b).congr_deriv (by rw [z0]; exact ((t.2.2 _).1 (o, b)).symm)
    · exact (has_deriv_sum_eq_lem _ _ ok.mem hΔ s1 n0 χ).congr_deriv (by rw [a, linear_recurrence_eq_lem_96, ok.matrix_linear_eq_lem_4168])
  have polynomial_rings_prop_of_mvpoly_poly_lem_186 := congrFun (ok.polynomial_rings_eq_lem_3804 0 0)
  have IsAbelianHeightsLePred24 : ∀ {j} {a : k}, a ∈ Set.range κ → (∀ s, y s j = a) → ∃ i, y 0 j = Sum.elim κ (Sum.elim D.x (D.artin_galois_prop_of_ideal_lem_22 δ)) i ∧
      HasDerivAt (y · j) (Sum.elim (0 : γ → k) (Sum.elim δ φ) i : k) 0 := fun ⟨i, e⟩ h =>
    ⟨.inl i, (h 0).trans (congrArg Subtype.val e).symm, by rw [funext h]; exact hasDerivAt_const _ _⟩
  have E : ∀ j, ∃ i, y 0 j = Sum.elim κ (Sum.elim D.x (D.artin_galois_prop_of_ideal_lem_22 δ)) i ∧
      HasDerivAt (y · j) (Sum.elim (0 : γ → k) (Sum.elim δ φ) i : k) 0 := by
    rintro (a | ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ)
    · exact IsAbelianHeightsLePred24 (hκ ⟨.inl a, rfl⟩) fun _ => rfl
    · exact IsAbelianHeightsLePred24 (hκ ⟨.inr none, rfl⟩) fun _ => (polynomial_rings_prop_of_mvpoly_poly_lem_186 none).symm
    · fin_cases i
      · exact IsAbelianHeightsLePred24 (hκ ⟨.inr (some (0, c)), rfl⟩) fun _ => (polynomial_rings_prop_of_mvpoly_poly_lem_186 (some (0, c))).symm
      · exact IsAbelianHeightsLePred24 (hκ ⟨.inr (some (1, c)), rfl⟩) fun _ => (polynomial_rings_prop_of_mvpoly_poly_lem_186 (some (1, c))).symm
      · cases b
        · exact IsAbelianHeightsLePred24 (hκ ⟨.inr (some (2, c)), rfl⟩) fun _ => rfl
        · exact IsAbelianHeightsLePred24 (hκ' (.inl ⟨(o, c), rfl⟩)) fun _ => (ok.matrix_sum_eq_lem_172 t o c).symm
      · exact ⟨.inr (.inl (D.c₀, .inl (o, c))), derivDef_58 (.inl (o, c))⟩
    · exact ⟨.inr (.inl (D.c₀, .inr χ)), derivDef_58 (.inr χ)⟩
    · refine ⟨.inr (.inr (D.c₀, χ)), linear_recurrence_eq_lem_96 χ, (HasDerivAt.fun_sum fun o _ => (has_deriv_prop_lem_10 ok.mem (n0 o) _).const_mul _).congr_deriv ?_⟩
      have a := (ok.sum_eq_lem_2008 t φ D.c₀ χ).symm.trans (s2 _ χ)
      simp only [z0, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Sum.elim_inr] at a ⊢
      linear_combination -a
    · exact IsAbelianHeightsLePred24 (hκ' (.inr ⟨χ, rfl⟩)) fun _ => (s2 _ χ).symm
  have p2 : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
  have V : ∀ j, ArtinGaloisNs1868 y 1 (y · j) := fun j => ArtinGaloisNs1868.polynomialRingsDef_42 ⟨j, fun _ => rfl⟩
  have F : ∀ j, ∃ h, ArtinGaloisNs1868 y Y h ∧ ∀ s, (∀ o, MatrixLinearSizeNs M (tau_2 D.T) (D.c₀.1 o) (coeff_exists_lem_24 D.T o + s • coeff_exists_lem_24 Δ o) ≠ 0) →
      HasDerivAt (y · j) ((2 ^ N)⁻¹ * h s) s := by
    have c0 : ∀ a : ℂ, ∃ h, ArtinGaloisNs1868 y Y h ∧ ∀ s, (∀ o, MatrixLinearSizeNs M (tau_2 D.T) (D.c₀.1 o) (coeff_exists_lem_24 D.T o + s • coeff_exists_lem_24 Δ o) ≠ 0) →
        HasDerivAt (fun _ => a) ((2 ^ N)⁻¹ * h s) s := fun a =>
      ⟨_, ArtinGaloisNs1868.convex_measure_eq_lem_2568 (n := 0) (Nat.zero_le _), fun s _ => (hasDerivAt_const s a).congr_deriv (by simp)⟩
    rintro (a | ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ)
    · exact c0 _
    · exact c0 _
    · fin_cases i
      iterate 3 exact c0 _
      obtain ⟨h, a1, a2⟩ := ok.mvpoly_poly_ideal_eq_zero_lem_10 t (y := y) (by
          rintro (a | _ | ⟨i, c⟩)
          · exact ⟨.inl a, fun _ => rfl⟩
          · exact ⟨.inr (.inl (none, false, none)), fun _ => (polynomial_rings_prop_of_mvpoly_poly_lem_186 none).symm⟩
          · fin_cases i
            exacts [⟨.inr (.inl (none, false, some (0, c))), fun _ => (polynomial_rings_prop_of_mvpoly_poly_lem_186 (some (0, c))).symm⟩,
              ⟨.inr (.inl (none, false, some (1, c))), fun _ => (polynomial_rings_prop_of_mvpoly_poly_lem_186 (some (1, c))).symm⟩,
              ⟨.inr (.inl (none, false, some (2, c))), fun _ => rfl⟩, ⟨.inr (.inl (none, false, some (2, c))), fun _ => rfl⟩])
        (fun p => ⟨.inr (.inl (p.1, true, some (2, p.2))), fun _ => (ok.matrix_sum_eq_lem_172 t p.1 p.2).symm⟩) o (D.c₀.1 o) c
        (z := fun s => coeff_exists_lem_24 D.T o + s • coeff_exists_lem_24 Δ o) fun e => ⟨.inr (.inl (o, false, some (3, e))), fun _ => rfl⟩
      exact ⟨h, a1.mono (hY (by omega)), fun s hs => (has_deriv_eq_lem_86 τ _ _ (hs o) c).congr_deriv (by
        rw [a2 s (hs o), inv_mul_cancel_left₀ p2])⟩
    · exact ⟨_, ((ArtinGaloisNs1868.IsCoreArithmeticEqPred2 (Y := N)).mul ((V (.inr (.inr (.inl χ)))).mul (V (.inr (.inr (.inr (.inl χ))))))).mono (hY (by omega)),
        fun s hs => (has_deriv_sum_eq_lem _ _ ok.mem hΔ s1 hs χ).congr_deriv (inv_mul_cancel_left₀ p2 _).symm⟩
    · refine ⟨_, (((ArtinGaloisNs1868.core_arithmetic_prop_lem_8 Finset.univ fun o => (ArtinGaloisNs1868.convex_measure_eq_lem_2568 ((ok.e χ).2 o)).mul (ArtinGaloisNs1868.cont_measurable_norm_eq_lem (y := y)
        (w := fun s j => y s (.inr (.inl (o, true, j)))) (fun i => ⟨_, fun _ => rfl⟩) (ok.sq (D.c₀.1 o)).1)).mono
          (show _ ≤ 9 * N by rw [Finset.card_univ]; omega)).add
        (((ArtinGaloisNs1868.IsCoreArithmeticEqPred2 (Y := N)).mul (V (.inr (.inr (.inr (.inr χ)))))).mono (by omega))).mono (hY (by omega)),
        fun s hs => (has_deriv_eq_lem_8 _ _ ok.mem hΔ s1 ok.idealSubmoduleDef hs (.inr (.inr (.inl χ)))).congr_deriv ?_⟩
      simp only [mul_left_comm _ ((2 : ℂ) ^ N), ← Finset.mul_sum, ← mul_add]
      rw [mul_inv_cancel_left₀ p2]
      refine (map_add _ _ _).trans ?_
      rw [MvPolynomial.aeval_X, map_sum]
      simp only [map_mul, map_intCast, MvPolynomial.aeval_rename]
      rfl
    · exact c0 _
  choose e e1 e2 using E
  choose h h1 h2 using F
  choose P p1 core_arithmetic_ne_zero_lem_70 using h1
  have sumDef_200 : y 0 = algebraMap k ℂ ∘ (Sum.elim κ (Sum.elim D.x (D.artin_galois_prop_of_ideal_lem_22 δ)) ∘ e) := funext e1
  have ev : ∀ f, algebraMap k ℂ (aeval (Sum.elim κ (Sum.elim D.x (D.artin_galois_prop_of_ideal_lem_22 δ)) ∘ e) f) = aeval (y 0) f := fun f =>
    sumDef_200 ▸ (matrix_linear_eq_of_mvpoly_poly_lem_400 (v := 0) (algebraMap k ℂ) f).1
  have K := flow _ k Z Y _ P (2 ^ N)⁻¹ (st.comp e ((Nat.le_add_left _ _).trans (ok.card.trans ((CoreArithmeticNs1418.core_arithmetic_le_lem_5336 9 N).trans IsConvexMeasureExistsPred82)))) p1
    (Set.mem_of_eq_of_mem (funext fun j => (algebraMap k ℂ).injective (by
      rw [ev, core_arithmetic_ne_zero_lem_70, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat]
      exact (mul_inv_cancel_left₀ p2 _).symm.trans (congrArg _ ((h2 j 0 n0).unique (e2 j)))))
      (Submodule.smul_mem _ ((2 : k) ^ N) (matrix_linear_le_lem_1280 (matrix_linear_iff_lem_1184.1 hφ) e))) y sumDef_200
    ((eventually_all.2 fun o => abelian_heights_eventually_lem_10 τ _ (coeff_exists_lem_24 Δ o) (ok.tensor_liouville_iff_lem_34 D.c₀ o)).mono fun s hs => hasDerivAt_pi.2 fun j => by
      simp only [core_arithmetic_ne_zero_lem_70]; exact h2 j s hs)
  have combinatoricsGraphDef_88 : ∀ s f, aeval (y s) (MvPolynomial.rename (Sum.map id core_arithmetic_iff_lem_206) f) =
      aeval (R := ℤ) (Sum.elim (mvpoly_poly_eq_lem_10 D.a) (mvpolyPolySuppDef_90 D.c₀.1 D.e (abs_ne_zero_of_mvpoly_poly_lem_22 D.T Δ S s))) f := fun s f => by
    rw [MvPolynomial.aeval_rename, ← ci]
    exact congrArg (aeval · f) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  have Q := ok.par Δ S t.1 t.2.1 s1 fun f sf linear_recurrence_eq_lem_96 => by
    simp only [← combinatoricsGraphDef_88]
    exact K _ (CoreArithmeticNs3798.mono (artin_galois_prop_of_mvpoly_poly_lem_46 sf _) (hY (by omega))) ((map_eq_zero _).1 ((ev _).trans (by rw [combinatoricsGraphDef_88, tensor_liouville_eq_zero_lem_40, linear_recurrence_eq_lem_96])))
  exact ok.polynomial_rings_eq_zero_of_mvpoly_poly_lem t fun j => (derivDef_58 j).2.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    ((Q j).mono fun s hs => (congrFun (ci s) j).trans hs))

end ArtinGaloisNs298.MatrixLinearNs206
