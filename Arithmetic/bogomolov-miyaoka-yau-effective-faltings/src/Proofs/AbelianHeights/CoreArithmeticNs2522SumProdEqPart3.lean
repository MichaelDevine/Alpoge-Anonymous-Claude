import Proofs.MatrixLinear.CoreArithmeticNs2522MvpolyPolyEq

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open MvPolynomial Height Module

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : CombinatoricsGraphNs30 g k C Γ}
  {F F' F'' G G' : MatrixStruct42 (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → MatrixStruct42 (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem CombinatoricsGraphNs30.SchemesCurvesNs554.sum_prod_eq_zero_of_mvpoly_poly_lem [Fintype ι] [DecidableEq ι] (s : X.SchemesCurvesNs554 ψ) {r : ℕ}
    (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M) (h : X.CombinatoricsGraphNs2 M B ω) (low : ∀ i,
      X.MatrixLinearNs2268 M B' (ψ i)) {K : Type} [Field K]
    [NumberField K] (e : K →+* ℂ) (fixed : ∀ z, IsAlgebraic ℚ z → (∀ σ : Γ, σ.1 z = z) →
      z ∈ e.range)
    {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous r) (zero : ∀ x, eval (fun i => ψ i x) Q = 0)
      {y : ι → ℂ}
    (ne : eval y Q ≠ 0) : ∃ v : (Fin r → ι) → K, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ∧
      ∑ μ, e (v μ) * ∏ j, y (μ j) ≠ 0 ∧ ∀ μ,
        logHeight₁ (v μ) ≤ ((Fintype.card ι ^ r) ^ 2 * (abelianHeightsDef_662 B (r * B') + 1) * finrank ℚ K :
          ℕ) := by
  obtain ⟨w, rfl⟩ := MatrixLinearNs122.sum_prod_eq_of_mvpoly_poly_lem_2 r Q hQ
  simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
  obtain ⟨n, hn, a, ha⟩ := SubmoduleSumNcardStruct h.orbit
  let T := {x // X.map (M • x) = 0}
  let row : T → (Fin r → ι) → ℂ := fun x μ => ∏ j, ψ (μ j) x
  have conj : ∀ (σ : Γ) (x : T), ∃ x' : T, ∀ μ, σ.1 (row x μ) = row x' μ := fun σ x => by
    obtain ⟨x', h₁, h₂⟩ := CombinatoricsGraphNs30.supp_exists_of_mvpoly_poly_lem_22 σ⁻¹ M₀ x.2
    refine ⟨⟨x', h₁⟩, fun μ => (map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ => ?_)⟩
    rw [h₂ _ _ (s.matrix_linear_eq_lem_2868 _ _)]
    exact σ.1.apply_symm_apply _
  have traces :=
    fun x : T => ha ((Fin r → ι) → ℂ) (fun σ => σ.1.toAddMonoidHom.compLeft _) (fun _ _ _ => rfl)
    (fun σ c v => funext fun μ => map_mul σ.1 c (v μ)) (row x) fun σ hσ => funext fun μ =>
      (map_prod σ.1 _ _).trans (Finset.prod_congr rfl fun j _ =>
        ((s.matrix_linear_eq_lem_2868 σ _).core_arithmetic_eq_lem_7988 M₀ (h.fixed σ hσ) x.2).symm)
  let t : T × Fin n → (Fin r → ι) → ℂ := fun l μ => ∑ j, (a j).1 ω ^ (l.2 : ℕ) * (a j).1 (row l.1 μ)
  have ht : ∀ l, t l = ∑ j, (a j).1 ω ^ (l.2 : ℕ) • (a j).1.toAddMonoidHom.compLeft _ (row l.1) :=
    fun l =>
    funext fun μ => by rw [Finset.sum_apply]; rfl
  have h_step_hyp_3218 : ∀ l μ, ArtinGaloisNs2078 (abelianHeightsDef_662 B (r * B')) (t l μ) := fun l μ =>
    ArtinGaloisNs2078.trace hn (l.2.2.le.trans hn) (fun j => h.low.map _) fun j =>
      (Nat.cast_mul (α := ℝ) r B' ▸ ArtinGaloisNs2078.sum_prod_mem_of_mvpoly_poly_lem fun i => (low (μ i)).low _ l.1.2).map _
  choose ρ hρ using fun l μ => fixed (t l μ) (h_step_hyp_3218 l μ).polynomial_rings_eq_lem_8 fun σ => by
    have := congrFun ((traces l.1).1 l.2 σ) μ
    rwa [← ht l] at this
  obtain ⟨v, h₁, h₂, ⟨μ₀, h₃⟩, h₄⟩ := MatrixLinearNs122.log_height_finrank_exists_of_sum_lem e ρ (by positivity)
    (fun l => log_height_finrank_card_le_lem_2 (i := e) fun μ => hρ l μ ▸ h_step_hyp_3218 l μ) (fun μ => ∏ j,
      y (μ j)) w (fun l => by
      choose x hx using fun j => conj (a j) l.1
      simp only [hρ, t, hx, Finset.mul_sum, mul_left_comm (w _)]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, zero, mul_zero]) ne
  refine ⟨v, fun x => ?_, h₂, fun μ => ?_⟩
  · have hom : (∑ μ, MvPolynomial.C (e (v μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial ι ℂ).IsHomogeneous r :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
          isHomogeneous_X ℂ (μ j)) _
    have sec := AbelianHeightsNs520.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).matrix_linear_iff_lem_10) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (CombinatoricsGraphNs30.matrix_linear_eq_zero_lem_1394 sec M₀ hM fun x hx => ?_) x
    let L : ((Fin r → ι) → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ fun μ => e (v μ)
    have : row ⟨x, hx⟩ ∈ LinearMap.ker L := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      have := congrArg e (h₁ (⟨x, hx⟩, i))
      simp only [map_sum, map_mul, hρ, map_zero] at this
      refine (congrArg L (ht (⟨x, hx⟩, i))).symm.trans ?_
      rw [← this, Fintype.linearCombination_apply]
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _) (traces ⟨x, hx⟩).2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
    exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans this
  · have e₁ : ![v μ, 1] = v ∘ ![μ, μ₀] := by
      ext i
      fin_cases i <;> simp [h₃]
    rw [logHeight₁_eq_logHeight, e₁]
    refine ((logHeight_comp_le _ _).trans h₄).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring

end CoreArithmeticNs2522

end

section

open ExplicitBounds ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24
namespace CoreArithmeticNs2522

open Height Module

theorem abelian_heights_le_lem_1034 {g b N : ℕ} (N₀ : N ≠ 0) (h : g ≤ b) :
    wittSubspaceDef_174 g N ≤ wittSubspaceDef_174 b N :=
  Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _).trans
    (Nat.pow_le_pow_right (by positivity) h))

variable {K : schemesCurvesDef_174} [NumberField K]

theorem abelian_heights_mem_lem_104 (e : ArtinGaloisStruct462 →+* ℂ) {z : ℂ} (hz : IsAlgebraic ℚ z)
    (h : ∀ σ : schemesCurvesDef_498 (e '' K), σ.1 z = z) : z ∈ (e.comp (algebraMap K ArtinGaloisStruct462)).range := by
  obtain ⟨w, rfl⟩ := PolynomialRingsNs24.matrix_linear_exists_lem_1038 e hz
  refine ⟨⟨w, schemes_curves_mem_lem_100 fun γ => ?_⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := artin_galois_eq_lem_7670 e γ.1
  exact e.injective ((hσ w).symm.trans (h ⟨σ, by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ, γ.2 x hx]⟩))

theorem SchemesCurvesNs684.AbelianHeightsNs8.log_height_le_of_finrank_lem_10 (frames : IsSchemesCurvesExistsPred94) (linear : SchemesCurvesNs18)
    {A : SchemesCurvesStruct128 K} {e : ArtinGaloisStruct462 →+* ℂ}
    {g k b n B : ℕ} {F : SchemesCurvesNs684 A e g} {X : CombinatoricsGraphNs30 g k _ _} (cover : F.AbelianHeightsNs8 X) (hg : g ≤ b)
    (hK : finrank ℚ K ≤ n) {c ω : ℂ} (c₀ : c ≠ 0) (h : X.CombinatoricsGraphNs2 (abelianHeightsDef_582 g k) B ω)
    (low : ∀ b, X.MatrixLinearNs2268 (abelianHeightsDef_582 g k) B (c • X.matrix_linear_prop_lem_16 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (abelianHeightsDef_582 g k • x) = 0 → σ (c * X.matrix_linear_prop_lem_16 b x) = c * X.matrix_linear_prop_lem_16 b x) :
    SchemesCurvesNs802 (IsAbelianHeightsNeZeroPred42 b n k B) (logHeight₁ · ≤ IsAbelianHeightsNeZeroPred42 b n k B) A := by
  have k₀ := X.ne_zero
  have M₀ : abelianHeightsDef_582 g k ≠ 0 := by
    unfold abelianHeightsDef_582 wittSubspaceDef_174
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    CombinatoricsGraphNs30.matrix_linear_prop_lem_998 M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.matrix_linear_exists_lem_94
  obtain ⟨A', ch, iso, origin, points⟩ :=
    abelian_heights_exists_lem_34 frames linear cover s model fun i => (hψ i).core_arithmetic_prop_lem_1492
  have zero : X.map (abelianHeightsDef_582 g k • 0) = 0 := by simp
  choose o ho using fun i =>
    abelian_heights_mem_lem_104 (K := K) e ((hψ i).low 0 zero).polynomial_rings_eq_lem_8 fun σ => by
    simpa using s.matrix_linear_eq_lem_2868 σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := abelian_heights_le_lem_1034 (N := 16 * k) (by omega) hg
  have value (v : (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → K) (y : Fin m → ArtinGaloisStruct462) :
      e (∑ μ, (v μ : ArtinGaloisStruct462) * ∏ j, y (μ j)) = ∑ μ, e.comp (algebraMap K ArtinGaloisStruct462) (v μ) * ∏ j,
        (e ∘ y) (μ j) := by simp
  refine SchemesCurvesNs802.schemes_curves_prop_lem_350 ⟨m, by unfold IsAbelianHeightsNeZeroPred42; omega, wittSubspaceDef_174 g (16 * k),
    by unfold IsAbelianHeightsNeZeroPred42; omega, ch, o, {v | (∀ x, ∑ μ, e.comp (algebraMap K ArtinGaloisStruct462) (v μ) * ∏ j,
      ψ (μ j) x = 0) ∧
      ∀ μ, logHeight₁ (v μ) ≤ IsAbelianHeightsNeZeroPred42 b n k B}, origin _ (funext ho), fun i => ?_, fun _ core_arithmetic_eq_lem_15176 =>
        core_arithmetic_eq_lem_15176.2,
    fun y => (points y).trans (and_congr_right fun y₀ => ⟨?_, fun hy => by_contra fun off =>
      ?_⟩)⟩ iso
  · refine (ArtinGaloisNs2078.log_height_finrank_le_lem_36 (ho i ▸ (hψ i).low 0 zero)).trans ?_
    have := Nat.mul_le_mul_left (abelianHeightsDef_662 B B) hK
    rw [← Nat.cast_mul, Nat.cast_le, IsAbelianHeightsNeZeroPred42]
    omega
  · rintro ⟨z, a, hz⟩ v core_arithmetic_eq_lem_15176
    obtain ⟨P, hP⟩ := X.absDef_314.complex_analytic_eq_lem_676
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((value v y).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, core_arithmetic_eq_lem_15176.1, mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.sum_exists_lem_64 s (y := e ∘ y)
      (fun h0 => y₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun z a
        hz => off ⟨z, a, hz⟩
    obtain ⟨v, v₀, v₁, core_arithmetic_eq_lem_15176⟩ := s.sum_prod_eq_zero_of_mvpoly_poly_lem M₀ dvd_rfl h hψ (e.comp (algebraMap K ArtinGaloisStruct462))
      (fun _ => abelian_heights_mem_lem_104 e) hQ Q₀ Q₁
    refine v₁ ((value v y).symm.trans ((map_eq_zero e).2 (hy v ⟨v₀, fun μ =>
      (core_arithmetic_eq_lem_15176 μ).trans (Nat.cast_le.2 ?_)⟩)))
    rw [Fintype.card_fin, IsAbelianHeightsNeZeroPred42, add_assoc, add_assoc, add_assoc]
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
    · unfold abelianHeightsDef_662
      gcongr

end CoreArithmeticNs2522

end
