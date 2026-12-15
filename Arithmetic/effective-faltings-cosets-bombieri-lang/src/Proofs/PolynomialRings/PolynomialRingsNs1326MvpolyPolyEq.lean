module
public import Proofs.ArtinGalois.PolynomialRingsNs1326ArtinGaloisInj
public import Proofs.PolynomialRings.PolynomialRingsNs1326PolynomialRings1250
public import Proofs.CombinatoricsGraph.PolynomialRingsNs1326SumMem572
public import Proofs.ArtinGalois.PolynomialRingsNs1326ArtinGaloisLe
public import Proofs.PolynomialRings.PolynomialRingsNs1326CombinatoricsGraphLe
public import Proofs.PolynomialRings.PolynomialRingsNs1326CombinatoricsGraphMvpoly
public import Proofs.PolynomialRings.PolynomialRingsNs1326PolynomialRingsEq
public import Proofs.PolynomialRings.ArtinGaloisNs266PolynomialRingsNs694
public import Proofs.PolynomialRings.PolynomialRingsNs1662ArtinGaloisIff
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1326
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem mvpoly_poly_eq_lem_2476 {S : MatrixLinearNs708} {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R]
    [IsScalarTower S.k S.E R] (matrix_linear_prop_of_prime_lem_26 : Fin (S.r + 1) → S.E) (P : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (u : Fin (S.r + 1) → R) :
    aeval u (aeval (Sum.elim X fun i => C (matrix_linear_prop_of_prime_lem_26 i)) P : MvPolynomial (Fin (S.r + 1)) S.E) =
      aeval (Sum.elim u fun i => algebraMap S.E R (matrix_linear_prop_of_prime_lem_26 i)) P := by
  rw [← AlgHom.restrictScalars_apply S.k, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun s => ?_)
  rcases s with i | i <;> simp

theorem polynomial_rings_eq_lem_2440 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) {S : MatrixLinearNs708} {g M : ℕ} {θ : S.k}
    (hS : S.PolynomialRingsNs1340 g θ) (h_le_hyp_15442 : g ≤ M) {q : S.G.CoreArithmeticNs62 S.E} {tot_deg_exists_of_mvpoly_poly_lem_8 : Fin (S.r + 1) → S.E} (hq : q.ConvexMeasureNs74 tot_deg_exists_of_mvpoly_poly_lem_8)
    (hxq : ∀ l, Exceptional M fun _ : Unit => tot_deg_exists_of_mvpoly_poly_lem_8 l) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : e o = 1)
    (h0 : (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e) (l : Fin (S.r + 1)) : Exceptional (G^[2] M) fun _ : Unit => e l := by
  classical
  obtain ⟨_, ⟨-, ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_42264⟩, -⟩, hL⟩ := hS
  obtain ⟨j, l', hj⟩ := S.G.complete S.E q q tot_deg_exists_of_mvpoly_poly_lem_8 tot_deg_exists_of_mvpoly_poly_lem_8 hq hq
  have hz : (q - q).ConvexMeasureNs74 fun l => aeval (Sum.elim tot_deg_exists_of_mvpoly_poly_lem_8 tot_deg_exists_of_mvpoly_poly_lem_8) (S.G.law j l) := S.G.sound S.E q q tot_deg_exists_of_mvpoly_poly_lem_8 tot_deg_exists_of_mvpoly_poly_lem_8 hq hq j l' hj
  rw [sub_self] at hz
  obtain ⟨u, hu, h_step_hyp_13926⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 h0 hz
  choose qq hqb h_step_hyp_14030 using hL
  set W : Option (Fin (S.r + 1)) → S.E := fun p => Option.elim p (algebraMap S.k S.E θ) tot_deg_exists_of_mvpoly_poly_lem_8 with h_eq_hyp_5796
  have zmodDef_48 : ∀ l, aeval (Sum.elim tot_deg_exists_of_mvpoly_poly_lem_8 tot_deg_exists_of_mvpoly_poly_lem_8) (S.G.law j l) =
      aeval W (rename (Option.map (Sum.elim id id)) (qq j l)) := by
    intro l
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_168 S (h_step_hyp_14030 j l), aeval_rename]
    refine congrArg (fun f => aeval f (qq j l)) (funext fun p => ?_)
    rcases p with _ | (i | i) <;> rfl
  have hW : ∀ p, Exceptional M fun _ : Unit => W p := by
    rintro (_ | i)
    · refine ⟨μ, hμ0, h_step_hyp_38966.mono h_le_hyp_15442, ?_⟩
      have h1 := aeval_algebraMap_apply (R := ℤ) S.E (fun _ : Unit => θ) μ
      rw [h_step_hyp_42264, map_zero] at h1
      exact h1
    · exact hxq i
  have hB : ∀ l, Bounded2 M (rename (Option.map (Sum.elim id id)) (qq j l)) := fun l =>
    ((combinatorics_graph_eq_lem_6106 _ (Option (Fin (S.r + 1))) g g (qq j l) (qq j l)).2.2.2.2.2.2.2.2.2.1 (hqb j l) _).mono h_le_hyp_15442
  have hlo : aeval (Sum.elim tot_deg_exists_of_mvpoly_poly_lem_8 tot_deg_exists_of_mvpoly_poly_lem_8) (S.G.law j o) = u := by
    have := congrFun h_step_hyp_13926 o
    simp only [Pi.smul_apply, smul_eq_mul, he, mul_one] at this
    exact this
  have h_le_hyp_4608 : e l = aeval W (rename (Option.map (Sum.elim id id)) (qq j l)) /
      aeval W (rename (Option.map (Sum.elim id id)) (qq j o)) := by
    rw [← zmodDef_48, ← zmodDef_48, hlo]
    have := congrFun h_step_hyp_13926 l
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ hu]
  have hB0 : aeval W (rename (Option.map (Sum.elim id id)) (qq j o)) ≠ 0 := by rw [← zmodDef_48, hlo]; exact hu
  rw [h_le_hyp_4608]
  exact polynomial_rings_eq_of_mvpoly_poly_lem_926 hG hT W hW (hB l) (hB o) hB0

theorem polynomial_rings_prop_lem_1548 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (h_eq_hyp_2758 : PolynomialRingsNs1250 G) (h_mem_hyp_1024 : IsPolynomialRingsEqPred1504 G)
    (val_fld_5022 : IsMvpolyPolyCardExistsPred28 G) (S : MatrixLinearNs708) {g : ℕ} {θ : S.k} (hA : S.PolynomialRingsNs20 g θ) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.CoreArithmeticNs62 L} {h_step_hyp_22822 : Fin (S.r + 1)}
    {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))} (hδ : S.PolynomialRingsNs1212 g δ h_step_hyp_22822 b T)
    {H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} (hH : S.abelianHeightsDef_224 δ = H) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E}
    (he : S.ω.IsAbelianHeightsEqZeroPred8 o e) (h0 : (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω) (_ : IsScalarTower S.k S.E Ω)
      (Z Φ : S.G.CoreArithmeticNs62 Ω) (ζ : Fin (S.r + 1) → Ω) (n N : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E)
      (V : Finset S.E), Z.ConvexMeasureNs74 ζ ∧ ζ o = 1 ∧ S.abelianHeightsDef_224 Z = Set.univ ∧ 0 < n ∧ n ≤ G^[5] g ∧
      PolynomialRingsNs2214 (G^[3 * n + 30] g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, (f l).IsHomogeneous N) ∧
      (∀ l, eval e (f l) = e l) ∧ Φ.ConvexMeasureNs74 (fun l => aeval ζ (f l)) ∧
      S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) (Φ - n • Z) ∧
      ∀ s ∈ H, ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Z = Z + S.const Ω s ∧
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Φ = Φ := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hS : S.PolynomialRingsNs1340 g θ := hA.1
  have hr : S.r + 1 ≤ g := by obtain ⟨_, hD, -⟩ := hS; exact hD.2.2.2.1
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  obtain ⟨K₀, _, _, _, _, Z, h_eq_hyp_7248, ζ, T₀, IsConvexMeasureExistsPred82, h_step_hyp_21332, hgen⟩ := mvpoly_poly_eq_zero_lem_108 S hA
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  let Ω := AlgebraicClosure K₀
  set h_eq_hyp_9424 := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z with h_step_hyp_32148
  set ξ : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with hξ
  have h_step_hyp_41830 : h_eq_hyp_9424.ConvexMeasureNs74 ξ := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) IsConvexMeasureExistsPred82.2.1
  have h_step_hyp_35288 : S.abelianHeightsDef_224 h_eq_hyp_9424 = Set.univ := by
    have h := S.matrix_linear_eq_lem_944 (IsScalarTower.toAlgHom S.E K₀ Ω) Z
    rw [h_step_hyp_21332] at h
    exact h
  obtain ⟨n, Ψ, o', y, core_arithmetic_le_lem_1142, h_ne_zero_hyp_784, polynomial_rings_eq_lem_148, hinv, hy, h_step_hyp_7876, core_arithmetic_eq_lem_9086⟩ := separable_sum_mem_of_ncard_lem hG hT h_mem_hyp_1024 S hS IsConvexMeasureExistsPred82 h_step_hyp_21332 hδ hH Ω
  set m₁ := G^[3 * n + 10] g with hm₁
  have h_le_hyp_5870 : g ≤ m₁ := hG.core_arithmetic_le_lem_262 _ g
  have hfix : ∀ σ : Ω ≃ₐ[S.E] Ω, (∀ l, σ (algebraMap K₀ Ω (ζ l)) = algebraMap K₀ Ω (ζ l)) →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ := by
    intro σ hσ
    refine hinv σ 0 H.zero_mem ?_
    rw [map_zero, add_zero]
    have h1 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_step_hyp_41830
    have h2 : (fun l => ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) (ξ l)) = ξ := funext fun l => hσ l
    rw [h2] at h1
    exact PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext h1 h_step_hyp_41830
  obtain ⟨κ, _, c, d, A, -, hc, h_log_hyp_526, h_step_hyp_20170, h_step_hyp_45106⟩ := artin_galois_prop_lem_2534 hG hT val_fld_5022 S h_le_hyp_5870 hr IsConvexMeasureExistsPred82 Ω hy h_step_hyp_7876 core_arithmetic_eq_lem_9086 hfix
  set a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => aeval (Sum.elim X fun i => C (c i)) (A l)
    with ha
  have h_step_hyp_48078 : Ψ.ConvexMeasureNs74 fun l => aeval ξ (a l) := by simpa only [ha, mvpoly_poly_eq_lem_1136] using h_step_hyp_45106
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, aeval ξ (a l₀) ≠ 0 := by
    by_contra h
    exact h_step_hyp_48078.matrix_linear_ne_zero_lem_18 (funext fun l => not_not.1 fun h' => h ⟨l, h'⟩)
  set m₂ := G^[6] m₁ with hm₂
  have h_le_hyp_12088 : g ≤ m₂ := h_le_hyp_5870.trans (hG.core_arithmetic_le_lem_262 6 m₁)
  have hF0 : aeval (Sum.elim ζ fun i => algebraMap S.E K₀ (c i)) (A l₀) ≠ 0 := by
    intro h_deriv_hyp_28
    apply hl₀
    rw [ha, mvpoly_poly_eq_lem_1136]
    have h1 : (Sum.elim ξ fun i => algebraMap S.E Ω (c i)) =
        algebraMap K₀ Ω ∘ Sum.elim ζ fun i => algebraMap S.E K₀ (c i) := by
      funext s
      rcases s with i | i
      · rfl
      · simp [IsScalarTower.algebraMap_apply S.E K₀ Ω]
    rw [h1, aeval_algebraMap_apply, h_deriv_hyp_28, map_zero]
  obtain ⟨q, tot_deg_exists_of_mvpoly_poly_lem_8, -, hq, h_step_hyp_520, h_step_hyp_37826⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_108 hG hT h_eq_hyp_2758 S h_le_hyp_12088 (hr.trans h_le_hyp_12088) IsConvexMeasureExistsPred82 c hc (A l₀) (h_log_hyp_526 l₀) hF0
  have h_step_hyp_56950 : eval tot_deg_exists_of_mvpoly_poly_lem_8 (a l₀) ≠ 0 := by
    rw [← coe_aeval_eq_eval]
    change aeval tot_deg_exists_of_mvpoly_poly_lem_8 (aeval (Sum.elim X fun i => C (c i)) (A l₀) : MvPolynomial (Fin (S.r + 1)) S.E) ≠ 0
    rw [mvpoly_poly_eq_lem_1136]
    simpa using h_step_hyp_37826
  have h_diff_hyp : h_eq_hyp_9424.Specialises S.E (0 : S.G.CoreArithmeticNs62 S.E) := by
    have : (0 : S.G.CoreArithmeticNs62 S.E) ∈ S.abelianHeightsDef_224 h_eq_hyp_9424 := by rw [h_step_hyp_35288]; trivial
    exact this
  have he1 : e o = 1 := he.2.1
  have h_step_hyp_59752 : ξ o ≠ 0 := PolynomialRingsNs1216.CoreArithmeticNs62.Specialises.matrix_linear_ne_zero_lem_18 h_diff_hyp h_step_hyp_41830 h0 (by rw [he1]; exact one_ne_zero)
  set convexMeasureDef_824 : Fin (S.r + 1) → Ω := (ξ o)⁻¹ • ξ with h_step_hyp_19058
  have h_step_hyp_52956 : h_eq_hyp_9424.ConvexMeasureNs74 convexMeasureDef_824 := h_step_hyp_41830.smul (inv_ne_zero h_step_hyp_59752)
  have h_step_hyp_38358 : convexMeasureDef_824 o = 1 := by simp [h_step_hyp_19058, h_step_hyp_59752]
  have h_step_hyp_26176 : Ψ.ConvexMeasureNs74 fun l => aeval convexMeasureDef_824 (a l) := by
    have h1 : (fun l => aeval convexMeasureDef_824 (a l)) = ((ξ o)⁻¹ ^ d) • fun l => aeval ξ (a l) := by
      funext l
      rw [h_step_hyp_19058, polynomial_rings_eq_of_mvpoly_poly_lem_662 (h_step_hyp_20170 l)]
      rfl
    rw [h1]
    exact h_step_hyp_48078.smul (pow_ne_zero _ (inv_ne_zero h_step_hyp_59752))
  obtain ⟨j₀, i₀, prop_fld_236⟩ := S.G.complete S.E (0 : S.G.CoreArithmeticNs62 S.E) q e tot_deg_exists_of_mvpoly_poly_lem_8 h0 hq
  set matrix_linear_prop_of_prime_lem_26 : Fin (S.r + 1) → S.E := fun i => aeval (Sum.elim e tot_deg_exists_of_mvpoly_poly_lem_8) (S.G.law j₀ i) with h_le_hyp_2628
  have h_eq_hyp_7296 : (0 - q).ConvexMeasureNs74 matrix_linear_prop_of_prime_lem_26 := S.G.sound S.E (0 : S.G.CoreArithmeticNs62 S.E) q e tot_deg_exists_of_mvpoly_poly_lem_8 h0 hq j₀ i₀ prop_fld_236
  obtain ⟨j₁, i₁, hj₁⟩ := S.G.complete S.E (0 : S.G.CoreArithmeticNs62 S.E) (0 - q) e matrix_linear_prop_of_prime_lem_26 h0 h_eq_hyp_7296
  set w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E :=
    fun l => aeval (Sum.elim X fun i => C (matrix_linear_prop_of_prime_lem_26 i)) (S.G.law j₁ l) with hw
  have hwe : ∀ l, eval e (w l) = aeval (Sum.elim e matrix_linear_prop_of_prime_lem_26) (S.G.law j₁ l) := fun l => by
    have h := mvpoly_poly_eq_lem_2476 (R := S.E) matrix_linear_prop_of_prime_lem_26 (S.G.law j₁ l) e
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  have h_step_hyp_14030 : q.ConvexMeasureNs74 fun l => eval e (w l) := by
    have h1 : (0 - (0 - q)).ConvexMeasureNs74 fun l => aeval (Sum.elim e matrix_linear_prop_of_prime_lem_26) (S.G.law j₁ l) :=
      S.G.sound S.E (0 : S.G.CoreArithmeticNs62 S.E) (0 - q) e matrix_linear_prop_of_prime_lem_26 h0 h_eq_hyp_7296 j₁ i₁ hj₁
    rw [sub_sub_cancel] at h1
    simpa only [hwe] using h1
  obtain ⟨u₀, h_ne_zero_hyp_810, hwx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 hq h_step_hyp_14030
  obtain ⟨h_step_hyp_34466, h_step_hyp_7440⟩ := artin_galois_prop_lem_1010 S IsConvexMeasureExistsPred82.1 IsConvexMeasureExistsPred82.2.1 hgen h_step_hyp_21332 Ω q
  have h_lt_hyp_498 : (S.G.map S.homogeneous ((h_step_hyp_34466 : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_eq_hyp_9424).ConvexMeasureNs74
      fun l => aeval convexMeasureDef_824 (w l) := by
    rw [h_step_hyp_7440]
    have coeff_ne_zero_of_val_lem : aeval convexMeasureDef_824 (w i₁) ≠ 0 := fun h' =>
      hj₁ (by rw [← hwe i₁]; exact ArtinGaloisNs266.artin_galois_eq_zero_of_mvpoly_poly_lem_94 S h_step_hyp_52956 h0 h_step_hyp_38358 he1 h_diff_hyp h')
    have hc' : (S.const Ω (0 - q)).ConvexMeasureNs74 fun i => algebraMap S.E Ω (matrix_linear_prop_of_prime_lem_26 i) :=
      S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) h_eq_hyp_7296
    have h1 : (h_eq_hyp_9424 - S.const Ω (0 - q)).ConvexMeasureNs74
        fun l => aeval (Sum.elim convexMeasureDef_824 fun i => algebraMap S.E Ω (matrix_linear_prop_of_prime_lem_26 i)) (S.G.law j₁ l) :=
      S.G.sound Ω h_eq_hyp_9424 _ convexMeasureDef_824 _ h_step_hyp_52956 hc' j₁ i₁ (by rw [← mvpoly_poly_eq_lem_2476]; exact coeff_ne_zero_of_val_lem)
    have h2 : h_eq_hyp_9424 - S.const Ω (0 - q) = h_eq_hyp_9424 + S.const Ω q := by rw [map_sub, map_zero]; abel
    rw [h2] at h1
    simpa only [hw, mvpoly_poly_eq_lem_2476] using h1
  have h_eq_hyp_8462 := ArtinGaloisNs266.artin_galois_eq_of_mvpoly_poly_lem_320 S h_step_hyp_52956 (h_step_hyp_34466 : Ω →ₐ[S.E] Ω) h_lt_hyp_498 h_step_hyp_20170 h_step_hyp_26176
  obtain ⟨J₀, h_step_hyp_57096, -, h_step_hyp_8660⟩ := ArtinGaloisNs266.mvpoly_poly_exists_lem_240 S h_step_hyp_52956 h_step_hyp_38358 h0 he1 h_diff_hyp
  have h_ne_zero_hyp_1860 : eval e (bind₁ w (a l₀)) ≠ 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_434 hwx (h_step_hyp_20170 l₀)]
    exact mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_810) h_step_hyp_56950
  obtain ⟨h_step_hyp_24138, h_step_hyp_50150, h_step_hyp_12834⟩ := h_step_hyp_57096 _ _ h_eq_hyp_8462 l₀ (hΛ l₀) h_ne_zero_hyp_1860
  set v : Fin (S.r + 1) → S.E := fun m => eval e (bind₁ w (a m)) with core_arithmetic_eq_lem_15176
  obtain ⟨j₂, i₂, hj₂⟩ := S.G.complete S.E h_step_hyp_24138 h_step_hyp_24138 v v h_step_hyp_50150 h_step_hyp_50150
  have h_eq_hyp_7932 : (h_step_hyp_24138 - h_step_hyp_24138).ConvexMeasureNs74 fun l => aeval (Sum.elim v v) (S.G.law j₂ l) :=
    S.G.sound S.E h_step_hyp_24138 h_step_hyp_24138 v v h_step_hyp_50150 h_step_hyp_50150 j₂ i₂ hj₂
  rw [sub_self] at h_eq_hyp_7932
  obtain ⟨μ₀, hμ₀, h_exp_le_hyp_42⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 h0 h_eq_hyp_7932
  have hv' : ∀ m, v m = aeval (Sum.elim (fun l' => aeval (Sum.elim e matrix_linear_prop_of_prime_lem_26) (S.G.law j₁ l')) c) (A m) := by
    intro m
    have h1 : v m = aeval (fun i => eval e (w i)) (a m) := by
      rw [core_arithmetic_eq_lem_15176]
      exact (aeval_bind₁ e w (a m))
    rw [h1, ha]
    simp only
    rw [mvpoly_poly_eq_lem_1136]
    refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
    rcases s with i | i
    · exact hwe i
    · simp
  set W : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) → S.E :=
    fun p => Option.elim p (algebraMap S.k S.E θ) (Sum.elim c (Sum.elim tot_deg_exists_of_mvpoly_poly_lem_8 e)) with hW
  obtain ⟨U, h_step_hyp_39754, h_det_hyp_42, h_eventually_hyp_58⟩ := artin_galois_eq_zero_lem_168 S hS h_le_hyp_12088 (by omega) c A h_log_hyp_526 j₀ j₁ j₂ tot_deg_exists_of_mvpoly_poly_lem_8 e matrix_linear_prop_of_prime_lem_26 v
    (fun _ => rfl) hv' W (fun _ => rfl)
  have hinner : ∀ (R : Type) [Field R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (x : Fin (S.r + 1) → R), (fun m => aeval (Sum.elim (fun l' => aeval (Sum.elim x fun i => algebraMap S.E R (matrix_linear_prop_of_prime_lem_26 i))
        (S.G.law j₁ l')) fun i => algebraMap S.E R (c i)) (A m)) = fun m => aeval x (bind₁ w (a m)) := by
    intro R _ _ _ _ x
    funext m
    rw [aeval_bind₁, ha]
    simp only
    rw [mvpoly_poly_eq_lem_1136]
    refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
    rcases s with i | i
    · exact (mvpoly_poly_eq_lem_2476 matrix_linear_prop_of_prime_lem_26 _ x).symm
    · rfl
  have h_mem_hyp_2146 : ∀ l, aeval (Sum.elim e W) (U l) = μ₀ * e l := by
    intro l
    have h1 := h_eventually_hyp_58 S.E e l
    rw [hinner S.E e] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    have h2 := congrFun h_exp_le_hyp_42 l
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    exact h1
  obtain ⟨PolynomialRingsNs654, h_step_hyp_52182, h_le_hyp_5010⟩ := h_det_hyp_42 o
  have h_step_hyp_18784 : aeval W PolynomialRingsNs654 = μ₀ := by rw [h_le_hyp_5010, h_mem_hyp_2146 o, he1, mul_one]
  set M := G^[8] m₂ with hM
  have h_le_hyp_8154 : m₂ ≤ M := hG.core_arithmetic_le_lem_262 8 m₂
  have h_step_hyp_18926 : ∀ l, Exceptional M fun _ : Unit => e l := by
    intro l
    have h := polynomial_rings_eq_lem_2440 hG hT hS (h_le_hyp_12088.trans (hG.core_arithmetic_le_lem_262 6 m₂)) hq h_step_hyp_520 he1 h0 l
    rw [← Function.iterate_add_apply] at h
    exact h
  have hWs : ∀ p, Exceptional M fun _ : Unit => W p := by
    rintro (_ | (i | (i | i)))
    · obtain ⟨_, ⟨-, ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_42264⟩, -⟩, -⟩ := hS
      refine ⟨μ, hμ0, h_step_hyp_38966.mono (h_le_hyp_12088.trans h_le_hyp_8154), ?_⟩
      have h1 := aeval_algebraMap_apply (R := ℤ) S.E (fun _ : Unit => θ) μ
      rw [h_step_hyp_42264, map_zero] at h1
      exact h1
    · exact (hc i).mono h_le_hyp_8154
    · exact (h_step_hyp_520 i).mono (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
    · exact h_step_hyp_18926 i
  have val_fld_5000 : 5 * m₂ ^ 4 ≤ M := by
    have h1 : m₂ ≤ G^[1] m₂ + 2 := by have := hG.core_arithmetic_le_lem_262 1 m₂; omega
    have h2 : 4 ≤ G^[1] m₂ + 2 := by have := hG.witt_subspace_le_lem_236 m₂; simp only [Function.iterate_one]; omega
    have h3 : m₂ ^ 4 ≤ G^[2] m₂ := hG.core_arithmetic_le_lem_5132 h1 h2
    have h4 : 5 ≤ G^[2] m₂ := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 m₂)
    exact (hG.tensor_liouville_le_lem_8 h4 h3).trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  have hrM : S.r + 1 ≤ M := hr.trans (h_le_hyp_12088.trans h_le_hyp_8154)
  obtain ⟨N, f, V₀, h_step_hyp_53970, h_cont_hyp_40, hfh, h_diff_eventually_hyp_2⟩ := mvpoly_poly_exists_lem_232 hG hT W hWs U (fun l => (h_step_hyp_39754 l).mono val_fld_5000) hrM
    (h_step_hyp_52182.mono val_fld_5000) (by rw [h_step_hyp_18784]; exact hμ₀) o
  have hfe : ∀ l, eval e (f l) = e l := by
    intro l
    have h := h_diff_eventually_hyp_2 S.E e he1 l
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' : eval e (f l) = (aeval W PolynomialRingsNs654)⁻¹ * aeval (Sum.elim e W) (U l) := h
    rw [h', h_step_hyp_18784, h_mem_hyp_2146 l, inv_mul_cancel_left₀ hμ₀]
  set Φ := S.G.map S.homogeneous ((h_step_hyp_34466 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ - S.const Ω h_step_hyp_24138 with hΦ
  have h_eq_hyp_1924 : (S.const Ω h_step_hyp_24138).ConvexMeasureNs74 fun m => algebraMap S.E Ω (v m) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) h_step_hyp_50150
  have h_step_hyp_33028 : ∀ l, aeval (Sum.elim convexMeasureDef_824 fun p => algebraMap S.E Ω (W p)) (U l) =
      aeval (Sum.elim (fun m => aeval convexMeasureDef_824 (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) := by
    intro l
    have h := h_eventually_hyp_58 Ω convexMeasureDef_824 l
    rw [hinner Ω convexMeasureDef_824] at h
    exact h
  have hUo : aeval (Sum.elim convexMeasureDef_824 fun p => algebraMap S.E Ω (W p)) (U o) ≠ 0 := by
    intro h'
    have h'' : aeval convexMeasureDef_824 (aeval (Sum.elim X fun i => C (W i)) (U o) : MvPolynomial (Fin (S.r + 1)) S.E) = 0 := by
      rw [mvpoly_poly_eq_lem_1136]
      exact h'
    have h2 := ArtinGaloisNs266.artin_galois_eq_zero_of_mvpoly_poly_lem_94 S h_step_hyp_52956 h0 h_step_hyp_38358 he1 h_diff_hyp h''
    have h3 : eval e (aeval (Sum.elim X fun i => C (W i)) (U o) : MvPolynomial (Fin (S.r + 1)) S.E) =
        aeval (Sum.elim e W) (U o) := by
      have := mvpoly_poly_eq_lem_1136 (K := S.E) W (U o) e
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
      exact this
    rw [h3, h_mem_hyp_2146 o, he1, mul_one] at h2
    exact hμ₀ h2
  have h_le_hyp_2018 : Φ.ConvexMeasureNs74 fun l =>
      aeval (Sum.elim (fun m => aeval convexMeasureDef_824 (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) :=
    S.G.sound Ω _ _ _ _ h_eq_hyp_8462 h_eq_hyp_1924 j₂ o (by rw [← h_step_hyp_33028]; exact hUo)
  have h_coeff_eq_hyp_20 : Φ.ConvexMeasureNs74 fun l => aeval convexMeasureDef_824 (f l) := by
    have h1 : (fun l => aeval convexMeasureDef_824 (f l)) = (algebraMap S.E Ω μ₀)⁻¹ • fun l =>
        aeval (Sum.elim (fun m => aeval convexMeasureDef_824 (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) := by
      funext l
      rw [h_diff_eventually_hyp_2 Ω convexMeasureDef_824 h_step_hyp_38358 l, h_step_hyp_18784, map_inv₀, Pi.smul_apply, smul_eq_mul]
      congr 1
      exact h_step_hyp_33028 l
    rw [h1]
    exact h_le_hyp_2018.smul (inv_ne_zero ((map_ne_zero _).2 hμ₀))
  have h_eq_hyp_2318 := polynomial_rings_prop_lem_1146 S (H : Set (S.G.CoreArithmeticNs62 S.E)) (h_step_hyp_34466 : Ω →ₐ[S.E] Ω) polynomial_rings_eq_lem_148
  have h_step_hyp_47222 : S.G.map S.homogeneous ((h_step_hyp_34466 : Ω →ₐ[S.E] Ω).restrictScalars S.k) (n • h_eq_hyp_9424 - Ψ) =
      n • h_eq_hyp_9424 + n • S.const Ω q - S.G.map S.homogeneous ((h_step_hyp_34466 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ := by
    rw [map_sub, map_nsmul, h_step_hyp_7440, smul_add]
  set X₁ := S.G.map S.homogeneous ((h_step_hyp_34466 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ - n • h_eq_hyp_9424 - n • S.const Ω q with hX₁
  have h_step_hyp_29560 : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) X₁ := by
    have h1 := ArtinGaloisNs2970.PolynomialRingsNs1662.polynomial_rings_prop_lem_1926 S H
      (polynomial_rings_eq_lem_1096 S (H : Set (S.G.CoreArithmeticNs62 S.E)) (K := Ω) H.zero_mem) h_eq_hyp_2318
    have h2 : S.const Ω 0 - S.G.map S.homogeneous ((h_step_hyp_34466 : Ω →ₐ[S.E] Ω).restrictScalars S.k) (n • h_eq_hyp_9424 - Ψ) = X₁ := by
      rw [h_step_hyp_47222, map_zero, hX₁]
      abel
    rwa [h2] at h1
  have h_step_hyp_49800 := polynomial_rings_mem_of_mvpoly_poly_lem_142 h_step_hyp_57096 h_step_hyp_52956 h0 (hΛ o) he1
  have h_le_hyp_12064 := polynomial_rings_mem_of_mvpoly_poly_lem_262 h_step_hyp_57096 q
  have hJX : (X₁, h_step_hyp_24138 - n • q) ∈ J₀ := by
    have := J₀.sub_mem (J₀.sub_mem h_step_hyp_12834 (J₀.nsmul_mem h_step_hyp_49800 n)) (J₀.nsmul_mem h_le_hyp_12064 n)
    simpa [Prod.smul_mk, Prod.mk_sub_mk, hX₁] using this
  have hmem : h_step_hyp_24138 - n • q ∈ H := polynomial_rings_mem_lem_622 hH h_step_hyp_29560 (h_step_hyp_8660 _ _ hJX)
  have h_step_hyp_43944 : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) (Φ - n • h_eq_hyp_9424) := by
    have h1 := ArtinGaloisNs2970.PolynomialRingsNs1662.polynomial_rings_prop_lem_1926 S H h_step_hyp_29560
      (polynomial_rings_eq_lem_1096 S (H : Set (S.G.CoreArithmeticNs62 S.E)) (K := Ω) hmem)
    have h2 : X₁ - S.const Ω (h_step_hyp_24138 - n • q) = Φ - n • h_eq_hyp_9424 := by
      rw [hX₁, hΦ, map_sub, map_nsmul]
      abel
    rwa [h2] at h1
  have hinv' : ∀ s ∈ H, ∃ σ : Ω ≃ₐ[S.E] Ω,
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_eq_hyp_9424 = h_eq_hyp_9424 + S.const Ω s ∧
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Φ = Φ := by
    intro s hs
    obtain ⟨σs, h_ne_zero_hyp_1246⟩ := artin_galois_prop_lem_1010 S IsConvexMeasureExistsPred82.1 IsConvexMeasureExistsPred82.2.1 hgen h_step_hyp_21332 Ω s
    refine ⟨σs, h_ne_zero_hyp_1246, ?_⟩
    have h_step_hyp_52378 : S.G.map S.homogeneous ((h_step_hyp_34466.symm : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_eq_hyp_9424 = h_eq_hyp_9424 - S.const Ω q := by
      have h := ArtinGaloisNs266.artin_galois_eq_lem_98 S h_step_hyp_34466 h_eq_hyp_9424
      rw [h_step_hyp_7440, map_add, ArtinGaloisNs266.combinatorics_graph_eq_lem_32] at h
      exact eq_sub_of_add_eq h
    have hconj : S.G.map S.homogeneous
        (((h_step_hyp_34466.trans (σs.trans h_step_hyp_34466.symm) : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_eq_hyp_9424 = h_eq_hyp_9424 + S.const Ω s := by
      rw [ArtinGaloisNs266.polynomial_rings_eq_lem_5828, h_step_hyp_7440, ArtinGaloisNs266.polynomial_rings_eq_lem_5828, map_add, h_ne_zero_hyp_1246, ArtinGaloisNs266.combinatorics_graph_eq_lem_32, map_add,
        map_add, h_step_hyp_52378, ArtinGaloisNs266.combinatorics_graph_eq_lem_32, ArtinGaloisNs266.combinatorics_graph_eq_lem_32]
      abel
    have h := hinv _ s hs hconj
    simp only [ArtinGaloisNs266.polynomial_rings_eq_lem_5828] at h
    have h' := congrArg (S.G.map S.homogeneous ((h_step_hyp_34466 : Ω →ₐ[S.E] Ω).restrictScalars S.k)) h
    rw [ArtinGaloisNs266.matrix_linear_eq_of_mvpoly_poly_lem_572] at h'
    rw [hΦ, map_sub, h', ArtinGaloisNs266.combinatorics_graph_eq_lem_32]
  have h_diff_on_diff_hyp_40 : PolynomialRingsNs2214 M (Finset.univ.image e) := by
    refine ⟨(Finset.card_image_le.trans (by simp)).trans hrM, fun t ht => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ht
    exact h_step_hyp_18926 l
  have h_le_hyp_6386 := h_step_hyp_53970.convex_measure_prop_of_measurable_lem h_diff_on_diff_hyp_40
  have hbound : G^[3] M + M ≤ G^[3 * n + 30] g := by
    have h1 : G^[3] M + M ≤ G^[4] M := hG.log_le_lem_14 le_rfl (hG.core_arithmetic_le_lem_262 3 M)
    have h2 : G^[4] M = G^[4 + (8 + (6 + (3 * n + 10)))] g := by
      simp only [hM, hm₂, hm₁, Function.iterate_add_apply]
    rw [h2] at h1
    exact h1.trans (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, h_eq_hyp_9424, Φ, convexMeasureDef_824, n, N, f,
    V₀ ∪ Finset.univ.image e, h_step_hyp_52956, h_step_hyp_38358, h_step_hyp_35288, core_arithmetic_le_lem_1142, h_ne_zero_hyp_784, h_le_hyp_6386.mono hbound, fun l =>
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)),
        fun α => Finset.mem_union_left _ (h_cont_hyp_40 l α)⟩, hfh, hfe, h_coeff_eq_hyp_20, h_step_hyp_43944, hinv'⟩

end Corollaries.LogCotangent.PolynomialRingsNs1326
