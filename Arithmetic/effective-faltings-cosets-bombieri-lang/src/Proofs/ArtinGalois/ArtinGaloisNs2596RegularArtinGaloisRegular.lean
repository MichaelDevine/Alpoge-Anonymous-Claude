module
public import Mathlib.RingTheory.Nullstellensatz
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2596
open MvPolynomial PolynomialRingsNs1216


section Regular
variable {n E K : Type} [Field E] [Field K] [Algebra E K]

private def ArtinGaloisRegularNs (ξ : n → K) (y : n → E) (w : K) (v : E) : Prop :=
  ∃ a h : MvPolynomial n E, aeval y h ≠ 0 ∧ w * aeval ξ h = aeval ξ a ∧ v * aeval y h = aeval y a

private theorem artin_galois_prop_of_mvpoly_poly_lem_66 (ξ : n → K) (y : n → E) (q : MvPolynomial n E) :
    ArtinGaloisRegularNs ξ y (aeval ξ q) (aeval y q) :=
  ⟨q, 1, by simp, by simp, by simp⟩

private theorem ArtinGaloisRegularNs.add {ξ : n → K} {y : n → E} {w₁ w₂ : K} {v₁ v₂ : E} (h₁ : ArtinGaloisRegularNs ξ y w₁ v₁)
    (h₂ : ArtinGaloisRegularNs ξ y w₂ v₂) : ArtinGaloisRegularNs ξ y (w₁ + w₂) (v₁ + v₂) := by
  obtain ⟨a₁, d₁, hd₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, d₂, hd₂, e₂, f₂⟩ := h₂
  refine ⟨a₁ * d₂ + a₂ * d₁, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · simp only [map_add, map_mul]
    linear_combination aeval ξ d₂ * e₁ + aeval ξ d₁ * e₂
  · simp only [map_add, map_mul]
    linear_combination aeval y d₂ * f₁ + aeval y d₁ * f₂

private theorem ArtinGaloisRegularNs.mvpoly_poly_eq_lem_14 {ξ : n → K} {y : n → E} {w : K} {v : E} (h : ArtinGaloisRegularNs ξ y w v) :
    ArtinGaloisRegularNs ξ y (-w) (-v) := by
  obtain ⟨a, d, hd, e, f⟩ := h
  exact ⟨-a, d, hd, by rw [map_neg, neg_mul, e], by rw [map_neg, neg_mul, f]⟩

private theorem ArtinGaloisRegularNs.mul {ξ : n → K} {y : n → E} {w₁ w₂ : K} {v₁ v₂ : E} (h₁ : ArtinGaloisRegularNs ξ y w₁ v₁)
    (h₂ : ArtinGaloisRegularNs ξ y w₂ v₂) : ArtinGaloisRegularNs ξ y (w₁ * w₂) (v₁ * v₂) := by
  obtain ⟨a₁, d₁, hd₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, d₂, hd₂, e₂, f₂⟩ := h₂
  refine ⟨a₁ * a₂, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · simp only [map_mul]
    linear_combination w₂ * aeval ξ d₂ * e₁ + aeval ξ a₁ * e₂
  · simp only [map_mul]
    linear_combination v₂ * aeval y d₂ * f₁ + aeval y a₁ * f₂

private theorem ArtinGaloisRegularNs.core_arithmetic_eq_lem_90 {ξ : n → K} {y : n → E} (hy : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0)
    {w : K} {v : E} (h : ArtinGaloisRegularNs ξ y w v) (core_arithmetic_eq_lem_15176 : v ≠ 0) : ArtinGaloisRegularNs ξ y w⁻¹ v⁻¹ := by
  obtain ⟨a, d, hd, e, f⟩ := h
  have ha : aeval y a ≠ 0 := by rw [← f]; exact mul_ne_zero core_arithmetic_eq_lem_15176 hd
  have haK : aeval ξ a ≠ 0 := fun h0 => ha (hy a h0)
  have hw : w ≠ 0 := by
    rintro rfl
    rw [zero_mul] at e
    exact haK e.symm
  exact ⟨d, a, ha, by rw [← e, inv_mul_cancel_left₀ hw], by rw [← f, inv_mul_cancel_left₀ core_arithmetic_eq_lem_15176]⟩

private theorem artin_galois_prop_of_mvpoly_poly_lem_302 {ξ : n → K} {y : n → E} {g : n → K} {u : n → E}
    (hg : ∀ m, ArtinGaloisRegularNs ξ y (g m) (u m)) (q : MvPolynomial n E) : ArtinGaloisRegularNs ξ y (aeval g q) (aeval u q) := by
  induction q using MvPolynomial.induction_on with
  | C t => exact ⟨C t, 1, by simp, by simp, by simp⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact hp.add hq
  | mul_X p m hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact hp.mul (hg m)

private theorem artin_galois_exists_of_mvpoly_poly_lem_36 {ξ : n → K} {y : n → E} (D : Derivation E K K)
    (hD : ∀ m, ∃ v, ArtinGaloisRegularNs ξ y (D (ξ m)) v) (q : MvPolynomial n E) : ∃ v, ArtinGaloisRegularNs ξ y (D (aeval ξ q)) v := by
  induction q using MvPolynomial.induction_on with
  | C t =>
    refine ⟨0, ?_⟩
    rw [aeval_C, D.map_algebraMap]
    exact ⟨0, 1, by simp, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨v₁, h₁⟩ := hp
    obtain ⟨v₂, h₂⟩ := hq
    exact ⟨v₁ + v₂, by rw [map_add, map_add]; exact h₁.add h₂⟩
  | mul_X p m hp =>
    obtain ⟨v₁, h₁⟩ := hp
    obtain ⟨v₂, h₂⟩ := hD m
    have hX : ArtinGaloisRegularNs ξ y (ξ m) (y m) := by simpa using artin_galois_prop_of_mvpoly_poly_lem_66 ξ y (X m)
    refine ⟨aeval y p * v₂ + y m * v₁, ?_⟩
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((artin_galois_prop_of_mvpoly_poly_lem_66 ξ y p).mul h₂).add (hX.mul h₁)

private theorem ArtinGaloisRegularNs.map {ξ : n → K} {y z : n → E} (hy : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0)
    (hz : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval z q = 0) (σ : K →ₐ[E] K)
    (hσ : ∀ m, ArtinGaloisRegularNs ξ y (σ (ξ m)) (z m)) {w : K} {v : E} (hw : ArtinGaloisRegularNs ξ z w v) :
    ∃ v', ArtinGaloisRegularNs ξ y (σ w) v' := by
  obtain ⟨a, d, hd, e, -⟩ := hw
  have h_step_hyp_17474 : σ (aeval ξ d) ≠ 0 := (map_ne_zero σ).2 fun h0 => hd (hz d h0)
  have hw' : σ w = σ (aeval ξ a) * (σ (aeval ξ d))⁻¹ := by rw [← e, map_mul, mul_inv_cancel_right₀ h_step_hyp_17474]
  rw [hw', comp_aeval_apply, comp_aeval_apply]
  exact ⟨_, (artin_galois_prop_of_mvpoly_poly_lem_302 hσ a).mul ((artin_galois_prop_of_mvpoly_poly_lem_302 hσ d).core_arithmetic_eq_lem_90 hy hd)⟩

private theorem polynomial_rings_exists_lem_4 [Finite n] [IsAlgClosed E] {ξ : n → K} {h : MvPolynomial n E} (hh : aeval ξ h ≠ 0) :
    ∃ y : n → E, (∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0) ∧ aeval y h ≠ 0 := by
  by_contra! H
  apply hh
  have hmem : h ∈ vanishingIdeal E (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial n E →ₐ[E] K))) :=
    fun y hy => H y fun q hq => hy q (RingHom.mem_ker.2 hq)
  rw [vanishingIdeal_zeroLocus_eq_radical, (RingHom.ker_isPrime _).radical] at hmem
  exact RingHom.mem_ker.1 hmem

private theorem mvpoly_poly_mem_lem_320 [Finite n] [IsAlgClosed E] {ξ : n → K} {f : K}
    (hf : ∀ y : n → E, (∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0) → ∃ v, ArtinGaloisRegularNs ξ y f v) :
    f ∈ (aeval ξ : MvPolynomial n E →ₐ[E] K).range := by
  let J : Ideal (MvPolynomial n E) :=
    { carrier := {q | ∃ a, aeval ξ q * f = aeval ξ a}
      add_mem' := fun {p q} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, map_add, add_mul, ha, hb]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c {q} ⟨a, ha⟩ => ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, ha]⟩ }
  by_cases matrix_eq_zero_lem_168 : J = ⊤
  · obtain ⟨a, ha⟩ : (1 : MvPolynomial n E) ∈ J := matrix_eq_zero_lem_168 ▸ Submodule.mem_top
    exact ⟨a, by simpa using ha.symm⟩
  · obtain ⟨y, hy⟩ : ∃ y : n → E, ∀ q ∈ J, aeval y q = 0 := by
      by_contra! H
      apply matrix_eq_zero_lem_168
      have h1 : (1 : MvPolynomial n E) ∈ vanishingIdeal E (zeroLocus E J) := fun y hy' => by
        obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ := H y
        exact absurd (hy' q hq) polynomial_rings_eq_lem_1442
      rw [vanishingIdeal_zeroLocus_eq_radical] at h1
      exact Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2 h1)
    obtain ⟨-, a, d, hd, e, -⟩ := hf y fun q hq => hy q ⟨0, by rw [hq, zero_mul, map_zero]⟩
    exact absurd (hy d ⟨a, by rw [mul_comm]; exact e⟩) hd

end Regular

variable (S : MatrixLinearNs708) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem mvpoly_poly_eq_lem_1484 (c : S.G.CoreArithmeticNs62 S.E) : S.const S.E c = c := by
  have := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact CoreArithmeticNs62.ConvexMeasureNs74.ext this (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)

private theorem convex_measure_eq_lem_6604 (τ : K ≃ₐ[S.E] K) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (τ t) = τ (D t) := by
  refine ⟨Derivation.mk' (τ.toLinearMap.comp (D.toLinearMap.comp τ.symm.toLinearMap)) fun a b => ?_, fun t => ?_⟩
  · show τ (D (τ.symm (a * b))) = a • τ (D (τ.symm b)) + b • τ (D (τ.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  · show τ (D (τ.symm (τ t))) = τ (D t)
    rw [AlgEquiv.symm_apply_apply]

private theorem artin_galois_eq_lem_1096 {P : S.G.CoreArithmeticNs62 K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.IsAbelianHeightsEqZeroPred8 o ξ)
    (h_step_hyp_44974 : P.ConvexMeasureNs74 ξ) {b : S.G.CoreArithmeticNs62 S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b)
    (D D' : Derivation S.E K K) (hD : ∀ t, D' (τ t) = τ (D t)) (a : Fin S.ω.g) :
    S.ω.value_2 a o ξ D' = τ (S.ω.value_2 a o ξ D) := by
  have h1 := S.G.abelian_heights_eq_lem_336 S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) (fun t => hD t) P
  have h2 := congrFun (S.submodule_iff_lem_166 D' b) a
  change S.G.sum_eq_lem_32 S.homogeneous a (D'.restrictScalars S.k) (S.const K b) = 0 at h2
  have e1 := S.G.zmod_eq_lem_400 S.homogeneous a (D'.restrictScalars S.k) h_step_hyp_44974 h
  have e2 := S.G.zmod_eq_lem_400 S.homogeneous a (D.restrictScalars S.k) h_step_hyp_44974 h
  rw [hτ, map_add, h2, add_zero, e1, e2] at h1
  exact h1

private theorem artin_galois_eq_lem_2870 {P : S.G.CoreArithmeticNs62 K} {b : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (core_arithmetic_prop_lem_2620 : S.ω.IsAbelianHeightsEqZeroPred8 b ξ) (h_step_hyp_44974 : P.ConvexMeasureNs74 ξ) (hgen : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (D : Derivation S.E K K) (v : Fin S.ω.g → S.E) (hD : S.artinGaloisDef_1510 D P = fun a => algebraMap S.E K (v a))
    {c : S.G.CoreArithmeticNs62 S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K c) (w : K) :
    D (τ w) = τ (D w) := by
  obtain ⟨D', hD'⟩ := convex_measure_eq_lem_6604 S τ D
  have zmodDef_48 : ∀ a, S.ω.value_2 a b ξ D' = S.ω.value_2 a b ξ D := by
    intro a
    have h1 : S.ω.value_2 a b ξ D = algebraMap S.E K (v a) := by
      rw [← congrFun hD a]
      exact (S.G.zmod_eq_lem_400 S.homogeneous a (D.restrictScalars S.k) h_step_hyp_44974 core_arithmetic_prop_lem_2620).symm
    rw [artin_galois_eq_lem_1096 S core_arithmetic_prop_lem_2620 h_step_hyp_44974 τ hτ D D' hD' a, h1, AlgEquiv.commutes]
  have witt_subspace_eq_zero_lem_174 : ∀ m, (D' - D) (ξ m) = 0 := by
    intro m
    refine S.spanning K b ξ core_arithmetic_prop_lem_2620 ((D' - D).restrictScalars S.k) (fun a => ?_) m
    have := zmodDef_48 a
    simp only [PolynomialRingsNs1216.value_2, Derivation.coe_restrictScalars, Derivation.coe_sub, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib] at this ⊢
    rw [this, sub_self]
  have core_arithmetic_eq_lem_7230 : ∀ t, (D' - D) t = 0 := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.E (Set.range ξ) := hgen ▸ IntermediateField.mem_top
    exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 (D' - D) (S := Set.range ξ)
      (by rintro _ ⟨m, rfl⟩; exact witt_subspace_eq_zero_lem_174 m)
      (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  have := core_arithmetic_eq_lem_7230 (τ w)
  rw [Derivation.sub_apply, sub_eq_zero, hD'] at this
  exact this.symm

private theorem mvpoly_poly_ne_zero_lem_8 {P : S.G.CoreArithmeticNs62 K} {ξ : Fin (S.r + 1) → K} (h_step_hyp_44974 : P.ConvexMeasureNs74 ξ) {b : Fin (S.r + 1)}
    (hb : S.ω.Λ b = ∅) (h_mem_hyp_2296 : ξ b = 1) {y : Fin (S.r + 1) → S.E}
    (hy : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval y q = 0) :
    ∃ p : S.G.CoreArithmeticNs62 S.E, p.ConvexMeasureNs74 y ∧ y b = 1 ∧ p ∈ S.abelianHeightsDef_224 P := by
  have hyb : y b = 1 := by
    have h := hy (X b - 1) (by simp [h_mem_hyp_2296])
    simpa [sub_eq_zero] using h
  have hρ : ∀ i, aeval y (S.ρ i) = 0 := fun i => by
    have h := hy (map (algebraMap S.k S.E) (S.ρ i))
      (by rw [aeval_map_algebraMap]; exact h_step_hyp_44974.mvpoly_poly_iff_lem_6 S.homogeneous i)
    rwa [aeval_map_algebraMap] at h
  obtain ⟨p, hp⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous hρ ⟨b, hb, by rw [hyb]; exact one_ne_zero⟩
  exact ⟨p, hp, hyb, (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_step_hyp_44974 hp h_mem_hyp_2296 hyb).2 hy⟩

private theorem mvpoly_poly_eq_lem_902 {P : S.G.CoreArithmeticNs62 K} {ξ : Fin (S.r + 1) → K} (h_step_hyp_44974 : P.ConvexMeasureNs74 ξ) {a : S.G.CoreArithmeticNs62 S.E}
    {α : Fin (S.r + 1) → S.E} (ha : a.ConvexMeasureNs74 α)
    (hα : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval α q = 0) (c : S.G.CoreArithmeticNs62 S.E) :
    ∃ L : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      (P + S.const K c).ConvexMeasureNs74 (fun m => aeval ξ (L m)) ∧ (a + c).ConvexMeasureNs74 fun m => aeval α (L m) := by
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨φ, hφ⟩ := MatrixLinearNs2620.mvpoly_poly_eq_lem_324 (E := S.E) ξ α hα
  obtain ⟨J, matrix_eq_zero_lem_168, hc⟩ := S.convex_measure_eq_of_measurable_lem_46 A.val Subtype.val_injective φ
  let h_mem_hyp_3112 : Fin (S.r + 1) → A := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have h_eq_hyp_5538 : (fun l => φ (h_mem_hyp_3112 l)) = α := funext hφ
  have hPa : (P, a) ∈ J := (matrix_eq_zero_lem_168 P a).2 ⟨h_mem_hyp_3112, h_step_hyp_44974, by rw [h_eq_hyp_5538]; exact ha⟩
  have hsum : (P + S.const K c, a + c) ∈ J := by
    have h := J.add_mem hPa (hc c)
    rwa [Prod.mk_add_mk, mvpoly_poly_eq_lem_1484] at h
  obtain ⟨z, matrix_linear_eq_lem_13028, hz2⟩ := (matrix_eq_zero_lem_168 _ _).1 hsum
  choose L hL using fun m => (z m).2
  have h_mem_hyp_3538 : ∀ m, z m = aeval h_mem_hyp_3112 (L m) := fun m =>
    Subtype.ext (by rw [← hL m]; exact (comp_aeval_apply h_mem_hyp_3112 A.val (L m)).symm)
  refine ⟨L, ?_, ?_⟩
  · have e : (fun m => aeval ξ (L m)) = fun l => A.val (z l) := funext fun m => hL m
    rw [e]
    exact matrix_linear_eq_lem_13028
  · have e : (fun m => aeval α (L m)) = fun l => φ (z l) := funext fun m => by
      rw [h_mem_hyp_3538 m, comp_aeval_apply, h_eq_hyp_5538]
    rw [e]
    exact hz2

private theorem artin_galois_prop_of_mvpoly_poly_lem_30 {P : S.G.CoreArithmeticNs62 K} (hP : S.CoreArithmeticNs18 P) (H : AddSubgroup (S.G.CoreArithmeticNs62 S.E))
    (hH : S.abelianHeightsDef_224 P = (H : Set (S.G.CoreArithmeticNs62 S.E))) (D : Derivation S.E K K) (v : Fin S.ω.g → S.E)
    (hD : S.artinGaloisDef_1510 D P = fun a => algebraMap S.E K (v a)) {b : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (core_arithmetic_prop_lem_2620 : S.ω.IsAbelianHeightsEqZeroPred8 b ξ) (h_step_hyp_44974 : P.ConvexMeasureNs74 ξ) (hgen : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (l : Fin (S.r + 1)) {y : Fin (S.r + 1) → S.E}
    (hy : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval y q = 0) :
    ∃ v', ArtinGaloisRegularNs ξ y (D (ξ l)) v' := by
  classical
  obtain ⟨p, hp, hyb, h_le_hyp_7664⟩ := mvpoly_poly_ne_zero_lem_8 S h_step_hyp_44974 core_arithmetic_prop_lem_2620.1 core_arithmetic_prop_lem_2620.2.1 hy
  have hK : ∀ w : K, ∃ a d : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ d ≠ 0 ∧ w * aeval ξ d = aeval ξ a := by
    intro w
    have hw : w ∈ IntermediateField.adjoin S.E (Set.range ξ) := hgen ▸ IntermediateField.mem_top
    obtain ⟨a, d, rfl⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ w).1 hw
    by_cases hd : aeval ξ d = 0
    · exact ⟨0, 1, by simp, by simp [hd]⟩
    · exact ⟨a, d, hd, div_mul_cancel₀ _ hd⟩
  choose sum_le_lem_288 artin_galois_eq_lem_276 hda h_step_hyp_1308 using fun m => hK (D (ξ m))
  obtain ⟨z, hz, h_step_hyp_21172⟩ := polynomial_rings_exists_lem_4 (ξ := ξ) (h := ∏ m, artin_galois_eq_lem_276 m) (by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun m _ => hda m)
  rw [map_prod, Finset.prod_ne_zero_iff] at h_step_hyp_21172
  obtain ⟨g, hg, hzb, h_le_hyp_6738⟩ := mvpoly_poly_ne_zero_lem_8 S h_step_hyp_44974 core_arithmetic_prop_lem_2620.1 core_arithmetic_prop_lem_2620.2.1 hz
  have hDz : ∀ m, ∃ v', ArtinGaloisRegularNs ξ z (D (ξ m)) v' := fun m =>
    ⟨aeval z (sum_le_lem_288 m) / aeval z (artin_galois_eq_lem_276 m), sum_le_lem_288 m, artin_galois_eq_lem_276 m, h_step_hyp_21172 m (Finset.mem_univ m), h_step_hyp_1308 m,
      div_mul_cancel₀ _ (h_step_hyp_21172 m (Finset.mem_univ m))⟩
  have hc : p - g ∈ S.artinGaloisDef_1462 P := by
    rw [S.artin_galois_iff_lem_514]
    intro q hq
    rw [hH] at hq h_le_hyp_7664 h_le_hyp_6738 ⊢
    exact H.add_mem hq (H.sub_mem h_le_hyp_7664 h_le_hyp_6738)
  obtain ⟨T, hT⟩ := MatrixLinearNs708.CoreArithmeticNs18.core_arithmetic_prop_lem_1742 S hP
  let c : S.artinGaloisDef_1462 P := ⟨p - g, hc⟩
  let τ := T (.ofAdd c)
  let σ := T (.ofAdd (-c))
  have hστ : ∀ w, σ (τ w) = w := by
    intro w
    have h1 : σ * τ = 1 := by rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    rw [← AlgEquiv.mul_apply, h1, AlgEquiv.one_apply]
  have h_mem_hyp_3216 : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K (p - g) := hT c
  have h_le_hyp_15430 : S.G.map S.homogeneous ((σ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K (-(p - g)) :=
    hT (-c)
  obtain ⟨L, val_fld_5668, hL2⟩ := mvpoly_poly_eq_lem_902 S h_step_hyp_44974 hg hz (p - g)
  rw [show g + (p - g) = p by abel] at hL2
  obtain ⟨u, hu, h_step_hyp_10218⟩ := hp.artin_galois_ne_zero_lem_280 hL2
  have h_ne_zero_hyp_1758 : aeval z (L b) ≠ 0 := by
    have h := congrFun h_step_hyp_10218 b
    simp only [Pi.smul_apply, smul_eq_mul, hyb, mul_one] at h
    rw [h]
    exact hu
  have h_eq_hyp_5860 : (P + S.const K (p - g)).ConvexMeasureNs74 fun m => τ (ξ m) := by
    rw [← h_mem_hyp_3216]
    exact S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ h_step_hyp_44974
  obtain ⟨w, -, hwe⟩ := val_fld_5668.artin_galois_ne_zero_lem_280 h_eq_hyp_5860
  have hwb : w * aeval ξ (L b) = 1 := by
    have h := congrFun hwe b
    simp only [Pi.smul_apply, smul_eq_mul, core_arithmetic_prop_lem_2620.2.1, map_one] at h
    exact h.symm
  have h_step_hyp_40974 : τ (ξ l) = aeval ξ (L l) * (aeval ξ (L b))⁻¹ := by
    have h := congrFun hwe l
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [h, eq_inv_of_mul_eq_one_left hwb, mul_comm]
  have h_le_hyp_7494 : ∃ v', ArtinGaloisRegularNs ξ z (τ (D (ξ l))) v' := by
    rw [← artin_galois_eq_lem_2870 S core_arithmetic_prop_lem_2620 h_step_hyp_44974 hgen D v hD τ h_mem_hyp_3216, h_step_hyp_40974, Derivation.leibniz, Derivation.leibniz_inv]
    obtain ⟨v₁, h₁⟩ := artin_galois_exists_of_mvpoly_poly_lem_36 D hDz (L l)
    obtain ⟨v₂, h₂⟩ := artin_galois_exists_of_mvpoly_poly_lem_36 D hDz (L b)
    have hi := (artin_galois_prop_of_mvpoly_poly_lem_66 ξ z (L b)).core_arithmetic_eq_lem_90 hz h_ne_zero_hyp_1758
    simp only [smul_eq_mul, pow_two]
    exact ⟨_, ((artin_galois_prop_of_mvpoly_poly_lem_66 ξ z (L l)).mul ((hi.mul hi).mvpoly_poly_eq_lem_14.mul h₂)).add (hi.mul h₁)⟩
  obtain ⟨M, hM1, hM2⟩ := mvpoly_poly_eq_lem_902 S h_step_hyp_44974 hp hy (-(p - g))
  rw [show p + -(p - g) = g by abel] at hM2
  obtain ⟨u', hu', h_det_hyp_42⟩ := hg.artin_galois_ne_zero_lem_280 hM2
  have h_step_hyp_61964 : ∀ m, aeval y (M m) = u' * z m := fun m => by
    have h := congrFun h_det_hyp_42 m
    simpa only [Pi.smul_apply, smul_eq_mul] using h
  have h_eq_hyp_7724 : (P + S.const K (-(p - g))).ConvexMeasureNs74 fun m => σ (ξ m) := by
    rw [← h_le_hyp_15430]
    exact S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ h_step_hyp_44974
  obtain ⟨w', -, h_step_hyp_61500⟩ := hM1.artin_galois_ne_zero_lem_280 h_eq_hyp_7724
  have h_step_hyp_8618 : w' * aeval ξ (M b) = 1 := by
    have h := congrFun h_step_hyp_61500 b
    simp only [Pi.smul_apply, smul_eq_mul, core_arithmetic_prop_lem_2620.2.1, map_one] at h
    exact h.symm
  have h_step_hyp_47972 : ∀ m, ArtinGaloisRegularNs ξ y ((σ : K →ₐ[S.E] K) (ξ m)) (z m) := by
    intro m
    have h := congrFun h_step_hyp_61500 m
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have hMb : aeval y (M b) ≠ 0 := by rw [h_step_hyp_61964, hzb, mul_one]; exact hu'
    have matrix_linear_eq_lem_9940 : z m = aeval y (M m) * (aeval y (M b))⁻¹ := by
      rw [h_step_hyp_61964, h_step_hyp_61964, hzb, mul_one, mul_comm u', mul_inv_cancel_right₀ hu']
    show ArtinGaloisRegularNs ξ y (σ (ξ m)) (z m)
    rw [h, eq_inv_of_mul_eq_one_left h_step_hyp_8618, mul_comm, matrix_linear_eq_lem_9940]
    exact (artin_galois_prop_of_mvpoly_poly_lem_66 ξ y (M m)).mul ((artin_galois_prop_of_mvpoly_poly_lem_66 ξ y (M b)).core_arithmetic_eq_lem_90 hy hMb)
  obtain ⟨v₀, h₀⟩ := h_le_hyp_7494
  obtain ⟨v', h'⟩ := h₀.map hy hz (σ : K →ₐ[S.E] K) h_step_hyp_47972
  exact ⟨v', by simpa only [AlgEquiv.coe_algHom, hστ] using h'⟩

theorem artin_galois_mem_lem_1072 {P : S.G.CoreArithmeticNs62 K} (hP : S.CoreArithmeticNs18 P) (H : AddSubgroup (S.G.CoreArithmeticNs62 S.E))
    (hH : S.abelianHeightsDef_224 P = (H : Set (S.G.CoreArithmeticNs62 S.E))) (D : Derivation S.E K K) (v : Fin S.ω.g → S.E)
    (hD : S.artinGaloisDef_1510 D P = fun a => algebraMap S.E K (v a)) {x : Fin (S.r + 1) → K} (hx : P.ConvexMeasureNs74 x)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (hxb : x b ≠ 0) (l : Fin (S.r + 1)) :
    D (x l / x b) ∈ Algebra.adjoin S.E (Set.range fun j => x j / x b) := by
  set ξ : Fin (S.r + 1) → K := fun j => x j / x b
  have h_step_hyp_44974 : P.ConvexMeasureNs74 ξ := by
    have h := hx.smul (inv_ne_zero hxb)
    convert h using 1
    funext j
    simp [ξ, div_eq_inv_mul]
  have h_mem_hyp_2296 : ξ b = 1 := div_self hxb
  have core_arithmetic_prop_lem_2620 : S.ω.IsAbelianHeightsEqZeroPred8 b ξ := ⟨hb, h_mem_hyp_2296, fun i => h_step_hyp_44974.mvpoly_poly_iff_lem_6 S.homogeneous i⟩
  have hgen := MatrixLinearNs708.CoreArithmeticNs18.artin_galois_eq_lem_5068 S hP h_step_hyp_44974 h_mem_hyp_2296
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact mvpoly_poly_mem_lem_320 fun y hy => artin_galois_prop_of_mvpoly_poly_lem_30 S hP H hH D v hD core_arithmetic_prop_lem_2620 h_step_hyp_44974 hgen l hy

end Corollaries.LogCotangent.ArtinGaloisNs2596
