module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.PolynomialRings.ArtinGaloisNs1996MvpolyPolySum
public import Proofs.SchemesCurves.AbelianHeightsConeDiffEqMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs1996
open MvPolynomial Filter Topology

theorem artin_galois_eq_zero_of_diff_lem {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {f : X → ℂ}
    (hf : Differentiable ℂ f) {V : Set X} (hV : IsOpen V) (coeff_ne_zero_of_val_lem : V.Nonempty) (h0 : ∀ z ∈ V, f z = 0)
    (z : X) : f z = 0 := by
  obtain ⟨z₀, hz₀⟩ := coeff_ne_zero_of_val_lem
  set φ : ℂ → ℂ := fun t => f (z₀ + t • (z - z₀)) with hφ
  have hd : Differentiable ℂ φ := hf.comp (by fun_prop)
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hd.analyticAt t
  have hcont : Continuous fun t : ℂ => z₀ + t • (z - z₀) := by fun_prop
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : φ =ᶠ[𝓝 0] 0 := by
    have : (fun t : ℂ => z₀ + t • (z - z₀)) ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact h0 _ ht
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) matrix_linear_eq_of_mvpoly_poly_lem_12
    (Set.mem_univ 1)
  simpa [hφ] using this

theorem artin_galois_eventually_of_diff_lem {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [Countable κ]
    (f : κ → X → ℂ) (hf : ∀ k, Differentiable ℂ (f k)) :
    ∀ᶠ z in residual X, ∀ k, (∀ w, f k w = 0) ∨ f k z ≠ 0 := by
  refine eventually_countable_forall.2 fun k => ?_
  by_cases h : ∀ w, f k w = 0
  · exact Eventually.of_forall fun _ => Or.inl h
  refine Filter.mem_of_superset (residual_of_dense_open (s := {z | f k z ≠ 0}) ?_ ?_) fun z hz => Or.inr hz
  · exact isOpen_ne_fun (hf k).continuous continuous_const
  · rw [dense_iff_inter_open]
    intro U hU coeff_ne_zero_of_val_lem
    by_contra hc
    exact h (artin_galois_eq_zero_of_diff_lem (hf k) hU coeff_ne_zero_of_val_lem fun z hz => by
      by_contra hz'
      exact hc ⟨z, hz, hz'⟩)

variable [Algebra ArtinGaloisStruct462 ℂ]

theorem diff_eq_of_mvpoly_poly_lem {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (f : ι → X → ℂ)
    (hf : ∀ i, Differentiable ℂ (f i)) (Q : MvPolynomial ι ArtinGaloisStruct462) :
    Differentiable ℂ fun w => aeval (fun i => f i w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hf i)

omit [Algebra ArtinGaloisStruct462 ℂ]

theorem mvpoly_poly_card_eq_lem_6 : Countable ArtinGaloisStruct462 :=
  Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ ArtinGaloisStruct462).trans (by simp))

theorem mvpoly_poly_eq_lem_592 {σ : Type} [Countable σ] : Countable (MvPolynomial σ ArtinGaloisStruct462) := by
  haveI := mvpoly_poly_card_eq_lem_6
  exact Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

theorem mvpoly_poly_eq_lem_2038 {E σ : Type} [Field E] [Algebra ArtinGaloisStruct462 E] (x : σ → E)
    (hx : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range x) = ⊤) (y : E) :
    ∃ P Q : MvPolynomial σ ArtinGaloisStruct462, y = aeval x P / aeval x Q := by
  have hy : y ∈ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range x) := hx ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  exact ⟨P, Q, rfl⟩

theorem artin_galois_exists_of_mvpoly_poly_lem_28 {σ : Type} [Algebra ArtinGaloisStruct462 ℂ] (φ : MvPolynomial σ ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] ℂ) {b : ℂ}
    (hb : b ∈ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range φ)) : ∃ A B, b = φ A / φ B := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hb
  rw [← AlgHom.coe_range, Algebra.adjoin_eq] at hr hs
  obtain ⟨A, rfl⟩ := hr
  obtain ⟨B, rfl⟩ := hs
  exact ⟨A, B, rfl⟩

theorem artin_galois_prop_lem_1762 {E σ : Type} [Field E] [Algebra ArtinGaloisStruct462 E] [Finite σ] (x : σ → E)
    (hx : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range x) = ⊤) : Countable E := by
  haveI : Countable (MvPolynomial σ ArtinGaloisStruct462) := mvpoly_poly_eq_lem_592
  refine Function.Surjective.countable
    (f := fun polynomialRingsDef_1072 : MvPolynomial σ ArtinGaloisStruct462 × MvPolynomial σ ArtinGaloisStruct462 => aeval x polynomialRingsDef_1072.1 / aeval x polynomialRingsDef_1072.2) fun y => ?_
  obtain ⟨P, Q, rfl⟩ := mvpoly_poly_eq_lem_2038 x hx y
  exact ⟨(P, Q), rfl⟩

theorem artin_galois_eq_of_mvpoly_poly_lem_56 [Algebra ArtinGaloisStruct462 ℂ] {E σ : Type} [Field E] [Algebra ArtinGaloisStruct462 E] (x : σ → E)
    (hx : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range x) = ⊤) (φ : MvPolynomial σ ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] ℂ)
    (h : ∀ P, aeval x P = 0 ↔ φ P = 0) : ∃ ev : E →ₐ[ArtinGaloisStruct462] ℂ, ∀ P, ev (aeval x P) = φ P := by
  set I := RingHom.ker (aeval x : MvPolynomial σ ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] E)
  let e : MvPolynomial σ ArtinGaloisStruct462 ⧸ I →+* E := Ideal.Quotient.lift I (aeval x).toRingHom fun a ha => ha
  let f : MvPolynomial σ ArtinGaloisStruct462 ⧸ I →+* ℂ := Ideal.Quotient.lift I φ.toRingHom fun a ha => (h a).1 ha
  have he : Function.Injective e := by
    refine (injective_iff_map_eq_zero e).2 fun a ha => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ha)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun a ha => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((h P).2 ha))
  letI : Algebra (MvPolynomial σ ArtinGaloisStruct462 ⧸ I) E := e.toAlgebra
  haveI : FaithfulSMul (MvPolynomial σ ArtinGaloisStruct462 ⧸ I) E := (faithfulSMul_iff_algebraMap_injective _ _).2 he
  haveI : IsFractionRing (MvPolynomial σ ArtinGaloisStruct462 ⧸ I) E := IsFractionRing.of_field (R := _) (K := E) fun y => by
    obtain ⟨P, Q, rfl⟩ := mvpoly_poly_eq_lem_2038 x hx y
    exact ⟨Ideal.Quotient.mk I P, Ideal.Quotient.mk I Q, rfl⟩
  let ev : E →+* ℂ := IsFractionRing.lift hf
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P, ev (aeval x P) = φ P := fun P =>
    IsFractionRing.lift_algebraMap (K := E) hf (Ideal.Quotient.mk I P)
  refine ⟨⟨ev, fun a => ?_⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩
  have := matrix_linear_eq_of_mvpoly_poly_lem_12 (MvPolynomial.C a)
  rw [aeval_C, show φ (C a) = algebraMap ArtinGaloisStruct462 ℂ a from φ.commutes a] at this
  exact this

theorem tot_deg_le_of_mvpoly_poly_lem_58 {ι B R : Type} [Fintype ι] [DecidableEq B] [CommSemiring R] (β : ι → B)
    (b : B) {P : MvPolynomial ι R} {m : ι →₀ ℕ} (hm : m ∈ P.support) : mvpolyPolySumDef_10 β b m ≤ P.totalDegree := by
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

variable [Algebra ArtinGaloisStruct462 ℂ] {g M : ℕ}

def matrixDef_36 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {J : Type} (w : J → Fin g → ℂ)
    (p : J × CoreArithmeticNs3768 g M) : ℂ :=
  matrixDef_362 M τ (w p.1) p.2

def ArtinGaloisNs2004 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {J : Type} (z : J → Fin g → ℂ) : Prop :=
  ∀ Q : MvPolynomial (J × CoreArithmeticNs3768 g M) ArtinGaloisStruct462, (∀ w, aeval (matrixDef_36 M τ w) Q = 0) ∨
    aeval (matrixDef_36 M τ z) Q ≠ 0

def IsDiffMatrixMatrixEventuallyPred (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (c : CoreArithmeticNs3768 g M) : ℂ :=
  matrixDef_362 M τ w c / matrixDef_362 M τ w (IsMatrixLinearLtPred38 hM)

theorem artin_galois_eventually_of_diff_matrix_lem {J : Type} [Fintype J] (τ : Matrix (Fin g) (Fin g) ℂ)
    (hd : ∀ c : CoreArithmeticNs3768 g M, Differentiable ℂ fun z => matrixDef_362 M τ z c) :
    ∀ᶠ z in residual (J → Fin g → ℂ), ArtinGaloisNs2004 M τ z := by
  haveI : Countable (MvPolynomial (J × CoreArithmeticNs3768 g M) ArtinGaloisStruct462) := mvpoly_poly_eq_lem_592
  have hp : ∀ p : J × CoreArithmeticNs3768 g M, Differentiable ℂ fun w : J → Fin g → ℂ => matrixDef_36 M τ w p :=
    fun p => by
      have h1 : Differentiable ℂ fun w : J → Fin g → ℂ => w p.1 := differentiable_apply p.1
      exact (hd p.2).comp h1
  exact artin_galois_eventually_of_diff_lem (fun Q w => aeval (matrixDef_36 M τ w) Q) fun Q =>
    diff_eq_of_mvpoly_poly_lem (X := J → Fin g → ℂ) (fun p w => matrixDef_36 M τ w p) hp Q

theorem ArtinGaloisNs2004.artin_galois_ne_zero_of_matrix_lem {τ : Matrix (Fin g) (Fin g) ℂ} {J : Type} {z : J → Fin g → ℂ}
    (hz : ArtinGaloisNs2004 M τ z) {c : CoreArithmeticNs3768 g M} (hc : ∃ w, matrixDef_362 M τ w c ≠ 0) (j : J) :
    matrixDef_362 M τ (z j) c ≠ 0 := by
  rcases hz (X (j, c)) with h | h
  · obtain ⟨w, hw⟩ := hc
    exact absurd (by simpa [matrixDef_36] using h fun _ => w) hw
  · simpa [matrixDef_36] using h

theorem artin_galois_iff_of_mvpoly_poly_lem_50 {τ : Matrix (Fin g) (Fin g) ℂ} (P : MvPolynomial (CoreArithmeticNs3768 g M) ArtinGaloisStruct462) :
    P ∈ mvpolyPolyIdealDef_176 ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 ℂ) τ M ↔ ∀ w, aeval (fun c => matrixDef_362 M τ w c) P = 0 := by
  rw [schemes_curves_iff_of_mvpoly_poly_lem_10]
  simp only [eval_map, aeval_def]

end Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs1996
