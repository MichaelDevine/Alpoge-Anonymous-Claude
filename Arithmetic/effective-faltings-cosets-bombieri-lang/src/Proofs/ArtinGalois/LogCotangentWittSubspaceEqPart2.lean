module
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.PolynomialRings.MatrixLinearNs1694MvpolyPolyMvpoly
public import Proofs.PolynomialRings.LogCotangentSchemesCurves710
public import Proofs.MatrixLinear.LogCotangentMatrixLinearEqPart4
public import Proofs.PolynomialRings.PolynomialRingsNs1662ArtinGaloisIff
public import Proofs.ArtinGalois.LogCotangentArtinGaloisEqPart6
public import Proofs.CombinatoricsGraph.LogCotangentCombinatoricsGraphMem

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs2970

private theorem witt_subspace_eq_lem_918 {S : MatrixLinearNs708} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.PolynomialRingsNs1340 g θ) :
    S.PolynomialRingsNs1340 g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, h_step_hyp_38966, h_step_hyp_47262⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, h_step_hyp_38966.mono h, h_step_hyp_47262⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem artin_galois_prop_lem_1994 {S : MatrixLinearNs708} {g g' : ℕ} (h : g ≤ g') {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {δ : S.G.CoreArithmeticNs62 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (hδ : S.PolynomialRingsNs1212 g δ o b T) : S.PolynomialRingsNs1212 g' δ o b T :=
  ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono h⟩



theorem artin_galois_eq_lem_98 {S : MatrixLinearNs708} {L : Type} [Field L] [Algebra S.k L] (σ : L ≃ₐ[S.k] L) (a : S.G.CoreArithmeticNs62 L) :
    S.G.map S.homogeneous (σ.symm : L →ₐ[S.k] L) (S.G.map S.homogeneous (σ : L →ₐ[S.k] L) a) = a := by
  rw [S.G.matrix_eq_lem_46 S.homogeneous]
  refine PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 a)) ?_
  convert PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 a using 1
  funext l
  simp

theorem artin_galois_eq_lem_3866 {S : MatrixLinearNs708} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {P : S.G.CoreArithmeticNs62 Ω} {ξ : Fin (S.r + 1) → Ω} (hP : P.ConvexMeasureNs74 ξ) (σ : Ω ≃ₐ[S.k] Ω) (hσ : ∀ l, σ (ξ l) = ξ l)
    (s : S.G.CoreArithmeticNs62 S.E) (τ : S.E ≃ₐ[S.k] S.E) :
    S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (P - S.const Ω (S.arithmeticAction τ s)) =
      P - S.const Ω (S.arithmeticAction (σ.restrictNormal S.E * τ) s) := by
  have hP' : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) P = P := by
    refine PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hP) ?_
    convert hP using 1
    funext l
    exact hσ l
  have hc : (σ : Ω →ₐ[S.k] Ω).comp (IsScalarTower.toAlgHom S.k S.E Ω) =
      (IsScalarTower.toAlgHom S.k S.E Ω).comp (σ.restrictNormal S.E : S.E →ₐ[S.k] S.E) :=
    AlgHom.ext fun e => (σ.restrictNormal_commutes S.E e).symm
  rw [map_sub, hP', S.core_arithmetic_eq_lem_24950, Module.End.mul_apply]
  congr 1
  change S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _) =
    S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) (S.G.map S.homogeneous
      (σ.restrictNormal S.E : S.E →ₐ[S.k] S.E) _)
  rw [S.G.matrix_eq_lem_46 S.homogeneous, S.G.matrix_eq_lem_46 S.homogeneous, hc]


theorem artin_galois_eq_lem_9384 {S : MatrixLinearNs708} {L : Type} [Field L] [Algebra S.k L] {a : S.G.CoreArithmeticNs62 L}
    {x y : Fin (S.r + 1) → L} {o : Fin (S.r + 1)} (hx : a.ConvexMeasureNs74 x) (hy : a.ConvexMeasureNs74 y) (hxo : x o = 1) (hyo : y o = 1) :
    x = y := by
  obtain ⟨u, -, rfl⟩ := hx.artin_galois_ne_zero_lem_280 hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

private theorem schemes_curves_eq_lem_656 {S : MatrixLinearNs708} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (D : Derivation S.E K K) (A B : S.G.CoreArithmeticNs62 K) :
    S.artinGaloisDef_1510 D (A - B) = S.artinGaloisDef_1510 D A - S.artinGaloisDef_1510 D B := by
  funext a
  simp [MatrixLinearNs708.artinGaloisDef_1510, map_sub]

private theorem submodule_iff_lem_166 {S : MatrixLinearNs708} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (D : Derivation S.E K K) (p : S.G.CoreArithmeticNs62 S.E) : S.artinGaloisDef_1510 D (S.const K p) = 0 := by
  obtain ⟨o, x, ho, hx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous p
  have hm := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) hx
  have hfo : S.ω.IsAbelianHeightsEqZeroPred8 o fun l => (IsScalarTower.toAlgHom S.k S.E K) (x l) :=
    ⟨ho.1, show (IsScalarTower.toAlgHom S.k S.E K) (x o) = 1 by rw [ho.2.1, map_one],
      fun j => by rw [MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32, ho.2.2 j, map_zero]⟩
  funext b
  change S.G.sum_eq_lem_32 S.homogeneous b (D.restrictScalars S.k) (S.G.map S.homogeneous _ p) = 0
  rw [S.G.zmod_eq_lem_400 S.homogeneous b _ hm hfo]
  simp [PolynomialRingsNs1216.value_2]

private theorem artin_galois_prop_lem_2482 (hAC : MatrixLinearNs1694) {S : MatrixLinearNs708} {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P δ ε : S.G.CoreArithmeticNs62 Ω} {H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)}
    (hH : S.abelianHeightsDef_224 δ = H) (h_step_hyp_10084 : H ≤ S.artinGaloisDef_1462 P) (hε : δ.Specialises S.E ε) : S.CoreArithmeticNs3258 P ε := by
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.core_arithmetic_exists_lem_110 P
  have hst : S.artinGaloisDef_1462 P = S.artinGaloisDef_1462 P₀ := by
    rw [← hP₀, MatrixLinearNs708.artinGaloisDef_1462, MatrixLinearNs708.artinGaloisDef_1462, S.matrix_linear_eq_lem_944]
  have polynomial_rings_eq_lem_148 : S.IsMvpolyPolyEqZeroPred46 (S.artinGaloisDef_1462 P₀) ε := by
    have h1 := (S.matrix_linear_iff_lem_322 δ ε).2 hε
    rw [hH] at h1
    intro q e hq h_mem_hyp_1406
    exact h1 q e hq fun p hp => h_mem_hyp_1406 p (hst ▸ h_step_hyp_10084 hp)
  have key : S.CoreArithmeticNs3258 (S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀) ε := by
    simpa only [MatrixLinearNs708.CoreArithmeticNs3258, S.matrix_linear_eq_lem_11296] using hAC S K₀ Ω P₀ ε hgen polynomial_rings_eq_lem_148
  rwa [hP₀] at key

private theorem combinatorics_graph_prop_of_inj_lem_4 {C Ω α : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} {m : ℕ} {x : C}
    (h : AlgOfSize m (fun i => algebraMap C Ω (u i)) (algebraMap C Ω x)) : AlgOfSize m u x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap C Ω).injective ?_⟩
  rw [map_zero, ← hz, polynomial_rings_eq_of_mvpoly_poly_lem_440]
  have e : (fun i : Option α => algebraMap C Ω (i.elim x u)) =
      fun o => o.elim (algebraMap C Ω x) fun i => algebraMap C Ω (u i) := by
    funext o
    cases o <;> rfl
  rw [e]

private theorem artin_galois_prop_lem_488 {C Ω α : Type} [Field C] [Field Ω] [Algebra C Ω] (f : Ω →+* Ω) {u : α → C}
    {m : ℕ} {x x' : C} (h : AlgOfSize m u x) (hx : algebraMap C Ω x' = f (algebraMap C Ω x))
    (hu : ∀ i, f (algebraMap C Ω (u i)) = algebraMap C Ω (u i)) : AlgOfSize m u x' := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap C Ω).injective ?_⟩
  have h1 := polynomial_rings_eq_of_mvpoly_poly_lem_440 (f.comp (algebraMap C Ω)) (fun o => o.elim x u) H
  rw [hz, map_zero] at h1
  rw [map_zero, polynomial_rings_eq_of_mvpoly_poly_lem_440]
  have e : (fun i : Option α => algebraMap C Ω (i.elim x' u)) =
      fun i => (f.comp (algebraMap C Ω)) (i.elim x u) := by
    funext o
    cases o with
    | none => exact hx
    | some i => exact (hu i).symm
  rw [e]
  exact h1.symm


private theorem prod_prop_of_mvpoly_poly_lem_2 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g r : ℕ} (hr : r + 1 ≤ g)
    (R : Fin (r + 1) → Polynomial (MvPolynomial (Fin (r + 1)) ℤ)) (hR : ∀ l, PolynomialRingsNs1488 (G^[2] g) (R l)) :
    Bounded2 (G^[3] g) (∏ l, (R l).leadingCoeff) := by
  have h := Bounded2.sum_prod_mem_of_mvpoly_poly_lem Finset.univ (fun l => (R l).leadingCoeff) fun l _ => (hR l).2 (R l).natDegree
  refine h.mono ?_
  rw [Finset.card_univ, Fintype.card_fin, Function.iterate_succ_apply' G 2 g]
  have hm : g ≤ G^[2] g := hG.core_arithmetic_le_lem_262 2 g
  calc (r + 1) * G^[2] g ≤ G^[2] g * G^[2] g := Nat.mul_le_mul_right _ (hr.trans hm)
    _ ≤ (G^[2] g + 2) ^ 2 := by nlinarith
    _ ≤ (G^[2] g + 2) ^ (G^[2] g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G^[2] g) := hG.2 _

theorem artin_galois_prop_lem_2166 {G : ℕ → ℕ} (hAC : MatrixLinearNs1694) (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (hRS : IsPolyCoeffNatDegNeZeroPred4 G)
    (h_step_hyp_12104 : IsPolynomialRingsExistsPred158 G) (h_mem_hyp_1024 : IsPolynomialRingsEqPred1504 G)
    (S : MatrixLinearNs708) (g : ℕ) (θ : S.k) (hS : S.PolynomialRingsNs1340 g θ) (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] (Z : S.G.CoreArithmeticNs62 K₀) (h_eq_hyp_7248 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (IsConvexMeasureExistsPred82 : S.PolynomialRingsNs1212 g Z h_eq_hyp_7248 ζ T₀) (h_step_hyp_21332 : S.abelianHeightsDef_224 Z = Set.univ)
    (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.CoreArithmeticNs62 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.PolynomialRingsNs1844 g θ P o ξ C) :
    ∃ q : MvPolynomial (Fin (S.r + 1)) ℤ, Bounded2 (G^[3] g) q ∧ aeval ζ q ≠ 0 ∧
      ∀ (s : S.G.CoreArithmeticNs62 S.E) (artinGaloisDef_1116 : Fin (S.r + 1) → S.E), s.ConvexMeasureNs74 artinGaloisDef_1116 →
        (∀ l, Exceptional (G^[4] g) fun _ : Unit => artinGaloisDef_1116 l) →
        (∀ τ, ∃ x, (P - S.const Ω (S.arithmeticAction τ s)).ConvexMeasureNs74 x ∧ x h_eq_hyp_7248 = 1 ∧ aeval x q ≠ 0) →
        ∃ A : Finset (S.G.CoreArithmeticNs62 Ω), A.Nonempty ∧ A.card ≤ G^[20] g ∧
          (∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ a ∈ A, S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a ∈ A) ∧
          (∀ a ∈ A, ∃ (a' : S.G.CoreArithmeticNs62 C) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → C),
            a = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a' ∧ S.ω.IsAbelianHeightsEqZeroPred8 o' y ∧ a'.ConvexMeasureNs74 y ∧
              ∀ l, AlgOfSize (G^[20] g) Γ.u (y l)) ∧
          (∀ a ∈ A, ∀ (D : Derivation S.E Ω Ω) i,
            ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D a b = ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D P b) ∧
          ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
            (∀ τ, ∃ x, (P - S.const Ω (S.arithmeticAction τ s)).ConvexMeasureNs74 x ∧ x h_eq_hyp_7248 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
              (aeval x q)⁻¹ ∈ O) →
            ∀ a ∈ A, ∃ x, a.ConvexMeasureNs74 x ∧ IntegralAt S.ω.Λ O x := by
  classical
  obtain ⟨Q, η, H, δ, o', b, T, -, -, -, -, hδ, hH, h_step_hyp_10084, h_mem_hyp_26⟩ := h_step_hyp_12104 S g θ hS Ω C P o ξ Γ
  have h_le_hyp_13138 : g ≤ G g := (hG.core_arithmetic_le_lem_36 g).le
  obtain ⟨R, K₁, _, _, _, κ, hR, polynomial_rings_eq_lem_5442⟩ :=
    h_mem_hyp_1024 S (G g) θ (witt_subspace_eq_lem_918 h_le_hyp_13138 hS) K₀ Z h_eq_hyp_7248 ζ T₀ (artin_galois_prop_lem_1994 h_le_hyp_13138 IsConvexMeasureExistsPred82) h_step_hyp_21332 Ω δ o' b T h_mem_hyp_26
  have h_le_hyp_668 : ∀ l, PolynomialRingsNs1488 (G^[2] g) (R l) := fun l => (hR l).1
  have h_step_hyp_53530 : S.r + 1 ≤ g := by have := Γ.card; omega
  refine ⟨∏ l, (R l).leadingCoeff, prod_prop_of_mvpoly_poly_lem_2 hG h_step_hyp_53530 R h_le_hyp_668, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => (hR l).2
  intro s artinGaloisDef_1116 hs core_arithmetic_eq_lem_9086 matrix_linear_mem_lem_1702
  have hlc : ∀ x : Fin (S.r + 1) → Ω, aeval x (∏ l, (R l).leadingCoeff) ≠ 0 → ∀ l, aeval x (R l).leadingCoeff ≠ 0 :=
    fun x hx l => by
      rw [map_prod] at hx
      exact Finset.prod_ne_zero_iff.1 hx l (Finset.mem_univ _)
  set X : (S.E ≃ₐ[S.k] S.E) → S.G.CoreArithmeticNs62 Ω := fun τ => P - S.const Ω (S.arithmeticAction τ s) with hX
  set PolynomialRingsNs1906 : (S.E ≃ₐ[S.k] S.E) → Set (S.G.CoreArithmeticNs62 Ω) := fun τ =>
    {a | κ.Specialises S.E a ∧ δ.Specialises S.E (X τ - a) ∧ ∃ y, a.ConvexMeasureNs74 y ∧ y h_eq_hyp_7248 = 1}
  set ArtinGaloisNs2632 : Set (S.G.CoreArithmeticNs62 Ω) := {a | ∃ τ y, a.ConvexMeasureNs74 y ∧ y h_eq_hyp_7248 = 1 ∧ ∀ x, (X τ).ConvexMeasureNs74 x → x h_eq_hyp_7248 = 1 →
    ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0}
  set A' : Set (S.G.CoreArithmeticNs62 Ω) := {a | ∃ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) ∧ ∃ τ, ∃ a₀ ∈ PolynomialRingsNs1906 τ,
    a = S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a₀}
  have h_subset_hyp_112 : ∀ τ, PolynomialRingsNs1906 τ ⊆ ArtinGaloisNs2632 := by
    rintro τ a ⟨h_step_hyp_23748, h_ne_zero_hyp_1834, y, hay, hyo⟩
    exact ⟨τ, y, hay, hyo, fun x hx hxo l => (polynomial_rings_eq_lem_5442 Ω (X τ) x hx hxo).1 a y h_step_hyp_23748 h_ne_zero_hyp_1834 hay hyo l⟩
  have h_step_hyp_27516 : ∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ a ∈ ArtinGaloisNs2632,
      S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a ∈ ArtinGaloisNs2632 := by
    rintro σ hσ a ⟨τ, y, hay, hyo, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
    have h_eq_hyp_628 := artin_galois_eq_lem_3866 Γ.convex_measure_prop_lem_1812 σ hσ s
    have h_step_hyp_10104 : ∀ τ', S.G.map S.homogeneous (σ.symm : Ω →ₐ[S.k] Ω)
        (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (X τ')) = X τ' := fun τ' => artin_galois_eq_lem_98 σ _
    refine ⟨σ.restrictNormal S.E * τ, fun l => σ (y l), S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ : Ω →ₐ[S.k] Ω) hay,
      by simp [hyo],
      fun x hx hxo l => ?_⟩
    have hx' : (X τ).ConvexMeasureNs74 fun l => σ.symm (x l) := by
      rw [← h_step_hyp_10104 τ, h_eq_hyp_628 τ]
      exact S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ.symm : Ω →ₐ[S.k] Ω) hx
    have e : (σ : Ω →+* Ω).comp
        (aeval (fun l => σ.symm (x l)) : MvPolynomial (Fin (S.r + 1)) ℤ →ₐ[ℤ] Ω).toRingHom =
          (aeval x : MvPolynomial (Fin (S.r + 1)) ℤ →ₐ[ℤ] Ω).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp
      · intro i
        simp
    have h0 := congrArg (σ : Ω →+* Ω) (witt_subspace_prop_of_mvpoly_poly_lem_138 _ hx' (by simp [hxo]) l)
    rw [map_zero, Polynomial.hom_eval₂, e] at h0
    exact h0
  have h_subset_hyp_212 : A' ⊆ ArtinGaloisNs2632 := by
    rintro _ ⟨σ, hσ, τ, a₀, ha₀, rfl⟩
    exact h_step_hyp_27516 σ hσ a₀ (h_subset_hyp_112 τ ha₀)
  obtain ⟨h_step_hyp_25504, h_step_hyp_62258⟩ : ArtinGaloisNs2632.Finite ∧ ArtinGaloisNs2632.ncard ≤ G^[20] g := by
    obtain ⟨U, hUc, hU⟩ := combinatorics_graph_prop_of_mvpoly_poly_lem_142 P hs core_arithmetic_eq_lem_9086 h_eq_hyp_7248 R (fun l => (h_le_hyp_668 l).1) fun τ => by
      obtain ⟨x, hx, hxo, hq⟩ := matrix_linear_mem_lem_1702 τ
      exact ⟨x, hx, hxo, hlc x hq⟩
    let f : S.G.CoreArithmeticNs62 Ω → Fin (S.r + 1) → Ω := fun a =>
      if h : ∃ y, a.ConvexMeasureNs74 y ∧ y ∈ U then Classical.choose h else 0
    have hf : ∀ a ∈ ArtinGaloisNs2632, a.ConvexMeasureNs74 (f a) ∧ f a ∈ U := by
      rintro a ⟨τ, y, hay, -, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
      have h : ∃ y, a.ConvexMeasureNs74 y ∧ y ∈ U := ⟨y, hay, hU τ y witt_subspace_prop_of_mvpoly_poly_lem_138⟩
      simp only [f, dif_pos h]
      exact Classical.choose_spec h
    have hmaps : Set.MapsTo f ArtinGaloisNs2632 U := fun a ha => (hf a ha).2
    have hinj : Set.InjOn f ArtinGaloisNs2632 := fun a ha a' ha' e =>
      PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext (hf a ha).1 (e ▸ (hf a' ha').1)
    refine ⟨Set.Finite.of_injOn hmaps hinj U.finite_toSet,
      (Set.ncard_le_ncard_of_injOn f hmaps hinj U.finite_toSet).trans ?_⟩
    rw [Set.ncard_coe_finset]
    exact hUc.trans (polynomial_rings_le_lem_1388 hG h_step_hyp_53530)
  have h_finite_hyp_206 : A'.Finite := h_step_hyp_25504.subset h_subset_hyp_212
  have h_eq_hyp_9776 : (PolynomialRingsNs1906 1).Nonempty := by
    obtain ⟨x, hx, hxo, hq⟩ := matrix_linear_mem_lem_1702 1
    obtain ⟨a, y, h_step_hyp_23748, h_ne_zero_hyp_1834, hay, hyo⟩ := (polynomial_rings_eq_lem_5442 Ω (X 1) x hx hxo).2 inferInstance (hlc x hq)
    exact ⟨a, h_step_hyp_23748, h_ne_zero_hyp_1834, y, hay, hyo⟩
  have h_step_hyp_44728 : ∀ τ, (PolynomialRingsNs1906 τ).Finite := fun τ => h_step_hyp_25504.subset (h_subset_hyp_112 τ)
  have hPQ : P = δ + S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q := by rw [hδ]; abel
  have h_step_hyp_2102 : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) δ := by
    have h1 := (S.matrix_linear_iff_lem_322 δ δ).2 fun _ _ _ h => h
    rwa [hH] at h1
  have h_mem_hyp_3498 : ∀ h ∈ H, h ∈ S.artinGaloisDef_1462 δ := fun h hh => (S.artin_galois_iff_lem_514 δ h).2 fun p hp => by
    rw [hH] at hp ⊢
    exact H.add_mem hp hh
  have hstab : ∀ τ (φ : Ω ≃ₐ[C] Ω), ∀ a ∈ PolynomialRingsNs1906 τ,
      S.G.map S.homogeneous (((φ : Ω →ₐ[C] Ω).restrictScalars S.E).restrictScalars S.k) a ∈ PolynomialRingsNs1906 τ := by
    rintro τ φ a ⟨h_step_hyp_23748, h_ne_zero_hyp_1834, y, hay, hyo⟩
    set h_step_hyp_10372 : Ω →ₐ[S.E] Ω := (φ : Ω →ₐ[C] Ω).restrictScalars S.E with h_step_hyp_46572
    refine ⟨h_step_hyp_23748.trans (PolynomialRingsNs1216.CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 (AlgHom.id S.E Ω) Function.injective_id h_step_hyp_10372 a.1.rep
      (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 a) (S.G.polynomial_rings_eq_lem_3870 S.homogeneous (h_step_hyp_10372.restrictScalars S.k) (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 a))),
      ?_, fun l => φ (y l), S.G.polynomial_rings_eq_lem_3870 S.homogeneous (h_step_hyp_10372.restrictScalars S.k) hay, by simp [hyo]⟩
    have hε : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) (X τ - a) := by
      have h1 := (S.matrix_linear_iff_lem_322 δ _).2 h_ne_zero_hyp_1834
      rwa [hH] at h1
    have polynomial_rings_eq_lem_148 : S.IsMvpolyPolyEqZeroPred46 (S.artinGaloisDef_1462 δ) (X τ - a - δ) := by
      intro q e hq h_mem_hyp_1406
      exact PolynomialRingsNs1662.polynomial_rings_prop_lem_1926 S H hε h_step_hyp_2102 q e hq fun p hp => h_mem_hyp_1406 p (h_mem_hyp_3498 p hp)
    have key := MatrixLinearNs1694.polynomial_rings_prop_lem_1770 S δ (X τ - a - δ) polynomial_rings_eq_lem_148 (AlgHom.id S.E Ω) h_step_hyp_10372
    have coreArithmeticDef_2274 : S.G.map S.homogeneous ((AlgHom.id S.E Ω).restrictScalars S.k) δ = δ :=
      PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 δ)) (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 δ)
    have h_eq_hyp_4342 : S.G.map S.homogeneous (h_step_hyp_10372.restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q := by
      have e : (h_step_hyp_10372.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k C Ω) = IsScalarTower.toAlgHom S.k C Ω :=
        AlgHom.ext fun c => φ.commutes c
      rw [S.G.matrix_eq_lem_46 S.homogeneous, e]
    have h_step_hyp_53158 : S.G.map S.homogeneous (h_step_hyp_10372.restrictScalars S.k) (S.const Ω (S.arithmeticAction τ s)) =
        S.const Ω (S.arithmeticAction τ s) := by
      change S.G.map S.homogeneous (h_step_hyp_10372.restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _
      have e : (h_step_hyp_10372.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E Ω) =
          IsScalarTower.toAlgHom S.k S.E Ω := AlgHom.ext fun e => h_step_hyp_10372.commutes e
      rw [S.G.matrix_eq_lem_46 S.homogeneous, e]
    rw [coreArithmeticDef_2274, map_sub, map_sub] at key
    convert key using 1
    simp only [hX]
    rw [map_sub, h_step_hyp_53158, hPQ, map_add, h_eq_hyp_4342]
    abel
  have val_fld_1804 : ∀ τ, ∀ a ∈ PolynomialRingsNs1906 τ, ∃ (a' : S.G.CoreArithmeticNs62 C) (y : Fin (S.r + 1) → C),
      a = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a' ∧ S.ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 y ∧ a'.ConvexMeasureNs74 y ∧
        ∀ l, AlgOfSize (G^[20] g) Γ.u (y l) := by
    intro τ a ha
    obtain ⟨h_step_hyp_23748, h_ne_zero_hyp_1834, y, hay, hyo⟩ := ha
    let c : S.G.CoreArithmeticNs62 Ω → Fin (S.r + 1) → Ω := fun a' =>
      if h : ∃ y', a'.ConvexMeasureNs74 y' ∧ y' h_eq_hyp_7248 = 1 then Classical.choose h else 0
    have hc : ∀ a' y', a'.ConvexMeasureNs74 y' → y' h_eq_hyp_7248 = 1 → c a' = y' := fun a' y' h1 h2 => by
      have h : ∃ y', a'.ConvexMeasureNs74 y' ∧ y' h_eq_hyp_7248 = 1 := ⟨y', h1, h2⟩
      simp only [c, dif_pos h]
      exact artin_galois_eq_lem_9384 (Classical.choose_spec h).1 h1 (Classical.choose_spec h).2 h2
    have h_step_hyp_36306 : ∀ l, y l ∈ (algebraMap C Ω).range := fun l => by
      refine polynomial_rings_mem_lem_226 Γ.u Γ.closure (y l) (((h_step_hyp_44728 τ).image fun a' => c a' l).subset ?_)
      rintro _ ⟨φ, rfl⟩
      refine ⟨_, hstab τ φ a ⟨h_step_hyp_23748, h_ne_zero_hyp_1834, y, hay, hyo⟩, ?_⟩
      show c _ l = φ (y l)
      rw [hc _ (fun l => φ (y l))
        (S.G.polynomial_rings_eq_lem_3870 S.homogeneous (((φ : Ω →ₐ[C] Ω).restrictScalars S.E).restrictScalars S.k) hay) (by simp [hyo])]
    choose y' hy' using h_step_hyp_36306
    have hι := (algebraMap C Ω).injective
    have h_step_hyp_19990 : ∀ l, (IsScalarTower.toAlgHom S.k C Ω) (y' l) = y l := fun l => hy' l
    have h_step_hyp_53218 : S.ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 y' := ⟨IsConvexMeasureExistsPred82.1.1, hι (by rw [hy', hyo, map_one]), fun i => hι (by
      rw [map_zero, ← IsScalarTower.toAlgHom_apply S.k C Ω, ← MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32]
      simp only [h_step_hyp_19990]
      exact hay.mvpoly_poly_iff_lem_6 S.homogeneous i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : S.G.CoreArithmeticNs62 C, a'.ConvexMeasureNs74 y' :=
      PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous h_step_hyp_53218.2.2 ⟨h_eq_hyp_7248, IsConvexMeasureExistsPred82.1.1, by rw [h_step_hyp_53218.2.1]; exact one_ne_zero⟩
    have mvpoly_poly_coeff_eq_lem_106 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a').ConvexMeasureNs74 y := by
      have h1 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) ha'
      simp only [h_step_hyp_19990] at h1
      exact h1
    obtain ⟨x, hx, hxo, hq⟩ := matrix_linear_mem_lem_1702 τ
    have h_eq_hyp_4664 : (S.arithmeticAction τ s).ConvexMeasureNs74 fun l => τ (artinGaloisDef_1116 l) := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hs
    refine ⟨a', y', PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext hay mvpoly_poly_coeff_eq_lem_106, h_step_hyp_53218, ha', fun l => ?_⟩
    have h := polynomial_rings_prop_of_poly_coeff_lem_8 hG hT hRS hS Γ h_eq_hyp_4664 (fun l => polynomial_rings_prop_lem_1250 τ (core_arithmetic_eq_lem_9086 l)) hx hxo (R l) (h_le_hyp_668 l)
      (hlc x hq l) ((polynomial_rings_eq_lem_5442 Ω (X τ) x hx hxo).1 a y h_step_hyp_23748 h_ne_zero_hyp_1834 hay hyo l) ((Γ.closure (y l)).1 ⟨y' l, hy' l⟩)
    rw [← hy' l] at h
    exact (combinatorics_graph_prop_of_inj_lem_4 h).mono (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  have h_mem_hyp_536 : ∀ τ, ∀ a ∈ PolynomialRingsNs1906 τ, ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D a b = ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D P b := by
    rintro τ a ⟨-, h_ne_zero_hyp_1834, -⟩ D i
    have h1 : ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D (X τ - a) b = 0 :=
      artin_galois_prop_lem_2482 hAC hH h_step_hyp_10084 h_ne_zero_hyp_1834 (Γ.lam i) (fun v core_arithmetic_eq_lem_15176 => (Γ.constant v).2 core_arithmetic_eq_lem_15176 i) D
    have e : a = P - S.const Ω (S.arithmeticAction τ s) - (X τ - a) := by simp [hX]
    rw [e, schemes_curves_eq_lem_656, schemes_curves_eq_lem_656, submodule_iff_lem_166]
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, smul_sub, Finset.sum_sub_distrib, h1]
  have h_step_hyp_14308 : ∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ (a' : S.G.CoreArithmeticNs62 C) (o' : Fin (S.r + 1))
      (y : Fin (S.r + 1) → C), S.ω.IsAbelianHeightsEqZeroPred8 o' y → a'.ConvexMeasureNs74 y → (∀ l, AlgOfSize (G^[20] g) Γ.u (y l)) →
      ∃ (a'' : S.G.CoreArithmeticNs62 C) (y' : Fin (S.r + 1) → C),
        S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a') =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a'' ∧ S.ω.IsAbelianHeightsEqZeroPred8 o' y' ∧ a''.ConvexMeasureNs74 y' ∧
          ∀ l, AlgOfSize (G^[20] g) Γ.u (y' l) := by
    intro σ hσ a' o' y hy h_step_hyp_35072 core_arithmetic_eq_lem_9086
    have hu : ∀ i, σ (algebraMap C Ω (Γ.u i)) = algebraMap C Ω (Γ.u i) := fun i => by
      obtain ⟨p₁, p₂, -, -, h0, he⟩ := Γ.quot i
      have hw : ∀ f : MvPolynomial (Option (Fin (S.r + 1))) ℤ,
          σ (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) =
            aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f := fun f => by
        rw [show σ (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) =
          (σ : Ω →+* Ω) (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) from rfl,
          polynomial_rings_eq_of_mvpoly_poly_lem_440]
        have e : (fun j : Option (Fin (S.r + 1)) => (σ : Ω →+* Ω) (j.elim (algebraMap S.k Ω θ) ξ)) =
            fun j => j.elim (algebraMap S.k Ω θ) ξ := by
          funext j
          cases j with
          | none => exact σ.commutes θ
          | some l => exact hσ l
        rw [e]
      have h1 := congrArg σ he
      rw [map_mul, hw, hw] at h1
      exact mul_left_cancel₀ h0 (h1.trans he.symm)
    have hfix : ∀ z ∈ gen (fun i => algebraMap C Ω (Γ.u i)), σ z = z := by
      intro z hz
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hu i
      | algebraMap x => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    let σ' : Ω →ₐ[gen (fun i => algebraMap C Ω (Γ.u i))] Ω :=
      { (σ : Ω →+* Ω) with commutes' := fun r => hfix r r.2 }
    have h_step_hyp_36306 : ∀ l, σ (algebraMap C Ω (y l)) ∈ (algebraMap C Ω).range := fun l =>
      (Γ.closure _).2 (((Γ.closure _).1 ⟨y l, rfl⟩).algHom σ')
    choose z hz using h_step_hyp_36306
    have hι := (algebraMap C Ω).injective
    have h_eq_hyp_7932 : ∀ l, (IsScalarTower.toAlgHom S.k C Ω) (z l) =
        ((σ : Ω →ₐ[S.k] Ω).comp (IsScalarTower.toAlgHom S.k C Ω)) (y l) := fun l => hz l
    have deriv_card_coeff_prop_lem : S.ω.IsAbelianHeightsEqZeroPred8 o' z := ⟨hy.1, hι (by rw [hz, hy.2.1, map_one, map_one]), fun i => hι (by
      rw [map_zero, ← IsScalarTower.toAlgHom_apply S.k C Ω, ← MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32]
      simp only [h_eq_hyp_7932]
      rw [MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32, hy.2.2 i, map_zero])⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : S.G.CoreArithmeticNs62 C, a''.ConvexMeasureNs74 z :=
      PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous deriv_card_coeff_prop_lem.2.2 ⟨o', deriv_card_coeff_prop_lem.1, by rw [deriv_card_coeff_prop_lem.2.1]; exact one_ne_zero⟩
    refine ⟨a'', z, ?_, deriv_card_coeff_prop_lem, ha'', fun l => artin_galois_prop_lem_488 (σ : Ω →+* Ω) (core_arithmetic_eq_lem_9086 l) (hz l) hu⟩
    refine PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ h_step_hyp_35072)) ?_
    have h1 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) ha''
    simp only [h_eq_hyp_7932] at h1
    exact h1
  have hint : ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
      (∀ τ, ∃ x, (X τ).ConvexMeasureNs74 x ∧ x h_eq_hyp_7248 = 1 ∧ aeval x (∏ l, (R l).leadingCoeff) ≠ 0 ∧ (∀ l, x l ∈ O) ∧
        (aeval x (∏ l, (R l).leadingCoeff))⁻¹ ∈ O) →
      ∀ a ∈ ArtinGaloisNs2632, ∃ x, a.ConvexMeasureNs74 x ∧ IntegralAt S.ω.Λ O x := by
    rintro O - h_step_hyp_38190 a ⟨τ, y, hay, hyo, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
    obtain ⟨x, hx, hxo, polynomial_rings_eq_lem_1442, h_eq_hyp_5250, h_poly_hyp_98⟩ := h_step_hyp_38190 τ
    have h_mem_hyp_2236 : ∀ f : MvPolynomial (Fin (S.r + 1)) ℤ, aeval x f ∈ O := fun f => by
      induction f using MvPolynomial.induction_on with
      | C c => simpa using O.toSubring.intCast_mem c
      | add f f' hf hf' => rw [map_add]; exact O.add_mem _ _ hf hf'
      | mul_X f i hf => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hf (h_eq_hyp_5250 i)
    have coeff_ne_zero_of_val_lem : ∀ j, aeval x (R j).leadingCoeff ≠ 0 := hlc x polynomial_rings_eq_lem_1442
    have h_step_hyp_53154 : ∀ l, (aeval x (R l).leadingCoeff)⁻¹ ∈ O := fun l => by
      have hm := Finset.mul_prod_erase Finset.univ (fun j => aeval x (R j).leadingCoeff) (Finset.mem_univ l)
      have hpe : ∏ j ∈ Finset.univ.erase l, aeval x (R j).leadingCoeff ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => coeff_ne_zero_of_val_lem j
      have e : (aeval x (R l).leadingCoeff)⁻¹ = (aeval x (∏ l, (R l).leadingCoeff))⁻¹ *
          ∏ j ∈ Finset.univ.erase l, aeval x (R j).leadingCoeff := by
        rw [map_prod, ← hm, mul_inv, mul_assoc, inv_mul_cancel₀ hpe, mul_one]
      rw [e]
      exact O.mul_mem _ _ h_poly_hyp_98 (O.toSubring.prod_mem fun j _ => h_mem_hyp_2236 _)
    have h_mem_hyp_2612 : ∀ l, y l ∈ O := fun l => by
      have hlm : ((R l).map (aeval x).toRingHom).leadingCoeff = aeval x (R l).leadingCoeff :=
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (coeff_ne_zero_of_val_lem l)
      refine combinatorics_graph_mem_of_poly_coeff_lem O ((R l).map (aeval x).toRingHom) (fun k => ?_) (by rw [hlm]; exact h_step_hyp_53154 l)
        (by rw [hlm]; exact coeff_ne_zero_of_val_lem l) ?_
      · rw [Polynomial.coeff_map]
        exact h_mem_hyp_2236 _
      · rw [Polynomial.eval_map]
        exact witt_subspace_prop_of_mvpoly_poly_lem_138 x hx hxo l
    exact ⟨y, hay, h_eq_hyp_7248, IsConvexMeasureExistsPred82.1.1, by rw [hyo]; exact one_ne_zero, fun l => by rw [hyo, div_one]; exact h_mem_hyp_2612 l⟩
  have hrefl : ∀ a : S.G.CoreArithmeticNs62 Ω, S.G.map S.homogeneous ((AlgEquiv.refl : Ω ≃ₐ[S.k] Ω) : Ω →ₐ[S.k] Ω) a = a :=
    fun a => PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 a))
      (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 a)
  refine ⟨h_finite_hyp_206.toFinset, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := h_eq_hyp_9776
    exact ⟨a, h_finite_hyp_206.mem_toFinset.2 ⟨AlgEquiv.refl, fun _ => rfl, 1, a, ha, (hrefl a).symm⟩⟩
  · rw [← Set.ncard_eq_toFinset_card A' h_finite_hyp_206]
    exact (Set.ncard_le_ncard h_subset_hyp_212 h_step_hyp_25504).trans h_step_hyp_62258
  · intro σ hσ a ha
    rw [h_finite_hyp_206.mem_toFinset] at ha ⊢
    obtain ⟨σ', hσ', τ, a₀, ha₀, rfl⟩ := ha
    refine ⟨σ'.trans σ, fun l => by simp [hσ', hσ], τ, a₀, ha₀, ?_⟩
    rw [S.G.matrix_eq_lem_46 S.homogeneous]
    rfl
  · intro a ha
    rw [h_finite_hyp_206.mem_toFinset] at ha
    obtain ⟨σ, hσ, τ, a₀, ha₀, rfl⟩ := ha
    obtain ⟨a', y, rfl, hy, h_step_hyp_35072, core_arithmetic_eq_lem_9086⟩ := val_fld_1804 τ a₀ ha₀
    obtain ⟨a'', y', e, hy', h_step_hyp_25684, h_exists_hyp_414⟩ := h_step_hyp_14308 σ hσ a' h_eq_hyp_7248 y hy h_step_hyp_35072 core_arithmetic_eq_lem_9086
    exact ⟨a'', h_eq_hyp_7248, y', e, hy', h_step_hyp_25684, h_exists_hyp_414⟩
  · intro a ha D i
    rw [h_finite_hyp_206.mem_toFinset] at ha
    obtain ⟨σ, hσ, τ, a₀, ha₀, rfl⟩ := ha
    exact sum_prop_lem_54 Γ σ hσ a₀ (h_mem_hyp_536 τ a₀ ha₀) D i
  · intro O hO h_step_hyp_38190 a ha
    exact hint O hO h_step_hyp_38190 a (h_subset_hyp_212 (h_finite_hyp_206.mem_toFinset.1 ha))

end ArtinGaloisNs2970

end Corollaries.LogCotangent
