import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.PolynomialRings.CRel
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.PolynomialRingsNs982.C
open IntermediateField Set Module Submodule UniformPoints2.C
open UniformBounds (ArtinGaloisNs1316 ArtinGaloisNs ArtinGaloisNs1958 IsPolynomialRingsEqPred564 MatrixLinearRingNs4 IsMvpolyPolyValNeZeroPred MatrixLinearNs1134 IsSubmoduleAbsExistsPred18 ht coreArithmeticDef_62 tensor_liouville_le_lem_2)
open DynamicalSetting (ArtinGaloisStruct462)
theorem matrix_linear_prop_of_matrix_lem (matrix_linear_exists_lem_760 : IsSubmoduleValAbsExistsPred) (matrix_linear_le_lem_224 : IsSubmoduleExistsPred114) (artin_galois_eq_lem_5994 : IsPolynomialRingsNeZeroPred40) (artin_galois_eq_lem_2904 : IsPolynomialRingsExistsPred360) (core_arithmetic_mem_lem_832 : IsPolynomialRingsExistsPred36) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_iff_lem_120 : UniformBounds.MvpolyPolyStruct108) {k L S M S' σ τ : Type} [Field k] [Algebra ArtinGaloisStruct462 k]
    [Field L] [Field S] [Field M] [Field S'] [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M] [Algebra k S] [Algebra S S'] [Algebra k S']
    [IsScalarTower k S S'] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {O : ValuationSubring L} {φ : O →+* S} {O' : ValuationSubring M}
    {φ' : O' →+* S'} {X : M} {X' : S'} (c : ∀ c, rel φ (algebraMap k L c) (algebraMap k S c))
    (up : ∀ f r, rel φ f r → rel φ' (algebraMap L M f) (algebraMap S S' r)) (x : rel φ' X X') (mvpoly_poly_ideal_mem_lem_34 : Function.Surjective φ') (l : IsLocalHom φ')
    (t : Transcendental L X) (a : adjoin L {X} = ⊤) (t' : Transcendental S X') (a' : adjoin S {X'} = ⊤) {u : σ → L} {i : σ}
    {E : σ → Derivation k L L} (ε : {j // j ≠ i} ≃ τ) {v : τ → S} {Δ : τ → Derivation k S S} (f : ArtinGaloisNs1316 (k := k) u E) (f' : ArtinGaloisNs1316 (k := k) v Δ)
    (p : MatrixLinearNs1134 O' (algebraMap L M (u i))) (h : ∀ j, rel φ (u j.1) (v (ε j))) {R : ℕ → Submodule k L} (hR : ∀ a, ∀ g ∈ R a, u i ^ a * g ∈ O)
    (cn : ∀ (y : M) D, adjoin L {y} = ⊤ → ArtinGaloisNs1316 (k := k) (Option.elim · y (algebraMap L M ∘ u)) D → ∃ 𝒱 I, (∀ U ∈ insert I 𝒱, IsValLePred12 D (y ^ 2)⁻¹ U) ∧
      MatrixLinearNs1134 I y⁻¹ ∧ ∀ c f, f ∈ span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap L M g * y ^ a} ↔ Le 𝒱 I y c f)
    {ι κ : Type} [Finite ι] [Finite κ] {b : ι → S} {g : κ → S} {w m : ℕ} (polynomial_rings_lt_lem_158 : 0 < w) (m0 : 0 < m) (fg : ArtinGaloisNs ArtinGaloisStruct462 k) (matrix_linear_eq_lem_4104 : b ≠ 0)
    (hb : ∀ j, b j ∈ tensor_liouville_le_lem_2 φ ((u i ^ w * ·) '' R w) ∧ IsPolynomialRingsEqPred564 Δ w (b j)) (g1 : IsSubmoduleAbsExistsPred18 k (range b))
    (hc : ∃ c ≠ 0, c ∈ tensor_liouville_le_lem_2 φ ((u i ^ (w + 1) * ·) '' R (w + 1))) (hg : ∀ j, g j ∈ submoduleAbsDef_18 Δ (coreArithmeticDef_2492 Δ w b) m) :
    ∃ c ≠ 0, ∃ a, ∀ J, ∀ p ∈ coreArithmeticDef_62 k g ^ J, c * p ∈ tensor_liouville_le_lem_2 φ ((u i ^ (a + m * J) * ·) '' R (a + m * J)) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 k).injective
  let _ : Algebra ArtinGaloisStruct462 M := ((algebraMap k M).comp (algebraMap ArtinGaloisStruct462 k)).toAlgebra
  let _ : Algebra ArtinGaloisStruct462 S' := ((algebraMap k S').comp (algebraMap ArtinGaloisStruct462 k)).toAlgebra
  have : IsScalarTower ArtinGaloisStruct462 k M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ArtinGaloisStruct462 k S' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, hs⟩ := matrix_norm_sum_eq_lem fg
  obtain ⟨D, D', u', E', Δ', ε', d, d', e', δ', val_iff_lem_160, hu, r, matrix_linear_eq_lem_8260⟩ := polynomial_rings_eq_lem_2166 c up x matrixLinearDef_1116 matrix_linear_iff_lem_120 fg hs l t a t' a' ε f f' p h
  obtain ⟨𝒱, I, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := cn _ D (matrix_linear_eq_of_mvpoly_poly_lem_4 t a ((map_ne_zero _).1 p.1)).2 d
  have MatrixLinearNs766 : X' ≠ 0 := fun e => t' (e ▸ isAlgebraic_zero)
  have MatrixLinearNs2180 := inv_ne_zero (pow_ne_zero 2 MatrixLinearNs766)
  have o : 1 ≤ I.valuation (algebraMap L M (u i) * X) := by
    have := polynomial_rings_not_lem_24.2.1.le
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 fun e => polynomial_rings_not_lem_24.1 (by rw [e, inv_zero]))] at this
  have lv : ∀ a, ∀ r ∈ tensor_liouville_le_lem_2 φ ((u i ^ a * ·) '' R a), ∃ f, Le 𝒱 I (algebraMap L M (u i) * X) a f ∧ rel φ' f (algebraMap S S' r * X' ^ a) := fun a r q => by
    obtain ⟨_, ⟨g, q, rfl⟩, q'⟩ := val_iff_lem_456.1 q
    exact ⟨_, (convexMeasureDef_106 a _).1 (subset_span ⟨a, le_rfl, g, q, rfl⟩), prod_eq_lem_2 up x q'⟩
  have coreArithmeticDef_926 : ∀ a, ∀ U ∈ insert I 𝒱, algebraMap k M a ∈ U := fun a U q => (n1 U q).1.2 a
  obtain ⟨c₀, c0, hc⟩ := hc
  obtain ⟨N, y, core_arithmetic_eq_lem_4396⟩ := artin_galois_eq_lem_2904 k S' d'.fg _ _ D' d' ι κ _ _ _ m (artin_galois_eq_lem_5994 k S' d'.fg _ _ D' d' ι κ _ _ _ m m0 MatrixLinearNs2180
    ((core_arithmetic_mem_lem_832 k S S' τ v Δ X' D' f' a' d' w polynomial_rings_lt_lem_158).2 ι κ b g m m0 matrix_linear_eq_lem_4104 (fun j => (hb j).2) hg))
  have artin_galois_le_lem_2234 : ∀ c r, (∃ f, Le 𝒱 I (algebraMap L M (u i) * X) c f ∧ rel φ' f r) →
      r ∈ Subfield.closure {r | ∃ c f, Le 𝒱 I (algebraMap L M (u i) * X) c f ∧ rel φ' f r} := fun c r h => Subfield.subset_closure (by exact ⟨c, h⟩)
  have diffOnDiffProdDef := gen t' a' matrix_linear_eq_lem_4104 g1 c0 (fun a => artin_galois_le_lem_2234 0 _ ⟨_, ⟨fun U q => coreArithmeticDef_926 a U (Or.inr q), by
    rw [pow_zero]; exact (I.valuation_le_one_iff _).2 (coreArithmeticDef_926 a I (Or.inl rfl))⟩, core_arithmetic_le_lem c up a⟩) (fun j => artin_galois_le_lem_2234 w _ (lv w _ (hb j).1)) (artin_galois_le_lem_2234 _ _ (lv _ _ hc))
  obtain ⟨e, q, ρ, z, rfl, IsCoreArithmeticExistsPred468, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := den (x := y) l o fun j => diffOnDiffProdDef _
  have θ : rel φ' (u' (.inr (some i)) * (algebraMap L M (u i) * ((algebraMap L M (u i) * X) ^ 2)⁻¹)) (X' ^ 2)⁻¹ := by
    have := p.1
    have := x.matrix_linear_ne_zero_of_matrix_lem_2 MatrixLinearNs766
    convert (x.pow 2).core_arithmetic_eq_lem_90 l (pow_ne_zero 2 MatrixLinearNs766) using 1
    rw [hu]
    field_simp
  obtain ⟨Ψ, ac, ψ⟩ := matrix_linear_exists_lem_760 M S' _ _ O' φ' u' _ E' ε' _ Δ' mvpoly_poly_ideal_mem_lem_34 l (fun a => core_arithmetic_le_lem c up (algebraMap ArtinGaloisStruct462 k a)) e' val_iff_lem_160 (by rw [hu]; exact p) r δ' 𝒱 I _ _ θ.1
    k (Fin N) z (fun U q => matrix_linear_eq_lem_8260 U _ (n1 U q).1 (n1 U q).2) polynomial_rings_not_lem_24 (θ.2.trans_ne MatrixLinearNs2180) (range_subset_iff.2 fun a => val_iff_lem_456.2 ⟨_, coreArithmeticDef_926 a, core_arithmetic_le_lem c up a⟩)
  rw [θ.2] at ac
  obtain ⟨δ, absDef_436⟩ := matrix_linear_le_lem_224 k S' S' _ Empty _ _ Empty.elim _ D' Δ' hs d' δ' N (φ' ∘ z) Ψ ι κ _ 1 _ _ m w 0 1 ac MatrixLinearNs2180 core_arithmetic_eq_lem_4396 (fun j => by
    obtain ⟨f, q, q'⟩ := lv w _ (hb j).1
    refine (ψ w 0).ge (val_iff_lem_456.2 ⟨f, And.intro (fun U n => ?_) ?_, q'⟩)
    · rw [pow_zero]; exact (U.valuation_le_one_iff _).2 (q.1 U n)
    · rw [pow_zero, mul_one]; exact q.2) ⟨by simp, fun γ _ => by simpa using ac.one.1⟩
  have h1 : ∀ U : ValuationSubring M, U.valuation 1 ≤ ht (fun i => (z i : M)) U ^ δ := fun U => by
    rw [map_one]
    exact one_le_pow_of_one_le' (le_max_left _ _) δ
  obtain ⟨Q, linear_recurrence_eq_lem_486, -⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 c up x hR ((convexMeasureDef_106 _ _).2 (core_arithmetic_exists_lem_182 0 δ 1 (fun U _ => h1 U) (by rw [pow_zero, one_mul]; exact h1 I)))
  rw [mul_one] at linear_recurrence_eq_lem_486
  refine ⟨Q.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 fun n => pow_ne_zero δ IsCoreArithmeticExistsPred468 (((witt_subspace_eq_lem_336.pow δ).cont_eq_zero_lem linear_recurrence_eq_lem_486).trans (by rw [n, map_zero])),
    Q.natDegree, fun J π n => ?_⟩
  have linear_recurrence_eq_lem_500 := absDef_436 J (algebraMap S S' π * (X' ^ m) ^ J) (by rw [one_mul J]; exact tensorPower (X' ^ m) n)
  simp only [one_pow, one_mul] at linear_recurrence_eq_lem_500
  obtain ⟨F, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := val_iff_lem_456.1 ((ψ _ δ).le linear_recurrence_eq_lem_500)
  obtain ⟨P, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 c up x hR ((convexMeasureDef_106 _ _).2 (core_arithmetic_exists_lem_182 _ δ F linear_recurrence_eq_lem_320.1 linear_recurrence_eq_lem_320.2))
  obtain ⟨G, core_arithmetic_eq_lem_21820, core_arithmetic_eq_lem_17608⟩ := core_arithmetic_le_of_matrix_zmod_lem (Q.natDegree + m * J)
  rw [top t' (p := π) (m := m) (J := J) (linear_recurrence_eq_lem_372.cont_eq_zero_lem (linear_recurrence_eq_lem_486.mul linear_recurrence_eq_lem_844))]
  exact val_iff_lem_456.2 ⟨_, ⟨G, core_arithmetic_eq_lem_21820, rfl⟩, core_arithmetic_eq_lem_17608⟩

theorem ext (core_arithmetic_eq_lem_15124 : UniformPoints2.C.SurjStruct14) (abelian_heights_ne_zero_lem_392 : UniformPoints2.C.IsValIffPred24) (matrix_linear_exists_lem_760 : UniformPoints2.C.IsSubmoduleValAbsExistsPred) (matrix_linear_le_lem_224 : UniformPoints2.C.IsSubmoduleExistsPred114) (artin_galois_eq_lem_5994 : UniformPoints2.C.IsPolynomialRingsNeZeroPred40) (artin_galois_eq_lem_2904 : UniformPoints2.C.IsPolynomialRingsExistsPred360) (core_arithmetic_mem_lem_832 : UniformPoints2.C.IsPolynomialRingsExistsPred36)
    (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_iff_lem_120 : UniformBounds.MvpolyPolyStruct108) (val_iff_lem_160 : UniformBounds.IsMatrixLinearExistsPred558) : UniformPoints2.C.IsMatrixExistsPred210 := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε v Δ mvpoly_poly_ideal_mem_lem_34 l c f d p h f' μ ι κ _ _ b g w polynomial_rings_lt_lem_158 m m0 fg z matrix_linear_eq_lem_4104 hb g1 hc hg
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 k).injective
  obtain ⟨O', φ', h_subset_hyp_236, l', -, un, x, up⟩ := core_arithmetic_eq_lem_15124 L S O φ mvpoly_poly_ideal_mem_lem_34 l
  obtain ⟨_, t, a⟩ := norm_le_lem_972 k L
  obtain ⟨_, t', a'⟩ := norm_le_lem_972 k S
  exact matrix_linear_prop_of_matrix_lem matrix_linear_exists_lem_760 matrix_linear_le_lem_224 artin_galois_eq_lem_5994 artin_galois_eq_lem_2904 core_arithmetic_mem_lem_832 matrixLinearDef_1116 matrix_linear_iff_lem_120 c (fun f r q => by obtain ⟨h, rfl⟩ := q; exact up ⟨f, h⟩) x h_subset_hyp_236 l' t a t' a' ε f f' (un _ p) h (R := submoduleAbsDef_18 E μ)
    (fun a g q => matrixDef_8 val_iff_lem_160 f d p z (fun g n r _ => by exact n O r _ p) q) (fun y D s s' => abelian_heights_ne_zero_lem_392 k L (RatFunc L) σ u E y D f s s' μ) polynomial_rings_lt_lem_158 m0 fg matrix_linear_eq_lem_4104 hb g1 hc hg
end UniformPoints2.PolynomialRingsNs982.C
