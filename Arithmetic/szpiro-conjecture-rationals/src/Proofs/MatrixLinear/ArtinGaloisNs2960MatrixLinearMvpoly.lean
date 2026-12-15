module
public import Proofs.PolynomialRings.PolynomialRingsNs800MvpolyPolyMem

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core MvPolynomial PolynomialRingsNs800

private theorem matrix_linear_prop_of_mvpoly_poly_lem_364 {ι : Type} {X b n : ℕ} (hX : 2 ≤ X) (hb : b ≤ n) {P : MvPolynomial ι ℤ}
    (h : ConvexMeasurePermNs X b P) : ConvexMeasurePermNs X n (rename (Sum.inr : ι → Empty ⊕ ι) P) := by
  classical
  refine ⟨(totalDegree_rename_le _ _).trans (h.1.trans hb), le_trans (le_of_eq ?_)
    (h.2.trans (Nat.pow_le_pow_right (by omega) hb))⟩
  rw [mvpolyPolySuppDef_48, mvpolyPolySuppDef_48, support_rename_of_injective Sum.inr_injective,
    Finset.sum_image fun _ _ _ _ e => Finsupp.mapDomain_injective Sum.inr_injective e]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain _ Sum.inr_injective]

private theorem matrix_linear_prop_of_mvpoly_poly_lem_480 {ι : Type} {X b n : ℕ} (hX : 2 ≤ X) (hb : b ≤ n)
    {q : Polynomial (MvPolynomial ι ℤ)} (h : MatrixLinearNs2674 X b q) :
    MatrixLinearNs2674 X n (q.map (rename (Sum.inr : ι → Empty ⊕ ι)).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans (h.1.trans hb), fun k => by
    rw [Polynomial.coeff_map]
    exact matrix_linear_prop_of_mvpoly_poly_lem_364 hX hb (h.2 k)⟩

private theorem matrix_linear_prop_of_prod_lem {s d X b : ℕ} {K : artinGaloisDef_462 s} {𝒟 : ArtinGaloisNs1078 K} {ζ : K} {x : Fin d → K}
    {S : Finset (Frame d s)} (𝒯 : ArtinGaloisNs1068 𝒟 (artinGaloisDef_596 ζ x) X b S) (h0 : ∀ φ, 𝒯.mvpolyPolyAbsDef φ ≠ 0) {A : Type}
    [CommRing A] {Γ : Subring (K × A)} (hΓ : CoreArithmeticNs1480 Γ) {T : Fin s → A} {v : LinearRecurrenceStruct22 d s S → A}
    (hT : ∀ i, (mvpolyPolyDef_882 K i, T i) ∈ Γ) (core_arithmetic_eq_lem_15176 : ∀ φ, (𝒯.mvpolyPolyAbsDef φ, v φ) ∈ Γ) :
    (∀ φ, v φ * v (!φ.1, φ.2) = 1) ∧ (∀ i, v (polynomialRingsDef_274 𝒯.root i) = T i) ∧ v (artinGaloisDef_1288 𝒯.root 2) = ∏ i, T i ∧
    ∀ β ≠ 𝒯.root, ∀ y : Option (Fin s) → A, y none = v (polynomialRingsDef_274 (𝒯.par β) (𝒯.pos β)) →
      (∀ i, y (some i) = v (polynomialRingsDef_274 β i)) → aeval y (𝒯.P β) = 0 ∧
      v (artinGaloisDef_1288 β 0) * aeval y (pderiv none (𝒯.P β)) = 1 ∧
      v (artinGaloisDef_1288 β 1) * aeval y (pderiv (some (𝒯.pos β)) (𝒯.P β)) = 1 ∧
      v (artinGaloisDef_1288 β 2) * v (polynomialRingsDef_274 (𝒯.par β) (𝒯.pos β)) * v (artinGaloisDef_1288 β 1) =
        -(v (artinGaloisDef_1288 (𝒯.par β) 2) * v (polynomialRingsDef_274 β (𝒯.pos β)) * v (artinGaloisDef_1288 β 0)) := by
  have eq : ∀ {a a' : K} {c c' : A}, (a, c) ∈ Γ → (a', c') ∈ Γ → a = a' → c = c' :=
    fun h h' e => mvpoly_poly_mem_lem_302 hΓ h (e ▸ h')
  have mul : ∀ {a a' : K} {c c' : A}, (a, c) ∈ Γ → (a', c') ∈ Γ → (a * a', c * c') ∈ Γ := fun h h' => Γ.mul_mem h h'
  have one : ((1 : K), (1 : A)) ∈ Γ := Γ.one_mem
  have fr : ∀ (β : S) i, (artinGaloisDef_262 (artinGaloisDef_596 ζ x) β.1 i, v (polynomialRingsDef_274 β i)) ∈ Γ := fun β i => by
    have e : 𝒯.mvpolyPolyAbsDef (polynomialRingsDef_274 β i) = artinGaloisDef_262 (artinGaloisDef_596 ζ x) β.1 i := by
      unfold polynomialRingsDef_274 artinGaloisDef_262
      cases β.1 i <;> rfl
    exact e ▸ core_arithmetic_eq_lem_15176 _
  have absDef_232 : ∀ β : S, ((∏ i, artinGaloisDef_262 (artinGaloisDef_596 ζ x) β.1 i) / 𝒟.det (artinGaloisDef_262 (artinGaloisDef_596 ζ x) β.1),
    v (artinGaloisDef_1288 β 2)) ∈ Γ := fun β => core_arithmetic_eq_lem_15176 (artinGaloisDef_1288 β 2)
  have IsMvpolyPolyCoeffNeZeroPred : artinGaloisDef_262 (artinGaloisDef_596 ζ x) 𝒯.root.1 = mvpolyPolyDef_882 K := by
    rw [𝒯.abelian_heights_eq_zero_lem_208]
    rfl
  refine ⟨?_, fun i => eq (fr _ i) (hT i) (congrFun IsMvpolyPolyCoeffNeZeroPred i), ?_, fun β hβ y sumDef_200 core_arithmetic_le_lem_1694 => ?_⟩
  · rintro ⟨_ | _, φ⟩
    · exact eq (mul (core_arithmetic_eq_lem_15176 _) (core_arithmetic_eq_lem_15176 _)) one (mul_inv_cancel₀ (h0 (false, φ)))
    · exact eq (mul (core_arithmetic_eq_lem_15176 _) (core_arithmetic_eq_lem_15176 _)) one (inv_mul_cancel₀ (h0 (false, φ)))
  · have h1 := mvpoly_poly_mem_lem_140 hT (∏ i, MvPolynomial.X i)
    simp only [map_prod, aeval_X] at h1
    have h2 : (Matrix.of fun a i => 𝒟.D i (mvpolyPolyDef_882 K a)) = 1 := Matrix.ext fun a i => by
      rw [Matrix.of_apply, 𝒟.coord, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    exact eq (absDef_232 _) h1 (by rw [IsMvpolyPolyCoeffNeZeroPred, ArtinGaloisNs1078.det, h2, Matrix.det_one, div_one])
  obtain ⟨-, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := 𝒯.edge β hβ
  have p1 : artinGaloisDef_262 (artinGaloisDef_596 ζ x) (𝒯.par β).1 (𝒯.pos β) = mvpolyPolyDef_882 K (𝒯.pos β) := by
    rw [artinGaloisDef_262, e1, Function.update_self]
    rfl
  have p2 : ∏ i ∈ Finset.univ.erase (𝒯.pos β), artinGaloisDef_262 (artinGaloisDef_596 ζ x) (𝒯.par β).1 i =
      ∏ i ∈ Finset.univ.erase (𝒯.pos β), artinGaloisDef_262 (artinGaloisDef_596 ζ x) β.1 i := Finset.prod_congr rfl fun i hi => by
    rw [artinGaloisDef_262, artinGaloisDef_262, e1, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have arg : ∀ o, (artinGaloisDef_1082 (artinGaloisDef_596 ζ x) β.1 (𝒯.pos β) o, y o) ∈ Γ := by
    rintro (_ | i)
    · have := fr (𝒯.par β) (𝒯.pos β)
      rwa [p1, ← sumDef_200] at this
    · exact core_arithmetic_le_lem_1694 i ▸ fr β i
  have u0 : (artinGaloisDef_1476 (aeval (artinGaloisDef_1082 (artinGaloisDef_596 ζ x) β.1 (𝒯.pos β)) (pderiv none (𝒯.P β)))⁻¹, v (artinGaloisDef_1288 β 0)) ∈ Γ :=
    core_arithmetic_eq_lem_15176 (artinGaloisDef_1288 β 0)
  have u1 : (artinGaloisDef_1476 (aeval (artinGaloisDef_1082 (artinGaloisDef_596 ζ x) β.1 (𝒯.pos β)) (pderiv (some (𝒯.pos β)) (𝒯.P β)))⁻¹,
    v (artinGaloisDef_1288 β 1)) ∈ Γ := core_arithmetic_eq_lem_15176 (artinGaloisDef_1288 β 1)
  rw [artinGaloisDef_1476, if_neg (inv_ne_zero matrix_linear_eq_lem_9940)] at u0
  rw [artinGaloisDef_1476, if_neg (inv_ne_zero matrix_linear_eq_lem_662)] at u1
  refine ⟨hΓ _ (e2 ▸ mvpoly_poly_mem_lem_140 arg _), eq (mul u0 (mvpoly_poly_mem_lem_140 arg _)) one (inv_mul_cancel₀ matrix_linear_eq_lem_9940),
    eq (mul u1 (mvpoly_poly_mem_lem_140 arg _)) one (inv_mul_cancel₀ matrix_linear_eq_lem_662),
    eq (mul (mul (absDef_232 β) (fr _ _)) u1) (Γ.neg_mem (mul (mul (absDef_232 _) (fr β _)) u0)) ?_⟩
  have d1 := (𝒯.lin_indep_det_exists_of_matrix_lem β).1
  show _ = -(_ : K)
  rw [eq_div_of_mul_eq matrix_linear_eq_lem_9940 matrix_linear_eq_lem_8308, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (𝒯.pos β)),
    ← Finset.mul_prod_erase _ (artinGaloisDef_262 (artinGaloisDef_596 ζ x) (𝒯.par β).1) (Finset.mem_univ (𝒯.pos β)), p2]
  field_simp

theorem matrix_linear_eq_lem_1600 : IsArtinGaloisExistsPred510 := by
  intro X b₁ b₂ n s d Θ 𝒟 ζ x S 𝒯 R hX h₁ h₂ h0
  refine ⟨{
    dl := rename .inr R.dl
    W := (minpoly (mvpolyPolyDef_380 s) Θ).map (rename .inr).toRingHom
    el := fun φ => (R.el φ).map (rename .inr).toRingHom
    mp := fun φ => (minpoly (mvpolyPolyDef_380 s) (Polynomial.aeval Θ (R.el φ))).map (rename .inr).toRingHom
    inv := fun φ => (!φ.1, φ.2)
    fr := polynomialRingsDef_274
    root := 𝒯.root
    par := 𝒯.par
    rk := fun β => (Finset.univ.filter fun i => β.1 i ≠ none).card
    pos := 𝒯.pos
    P := fun β => rename .inr (𝒯.P β)
    u := fun β => artinGaloisDef_1288 β 0
    u' := fun β => artinGaloisDef_1288 β 1
    absDef_232 := fun β => artinGaloisDef_1288 β 2
    monic := ⟨(minpoly.monic (integralClosure.isIntegral _)).map _,
      fun _ => (minpoly.monic (integralClosure.isIntegral _)).map _⟩
    finrank_le_lem_280 := fun β => (Finset.card_le_univ _).trans (Fintype.card_fin s).le
    nat_deg_prop_of_poly_coeff_lem_2 := by simp [𝒯.abelian_heights_eq_zero_lem_208]
    step := fun β hβ => ?_ }, ⟨matrix_linear_prop_of_mvpoly_poly_lem_364 hX h₂ R.small.1, matrix_linear_prop_of_mvpoly_poly_lem_480 hX h₂ R.small.2.2.1,
      fun φ => ⟨matrix_linear_prop_of_mvpoly_poly_lem_480 hX h₂ (R.small.2.2.2 φ).1, matrix_linear_prop_of_mvpoly_poly_lem_480 hX h₂ (R.small.2.2.2 φ).2⟩,
      fun β => matrix_linear_prop_of_mvpoly_poly_lem_364 hX h₁ (𝒯.lin_indep_det_exists_of_matrix_lem β).2⟩, ?_, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  · obtain ⟨e0, e1, -⟩ := 𝒯.edge β hβ
    refine ⟨Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨𝒯.pos β, by simpa using e0, by simp [e1]⟩),
      fun i hi => by rw [polynomialRingsDef_274, polynomialRingsDef_274, e1, Function.update_of_ne hi]⟩
    rcases eq_or_ne i (𝒯.pos β) with rfl | h
    · simpa using e0
    · simpa [e1, h] using hi
  · intro A _ T ϑ v a1 a2 a3
    simp only [mvpoly_poly_eq_lem_834, polynomial_rings_eq_of_mvpoly_poly_lem_1222, Polynomial.derivative_map, pderiv_rename Sum.inr_injective] at a1 a2 a3 ⊢
    obtain ⟨c1, c2, -⟩ := R.spec A T ϑ v a1 a2 a3
    obtain ⟨Γ, hΓ, hT, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_mem_lem_552 R a1 a2 a3
    obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ := matrix_linear_prop_of_prod_lem 𝒯 h0 hΓ hT core_arithmetic_eq_lem_15176
    exact ⟨c1, fun φ => ⟨core_arithmetic_le_lem_4728 φ, c2 φ⟩, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, fun β hβ => core_arithmetic_le_lem_3792 β hβ _ rfl fun _ => rfl⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
