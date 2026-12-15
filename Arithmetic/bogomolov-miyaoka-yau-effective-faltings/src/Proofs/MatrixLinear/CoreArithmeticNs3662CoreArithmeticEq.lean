import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical TensorProduct

namespace MatrixLinearNs1098

variable {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F]
  [Algebra k' F'] [Algebra F F']

private noncomputable def core_arithmetic_eq_lem_1936
    (h : ∀ P : Place k F, ∃! P' : Place k' F', P'.R.comap (algebraMap F F') = P.R)
    (P : Place k F) : Place k' F' :=
  (h P).exists.choose

variable (h : ∀ P : Place k F, ∃! P' : Place k' F', P'.R.comap (algebraMap F F') = P.R)

private theorem matrix_linear_eq_lem_7364 (P : Place k F) :
    (core_arithmetic_eq_lem_1936 h P).R.comap (algebraMap F F') = P.R :=
  (h P).exists.choose_spec

private theorem matrix_linear_eq_lem_12444 {P : Place k F} {P' : Place k' F'}
    (hP : P'.R.comap (algebraMap F F') = P.R) : P' = core_arithmetic_eq_lem_1936 h P :=
  (h P).unique hP (matrix_linear_eq_lem_7364 h P)

private theorem inj_eq_lem_194 [MatrixLinearNs232 k F] : Function.Injective (core_arithmetic_eq_lem_1936 h) := by
  intro P Q hPQ
  apply Place.matrix_linear_eq_lem_12806
  rw [← matrix_linear_eq_lem_7364 h P, ← matrix_linear_eq_lem_7364 h Q, hPQ]

private noncomputable def matrixLinearDef_1388 (E : SchemesCurvesNs8 k F) : SchemesCurvesNs8 k' F' :=
  E.mapDomain (core_arithmetic_eq_lem_1936 h)

private theorem matrix_linear_eq_lem_11558 [MatrixLinearNs232 k F] (E : SchemesCurvesNs8 k F) (P : Place k F) :
    matrixLinearDef_1388 h E (core_arithmetic_eq_lem_1936 h P) = E P :=
  Finsupp.mapDomain_apply_of_injective (inj_eq_lem_194 h) E P

private theorem matrix_linear_eq_zero_lem_1012 (E : SchemesCurvesNs8 k F) {P' : Place k' F'}
    (hP' : ∀ P : Place k F, P'.R.comap (algebraMap F F') ≠ P.R) : matrixLinearDef_1388 h E P' = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨P, rfl⟩
  exact hP' P (matrix_linear_eq_lem_7364 h P)

private theorem matrix_linear_eq_lem_5112 [MatrixLinearNs232 k F] (E : SchemesCurvesNs8 k F) (E' : SchemesCurvesNs8 k' F')
    (h1 : ∀ (P : Place k F) (P' : Place k' F'), P'.R.comap (algebraMap F F') = P.R → E' P' = E P)
    (h2 : ∀ P' : Place k' F', (∀ P : Place k F, P'.R.comap (algebraMap F F') ≠ P.R) →
      E' P' = 0) :
    E' = matrixLinearDef_1388 h E := by
  ext P'
  by_cases hex : ∃ P : Place k F, P'.R.comap (algebraMap F F') = P.R
  · obtain ⟨P, hP⟩ := hex
    rw [h1 P P' hP, matrix_linear_eq_lem_12444 h hP, matrix_linear_eq_lem_11558]
  · simp only [not_exists] at hex
    rw [h2 P' hex, matrix_linear_eq_zero_lem_1012 h E hex]

private theorem matrix_linear_eq_lem_9686 (E : SchemesCurvesNs8 k F) : (matrixLinearDef_1388 h E).deg_ne_lem = E.deg_ne_lem := by
  unfold matrixLinearDef_1388 SchemesCurvesNs8.deg_ne_lem
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

private theorem matrix_linear_eq_lem_11144 (E : SchemesCurvesNs8 k F) (P : Place k F) (n : ℤ) :
    matrixLinearDef_1388 h (E + Finsupp.single P n) = matrixLinearDef_1388 h E + Finsupp.single (core_arithmetic_eq_lem_1936 h P) n := by
  unfold matrixLinearDef_1388
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]

private theorem polynomial_rings_eq_lem_1690 (P : Place k F) (n : ℤ) :
    SchemesCurvesNs8.deg_ne_lem (Finsupp.single P n : SchemesCurvesNs8 k F) = n := by
  unfold SchemesCurvesNs8.deg_ne_lem
  exact Finsupp.sum_single_index rfl

private theorem witt_subspace_le_lem_98 {D : SchemesCurvesNs8 k F} (hD : 0 ≤ D) : 0 ≤ D.deg_ne_lem :=
  Finsupp.sum_nonneg fun P _ => hD P

variable [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
  [MatrixLinearNs232 k F] [MatrixLinearNs232 k' F']

private theorem artin_galois_eq_lem_9006 (hPl : IsArtinGaloisExistsPred152) (hR : ArtinGaloisStruct296) (hc : IsArtinGaloisPropPred114 k F k' F')
    {P : Place k F} {P' : Place k' F'} (hP : P'.R.comap (algebraMap F F') = P.R) (f : F) :
    P'.nat_deg_exists_lem (algebraMap F F' f) = P.nat_deg_exists_lem f := by
  rcases (hPl k F k' F' ‹_› ‹_› hc).1 P' with ⟨Q, hQ, h_step_hyp_30152⟩ | hreg
  · have hQP : Q = P := Place.matrix_linear_eq_lem_12806 (hQ.symm.trans hP)
    subst hQP
    exact h_step_hyp_30152 f
  · exfalso
    apply P.ne_top
    rw [eq_top_iff]
    intro a _
    rw [← hP, ValuationSubring.mem_comap]
    exact (hR k' F' P' _).2 (hreg a)

private theorem matrix_linear_iff_lem_64 (hPl : IsArtinGaloisExistsPred152) (hR : ArtinGaloisStruct296) (hc : IsArtinGaloisPropPred114 k F k' F')
    {P : Place k F} {P' : Place k' F'} (hP : P'.R.comap (algebraMap F F') = P.R) (n : ℤ)
    (f : F) : P'.suppSumProdDef n (algebraMap F F' f) ↔ P.suppSumProdDef n f := by
  unfold Place.suppSumProdDef
  rw [artin_galois_eq_lem_9006 hPl hR hc hP f, map_eq_zero_iff _ (algebraMap F F').injective]

private theorem matrix_linear_prop_lem_714 (hPl : IsArtinGaloisExistsPred152) (hc : IsArtinGaloisPropPred114 k F k' F')
    {P' : Place k' F'} (hP' : ∀ P : Place k F, P'.R.comap (algebraMap F F') ≠ P.R) (f : F) :
    P'.suppSumProdDef 0 (algebraMap F F' f) := by
  rcases (hPl k F k' F' ‹_› ‹_› hc).1 P' with ⟨Q, hQ, _⟩ | hreg
  · exact absurd hQ (hP' Q)
  · exact hreg f

private theorem core_arithmetic_iff_lem_952 (hPl : IsArtinGaloisExistsPred152) (hR : ArtinGaloisStruct296) (hc : IsArtinGaloisPropPred114 k F k' F')
    (hI : ArtinGaloisStruct230) (E : SchemesCurvesNs8 k F) (f : F) :
    algebraMap F F' f ∈ matrixDef_200 k' (matrixLinearDef_1388 h E) ↔ f ∈ matrixDef_200 k E := by
  rw [hI k' F', hI k F]
  constructor
  · intro hf P
    have hP := hf (core_arithmetic_eq_lem_1936 h P)
    rwa [matrix_linear_eq_lem_11558, matrix_linear_iff_lem_64 hPl hR hc (matrix_linear_eq_lem_7364 h P)] at hP
  · intro hf P'
    by_cases hex : ∃ P : Place k F, P'.R.comap (algebraMap F F') = P.R
    · obtain ⟨P, hP⟩ := hex
      rw [matrix_linear_eq_lem_12444 h hP, matrix_linear_eq_lem_11558,
        matrix_linear_iff_lem_64 hPl hR hc (matrix_linear_eq_lem_7364 h P)]
      exact hf P
    · simp only [not_exists] at hex
      rw [matrix_linear_eq_zero_lem_1012 h E hex, neg_zero]
      exact matrix_linear_prop_lem_714 hPl hc hex f


private theorem finrank_le_lem_58 (hPl : IsArtinGaloisExistsPred152) (hR : ArtinGaloisStruct296) (hc : IsArtinGaloisPropPred114 k F k' F')
    (hI : ArtinGaloisStruct230) (cardDef_78 : ArtinGaloisStruct182) (E : SchemesCurvesNs8 k F) :
    Module.finrank k (matrixDef_200 k E) ≤ Module.finrank k' (matrixDef_200 k' (matrixLinearDef_1388 h E)) := by
  have := cardDef_78 k F E
  have := cardDef_78 k' F' (matrixLinearDef_1388 h E)
  let φ : k' ⊗[k] F →ₐ[k'] F' :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k' F') (IsScalarTower.toAlgHom k F F')
  have hφ : Function.Injective φ := by
    have heq : ∀ x, φ x = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
        (IsScalarTower.toAlgHom k F F') x := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a b => simp [φ]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro x y hxy
    apply hc.2
    rw [← heq, ← heq, hxy]
  let ψ : k' ⊗[k] matrixDef_200 k E →ₗ[k'] F' := φ.toLinearMap ∘ₗ (matrixDef_200 k E).subtype.baseChange k'
  have hψ : Function.Injective ψ := by
    apply hφ.comp
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hrange : ∀ x, ψ x ∈ matrixDef_200 k' (matrixLinearDef_1388 h E) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have hb : algebraMap F F' b ∈ matrixDef_200 k' (matrixLinearDef_1388 h E) :=
        (core_arithmetic_iff_lem_952 h hPl hR hc hI E b).2 b.2
      have hab := (matrixDef_200 k' (matrixLinearDef_1388 h E)).smul_mem a hb
      simpa [ψ, φ, Algebra.smul_def] using hab
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.codRestrict (matrixDef_200 k' (matrixLinearDef_1388 h E)) ψ hrange)
    (fun x y hxy => hψ (congrArg Subtype.val hxy))
  rwa [Module.finrank_baseChange] at hle

private theorem finrank_le_lem_170 (hPl : IsArtinGaloisExistsPred152) (hR : ArtinGaloisStruct296)
    (hc : IsArtinGaloisPropPred114 k F k' F') (hI : ArtinGaloisStruct230) (cardDef_78 : ArtinGaloisStruct182) (hS : FinrankStruct48) (E : SchemesCurvesNs8 k F)
    (P : Place k F) :
    (Module.finrank k (matrixDef_200 k (E + Finsupp.single P 1)) : ℤ) - Module.finrank k (matrixDef_200 k E) ≤
      (Module.finrank k' (matrixDef_200 k' (matrixLinearDef_1388 h (E + Finsupp.single P 1))) : ℤ) -
        Module.finrank k' (matrixDef_200 k' (matrixLinearDef_1388 h E)) := by
  have := cardDef_78 k F (E + Finsupp.single P 1)
  have := cardDef_78 k' F' (matrixLinearDef_1388 h (E + Finsupp.single P 1))
  have hle : E ≤ E + Finsupp.single P 1 :=
    le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have hle' : matrixLinearDef_1388 h E ≤ matrixLinearDef_1388 h (E + Finsupp.single P 1) := by
    rw [matrix_linear_eq_lem_11144]
    exact le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have core_arithmetic_exists_lem_630 := hS k F E _ hle
  rw [add_sub_cancel_left, polynomial_rings_eq_lem_1690] at core_arithmetic_exists_lem_630
  have h_finrank_submodule_eq_hyp_2 := Submodule.finrank_mono (artin_galois_le_lem_3462 hI hle')
  by_cases hlt : matrixDef_200 k E < matrixDef_200 k (E + Finsupp.single P 1)
  · obtain ⟨f, hf, hfE⟩ := SetLike.exists_of_lt hlt
    have hlt' : matrixDef_200 k' (matrixLinearDef_1388 h E) < matrixDef_200 k' (matrixLinearDef_1388 h (E + Finsupp.single P 1)) :=
      SetLike.lt_iff_le_and_exists.2 ⟨artin_galois_le_lem_3462 hI hle', algebraMap F F' f,
        (core_arithmetic_iff_lem_952 h hPl hR hc hI _ f).2 hf,
        fun hf' => hfE ((core_arithmetic_iff_lem_952 h hPl hR hc hI _ f).1 hf')⟩
    have := Submodule.finrank_lt_finrank_of_lt hlt'
    omega
  · have heq : matrixDef_200 k E = matrixDef_200 k (E + Finsupp.single P 1) :=
      eq_of_le_of_not_lt (artin_galois_le_lem_3462 hI hle) hlt
    rw [← heq]
    omega

private theorem artin_galois_le_of_finrank_lem_4 (hPl : IsArtinGaloisExistsPred152) (hR : ArtinGaloisStruct296) (hc : IsArtinGaloisPropPred114 k F k' F')
    (hD : IsArtinGaloisExistsPred584) (hK : ArtinGaloisStruct500) (hO : ArtinGaloisStruct190) (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412)
    (hP : ArtinGaloisStruct334)
    (hE : IsLinearRecurrenceLtPred6) (hX : SumStruct90) (IsPolyCoeffNatDegLePred6 : ArtinGaloisStruct278) :
    genus k F ≤ genus k' F' := by
  have h := (hPl k F k' F' ‹_› ‹_› hc).2
  obtain ⟨x, hxt, -⟩ := (‹MatrixLinearNs232 k F›).prime_spectrum_abs_mem_lem
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c hx =>
    hxt (by rw [hx]; exact isAlgebraic_algebraMap c)
  obtain ⟨D, h_coeff_ne_zero_hyp_14⟩ := hE k F x hxc
  obtain ⟨D', hD'⟩ := (hD k F k' F' ‹_› ‹_› hc).1 D
  let Φ : Frame k F := ⟨x, D, h_coeff_ne_zero_hyp_14⟩
  let Φ' : Frame k' F' := ⟨algebraMap F F' x, D', by rw [hD', h_coeff_ne_zero_hyp_14, map_one]⟩
  have hK1 : ∀ P : Place k F, Φ'.K (core_arithmetic_eq_lem_1936 h P) = Φ.K P := by
    intro P
    obtain ⟨z, hz⟩ := hP k F P
    have hz' : (core_arithmetic_eq_lem_1936 h P).nat_deg_exists_lem (algebraMap F F' z) = 1 := by
      rw [artin_galois_eq_lem_9006 hPl hR hc (matrix_linear_eq_lem_7364 h P)]
      exact hz
    rw [hK k' F' Φ' _ _ hz', hK k F Φ P z hz]
    change -((core_arithmetic_eq_lem_1936 h P).nat_deg_exists_lem (D' (algebraMap F F' z))) = -(P.nat_deg_exists_lem (D z))
    rw [hD', artin_galois_eq_lem_9006 hPl hR hc (matrix_linear_eq_lem_7364 h P)]
  have hK2 : ∀ P' : Place k' F', (∀ P : Place k F, P'.R.comap (algebraMap F F') ≠ P.R) →
      0 ≤ Φ'.K P' := by
    intro P' hP'
    obtain ⟨t, ht⟩ := hP k' F' P'
    have htc : ∀ c : k', t ≠ algebraMap k' F' c := by
      intro c htc
      by_cases hc0 : c = 0
      · rw [htc, hc0, map_zero, Place.artin_galois_eq_zero_lem_4] at ht
        exact absurd ht (by norm_num)
      · rw [htc, hC k' F' P' c hc0] at ht
        exact absurd ht (by norm_num)
    obtain ⟨PolynomialRingsNs280, h_step_hyp_24056⟩ := hE k' F' t htc
    have hx1 : D' t * PolynomialRingsNs280 (algebraMap F F' x) = 1 := by
      have h1 := congrArg (fun δ : Derivation k' F' F' => δ (algebraMap F F' x))
        (hO k' F' PolynomialRingsNs280 D' t h_step_hyp_24056)
      simp only [Derivation.smul_apply, smul_eq_mul] at h1
      rw [← h1]
      exact Φ'.hD
    have hreg : PolynomialRingsNs280 (algebraMap F F' x) ∈ P'.R := by
      have hX' := (hX k' F' P' t (PolynomialRingsNs280.restrictScalars ℤ) 0 ht (by intro c; simp)).1
      have core_arithmetic_eq_lem_7230 := hX'.2 (by simp [h_step_hyp_24056])
      exact core_arithmetic_eq_lem_7230 _ ((hR k' F' P' _).2 (matrix_linear_prop_lem_714 hPl hc hP' x))
    have coeff_ne_zero_of_val_lem : PolynomialRingsNs280 (algebraMap F F' x) ≠ 0 := right_ne_zero_of_mul_eq_one hx1
    have h_step_hyp_30152 := hM k' F' P' _ _ (left_ne_zero_of_mul_eq_one hx1) coeff_ne_zero_of_val_lem
    rw [hx1, Place.artin_galois_eq_zero_lem_10 P' hM] at h_step_hyp_30152
    rcases (hR k' F' P' _).1 hreg with h0 | h0
    · exact absurd h0 coeff_ne_zero_of_val_lem
    rw [hK k' F' Φ' P' t ht]
    change 0 ≤ -P'.nat_deg_exists_lem (D' t)
    omega
  have hdiff : 0 ≤ Φ'.K - matrixLinearDef_1388 h Φ.K := by
    intro P'
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, sub_nonneg]
    by_cases hex : ∃ P : Place k F, P'.R.comap (algebraMap F F') = P.R
    · obtain ⟨P, hP⟩ := hex
      rw [matrix_linear_eq_lem_12444 h hP, matrix_linear_eq_lem_11558, hK1]
    · simp only [not_exists] at hex
      rw [matrix_linear_eq_zero_lem_1012 h _ hex]
      exact hK2 P' hex
  have h_step_hyp_26510 := witt_subspace_le_lem_98 hdiff
  rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, matrix_linear_eq_lem_9686, IsPolyCoeffNatDegLePred6 k F Φ, IsPolyCoeffNatDegLePred6 k' F' Φ'] at h_step_hyp_26510
  omega

end MatrixLinearNs1098

open MatrixLinearNs1098 in
theorem matrix_linear_eq_lem_5872 : IsArtinGaloisExistsPred584 → ArtinGaloisStruct500 → ArtinGaloisStruct190 → ArtinGaloisStruct296 → ArtinGaloisStruct316 → ArtinGaloisStruct216 → ArtinGaloisStruct412 → ArtinGaloisStruct334 → ArtinGaloisStruct298 → ArtinGaloisStruct294 → SuppStruct2 → ArtinGaloisStruct274 → SumStruct90 → ArtinGaloisStruct354 → IsArtinGaloisEqPred1210 := by
  intro hD hK hO hR hM _ hC hP _ convexMeasureDef_844 _ _ hX _ hPl hI cardDef_78 _ IsPolyCoeffNatDegLePred6 h_le_hyp_1704 hS hE k F k' F'
    _ _ _ _ _ _ _ _ _ _ _ hF hF' hc E E' h1 h2
  have h := (hPl k F k' F' hF hF' hc).2
  rw [matrix_linear_eq_lem_5112 h E E' h1 h2]
  have hg := artin_galois_le_of_finrank_lem_4 hPl hR hc hD hK hO hM hC hP hE hX IsPolyCoeffNatDegLePred6
  have : Nonempty (Place k F) := (convexMeasureDef_844 k F).nonempty
  obtain ⟨P₀⟩ := this
  have mvpoly_poly_ideal_exists_lem_42 : ∀ n : ℕ,
      (Module.finrank k' (matrixDef_200 k' (matrixLinearDef_1388 h E)) : ℤ) - Module.finrank k (matrixDef_200 k E) ≤
        (Module.finrank k' (matrixDef_200 k' (matrixLinearDef_1388 h (E + Finsupp.single P₀ (n : ℤ)))) : ℤ) -
          Module.finrank k (matrixDef_200 k (E + Finsupp.single P₀ (n : ℤ))) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, Finsupp.single_zero, add_zero]
    | succ n ih =>
      have hsplit : E + Finsupp.single P₀ ((n + 1 : ℕ) : ℤ) =
          (E + Finsupp.single P₀ (n : ℤ)) + Finsupp.single P₀ 1 := by
        rw [add_assoc, ← Finsupp.single_add]
        push_cast
        rfl
      have core_arithmetic_exists_lem_630 := finrank_le_lem_170 h hPl hR hc hI cardDef_78 hS
        (E + Finsupp.single P₀ (n : ℤ)) P₀
      rw [hsplit]
      omega
  set n : ℕ := 2 * genus k F + 2 * genus k' F' + E.deg_ne_lem.natAbs with hn
  set B := E + Finsupp.single P₀ (n : ℤ) with hB
  have h_eq_hyp_3906 : B.deg_ne_lem = E.deg_ne_lem + n := by rw [hB, SchemesCurvesNs8.witt_subspace_le_lem_1044, polynomial_rings_eq_lem_1690]
  have h_eq_hyp_6426 : 2 * (genus k F : ℤ) - 2 < B.deg_ne_lem := by omega
  have h_not_hyp_6 : 2 * (genus k' F' : ℤ) - 2 < (matrixLinearDef_1388 h B).deg_ne_lem := by
    rw [matrix_linear_eq_lem_9686]
    omega
  have hB1 := h_le_hyp_1704 k F B h_eq_hyp_6426
  have val_fld_2436 := h_le_hyp_1704 k' F' (matrixLinearDef_1388 h B) h_not_hyp_6
  rw [matrix_linear_eq_lem_9686] at val_fld_2436
  have h_step_hyp_4904 := finrank_le_lem_58 h hPl hR hc hI cardDef_78 E
  have h_le_hyp_810 := mvpoly_poly_ideal_exists_lem_42 n
  rw [← hB] at h_le_hyp_810
  omega

end Arithmetic2.CoreArithmeticNs3662
