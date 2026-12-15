module
public import Proofs.ArtinGalois.ArtinGaloisNs2802CoreArithmetic646
public import Proofs.WittSubspace.WittSubspaceNs418WittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2802
open NumberField MvPolynomial Module AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace WittSubspaceNs54

theorem polynomial_rings_eq_lem_4206 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := dif_pos hx

theorem witt_subspace_eq_of_mvpoly_poly_lem_314 {R L σ : Type} [CommSemiring R] [CommSemiring L] [Algebra R L] {f f' : σ → L}
    (h : ∀ i, f i = f' i) (q : MvPolynomial σ R) : aeval f q = aeval f' q := by
  rw [funext h]

theorem artin_galois_eq_zero_lem_6 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem _)]
  exact map_zero z.φ

theorem tensor_liouville_eq_zero_lem_2 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z (one_mem _)]
  exact map_one z.φ

theorem artin_galois_mem_lem_24 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (mul_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, ← map_mul]
  rfl

theorem artin_galois_mem_lem_22 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (add_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, ← map_add]
  rfl

theorem sum_mem_lem_4 {K F ι : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, x i ∈ z.A) : z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, artin_galois_eq_zero_lem_6 z]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, x j ∈ z.A := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, artin_galois_mem_lem_22 z (hx i (Finset.mem_insert_self i s)) (sum_mem hs),
      ih hs]

theorem mvpoly_poly_mem_lem_304 {K F σ : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (x : σ → K) (hx : ∀ i, x i ∈ z.A)
    (μ : MvPolynomial σ ℤ) : aeval x μ ∈ z.A ∧ z.val (aeval x μ) = aeval (fun i => z.val (x i)) μ := by
  let xa : σ → z.A := fun i => ⟨x i, hx i⟩
  have h : aeval x μ = (aeval xa μ : z.A) :=
    (MvPolynomial.comp_aeval_apply (f := xa) (z.A.subtype : z.A →+* K).toIntAlgHom μ).symm
  have hm : aeval x μ ∈ z.A := h ▸ (aeval xa μ).2
  refine ⟨hm, ?_⟩
  rw [polynomial_rings_eq_lem_4206 z hm]
  have h2 : (⟨aeval x μ, hm⟩ : z.A) = aeval xa μ := Subtype.ext h
  rw [h2]
  refine (MvPolynomial.comp_aeval_apply (f := xa) z.φ.toIntAlgHom μ).trans ?_
  exact witt_subspace_eq_of_mvpoly_poly_lem_314 (fun i => (polynomial_rings_eq_lem_4206 z (hx i)).symm) μ

theorem poly_mem_lem_34 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x : K} (hx : x ∈ z.A)
    (μ : Polynomial ℤ) : Polynomial.aeval x μ ∈ z.A ∧ z.val (Polynomial.aeval x μ) = Polynomial.aeval (z.val x) μ := by
  let xa : z.A := ⟨x, hx⟩
  have h : Polynomial.aeval x μ = (Polynomial.aeval xa μ : z.A) :=
    Polynomial.aeval_algHom_apply (z.A.subtype : z.A →+* K).toIntAlgHom xa μ
  have hm : Polynomial.aeval x μ ∈ z.A := h ▸ (Polynomial.aeval xa μ).2
  refine ⟨hm, ?_⟩
  rw [polynomial_rings_eq_lem_4206 z hm, polynomial_rings_eq_lem_4206 z hx]
  have h2 : (⟨Polynomial.aeval x μ, hm⟩ : z.A) = Polynomial.aeval xa μ := Subtype.ext h
  rw [h2]
  exact (Polynomial.aeval_algHom_apply z.φ.toIntAlgHom xa μ).symm

theorem mvpoly_poly_exists_lem_72 {C σ : Type} [Field C] [CharZero C] (K : IntermediateField ℚ C) (v : σ → K) (μ : MvPolynomial σ ℤ) :
    ((aeval v μ : K) : C) = aeval (fun i => (v i : C)) μ :=
  MvPolynomial.comp_aeval_apply (f := v) (K.val : K →+* C).toIntAlgHom μ

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1264 {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (x : Fin (r + 1) → L) :
    aeval x (GeneratedCotangent.specialise θ q) =
      aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) q := by
  refine (MvPolynomial.comp_aeval_apply
    (f := fun o : Option (Fin (r + 1)) => o.elim (C θ) (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k))
    (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L).toRingHom.toIntAlgHom q).trans ?_
  refine witt_subspace_eq_of_mvpoly_poly_lem_314 (fun o => ?_) q
  cases o with
  | none => exact aeval_C x θ
  | some l => exact aeval_X x l

theorem witt_subspace_le_lem_1300 {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) {q₀ q₁ : κ}
    (hq : q₀ ≠ q₁) : max 1 (f (t q₀)) ^ g * max 1 (f (t q₁)) ^ g ≤ IsSumProdLtPred f g t := by
  classical
  have h := Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun q => max 1 (f (t q)) ^ g)
    (Finset.subset_univ {q₀, q₁}) (fun i _ => by positivity) (fun i _ _ => one_le_pow₀ (le_max_left _ _))
  rwa [Finset.prod_pair hq] at h

theorem supp_sum_prod_le_lem {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) : 0 ≤ IsSumProdLtPred f g t :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem coeff_nat_deg_exists_lem_2 {F σ : Type} [Field F] (f : AbsoluteValue F ℝ) {g : ℕ} (m : σ →₀ ℕ)
    (hm : ∑ i ∈ m.support, m i ≤ g) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, f (x i) ≤ T) :
    f (∏ i ∈ m.support, x i ^ m i) ≤ T ^ g := by
  rw [map_prod]
  calc ∏ i ∈ m.support, f (x i ^ m i) ≤ ∏ i ∈ m.support, T ^ m i :=
        Finset.prod_le_prod₀ (fun i _ => apply_nonneg f _) fun i _ => by
          rw [map_pow]; exact pow_le_pow_left₀ (apply_nonneg f _) (hx i) _
    _ = T ^ ∑ i ∈ m.support, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ T ^ g := pow_le_pow_right₀ hT hm

theorem witt_subspace_le_of_mvpoly_poly_lem_30 {F σ : Type} [Field F] [NumberField F] (v : InfinitePlace F) {g : ℕ}
    (q : MvPolynomial σ ℤ) (hq : Bounded2 g q) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, v (x i) ≤ T) :
    v (aeval x q) ≤ 2 ^ g * T ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  calc v (∑ m ∈ q.support, algebraMap ℤ F (q.coeff m) * ∏ i ∈ m.support, x i ^ m i)
        ≤ ∑ m ∈ q.support, v (algebraMap ℤ F (q.coeff m) * ∏ i ∈ m.support, x i ^ m i) :=
          AbsoluteValue.sum_le v.1 _ _
    _ ≤ ∑ m ∈ q.support, ((q.coeff m).natAbs : ℝ) * T ^ g := Finset.sum_le_sum fun m hm => by
        rw [map_mul]
        refine mul_le_mul (le_of_eq ?_) (coeff_nat_deg_exists_lem_2 v.1 m ((le_totalDegree hm).trans hq.1) x hT hx)
          (apply_nonneg v _) (by positivity)
        rw [eq_intCast, InfinitePlace.map_intCast, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    _ = (∑ m ∈ q.support, ((q.coeff m).natAbs : ℝ)) * T ^ g := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 ^ g * T ^ g := mul_le_mul_of_nonneg_right (by exact_mod_cast hq.2) (by positivity)

theorem witt_subspace_le_of_mvpoly_poly_lem_70 {F σ : Type} [Field F] [NumberField F] (w : FinitePlace F) {g : ℕ}
    (q : MvPolynomial σ ℤ) (hq : Bounded2 g q) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, w (x i) ≤ T) :
    w (aeval x q) ≤ T ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine WittSubspaceNs418.sum_le_of_fin_place_lem_8 w _ _ (by positivity) fun m hm => ?_
  rw [map_mul]
  calc w (algebraMap ℤ F (q.coeff m)) * w (∏ i ∈ m.support, x i ^ m i) ≤ 1 * T ^ g :=
        mul_le_mul (WittSubspaceNs418.witt_subspace_le_of_fin_place_lem_64 w isIntegral_algebraMap)
          (coeff_nat_deg_exists_lem_2 w.1 m ((le_totalDegree hm).trans hq.1) x hT hx) (apply_nonneg w _) zero_le_one
    _ = T ^ g := one_mul _

end WittSubspaceNs54

open WittSubspaceNs54

variable (S : MatrixLinearNs708) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

theorem witt_subspace_mem_lem_104 {F : Type} [Field F] (z : CoreArithmeticNs62 (gen (mvpolyPolyAbsDef θ lam y)) F)
    (hx : ∀ b, combinatorics_graph_eq_of_finrank_lem (mvpolyPolyAbsDef θ lam y) b ∈ z.A) (j : Fin N) (l : Fin (S.r + 1)) : core_arithmetic_nonempty_lem S θ lam y j l ∈ z.A := by
  by_cases h0 : y (j, l) = 0
  · have h : core_arithmetic_nonempty_lem S θ lam y j l = 0 := Subtype.ext h0
    rw [h]
    exact zero_mem _
  · have h := hx (Fintype.equivFin _ (some (.inr (j, l)))).succ
    convert h using 1
    apply Subtype.ext
    simp [combinatorics_graph_eq_of_finrank_lem, cardDef_42, artinGaloisDef_62, mvpolyPolyAbsDef, core_arithmetic_nonempty_lem, h0]

theorem mvpoly_poly_ne_zero_lem_134 (g : ℕ) (hS : S.PolynomialRingsNs1340 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (val_fld_4140 : ∀ i, Exceptional g fun _ : Unit => lam i) {F : Type} [Field F] (z : CoreArithmeticNs62 (gen (mvpolyPolyAbsDef θ lam y)) F)
    (h_step_hyp_13372 : artinGaloisDef_64 S θ lam y hθ ∈ z.A) (h_le_hyp_1944 : ∀ ia, artinGaloisDef_268 S θ lam y ia ∈ z.A)
    (q : Option (Fin p × Fin S.ω.g)) :
    ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded2 g μ ∧ aeval (fun _ => artinGaloisDef_1500 S θ lam y hθ z q) μ = 0 := by
  obtain ⟨_, hD, -⟩ := hS
  rcases q with _ | ia
  · obtain ⟨μ, hμ0, hμg, hμ⟩ := hD.2.1
    refine ⟨μ, hμ0, hμg, ?_⟩
    have hc : aeval (fun _ : Unit => artinGaloisDef_64 S θ lam y hθ) μ = 0 := by
      apply Subtype.val_injective
      rw [mvpoly_poly_exists_lem_72 (gen (mvpolyPolyAbsDef θ lam y))]
      have h := MvPolynomial.comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k C).toIntAlgHom μ
      rw [hμ, map_zero] at h
      exact h.symm
    show aeval (fun _ => z.val (artinGaloisDef_64 S θ lam y hθ)) μ = 0
    rw [← (mvpoly_poly_mem_lem_304 z _ (fun _ => h_step_hyp_13372) μ).2, hc, artin_galois_eq_zero_lem_6]
  · obtain ⟨μ, hμ0, hμg, hμ⟩ := val_fld_4140 ia
    refine ⟨μ, hμ0, hμg, ?_⟩
    have hc : aeval (fun _ : Unit => artinGaloisDef_268 S θ lam y ia) μ = 0 := by
      apply Subtype.val_injective
      rw [mvpoly_poly_exists_lem_72 (gen (mvpolyPolyAbsDef θ lam y))]
      have h := MvPolynomial.comp_aeval_apply (f := fun _ : Unit => lam ia) (algebraMap S.E C).toIntAlgHom μ
      rw [hμ, map_zero] at h
      exact h.symm
    show aeval (fun _ => z.val (artinGaloisDef_268 S θ lam y ia)) μ = 0
    rw [← (mvpoly_poly_mem_lem_304 z _ (fun _ => h_le_hyp_1944 ia) μ).2, hc, artin_galois_eq_zero_lem_6]

theorem witt_subspace_ne_zero_lem_36 (g : ℕ) (hS : S.PolynomialRingsNs1340 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (o : Fin N → Fin (S.r + 1)) (hy : ∀ j, S.ω.IsAbelianHeightsEqZeroPred8 (o j) (fun l => y (j, l))) {F : Type} [Field F]
    [NumberField F] (z : CoreArithmeticNs62 (gen (mvpolyPolyAbsDef θ lam y)) F) (h_step_hyp_13372 : artinGaloisDef_64 S θ lam y hθ ∈ z.A)
    (hx : ∀ b, combinatorics_graph_eq_of_finrank_lem (mvpolyPolyAbsDef θ lam y) b ∈ z.A) (j : Fin N) (b : Fin (S.r + 1))
    (hb : z.val (core_arithmetic_nonempty_lem S θ lam y j b) ≠ 0) (l : Fin (S.r + 1)) (hl : l ∈ S.ω.Λ b) :
    z.val (core_arithmetic_nonempty_lem S θ lam y j l) ≠ 0 := by
  obtain ⟨_, hD, -⟩ := hS
  have hρ := hD.2.2.2.2.2.2.1
  have hxA : ∀ l, core_arithmetic_nonempty_lem S θ lam y j l ∈ z.A := witt_subspace_mem_lem_104 S θ lam y z hx j
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  let pb : PowerBasis ℚ S.k := (IntermediateField.adjoin.powerBasis hint).map
    ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.aeval (z.val (artinGaloisDef_64 S θ lam y hθ)) (minpoly ℚ pb.gen) = 0 := by
    change Polynomial.aeval (z.val (artinGaloisDef_64 S θ lam y hθ)) (minpoly ℚ θ) = 0
    obtain ⟨d, hd, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ θ)
    have h_poly_hyp_76 : Polynomial.aeval θ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ)) = 0 :=
      IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ θ)
    have matrix_linear_eq_lem_12664 : Polynomial.aeval (artinGaloisDef_64 S θ lam y hθ)
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ)) = 0 := by
      apply Subtype.val_injective
      have h1 := Polynomial.aeval_algHom_apply ((gen (mvpolyPolyAbsDef θ lam y)).val : gen (mvpolyPolyAbsDef θ lam y) →+* C).toIntAlgHom
        (artinGaloisDef_64 S θ lam y hθ) (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))
      have h2 := Polynomial.aeval_algHom_apply (algebraMap S.k C).toIntAlgHom θ
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))
      rw [h_poly_hyp_76, map_zero] at h2
      exact h1.symm.trans h2
    have hQz := (poly_mem_lem_34 z h_step_hyp_13372
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))).2
    rw [matrix_linear_eq_lem_12664, artin_galois_eq_zero_lem_6] at hQz
    have h3 := hQz.symm
    rw [← Polynomial.aeval_map_algebraMap ℚ, hQ, ← algebraMap_smul ℚ d (minpoly ℚ θ), map_smul] at h3
    exact (smul_eq_zero.mp h3).resolve_left (by simpa using nonZeroDivisors.ne_zero hd)
  letI : Algebra S.k F := (pb.lift _ witt_subspace_prop_of_mvpoly_poly_lem_138).toRingHom.toAlgebra
  have hσ : algebraMap S.k F θ = z.val (artinGaloisDef_64 S θ lam y hθ) := pb.lift_gen _ witt_subspace_prop_of_mvpoly_poly_lem_138
  have witt_subspace_eq_zero_lem_174 : ∀ i, aeval (fun l => z.val (core_arithmetic_nonempty_lem S θ lam y j l)) (S.ρ i) = 0 := by
    intro i
    obtain ⟨q, -, hq⟩ := hρ i
    have core_arithmetic_eq_lem_15176 := mvpoly_poly_mem_lem_304 z (fun o : Option (Fin (S.r + 1)) => o.elim (artinGaloisDef_64 S θ lam y hθ) (core_arithmetic_nonempty_lem S θ lam y j))
      (by rintro (_ | l); exacts [h_step_hyp_13372, hxA l]) q
    have h0 : aeval (fun o : Option (Fin (S.r + 1)) => o.elim (artinGaloisDef_64 S θ lam y hθ) (core_arithmetic_nonempty_lem S θ lam y j)) q = 0 := by
      apply Subtype.val_injective
      rw [mvpoly_poly_exists_lem_72 (gen (mvpolyPolyAbsDef θ lam y))]
      have h := (hy j).2.2 i
      rw [← hq, polynomial_rings_eq_of_mvpoly_poly_lem_1264] at h
      refine (witt_subspace_eq_of_mvpoly_poly_lem_314 (fun o => ?_) q).trans h
      cases o <;> rfl
    rw [← hq, polynomial_rings_eq_of_mvpoly_poly_lem_1264, hσ]
    refine (witt_subspace_eq_of_mvpoly_poly_lem_314 (fun o => ?_) q).trans (core_arithmetic_eq_lem_15176.2.symm.trans (by rw [h0, artin_galois_eq_zero_lem_6]))
    cases o <;> rfl
  have core_arithmetic_prop_lem_2620 : Interior S.ω.Λ (fun l => z.val (core_arithmetic_nonempty_lem S θ lam y j l)) := by
    refine ⟨o j, (hy j).1, ?_⟩
    have h1 : core_arithmetic_nonempty_lem S θ lam y j (o j) = 1 := Subtype.ext (hy j).2.1
    simp only [h1, tensor_liouville_eq_zero_lem_2]
    exact one_ne_zero
  exact S.ω.unit F _ witt_subspace_eq_zero_lem_174 core_arithmetic_prop_lem_2620 b hb l hl

private theorem witt_subspace_prop_lem_758 (g : ℕ) (hS : S.PolynomialRingsNs1340 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    {F : Type} [Field F] (z : CoreArithmeticNs62 (gen (mvpolyPolyAbsDef θ lam y)) F)
    (hA : ∀ t ∈ mvpolyPolyCoeffDef S θ lam y hθ n deriv_sum_eq_of_coeff_lem, t ∈ z.A) (hx : ∀ b, combinatorics_graph_eq_of_finrank_lem (mvpolyPolyAbsDef θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (core_arithmetic_nonempty_lem S θ lam y j b) ≠ 0) (i : Fin p) (l : Fin (S.r + 1)) :
    ∃ qs : Fin S.ω.g → MvPolynomial (Option (Fin (S.r + 1))) ℤ, (∀ a, Bounded2 g (qs a)) ∧
      z.val (artinGaloisDef_940 S θ lam y hθ j b i l) = ∑ a, artinGaloisDef_1500 S θ lam y hθ z (some (i, a)) *
        aeval (fun o : Option (Fin (S.r + 1)) => o.elim (artinGaloisDef_1500 S θ lam y hθ z none)
          fun m => z.val (core_arithmetic_nonempty_lem S θ lam y j m) / z.val (core_arithmetic_nonempty_lem S θ lam y j b)) (qs a) := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  have hc : ∀ a, ∃ q, Bounded2 g q ∧ GeneratedCotangent.specialise θ q = S.ω.c a b l :=
    fun a => hD.2.2.2.2.2.2.2 a b l
  choose qs hqs using hc
  refine ⟨qs, fun a => (hqs a).1, ?_⟩
  have hxA : ∀ m, core_arithmetic_nonempty_lem S θ lam y j m ∈ z.A := witt_subspace_mem_lem_104 S θ lam y z hx j
  have h_step_hyp_36432 : ∀ m, coreArithmeticDef_646 S θ lam y j b m 0 ∈ z.A := fun m => hA _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (j, b, m, 0))))))))
  have h_step_hyp_61688 : artinGaloisDef_64 S θ lam y hθ ∈ z.A := hA _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
  have h_step_hyp_25724 : ∀ ia, artinGaloisDef_268 S θ lam y ia ∈ z.A := fun ia => hA _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ia))))
  have hpb : core_arithmetic_nonempty_lem S θ lam y j b ≠ 0 := fun h => hb (by rw [h, artin_galois_eq_zero_lem_6])
  have h_step_hyp_62560 : ∀ m, coreArithmeticDef_646 S θ lam y j b m 0 = core_arithmetic_nonempty_lem S θ lam y j m / core_arithmetic_nonempty_lem S θ lam y j b := fun m => by
    simp [coreArithmeticDef_646]
  have h_step_hyp_62280 : ∀ m, z.val (coreArithmeticDef_646 S θ lam y j b m 0) =
      z.val (core_arithmetic_nonempty_lem S θ lam y j m) / z.val (core_arithmetic_nonempty_lem S θ lam y j b) := by
    intro m
    refine eq_div_of_mul_eq hb ?_
    rw [← artin_galois_mem_lem_24 z (h_step_hyp_36432 m) (hxA b), h_step_hyp_62560, div_mul_cancel₀ _ hpb]
  let ex : Option (Fin (S.r + 1)) → gen (mvpolyPolyAbsDef θ lam y) :=
    fun o => o.elim (artinGaloisDef_64 S θ lam y hθ) fun m => coreArithmeticDef_646 S θ lam y j b m 0
  have h_mem_hyp_2836 : ∀ o, ex o ∈ z.A := by
    rintro (_ | m)
    exacts [h_step_hyp_61688, h_step_hyp_36432 m]
  have coreArithmeticDef_2274 : artinGaloisDef_940 S θ lam y hθ j b i l = ∑ a, artinGaloisDef_268 S θ lam y (i, a) * aeval ex (qs a) := by
    apply Subtype.val_injective
    show ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l) = _
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, mvpoly_poly_exists_lem_72 (gen (mvpolyPolyAbsDef θ lam y))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← (hqs a).2, polynomial_rings_eq_of_mvpoly_poly_lem_1264]
    refine congrArg₂ (· * ·) rfl (witt_subspace_eq_of_mvpoly_poly_lem_314 (fun o => ?_) _)
    cases o with
    | none => rfl
    | some m => simp [ex, coreArithmeticDef_646, core_arithmetic_nonempty_lem]
  rw [coreArithmeticDef_2274, sum_mem_lem_4 z _ _ fun a _ => mul_mem (h_step_hyp_25724 _) (mvpoly_poly_mem_lem_304 z ex h_mem_hyp_2836 _).1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [artin_galois_mem_lem_24 z (h_step_hyp_25724 _) (mvpoly_poly_mem_lem_304 z ex h_mem_hyp_2836 _).1, (mvpoly_poly_mem_lem_304 z ex h_mem_hyp_2836 _).2]
  refine congrArg₂ (· * ·) rfl (witt_subspace_eq_of_mvpoly_poly_lem_314 (fun o => ?_) _)
  cases o with
  | none => rfl
  | some m => exact h_step_hyp_62280 m

theorem witt_subspace_prop_lem_336 (g : ℕ) (hS : S.PolynomialRingsNs1340 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 (gen (mvpolyPolyAbsDef θ lam y)) F)
    (hA : ∀ t ∈ mvpolyPolyCoeffDef S θ lam y hθ n deriv_sum_eq_of_coeff_lem, t ∈ z.A) (hx : ∀ b, combinatorics_graph_eq_of_finrank_lem (mvpolyPolyAbsDef θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (core_arithmetic_nonempty_lem S θ lam y j b) ≠ 0) (v : InfinitePlace F)
    (log_height_finrank_le_lem_62 : ∀ l, v (z.val (core_arithmetic_nonempty_lem S θ lam y j l) / z.val (core_arithmetic_nonempty_lem S θ lam y j b)) ≤ 1) (i : Fin p)
    (l : Fin (S.r + 1)) :
    v (z.val (artinGaloisDef_940 S θ lam y hθ j b i l)) ≤
      S.ω.g * 2 ^ g * IsSumProdLtPred (fun x => v x) g (artinGaloisDef_1500 S θ lam y hθ z) := by
  obtain ⟨qs, hqs, heq⟩ := witt_subspace_prop_lem_758 S θ lam y g hS hθ n deriv_sum_eq_of_coeff_lem z hA hx j b hb i l
  have hg : g ≠ 0 := by
    obtain ⟨_, hD, -⟩ := hS
    have := hD.2.2.2.1
    omega
  rw [heq]
  have hT : 1 ≤ max 1 (v (artinGaloisDef_1500 S θ lam y hθ z none)) := le_max_left _ _
  refine (AbsoluteValue.sum_le v.1 _ _).trans ((Finset.sum_le_sum
    (g := fun _ => 2 ^ g * IsSumProdLtPred (fun x => v x) g (artinGaloisDef_1500 S θ lam y hθ z)) fun a _ => ?_).trans (le_of_eq ?_))
  · rw [map_mul]
    refine (mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hg))
      (witt_subspace_le_of_mvpoly_poly_lem_30 v (qs a) (hqs a) _ hT ?_) (apply_nonneg v _) (by positivity)).trans ?_
    · rintro (_ | m)
      · exact le_max_right _ _
      · exact (log_height_finrank_le_lem_62 m).trans hT
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (witt_subspace_le_lem_1300 (fun x => v x) g _ (Option.some_ne_none _))
        (by positivity)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem witt_subspace_prop_lem_74 (g : ℕ) (hS : S.PolynomialRingsNs1340 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 (gen (mvpolyPolyAbsDef θ lam y)) F)
    (hA : ∀ t ∈ mvpolyPolyCoeffDef S θ lam y hθ n deriv_sum_eq_of_coeff_lem, t ∈ z.A) (hx : ∀ b, combinatorics_graph_eq_of_finrank_lem (mvpolyPolyAbsDef θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (core_arithmetic_nonempty_lem S θ lam y j b) ≠ 0) (w : FinitePlace F)
    (log_height_finrank_le_lem_62 : ∀ l, w (z.val (core_arithmetic_nonempty_lem S θ lam y j l) / z.val (core_arithmetic_nonempty_lem S θ lam y j b)) ≤ 1) (i : Fin p)
    (l : Fin (S.r + 1)) :
    w (z.val (artinGaloisDef_940 S θ lam y hθ j b i l)) ≤ IsSumProdLtPred (fun x => w x) g (artinGaloisDef_1500 S θ lam y hθ z) := by
  obtain ⟨qs, hqs, heq⟩ := witt_subspace_prop_lem_758 S θ lam y g hS hθ n deriv_sum_eq_of_coeff_lem z hA hx j b hb i l
  have hg : g ≠ 0 := by
    obtain ⟨_, hD, -⟩ := hS
    have := hD.2.2.2.1
    omega
  rw [heq]
  have hT : 1 ≤ max 1 (w (artinGaloisDef_1500 S θ lam y hθ z none)) := le_max_left _ _
  refine WittSubspaceNs418.sum_le_of_fin_place_lem_8 w _ _ (supp_sum_prod_le_lem _ g _) fun a _ => ?_
  rw [map_mul]
  refine (mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hg))
    (witt_subspace_le_of_mvpoly_poly_lem_70 w (qs a) (hqs a) _ hT ?_) (apply_nonneg w _) (by positivity)).trans
    (witt_subspace_le_lem_1300 (fun x => w x) g _ (Option.some_ne_none _))
  rintro (_ | m)
  · exact le_max_right _ _
  · exact (log_height_finrank_le_lem_62 m).trans hT

end Corollaries.LogCotangent.ArtinGaloisNs2802
