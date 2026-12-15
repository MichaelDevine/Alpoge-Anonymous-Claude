module
public import Proofs.SchemesCurves.PolynomialRingsNs1904MvpolyPolyIdeal

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (hab : a ≤ b) (hp : Bounded2 a p) :
    Bounded2 b p :=
  ⟨hp.1.trans hab, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem matrix_linear_prop_of_mvpoly_poly_lem_434 {σ : Type} (w : σ → ℕ) {b : ℕ} {p : MvPolynomial σ ℤ}
    (hp : Bounded2 b p) (d : ℕ) : Bounded2 b (weightedHomogeneousComponent w d p) := by
  have hsub : (weightedHomogeneousComponent w d p).support ⊆ p.support := by
    intro a ha
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
    rw [mem_support_iff]
    split_ifs at ha
    · exact ha
    · exact absurd rfl ha
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hp.1, le_trans ?_ hp.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent w d p).support, ((weightedHomogeneousComponent w d p).coeff a).natAbs
      = ∑ a ∈ (weightedHomogeneousComponent w d p).support, (p.coeff a).natAbs := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
        rw [coeff_weightedHomogeneousComponent]
        split_ifs at ha ⊢ <;> simp_all
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem ideal_mem_of_mvpoly_poly_lem_78 {σ ι : Type} (w : σ → ℕ) (e : ι → MvPolynomial σ ℤ)
    (he : ∀ i, ∃ n, (e i).IsWeightedHomogeneous w n) {F : MvPolynomial σ ℤ}
    (hF : F ∈ Ideal.span (Set.range e)) (n : ℕ) :
    weightedHomogeneousComponent w n F ∈ Ideal.span (Set.range e) := by
  let _ := weightedGradedAlgebra ℤ w
  have hI : (Ideal.span (Set.range e)).IsHomogeneous (weightedHomogeneousSubmodule ℤ w) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := he i
    exact ⟨m, hm⟩
  have key : (DirectSum.decompose (weightedHomogeneousSubmodule ℤ w) F n : MvPolynomial σ ℤ) =
      weightedHomogeneousComponent w n F := decompose'_apply ℤ w F n
  rw [← key]
  exact hI.mem_iff.1 hF n

private theorem matrix_linear_eq_of_mvpoly_poly_lem_346 {σ : Type} (w : σ → ℕ) (p : MvPolynomial σ ℤ)
    {q : MvPolynomial σ ℤ} {e : ℕ} (hq : q.IsWeightedHomogeneous w e) (n : ℕ) :
    weightedHomogeneousComponent w (n + e) (p * q) = weightedHomogeneousComponent w n p * q := by
  let _ := weightedGradedAlgebra ℤ w
  have key : ∀ (u : MvPolynomial σ ℤ) (m : ℕ),
      (DirectSum.decompose (weightedHomogeneousSubmodule ℤ w) u m : MvPolynomial σ ℤ) =
        weightedHomogeneousComponent w m u := fun u m => decompose'_apply ℤ w u m
  have h := DirectSum.coe_decompose_mul_add_of_right_mem (weightedHomogeneousSubmodule ℤ w) (a := p) (i := n)
    (show q ∈ weightedHomogeneousSubmodule ℤ w e from hq)
  rwa [key, key] at h

theorem matrix_linear_prop_of_mvpoly_poly_lem_238 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : IsWittSubspaceEqPred448 G) {P : PolynomialRingsNs1208 g M}
    {s B : ℕ} (hP : PolynomialRingsNs894 P s) (hsB : s ≤ B) (h_step_hyp_58940 : IsWittSubspaceExistsPred62 g M)
    (f : Fin B → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hf : ∀ j, f j ∈ P.mvpolyPolyIdealDef_2 ∧ Bounded2 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.mvpolyPolyIdealDef e)
    (h_exists_hyp_278 : ∀ F ∈ P.mvpolyPolyIdealDef_2, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f))
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hW : ∀ f, aeval P.wittSubspaceDef_824 (W f) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M f))
    (h_step_hyp_44912 : ∀ f, Bounded2 B (W f)) (D : (Fin g → CoreArithmeticNs3768 g M) → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hD : ∀ E, aeval P.wittSubspaceDef_824 (D E) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (matrixDetDef_70 M E))
    (h_step_hyp_52604 : ∀ E, Bounded2 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hch : ∀ k, ∃ n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ, (∀ σ, n σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) ∧
      aeval P.wittSubspaceDef_824 (ch k) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n))
    (h_step_hyp_27886 : ∀ k, Bounded2 B (ch k))
    (h_step_hyp_24238 : ∀ f, (W f).IsWeightedHomogeneous P.mvpolyPolyIdealDef (abelianHeightsDef_282 g))
    (h_eq_hyp_6942 : ∀ E, (D E).IsWeightedHomogeneous P.mvpolyPolyIdealDef (g + 2))
    (h_step_hyp_61516 : ∀ k, (ch k).IsWeightedHomogeneous P.mvpolyPolyIdealDef (4 ^ g))
    (x : P.WittSubspaceNs16 → ℂ) (hx : ∀ F ∈ P.mvpolyPolyIdealDef_2, aeval x F = 0) {k : Fin r} {fr : Frame g M}
    {E : Fin g → CoreArithmeticNs3768 g M} (coeff_ne_zero_of_val_lem : aeval x (ch k * D E * W fr) ≠ 0) :
    ∃ (k' : Fin r) (fr' : Frame g M) (E' : Fin g → CoreArithmeticNs3768 g M) (IsCoreArithmeticExistsPred526 : schemesCurvesDef_116 P fr' → Fin B)
      (h : MvPolynomial P.WittSubspaceNs16 ℤ), W fr' ∉ P.mvpolyPolyIdealDef_2 ∧ D E' ∉ P.mvpolyPolyIdealDef_2 ∧ aeval x (ch k' * D E' * W fr') ≠ 0 ∧
      Bounded2 (G^[2] B) h ∧ (∃ e, h.IsWeightedHomogeneous P.mvpolyPolyIdealDef e) ∧
      (∀ F ∈ Ideal.span (Set.range f), h * F ∈ Ideal.span (Set.range (f ∘ IsCoreArithmeticExistsPred526))) ∧
      aeval x (h * (Matrix.of fun i j : schemesCurvesDef_116 P fr' => pderiv (j : P.WittSubspaceNs16) (f (IsCoreArithmeticExistsPred526 i))).det) ≠ 0 := by
  obtain ⟨-, -, -, hfin, matrix_linear_mem_lem_1702, -, -, h_integral_hyp_2, -⟩ := h_step_hyp_58940
  obtain ⟨a, m, artin_galois_eq_lem_7100, eqn, Δ, ha, h_mem_hyp_2504, -, h_step_hyp_7502, h_mem_hyp_2074, hdvd, h_eq_hyp_2980, -⟩ :=
    P.schemes_curves_eq_lem_1968 hfin matrix_linear_mem_lem_1702 h_integral_hyp_2 hc W h_step_hyp_24238 hW D h_eq_hyp_6942 hD ch h_step_hyp_61516 hch
  obtain ⟨α, hα⟩ : ∃ α, aeval x (Δ α) ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have hle : P.mvpolyPolyIdealDef_2 ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker (aeval x : MvPolynomial P.WittSubspaceNs16 ℤ →ₐ[ℤ] ℂ) := by
      refine sup_le (fun F hF => RingHom.mem_ker.2 (hx F hF)) ?_
      rw [Ideal.span_le]
      rintro _ ⟨β, rfl⟩
      exact RingHom.mem_ker.2 (core_arithmetic_eq_lem_7230 β)
    have hmem := Ideal.radical_mono hle (h_eq_hyp_2980 k fr E)
    rw [(RingHom.ker_isPrime _).radical] at hmem
    have h0 := RingHom.mem_ker.1 hmem
    rw [map_mul, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact ha (by simpa using h0)
    · exact coeff_ne_zero_of_val_lem h0
  change ∀ α, (Matrix.of fun i j : schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1 =>
    pderiv (j : P.WittSubspaceNs16) (eqn α i)).det ∣ Δ α at h_step_hyp_7502
  obtain ⟨h_step_hyp_53648, h_step_hyp_12852, h_step_hyp_51446⟩ := hdvd α
  have mvpoly_poly_tot_deg_le_lem_206 : aeval x (ch (artin_galois_eq_lem_7100 α).1 * D (artin_galois_eq_lem_7100 α).2.2 * W (artin_galois_eq_lem_7100 α).2.1) ≠ 0 := by
    intro h0
    apply hα
    have := map_dvd (aeval x) h_step_hyp_51446
    rw [map_mul, h0, mul_zero, zero_dvd_iff] at this
    exact this
  have h_matrix_det_eq_zero_hyp : aeval x (Matrix.of fun i j : schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1 =>
      pderiv (j : P.WittSubspaceNs16) (eqn α i)).det ≠ 0 := by
    intro h0
    apply hα
    have := map_dvd (aeval x) (h_step_hyp_7502 α)
    rw [h0, zero_dvd_iff] at this
    exact this
  choose polynomial_rings_eq_lem_3548 hai using fun i : schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1 => h_exists_hyp_278 (eqn α i) (h_mem_hyp_2504 α i)
  set A := ∑ i, polynomial_rings_eq_lem_3548 i with h_step_hyp_60346
  set K : MvPolynomial P.WittSubspaceNs16 ℤ := ((B ! ^ A : ℕ) : MvPolynomial P.WittSubspaceNs16 ℤ) with h_step_hyp_26958
  have hKx : aeval x K ≠ 0 := by
    simp only [K, map_natCast]
    exact_mod_cast (pow_pos (Nat.factorial_pos B) A).ne'
  let e : schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1 → MvPolynomial P.WittSubspaceNs16 ℤ := fun i => K * eqn α i
  have he : ∀ i, e i ∈ Ideal.span (Set.range f) := by
    intro i
    have hsplit : B ! ^ A = B ! ^ (A - polynomial_rings_eq_lem_3548 i) * B ! ^ polynomial_rings_eq_lem_3548 i := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))]
    have : (B ! ^ A) • eqn α i ∈ Ideal.span (Set.range f) := by
      rw [hsplit, mul_smul]
      exact nsmul_mem (hai i) _
    simpa only [e, K, nsmul_eq_mul] using this
  have hfI : Ideal.span (Set.range f) ≤ P.mvpolyPolyIdealDef_2 := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact (hf j).1
  have h_submodule_mem_hyp_64 : ∀ F ∈ Ideal.span (Set.range f), K * Δ α * F ∈ Ideal.span (Set.range e) := by
    intro F hF
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h_mem_hyp_2074 α F (hfI hF))
    refine Ideal.mem_span_range_iff_exists_fun.2 ⟨c, ?_⟩
    rw [mul_assoc, ← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e]
    ring
  have hpd : ∀ (j : P.WittSubspaceNs16) (p : MvPolynomial P.WittSubspaceNs16 ℤ), pderiv j (K * p) = K * pderiv j p := by
    intro j p
    simp [K, Derivation.leibniz]
  have h_det_ne_zero_hyp_54 : (Matrix.of fun i j : schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1 => pderiv (j : P.WittSubspaceNs16) (e i)).det =
      K ^ card (schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1) *
        (Matrix.of fun i j : schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1 => pderiv (j : P.WittSubspaceNs16) (eqn α i)).det := by
    have : (Matrix.of fun i j : schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1 => pderiv (j : P.WittSubspaceNs16) (e i)) =
        Matrix.of fun i j => (fun _ => K) i *
          (Matrix.of fun i j : schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1 => pderiv (j : P.WittSubspaceNs16) (eqn α i)) i j := by
      ext i j
      simp only [Matrix.of_apply, e, hpd]
    rw [this, Matrix.det_mul_column, Finset.prod_const, Finset.card_univ]
  have h_step_hyp_260 : IsMvpolyPolyPropPred138 (Ideal.span (Set.range f)) (schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1) e (K * Δ α) x := by
    refine ⟨he, h_submodule_mem_hyp_64, ?_⟩
    rw [h_det_ne_zero_hyp_54, map_mul, map_mul, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero hKx hα) (mul_ne_zero (pow_ne_zero _ hKx) h_matrix_det_eq_zero_hyp)
  have h_step_hyp_22222 : card P.WittSubspaceNs16 ≤ B := by
    obtain ⟨τ, _, y, hy, sumDef_588⟩ := hP.sized
    have := sumDef_588.2.1
    rw [Fintype.card_sum] at this
    omega
  have hgB : card P.WittSubspaceNs16 + B ≤ G B := by
    have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 B
    nlinarith
  obtain ⟨IsCoreArithmeticExistsPred526, h, h_step_hyp_32836, -, h_step_hyp_16282, h_step_hyp_42060⟩ := hT.2.1.2.2.2.2.2.2.2.2 (card P.WittSubspaceNs16 + B) P.WittSubspaceNs16 (Fin B) f
    (schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1) x (by simp) (fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hf j).2.1)
    (fun j => hx _ (hf j).1) ⟨e, K * Δ α, h_step_hyp_260⟩
  have h_eq_hyp_6446 : Bounded2 (G^[2] B) h := witt_subspace_prop_of_mvpoly_poly_lem_190 (hG.1 hgB) h_step_hyp_32836
  rw [map_mul] at h_step_hyp_42060
  have hhx : aeval x h ≠ 0 := left_ne_zero_of_mul h_step_hyp_42060
  have hdx := right_ne_zero_of_mul h_step_hyp_42060
  obtain ⟨d, hd⟩ : ∃ d, aeval x (weightedHomogeneousComponent P.mvpolyPolyIdealDef d h) ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    apply hhx
    rw [← sum_weightedHomogeneousComponent P.mvpolyPolyIdealDef h, finsum_eq_sum _ (weightedHomogeneousComponent_finsupp h),
      map_sum]
    exact Finset.sum_eq_zero fun d _ => core_arithmetic_eq_lem_7230 d
  have hfh : ∀ i, ∃ n, ((f ∘ IsCoreArithmeticExistsPred526) i).IsWeightedHomogeneous P.mvpolyPolyIdealDef n := fun i => (hf (IsCoreArithmeticExistsPred526 i)).2.2
  refine ⟨(artin_galois_eq_lem_7100 α).1, (artin_galois_eq_lem_7100 α).2.1, (artin_galois_eq_lem_7100 α).2.2, IsCoreArithmeticExistsPred526, weightedHomogeneousComponent P.mvpolyPolyIdealDef d h, h_step_hyp_53648, h_step_hyp_12852,
    mvpoly_poly_tot_deg_le_lem_206, matrix_linear_prop_of_mvpoly_poly_lem_434 _ h_eq_hyp_6446 d,
    ⟨d, weightedHomogeneousComponent_isWeightedHomogeneous d h⟩, ?_, ?_⟩
  · intro F hF
    have hsum := sum_weightedHomogeneousComponent P.mvpolyPolyIdealDef F
    rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp F)] at hsum
    rw [← hsum, Finset.mul_sum]
    refine Ideal.sum_mem _ fun n _ => ?_
    have hFn := ideal_mem_of_mvpoly_poly_lem_78 P.mvpolyPolyIdealDef f (fun j => (hf j).2.2) hF n
    have hmem := ideal_mem_of_mvpoly_poly_lem_78 P.mvpolyPolyIdealDef (f ∘ IsCoreArithmeticExistsPred526) hfh (h_step_hyp_16282 _ hFn) (d + n)
    rwa [matrix_linear_eq_of_mvpoly_poly_lem_346 P.mvpolyPolyIdealDef h
      (weightedHomogeneousComponent_isWeightedHomogeneous n F) d] at hmem
  · rw [map_mul]
    exact mul_ne_zero hd hdx

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
