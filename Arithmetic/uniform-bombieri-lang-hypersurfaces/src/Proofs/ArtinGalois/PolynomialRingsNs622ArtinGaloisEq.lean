import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14
import Proofs.ArtinGalois.ArtinGaloisNs140MatrixLinearEq
import Proofs.SchemesCurves.PolynomialRingsNs622SchemesCurvesMem
import Proofs.PolynomialRings.PolynomialRingsNs622MvpolyPolyEq
import Proofs.PolynomialRings.PolynomialRingsNs622CardExistsLog

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting

namespace Arithmetic2.WittSubspaceNs904.PolynomialRingsNs622

open ArtinGaloisNs140

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_eq_zero_lem_488 {p : ℕ} (m : ℕ) (τ : Fin p → K) : power_2 k m τ 0 = 0 :=
  zero_smul _ _

theorem artin_galois_eq_lem_6162 {p : ℕ} (m : ℕ) (τ : Fin p → K) (a b : K) :
    a • power_2 k m τ b = power_2 k m τ (a * b) :=
  smul_smul _ _ _

theorem artin_galois_prop_lem_170 (Y : ArtinGaloisNs80 k K) {F : Type} [Field F] [Algebra k F] (T : Finset F)
    (y : Fin (Y.M + 1) → F) : (artinGaloisDef_776 Y).IsPolynomialRingsPropPred14 T y :=
  fun _ _ j => j.elim0

theorem artin_galois_eq_lem_3014 (Y : ArtinGaloisNs80 k K) {F : Type} [Field F] [Algebra k F] {y : Fin (Y.M + 1) → F}
    (hy : IsArtinGaloisPropPred76 Y y) {c : F} (hc : c ≠ 0) : IsArtinGaloisPropPred76 Y fun i => c * y i := by
  refine ⟨fun h => hy.1 (funext fun i => ?_), fun G e hG h_ne_zero_hyp_1812 => ?_⟩
  · have := congrFun h i
    simpa [hc] using this
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_186 hG, hy.2 G e hG h_ne_zero_hyp_1812, mul_zero]

theorem artin_galois_prop_of_inj_lem_8 {V : PolynomialRingsNs1224 k} (Y : ArtinGaloisNs80 k V.SchemesCurvesStruct8)
    (ι : Fin (Y.M + 1) → Fin (V.M + 1))
    (hx : ∀ j, (Y.x j : V.MvpolyPolyStruct28) = V.artinGaloisDef_50 (ι j) / V.artinGaloisDef_50 (ι 0)) (hc : V.artinGaloisDef_50 (ι 0) ≠ 0)
    (hsurj : ∀ i, X i ∉ V.ideal → ∃ j, ι j = i) {F : Type} [Field F] [Algebra k F]
    {y : Fin (V.M + 1) → F} (hy : V.IsWittSubspacePropPred52 y) : IsArtinGaloisPropPred76 Y (y ∘ ι) := by
  refine ⟨fun h0 => ?_, fun H e hH h_step_hyp_45232 => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
    have h_step_hyp_38152 : X i ∉ V.ideal := fun h_step_hyp_38152 => hi (by simpa using hy.2 _ h_step_hyp_38152)
    obtain ⟨j, rfl⟩ := hsurj i h_step_hyp_38152
    exact hi (congrFun h0 j)
  · rw [← aeval_rename]
    exact hy.2 _ ((artin_galois_iff_of_mvpoly_poly_lem_74 V Y ι hx hc hH).1 h_step_hyp_45232)

theorem mvpoly_poly_exists_lem_20 (hFI : MvpolyPolyStruct278) [CharZero k] (hk : (⊤ : IntermediateField ℚ k).FG)
    (Y : ArtinGaloisNs80 k K) (Δ : PolynomialRingsNs1372 Y) {n m : ℕ} (hn : 0 < n) (matrix_linear_mem_lem_1702 : HasTrdeg k K n)
    (ω : Fin (n + 1) → PluriForm k K n m) (hind : IndependentRatios k n m ω)
    (hreg : ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Δ.LinearRecurrenceNs O (ω i)) :
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {r : Fin (Y.M + 1) → F | r 0 = 1 ∧ IsArtinGaloisPropPred76 Y r ∧ aeval r G ≠ 0 ∧ Δ.IsPolynomialRingsPropPred14 T r}.Finite := by
  classical
  obtain ⟨s, hs⟩ := matrix_linear_mem_lem_1702
  obtain ⟨h_step_hyp_2520, g, hg, h_le_hyp_10964⟩ := hind
  obtain ⟨f₀, hf₀⟩ := schemes_curves_eq_lem_1704 hs m (ω 0)
  have h_ne_zero_hyp_516 : f₀ ≠ 0 := by
    rintro rfl
    exact h_step_hyp_2520 (hf₀.trans (artin_galois_eq_zero_lem_488 _ _))
  let f : Fin (n + 1) → K := Fin.cons f₀ fun i => g i * f₀
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i, ω i = power_2 k m s (f i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hf₀
    · rw [h_le_hyp_10964, hf₀, artin_galois_eq_lem_6162]
      rfl
  have h_step_hyp_26934 : Δ.IsFinPlaceEqZeroPred m s f := by
    refine ⟨hn, ?_, fun i O hO => (deriv_coeff_nat_deg_le_lem_6 i) ▸ hreg i O hO⟩
    have h : (fun i => power_2 k m s (f i)) = ω := funext fun i => (deriv_coeff_nat_deg_le_lem_6 i).symm
    rw [h]
    exact ⟨h_step_hyp_2520, g, hg, h_le_hyp_10964⟩
  obtain ⟨Q, P, hQ, hP⟩ := card_exists_of_log_height_lem Y f
  have h_eq_hyp_4996 : ∀ i, (P i).totalDegree ≤ Finset.univ.sup fun i => (P i).totalDegree :=
    fun i => Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)
  choose q h_le_hyp_5456 hqv using fun i => mvpoly_poly_eq_lem_1520 (P i) (h_eq_hyp_4996 i)
  have hq : ∀ i, (q i).IsHomogeneous (Finset.univ.sup fun i => (P i).totalDegree) ∧
      aeval Y.x (q i) = aeval Y.x Q * f i := fun i =>
    ⟨h_le_hyp_5456 i, by rw [hqv i _ Y.x Y.x_zero, ← hP i, mul_comm]⟩
  obtain ⟨G, mvpolyPolyDef_250, h_step_hyp_59874, h_ne_zero_hyp_1812, hfin⟩ := hFI k K Y Δ n m _ s f q (aeval Y.x Q) hk h_step_hyp_26934 hQ hq
  have hP0 : aeval Y.x (P 0) ≠ 0 := by
    rw [← hP 0]
    exact mul_ne_zero h_ne_zero_hyp_516 hQ
  have hgx : (fun i => aeval Y.x (P i.succ) / aeval Y.x (P 0)) = g := by
    funext i
    rw [← hP, ← hP]
    change g i * f₀ * aeval Y.x Q / (f₀ * aeval Y.x Q) = g i
    field_simp
  choose R h_step_hyp_34384 h_step_hyp_55674 using fun j : Fin (Y.M + 1) => mvpoly_poly_sum_exists_lem_16 hg ⟨s, hs⟩ (Y.x j)
  let D := Finset.univ.sup fun j => (Finset.range ((R j).natDegree + 1)).sup
    fun l => ((R j).coeff l).totalDegree
  have h_prod_le_hyp_10 : ∀ j l, ((R j).coeff l).totalDegree ≤ D := by
    intro j l
    by_cases hl : l ≤ (R j).natDegree
    · exact le_trans (Finset.le_sup (f := fun l => ((R j).coeff l).totalDegree)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
        (Finset.le_sup (f := fun j => (Finset.range ((R j).natDegree + 1)).sup
          fun l => ((R j).coeff l).totalDegree) (Finset.mem_univ j))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hl), totalDegree_zero]
      exact Nat.zero_le _
  choose H hH using fun j l => mvpoly_poly_ne_zero_lem_70 ((R j).coeff l) (h_prod_le_hyp_10 j l) (P 0)
    fun i => P i.succ
  let Rel : Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k := fun j =>
    ∑ l ∈ Finset.range ((R j).natDegree + 1), H j l * X j ^ l
  let W : MvPolynomial (Fin (Y.M + 1)) k := P 0 * ∏ j, H j (R j).natDegree
  have core_arithmetic_eq_lem_21646 : ∀ j (S : Type) [Field S] [Algebra k S] (z : Fin (Y.M + 1) → S), aeval z (P 0) ≠ 0 →
      aeval z (Rel j) = aeval z (P 0) ^ D * (R j).eval₂
        (aeval fun i => aeval z (P i.succ) / aeval z (P 0) :
          MvPolynomial (Fin n) k →ₐ[k] S).toRingHom (z j) := by
    intro j S _ _ z hz
    simp only [Rel, map_sum, map_mul, map_pow, aeval_X, hH j _ S z hz,
      Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [mul_assoc]
  have h_step_hyp_43882 : ∀ j (S : Type) [Field S] [Algebra k S] (z : Fin (Y.M + 1) → S), aeval z (P 0) ≠ 0 →
      aeval z (H j (R j).natDegree) = aeval z (P 0) ^ D *
        aeval (fun i => aeval z (P i.succ) / aeval z (P 0)) (R j).leadingCoeff := by
    intro j S _ _ z hz
    rw [hH j _ S z hz, Polynomial.coeff_natDegree]
  have h_step_hyp_33986 : ∀ j, aeval Y.x (Rel j) = 0 := by
    intro j
    rw [core_arithmetic_eq_lem_21646 j K Y.x hP0, hgx, h_step_hyp_55674 j, mul_zero]
  have hWx : aeval Y.x W ≠ 0 := by
    simp only [W, map_mul, map_prod]
    refine mul_ne_zero hP0 (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    rw [h_step_hyp_43882 j K Y.x hP0, hgx]
    exact mul_ne_zero (pow_ne_zero _ hP0) (h_step_hyp_34384 j)
  obtain ⟨artinGaloisDef_852, h_step_hyp_24238, h_step_hyp_36332⟩ := mvpoly_poly_eq_lem_1520 W le_rfl
  refine ⟨G * artinGaloisDef_852, _, h_step_hyp_59874.mul h_step_hyp_24238, by rw [map_mul, h_step_hyp_36332 _ Y.x Y.x_zero]; exact mul_ne_zero h_ne_zero_hyp_1812 hWx,
    fun F _ _ T hF => ?_⟩
  let Poly : Fin (Y.M + 1) → (Fin n → F) → Polynomial F := fun j v =>
    (R j).map (aeval v : MvPolynomial (Fin n) k →ₐ[k] F).toRingHom
  refine ((hfin F T hF).biUnion fun v _ => abs_eq_zero_of_mvpoly_poly_lem_28 fun j => Poly j v).subset ?_
  rintro r ⟨hr0, hr, h_le_hyp_12014, h_finrank_hyp⟩
  rw [map_mul, h_step_hyp_36332 _ r hr0] at h_le_hyp_12014
  have h_eq_hyp_702 := right_ne_zero_of_mul h_le_hyp_12014
  simp only [W, map_mul, map_prod] at h_eq_hyp_702
  have h_poly_hyp_56 : aeval r (P 0) ≠ 0 := left_ne_zero_of_mul h_eq_hyp_702
  have h_finrank_lt_hyp_32 : ∀ j, aeval r (H j (R j).natDegree) ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h_eq_hyp_702) j (Finset.mem_univ j)
  refine Set.mem_biUnion (x := fun i => aeval r (P i.succ) / aeval r (P 0))
    ⟨r, hr, left_ne_zero_of_mul h_le_hyp_12014, h_finrank_hyp, fun i => ?_⟩ fun j => ⟨?_, ?_⟩
  · rw [hqv 0 _ r hr0, hqv i.succ _ r hr0]
    exact div_mul_cancel₀ _ h_poly_hyp_56
  · intro h0
    have h1 := congrArg (fun p => Polynomial.coeff p (R j).natDegree) h0
    simp only [Poly, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
    apply h_finrank_lt_hyp_32 j
    rw [h_step_hyp_43882 j F r h_poly_hyp_56]
    exact mul_eq_zero_of_right _ h1
  · have h1 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_188 Y hr hr0 (h_step_hyp_33986 j)
    rw [core_arithmetic_eq_lem_21646 j F r h_poly_hyp_56] at h1
    simp only [Poly, Polynomial.eval_map]
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h_poly_hyp_56)

theorem mvpoly_poly_abs_exists_lem_2 (hFI : MvpolyPolyStruct278) [CharZero k] (hk : (⊤ : IntermediateField ℚ k).FG)
    (Y : ArtinGaloisNs80 k K) {n : ℕ} (hn : 0 < n) (hgt : IsSchemesCurvesExistsPred108 k K n) :
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
        {r : Fin (Y.M + 1) → F | r 0 = 1 ∧ IsArtinGaloisPropPred76 Y r ∧ aeval r G ≠ 0}.Finite := by
  obtain ⟨matrix_linear_mem_lem_1702, m, ω, hind, hreg⟩ := hgt
  obtain ⟨G, e, hG, h_ne_zero_hyp_1812, hfin⟩ := mvpoly_poly_exists_lem_20 hFI hk Y (artinGaloisDef_776 Y) hn matrix_linear_mem_lem_1702 ω hind
    fun i O hO => artin_galois_prop_lem_1106 Y O (hreg i O hO)
  exact ⟨G, e, hG, h_ne_zero_hyp_1812, fun F _ _ hF => (hfin F ∅ hF).subset
    fun r hr => ⟨hr.1, hr.2.1, hr.2.2, artin_galois_prop_lem_170 Y ∅ r⟩⟩

end Arithmetic2.WittSubspaceNs904.PolynomialRingsNs622

namespace Arithmetic2.WittSubspaceNs904

open PolynomialRingsNs622 ArtinGaloisNs140

theorem artin_galois_eq_lem_3954 : IsPolynomialRingsEqPred590 := by
  classical
  intro hFI k _ _ V n hn hk hgt
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := abelian_heights_exists_lem_34 V
  have hc0 : V.artinGaloisDef_50 (ι 0) ≠ 0 := (mvpoly_poly_ideal_iff_lem_10 V _).not.2 (hι 0)
  obtain ⟨G, e, hG, h_ne_zero_hyp_1812, hfin⟩ := mvpoly_poly_abs_exists_lem_2 hFI hk Y hn hgt
  have hGX : (G * X 0).IsHomogeneous (e + 1) := hG.mul (isHomogeneous_X _ _)
  refine ⟨rename ι (G * X 0), e + 1, hGX.rename_isHomogeneous, fun hmem => ?_, fun F _ _ hF => ?_⟩
  · have h := (artin_galois_iff_of_mvpoly_poly_lem_74 V Y ι hx hc0 hGX).2 hmem
    rw [map_mul, aeval_X, Y.x_zero, mul_one] at h
    exact h_ne_zero_hyp_1812 h
  let φ : Projectivization F (Fin (V.M + 1) → F) → Fin (Y.M + 1) → F :=
    fun x j => (x.rep (ι 0))⁻¹ * x.rep (ι j)
  have coeff_ne_zero_of_val_lem : ∀ x : Projectivization F (Fin (V.M + 1) → F),
      aeval x.rep (rename ι (G * X 0)) ≠ 0 → x.rep (ι 0) ≠ 0 ∧ aeval (x.rep ∘ ι) G ≠ 0 := by
    intro x h
    rw [aeval_rename, map_mul, aeval_X] at h
    exact ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩
  refine Set.Finite.of_finite_image (f := φ) ((hfin F hF).subset ?_) ?_
  · rintro _ ⟨x, ⟨hxV, h_step_hyp_56972⟩, rfl⟩
    obtain ⟨hy0, h_mem_hyp_4320⟩ := coeff_ne_zero_of_val_lem x h_step_hyp_56972
    refine ⟨inv_mul_cancel₀ hy0, artin_galois_eq_lem_3014 Y (artin_galois_prop_of_inj_lem_8 Y ι hx hc0 hsurj hxV)
      (inv_ne_zero hy0), ?_⟩
    change aeval (fun i => (x.rep (ι 0))⁻¹ * (x.rep ∘ ι) i) G ≠ 0
    rw [matrix_linear_eq_of_mvpoly_poly_lem_186 hG]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hy0)) h_mem_hyp_4320
  · rintro x ⟨hxV, h_step_hyp_56972⟩ x' ⟨h_mem_hyp_364, h_step_hyp_36622⟩ hxx'
    have hy0 := (coeff_ne_zero_of_val_lem x h_step_hyp_56972).1
    have h_ne_zero_hyp_98 := (coeff_ne_zero_of_val_lem x' h_step_hyp_36622).1
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x', Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep (ι 0) * (x'.rep (ι 0))⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hi : X i ∈ V.ideal
    · have h1 := hxV.2 _ hi
      have h_eq_hyp_8490 := h_mem_hyp_364.2 _ hi
      rw [aeval_X] at h1 h_eq_hyp_8490
      rw [h1, h_eq_hyp_8490, mul_zero]
    · obtain ⟨j, rfl⟩ := hsurj i hi
      have h := congrFun hxx' j
      simp only [φ] at h
      rw [mul_assoc, ← h, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]

end Arithmetic2.WittSubspaceNs904
