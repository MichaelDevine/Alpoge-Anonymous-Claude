module
public import Proofs.ArtinGalois.LogCotangentArtinGaloisLe
public import Proofs.MatrixLinear.LogCotangentPolynomialRingsEqPart2
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace ArtinGaloisNs2386
open MvPolynomial PolynomialRingsNs1216
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}

theorem matrix_linear_prop_lem_1436 (G : ω.PolynomialRingsNs1508) (hρ : Homogeneous2 ρ) {E K L : Type} [Field E] [Field K] [Field L]
    [Algebra k E] [Algebra k K] [Algebra k L] [Algebra E K] [Algebra E L] [IsScalarTower k E L] {P : G.CoreArithmeticNs62 K}
    {p : G.CoreArithmeticNs62 E} (h : P.Specialises E p) : P.Specialises E (G.map hρ (IsScalarTower.toAlgHom k E L) p) := by
  intro q e hq h0
  have hm := G.polynomial_rings_eq_lem_3870 hρ (IsScalarTower.toAlgHom k E L) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p)
  obtain ⟨u, -, hrep⟩ := hm.artin_galois_ne_zero_lem_280 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (G.map hρ (IsScalarTower.toAlgHom k E L) p))
  rw [hrep, MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E L) (p.1.rep l)) q = algebraMap E L (aeval p.1.rep q) :=
    MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (Algebra.ofId E L) _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

theorem mvpoly_poly_eq_lem_1906 {E T : Type} [Field E] [Algebra k E] [CommRing T] [Algebra k T] [Algebra E T]
    [IsScalarTower k E T] (c : Fin (r + 1) → E) (t : Fin (r + 1) → T)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim (fun m => C (c m)) X) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim (fun m => algebraMap E T (c m)) t) p := by
  have := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim (fun m => C (c m)) X) p
  have h_eq_hyp_9734 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim (fun m => C (c m)) X l)) = Sum.elim (fun m => algebraMap E T (c m)) t := by
    funext s
    cases s <;> simp
  rw [h_eq_hyp_9734, AlgHom.restrictScalars_apply] at this
  exact this.symm

theorem artin_galois_ne_zero_lem_766 {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, matrix_eq_zero_lem_168⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J matrix_eq_zero_lem_168 => h J matrix_eq_zero_lem_168)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  rw [AlgHom.comp_apply, Ne, map_eq_zero_iff ψ ψ.toRingHom.injective, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  exact haJ

theorem artin_galois_ne_zero_of_mvpoly_poly_lem_4 {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {V : ω.CoreArithmeticNs62 L}
    {y y' : Fin (r + 1) → L} (hy : V.ConvexMeasureNs74 y) (hy' : V.ConvexMeasureNs74 y') {Q : MvPolynomial (Fin (r + 1)) E} {e : ℕ}
    (hQ : Q.IsHomogeneous e) (h : aeval y Q ≠ 0) : aeval y' Q ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ := hy.artin_galois_ne_zero_lem_280 hy'
  rw [MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hQ]
  exact mul_ne_zero (pow_ne_zero _ hu) h

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {E K : Type} [Field E] [Field K] [Algebra E K] (O : ValuationSubring K)
    (hE : ∀ c, algebraMap E K c ∈ O) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ O) (p : MvPolynomial (Fin (r + 1)) E) :
    aeval y p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hE a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy l)

end ArtinGaloisNs2386

open MvPolynomial PolynomialRingsNs1216

theorem artin_galois_eq_lem_1004 : ArtinGaloisNs2386 := by
  intro k _ _ r ι ρ hρ ω G E K _ _ _ _ _ _ _ o ξ P hξ hP hgen
  classical
  obtain ⟨d, L, _, _, _, _, W, combinatoricsGraphDef_180, polynomial_rings_eq_lem_2716, h_cont_hyp_88, h_exp_norm_hyp, h_tot_deg_le_hyp_12, hmax⟩ := ArtinGaloisNs2386.mvpoly_poly_eq_zero_lem_108 G hρ E
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := MatrixLinearNs2620.InjStruct32 k E K L
  let Z : G.CoreArithmeticNs62 K₂ := G.map hρ (i.restrictScalars k) P - G.map hρ (i'.restrictScalars k) W
  obtain ⟨h_eq_hyp_7248, z, hz, h_step_hyp_12868⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ Z
  let K₀ := IntermediateField.adjoin E (Set.range z)
  let ζ : Fin (r + 1) → K₀ := fun l => ⟨z l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  have h_step_hyp_47580 : ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 ζ := ⟨hz.1, Subtype.ext hz.2.1, fun i => Subtype.val_injective
    ((MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (K₀.val.restrictScalars k) ζ (ρ i)).symm.trans (hz.2.2 i))⟩
  have h_step_hyp_17998 : IntermediateField.adjoin E (Set.range ζ) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, h_eq_hyp_7248, ζ, h_step_hyp_47580, h_step_hyp_17998, ?_⟩
  intro q hq
  obtain ⟨coeff_sum_mem_lem_80, h_le_hyp_5456, h_step_hyp_61622⟩ := mvpoly_poly_eq_lem_2184 q h_eq_hyp_7248 q.totalDegree le_rfl
  set Q : MvPolynomial (Fin (r + 1)) E := X h_eq_hyp_7248 * coeff_sum_mem_lem_80 with h_step_hyp_55996
  have hQ : Q.IsHomogeneous (1 + q.totalDegree) := (isHomogeneous_X E h_eq_hyp_7248).mul h_le_hyp_5456
  have h_step_hyp_9322 : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y h_eq_hyp_7248 = 1 → aeval y Q = aeval y q := by
    intro R _ _ y hy
    rw [h_step_hyp_55996, map_mul, aeval_X, hy, one_mul, h_step_hyp_61622 R y hy]
  have h_ne_zero_hyp_604 : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y h_eq_hyp_7248 = 0 → aeval y Q = 0 := by
    intro R _ _ y hy
    rw [h_step_hyp_55996, map_mul, aeval_X, hy, zero_mul]
  have hQs : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y h_eq_hyp_7248 ≠ 0 →
      aeval y Q = y h_eq_hyp_7248 ^ (1 + q.totalDegree) * aeval ((y h_eq_hyp_7248)⁻¹ • y) q := by
    intro R _ _ y hy
    rw [← h_step_hyp_9322 _ (by simp [hy]), MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hQ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, one_mul]
  have hQz : aeval z Q ≠ 0 := by
    rw [h_step_hyp_9322 z hz.2.1]
    intro h0
    have h1 : K₀.val (aeval ζ q) = 0 := (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 K₀.val ζ q).symm.trans h0
    exact hq (by simpa using h1)
  have h_step_hyp_848 : W.Specialises E W := fun _ _ _ h => h
  have PolynomialRingsNs1186 : ∀ (p : G.CoreArithmeticNs62 E) (x : Fin (r + 1) → E), P.Specialises E p → p.ConvexMeasureNs74 x →
      ∃ (s : G.CoreArithmeticNs62 E) (c : Fin (r + 1) → E) (j : Fin G.n), W.Specialises E s ∧ s.ConvexMeasureNs74 c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0 := by
    intro p x hPp hpx
    let contDef_4 := G.map hρ (IsScalarTower.toAlgHom k E L) p
    have S := G.polynomial_rings_prop_of_inj_lem_60 hρ i i' hi (ArtinGaloisNs2386.matrix_linear_prop_lem_1436 G hρ (L := L) hPp) h_step_hyp_848
    obtain ⟨b, δ, x', h_le_hyp_12672, hx', h_step_hyp_60002, hxc, -⟩ := S.convex_measure_exists_lem_112 hρ
    have hsub : (G.map hρ (IsScalarTower.toAlgHom k E L) p - (contDef_4 - W)).ConvexMeasureNs74 polynomial_rings_eq_lem_2716 := by
      rw [sub_sub_cancel]; exact h_exp_norm_hyp
    have ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
        Algebra.trdeg E (IntermediateField.adjoin E (Set.range x')) :=
      (hmax K₂ Z b δ h_le_hyp_12672 h_step_hyp_60002).trans (h_tot_deg_le_hyp_12.trans (ArtinGaloisNs2386.artin_galois_le_lem_1848 G hρ hx' p hsub h_cont_hyp_88.2.1))
    have S' := S.artin_galois_prop_lem_134 h_le_hyp_12672 hx' h_step_hyp_60002.2.1 hxc.2.1 ht
    have h_ne_zero_hyp_704 : aeval Z.1.rep Q ≠ 0 := ArtinGaloisNs2386.artin_galois_ne_zero_of_mvpoly_poly_lem_4 h_step_hyp_12868 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Z) hQ hQz
    have hpW : aeval (contDef_4 - W).1.rep Q ≠ 0 := fun h0 => h_ne_zero_hyp_704 (S' Q _ hQ h0)
    have hxL : contDef_4.ConvexMeasureNs74 fun l => IsScalarTower.toAlgHom k E L (x l) := G.polynomial_rings_eq_lem_3870 hρ _ hpx
    obtain ⟨j, convexMeasureDef_642, hjl⟩ := G.complete L contDef_4 W _ _ hxL h_exp_norm_hyp
    have artin_galois_eq_lem_3870 := G.sound L contDef_4 W _ _ hxL h_exp_norm_hyp j convexMeasureDef_642 hjl
    have hT : aeval (fun l => aeval (Sum.elim (fun l => IsScalarTower.toAlgHom k E L (x l)) polynomial_rings_eq_lem_2716) (G.law j l)) Q ≠ 0 :=
      ArtinGaloisNs2386.artin_galois_ne_zero_of_mvpoly_poly_lem_4 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) artin_galois_eq_lem_3870 hQ hpW
    let T : MvPolynomial (Fin (r + 1)) E :=
      bind₁ (fun l => (aeval (Sum.elim (fun m => C (x m)) X) (G.law j l) : MvPolynomial (Fin (r + 1)) E)) Q
    have h_step_hyp_7556 : ∀ {R : Type} [CommRing R] [Algebra k R] [Algebra E R] [IsScalarTower k E R]
        (t : Fin (r + 1) → R),
        aeval t T = aeval (fun l => aeval (Sum.elim (fun m => algebraMap E R (x m)) t) (G.law j l)) Q := by
      intro R _ _ _ _ t
      simp only [T, aeval_bind₁, ArtinGaloisNs2386.mvpoly_poly_eq_lem_1906]
    have hT' : aeval polynomial_rings_eq_lem_2716 T ≠ 0 := by rw [h_step_hyp_7556]; exact hT
    let A := (aeval polynomial_rings_eq_lem_2716 : MvPolynomial (Fin (r + 1)) E →ₐ[E] L).range
    let mvpolyPolyDef_1426 : Fin (r + 1) → A := fun l => ⟨polynomial_rings_eq_lem_2716 l, X l, aeval_X polynomial_rings_eq_lem_2716 l⟩
    have h_step_hyp_16050 : ∀ p : MvPolynomial (Fin (r + 1)) E, ((aeval mvpolyPolyDef_1426 p : A) : L) = aeval polynomial_rings_eq_lem_2716 p := fun p =>
      (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 A.val mvpolyPolyDef_1426 p).symm
    haveI : Algebra.FiniteType E A := Algebra.FiniteType.of_surjective
      (aeval polynomial_rings_eq_lem_2716 : MvPolynomial (Fin (r + 1)) E →ₐ[E] L).rangeRestrict (AlgHom.rangeRestrict_surjective _)
    have h_mem_hyp_672 : aeval mvpolyPolyDef_1426 T ≠ 0 := fun h0 => hT' (by rw [← h_step_hyp_16050, h0]; rfl)
    obtain ⟨φ, hφ⟩ := ArtinGaloisNs2386.artin_galois_ne_zero_lem_766 (E := E) h_mem_hyp_672
    let c : Fin (r + 1) → E := fun l => φ (mvpolyPolyDef_1426 l)
    have h_step_hyp_44198 : φ (aeval mvpolyPolyDef_1426 T) = aeval c T := (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 φ mvpolyPolyDef_1426 T).symm
    have h_norm_le_hyp_98 : ∀ i, aeval c (ρ i) = 0 := fun i => by
      have h1 : aeval mvpolyPolyDef_1426 (ρ i) = 0 := Subtype.val_injective
        ((MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (A.val.restrictScalars k) mvpolyPolyDef_1426 (ρ i)).symm.trans (h_cont_hyp_88.2.2 i))
      have h2 := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (φ.restrictScalars k) mvpolyPolyDef_1426 (ρ i)
      rw [h1, map_zero] at h2
      exact h2
    have hcb : c combinatoricsGraphDef_180 = 1 := by
      have : mvpolyPolyDef_1426 combinatoricsGraphDef_180 = 1 := Subtype.ext h_cont_hyp_88.2.1
      simp [c, this]
    obtain ⟨s, hs⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ h_norm_le_hyp_98 ⟨combinatoricsGraphDef_180, h_cont_hyp_88.1, by rw [hcb]; exact one_ne_zero⟩
    have hWs : W.Specialises E s :=
      PolynomialRingsNs1216.CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 (A.val) Subtype.val_injective φ mvpolyPolyDef_1426 h_exp_norm_hyp hs
    refine ⟨s, c, j, hWs, hs, ?_⟩
    have h2 := h_step_hyp_7556 (R := E) c
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h2
    rw [← h2, ← h_step_hyp_44198]
    exact hφ
  obtain ⟨CoreArithmeticNs428, h_le_hyp_1048, hcov⟩ := ArtinGaloisNs2386.core_arithmetic_prop_lem_2340 G hρ hP (fun s => W.Specialises E s) Q hQ (by omega) PolynomialRingsNs1186
  refine ⟨CoreArithmeticNs428.length, fun j => (CoreArithmeticNs428.get j).1, fun j => ((CoreArithmeticNs428.get j).2 h_eq_hyp_7248)⁻¹ • (CoreArithmeticNs428.get j).2, fun j => ?_, ?_⟩
  · obtain ⟨hWs, h_mem_hyp_342, h_step_hyp_38968⟩ := h_le_hyp_1048 _ (List.get_mem CoreArithmeticNs428 j)
    have hy0 : (CoreArithmeticNs428.get j).2 h_eq_hyp_7248 ≠ 0 := fun h0 => h_step_hyp_38968 (h_ne_zero_hyp_604 _ h0)
    have hx1 : (((CoreArithmeticNs428.get j).2 h_eq_hyp_7248)⁻¹ • (CoreArithmeticNs428.get j).2) h_eq_hyp_7248 = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy0]
    have h_step_hyp_45232 := h_mem_hyp_342.smul (inv_ne_zero hy0)
    refine ⟨h_step_hyp_45232, ?_, ?_⟩
    · have h_eq_hyp_7050 : P.Specialises E P := fun _ _ _ h => h
      have CoreArithmeticNs2740 := G.polynomial_rings_prop_of_inj_lem_60 hρ i i' hi h_eq_hyp_7050 (ArtinGaloisNs2386.matrix_linear_prop_lem_1436 G hρ (L := K) hWs)
      have h_step_hyp_45892 := (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_step_hyp_12868 h_step_hyp_45232 hz.2.1 hx1).1 CoreArithmeticNs2740
      intro q' hq'
      apply h_step_hyp_45892
      have := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 K₀.val ζ q'
      rw [hq', map_zero] at this
      exact this
    · rw [hQs _ hy0] at h_step_hyp_38968
      exact right_ne_zero_of_mul h_step_hyp_38968
  · intro O hE hint
    obtain ⟨t, ht, h_mem_hyp_2612, h_matrix_eq_hyp_12⟩ := hcov O hE hint
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ht
    refine ⟨j, ?_⟩
    obtain ⟨-, -, h_step_hyp_38968⟩ := h_le_hyp_1048 _ ht
    have hy0 : (CoreArithmeticNs428.get j).2 h_eq_hyp_7248 ≠ 0 := fun h0 => h_step_hyp_38968 (h_ne_zero_hyp_604 _ h0)
    have h_step_hyp_19416 : aeval (CoreArithmeticNs428.get j).2 Q = (CoreArithmeticNs428.get j).2 h_eq_hyp_7248 * aeval (CoreArithmeticNs428.get j).2 coeff_sum_mem_lem_80 := by
      rw [h_step_hyp_55996, map_mul, aeval_X]
    have ha0 : aeval (CoreArithmeticNs428.get j).2 coeff_sum_mem_lem_80 ≠ 0 := fun h0 => h_step_hyp_38968 (by rw [h_step_hyp_19416, h0, mul_zero])
    have hinv : ((CoreArithmeticNs428.get j).2 h_eq_hyp_7248)⁻¹ ∈ O := by
      have : ((CoreArithmeticNs428.get j).2 h_eq_hyp_7248)⁻¹ = aeval (CoreArithmeticNs428.get j).2 coeff_sum_mem_lem_80 * (aeval (CoreArithmeticNs428.get j).2 Q)⁻¹ := by
        rw [h_step_hyp_19416, mul_inv, mul_left_comm, mul_inv_cancel₀ ha0, mul_one]
      rw [this]
      exact mul_mem (ArtinGaloisNs2386.artin_galois_mem_of_mvpoly_poly_lem_90 O hE h_mem_hyp_2612 coeff_sum_mem_lem_80) h_matrix_eq_hyp_12
    refine ⟨fun l => ?_, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul] using mul_mem hinv (h_mem_hyp_2612 l)
    · have h := hQs _ hy0
      have : (aeval (((CoreArithmeticNs428.get j).2 h_eq_hyp_7248)⁻¹ • (CoreArithmeticNs428.get j).2) q)⁻¹ =
          (CoreArithmeticNs428.get j).2 h_eq_hyp_7248 ^ (1 + q.totalDegree) * (aeval (CoreArithmeticNs428.get j).2 Q)⁻¹ := by
        rw [h, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy0), one_mul]
      rw [this]
      exact mul_mem (pow_mem (h_mem_hyp_2612 h_eq_hyp_7248) _) h_matrix_eq_hyp_12

end Corollaries.LogCotangent
