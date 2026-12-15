module
public import Proofs.ArtinGalois.CurveReductionWittSubspaceEqPart2
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart19
public import Proofs.ArtinGalois.CurveReductionDegLe
public import Proofs.ArtinGalois.CurveReductionMatrixLinearNe

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}

theorem artin_galois_eq_lem_8688 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : C) (p : A[X][Y]) :
    aevalAeval x y (p.map (mapRingHom (algebraMap A B))) = aevalAeval x y p := by
  have h : ((aevalAeval x y : B[X][Y] →ₐ[B] C) : B[X][Y] →+* C).comp (mapRingHom (mapRingHom (algebraMap A B))) =
      ((aevalAeval x y : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_map_algebraMap]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem artin_galois_eq_lem_4080 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : B) (p : A[X][Y]) :
    algebraMap B C (aevalAeval x y p) = aevalAeval (algebraMap B C x) (algebraMap B C y) p := by
  have h : (algebraMap B C).comp ((aevalAeval x y : A[X][Y] →ₐ[A] B) : A[X][Y] →+* B) =
      ((aevalAeval (algebraMap B C x) (algebraMap B C y) : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_algebraMap_apply]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem deg_nat_deg_lt_lem {A : Type} [CommRing A] [Nontrivial A] {G : A[X]} (h : G.Monic) :
    (X ^ G.natDegree - G).degree < (G.natDegree : WithBot ℕ) := by
  have h1 : (X ^ G.natDegree : A[X]).degree = G.natDegree := degree_X_pow _
  calc _ < (X ^ G.natDegree : A[X]).degree :=
        degree_sub_lt_left (by rw [h1, degree_eq_natDegree h.ne_zero]) (monic_X_pow _).ne_zero
          (by rw [leadingCoeff_X_pow, h.leadingCoeff])
    _ = _ := h1

theorem artin_galois_mem_lem_1318 {io : Type} [Fintype io] {c : ℕ} {e : io → L} (he : ∀ a, e a ∈ R.W)
    (la : io → Fin (c + 1)) :
    submoduleSumDef e la ∈ R.W ∧ R.combinatoricsGraphDef_30 (submoduleSumDef e la) = submoduleSumDef (fun a => R.combinatoricsGraphDef_30 (e a)) la := by
  have hn : ∀ m : ℕ, (m : L) ∈ R.W ∧ R.combinatoricsGraphDef_30 (m : L) = m := fun m => by
    have h := R.artin_galois_eq_zero_lem_502 (m : R.W)
    rw [map_natCast] at h
    exact ⟨(m : R.W).2, by simpa using h⟩
  have hmem : ∀ a, ((la a : ℕ) : L) * e a ∈ R.W := fun a => mul_mem (hn _).1 (he a)
  refine ⟨R.W.sum_mem fun a _ => hmem a, ?_⟩
  unfold submoduleSumDef
  rw [R.sum_mem_lem_1140 fun a _ => hmem a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [R.polynomial_rings_eq_lem_2366 (hn _).1 (he a), (hn _).2]

variable [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] {sp : CoreArithmeticNs226 k L → CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380} {A : CoreArithmeticNs1746 k L} {s : Fin 3 → L}

theorem ArtinGaloisNs1092.artin_galois_prop_lem_1530 (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) {f : L} (hf : f ∈ matrixDef_200 A) {P : CoreArithmeticNs226 k L}
    (hP : ArtinGaloisNs998 (A.mapDomain sp) (R.combinatoricsGraphDef_30 f) (sp P)) : ArtinGaloisNs998 A f P := by
  have h0 : R.combinatoricsGraphDef_30 f ≠ 0 := hP.matrix_linear_ne_zero_lem_18
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact h0 (by simp)
  exact (artin_galois_iff_lem_682 core_arithmetic_eq_zero_lem_46).2 (mvpoly_poly_submodule_exists_lem_6.artin_galois_eq_lem_3620 hf h0 ((artin_galois_iff_lem_682 h0).1 hP))

theorem ArtinGaloisNs1092.finrank_eq_lem_172 (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) (hs : ∀ i, s i ∈ matrixDef_200 A)
    (hW : ∀ i, s i ∈ R.W) (hc : IsChart (A.mapDomain sp) fun i => R.combinatoricsGraphDef_30 (s i)) :
    IsChart A s ∧ artinGaloisDef_1564 s ∈ R.W ∧ R.combinatoricsGraphDef_30 (artinGaloisDef_278 s) = artinGaloisDef_278 (fun i => R.combinatoricsGraphDef_30 (s i)) ∧
      R.combinatoricsGraphDef_30 (artinGaloisDef_1564 s) = artinGaloisDef_1564 (fun i => R.combinatoricsGraphDef_30 (s i)) ∧
      R.IsFrame (artinGaloisDef_278 s) fun j : Fin (finrank k⟮artinGaloisDef_278 s⟯ L) => artinGaloisDef_1564 s ^ (j : ℕ) := by
  have hc0 := hc.matrix_linear_ne_zero_lem_18
  have h0 : R.artinGaloisDef_2 (s 0) = 1 := R.polynomial_rings_iff_of_val_lem_4.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.artin_galois_mem_lem_960 (hW 1) h0
  obtain ⟨h_step_hyp_4652, hyr⟩ := R.artin_galois_mem_lem_960 (hW 2) h0
  have h_step_hyp_20202 : R.combinatoricsGraphDef_30 (artinGaloisDef_278 s) = artinGaloisDef_278 fun i => R.combinatoricsGraphDef_30 (s i) := hxr
  have h_eq_hyp_3306 : artinGaloisDef_278 s ∈ R.W := hxW
  have h_mem_hyp_2238 : artinGaloisDef_1564 s ∈ R.W := h_step_hyp_4652
  have h_step_hyp_12628 : R.combinatoricsGraphDef_30 (artinGaloisDef_1564 s) = artinGaloisDef_1564 fun i => R.combinatoricsGraphDef_30 (s i) := hyr
  have coeff_ne_zero_of_val_lem : ∀ i, R.combinatoricsGraphDef_30 (s i) ≠ 0 → s i ≠ 0 := fun i h h' => h (by rw [h']; simp)
  have h_supp_mem_hyp_54 : ∀ P, ArtinGaloisNs998 A (s 0) P ∨ ArtinGaloisNs998 A (s 1) P := fun P =>
    (hc.free (sp P)).imp (mvpoly_poly_submodule_exists_lem_6.artin_galois_prop_lem_1530 (hs 0)) (mvpoly_poly_submodule_exists_lem_6.artin_galois_prop_lem_1530 (hs 1))
  have matrix_linear_mem_lem_1702 : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 (artinGaloisDef_278 s)) := h_step_hyp_20202 ▸ hc.transcendental
  have abs_exists_lem_270 : R.ArtinGaloisNs1984 (artinGaloisDef_278 s) := by
    refine ⟨h_eq_hyp_3306, matrix_linear_mem_lem_1702, ?_⟩
    have h1 := hc.finrank_matrix_eq_lem
    have h2 : ((val_iff_lem_160 k (s 1 / s 0))⁻).degree = finrank k⟮artinGaloisDef_278 s⟯ L :=
      finrank_deg_eq_lem_2 (matrix_linear_eq_lem_2086 matrix_linear_mem_lem_1702)
    rw [artin_galois_eq_lem_2500 (hs 0) (hs 1) (coeff_ne_zero_of_val_lem 0 hc0.1) (coeff_ne_zero_of_val_lem 1 hc0.2) h_supp_mem_hyp_54, map_add, deriv_deg_le_of_mvpoly_poly_lem, zero_add] at h2
    rw [deg_le_lem, ← h_step_hyp_20202] at h1
    exact_mod_cast h1.trans h2
  have hfr := abs_exists_lem_270.finrank_eq_lem_116 h_mem_hyp_2238 (by rw [h_step_hyp_20202, h_step_hyp_12628]; exact hc.artin_galois_eq_lem_5068)
  refine ⟨⟨hs, h_supp_mem_hyp_54, matrix_linear_eq_lem_2086 matrix_linear_mem_lem_1702, ?_⟩, h_mem_hyp_2238, h_step_hyp_20202, h_step_hyp_12628, hfr⟩
  rw [eq_top_iff]
  intro f _
  have hf : f ∈ Submodule.span k⟮artinGaloisDef_278 s⟯ (Set.range fun j : Fin (finrank k⟮artinGaloisDef_278 s⟯ L) =>
      artinGaloisDef_1564 s ^ (j : ℕ)) := by
    rw [hfr.submodule_eq_lem_234]
    trivial
  have hle : k⟮artinGaloisDef_278 s⟯ ≤ adjoin k {artinGaloisDef_278 s, artinGaloisDef_1564 s} :=
    adjoin.mono k _ _ (Set.singleton_subset_iff.2 (by simp))
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb) ?_ hf
  · rintro _ ⟨j, rfl⟩
    exact pow_mem (subset_adjoin _ _ (by simp)) _
  · intro c a _ ha
    rw [Algebra.smul_def]
    exact mul_mem (hle c.2) ha

theorem ArtinGaloisNs1092.deriv_eq_lem_278 [CharZero k] (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp)
    (hs : ∀ i, s i ∈ matrixDef_200 A) (hW : ∀ i, s i ∈ R.W) {IsNatDegLePred24 : coreArithmeticDef_352[X][Y]}
    (hc : ArtinGaloisNs2528 (A.mapDomain sp) (fun i => R.combinatoricsGraphDef_30 (s i)) IsNatDegLePred24) :
    ∃ G : R.matrixLinearDef_1540[X][Y], ArtinGaloisNs2528 A s (G.map (mapRingHom (algebraMap R.matrixLinearDef_1540 k))) ∧
      G.map (mapRingHom R.polynomialRingsDef_1218) = IsNatDegLePred24 ∧ R.ArtinGaloisNs92 (artinGaloisDef_278 s) ∧
      R.artinGaloisDef_2 (aevalAeval (artinGaloisDef_278 s) (artinGaloisDef_1564 s) (derivative G)) = 1 := by
  classical
  obtain ⟨hch, h_step_hyp_4652, hxr, hyr, hfr⟩ := mvpoly_poly_submodule_exists_lem_6.finrank_eq_lem_172 hs hW hc.toIsChart
  have IsPolyCoeffNatDegLePred6 : (IsNatDegLePred24.natDegree : ℤ) = A.degree := by rw [hc.coeff_nat_deg_eq_lem, deg_le_lem]
  have hpos := hc.CombinatoricsGraphNs350.nat_deg_lt_lem
  obtain ⟨MatrixLinearNs1222, h_ne_zero_hyp_1506⟩ := hch.artin_galois_exists_of_deg_lem_8 (by rw [← IsPolyCoeffNatDegLePred6, Int.cast_natCast]; exact Nat.cast_ne_zero.2 hpos.ne')
  have hn : MatrixLinearNs1222.natDegree = finrank k⟮artinGaloisDef_278 s⟯ L := h_ne_zero_hyp_1506.CombinatoricsGraphNs350.natDegree_eq
  have h_step_hyp_18768 : MatrixLinearNs1222.Monic := h_ne_zero_hyp_1506.CombinatoricsGraphNs350.monic
  rw [← hn] at hfr
  have hq := deg_nat_deg_lt_lem h_step_hyp_18768
  have hqW : aevalAeval (artinGaloisDef_278 s) (artinGaloisDef_1564 s) (X ^ MatrixLinearNs1222.natDegree - MatrixLinearNs1222) ∈ R.W := by
    rw [map_sub, h_ne_zero_hyp_1506.CombinatoricsGraphNs350.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y]
    exact pow_mem h_step_hyp_4652 _
  have hqc := (hfr.coeff_iff_of_deg_lem hq).1 hqW
  have hc0 : ∀ j i, (MatrixLinearNs1222.coeff j).coeff i ∈ R.matrixLinearDef_1540 := fun j i => by
    have h : MatrixLinearNs1222 = X ^ MatrixLinearNs1222.natDegree - (X ^ MatrixLinearNs1222.natDegree - MatrixLinearNs1222) := by ring
    rw [h, coeff_sub, coeff_sub, coeff_X_pow]
    refine sub_mem ?_ (hqc j i)
    split_ifs
    · rw [coeff_one]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [coeff_zero]
      exact zero_mem _
  obtain ⟨G, hG⟩ := artin_galois_eq_of_coeff_lem_4 hc0
  have hinj : Function.Injective (mapRingHom (mapRingHom (algebraMap R.matrixLinearDef_1540 k))) :=
    map_injective _ (map_injective _ Subtype.val_injective)
  have h_measurable_hyp_90 : G.Monic := monic_of_injective (map_injective _ Subtype.val_injective) (hG ▸ h_step_hyp_18768)
  have h_supp_le_hyp_2 : G.natDegree = MatrixLinearNs1222.natDegree := by
    rw [← hG, natDegree_map_eq_of_injective (map_injective _ Subtype.val_injective)]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : aevalAeval (artinGaloisDef_278 s) (artinGaloisDef_1564 s) G = aevalAeval (artinGaloisDef_278 s) (artinGaloisDef_1564 s) MatrixLinearNs1222 := by
    rw [← hG, artin_galois_eq_lem_8688]
  have hxW := hfr.val_fld_4866.mem
  have hres := R.artin_galois_mem_lem_418 hxW h_step_hyp_4652 G
  have h_eq_hyp_696 : G.map (mapRingHom R.polynomialRingsDef_1218) = IsNatDegLePred24 := by
    refine eq_of_monic_of_dvd_of_natDegree_le hc.CombinatoricsGraphNs350.monic (h_measurable_hyp_90.map _) ?_ ?_
    · rw [← hc.CombinatoricsGraphNs350.polynomial_rings_iff_lem_186, ← hxr, ← hyr, ← hres.2, matrix_linear_eq_of_mvpoly_poly_lem_12, h_ne_zero_hyp_1506.CombinatoricsGraphNs350.aeval_eq_zero]
      simp
    · rw [h_measurable_hyp_90.natDegree_map, h_supp_le_hyp_2, hn, hc.CombinatoricsGraphNs350.natDegree_eq, ← hxr, hfr.val_fld_4866.finrank_eq]
  refine ⟨G, hG ▸ h_ne_zero_hyp_1506, h_eq_hyp_696, hfr.val_fld_4866.artin_galois_prop_lem_38 h_ne_zero_hyp_1506.IsMvpolyPolyExistsPred114 (hxr ▸ hc.IsMvpolyPolyExistsPred114), ?_⟩
  refine R.polynomial_rings_iff_of_val_lem_4.1 ?_
  rw [(R.artin_galois_mem_lem_418 hxW h_step_hyp_4652 (derivative G)).2, ← derivative_map, h_eq_hyp_696, hxr, hyr]
  exact hc.CombinatoricsGraphNs350.deriv_iff_lem_8.2 hc.IsMvpolyPolyExistsPred114

theorem ArtinGaloisNs1092.artin_galois_prop_lem_1670 (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) (hW : ∀ i, s i ∈ R.W)
    {G : R.matrixLinearDef_1540[X][Y]} (hG : ArtinGaloisNs2528 A s (G.map (mapRingHom (algebraMap R.matrixLinearDef_1540 k))))
    (hc : ArtinGaloisNs2528 (A.mapDomain sp) (fun i => R.combinatoricsGraphDef_30 (s i)) (G.map (mapRingHom R.polynomialRingsDef_1218))) {P : CoreArithmeticNs226 k L}
    (hP : ArtinGaloisNs3078 (artinGaloisDef_278 fun i => R.combinatoricsGraphDef_30 (s i)) (artinGaloisDef_1564 fun i => R.combinatoricsGraphDef_30 (s i))
      (G.map (mapRingHom R.polynomialRingsDef_1218)) (sp P)) :
    ArtinGaloisNs3078 (artinGaloisDef_278 s) (artinGaloisDef_1564 s) (G.map (mapRingHom (algebraMap R.matrixLinearDef_1540 k))) P := by
  have hc0 := hc.matrix_linear_ne_zero_lem_18
  have h0 : R.artinGaloisDef_2 (s 0) = 1 := R.polynomial_rings_iff_of_val_lem_4.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.artin_galois_mem_lem_960 (hW 1) h0
  obtain ⟨h_step_hyp_4652, hyr⟩ := R.artin_galois_mem_lem_960 (hW 2) h0
  have h_eq_hyp_3306 : artinGaloisDef_278 s ∈ R.W := hxW
  have h_mem_hyp_2238 : artinGaloisDef_1564 s ∈ R.W := h_step_hyp_4652
  have h_step_hyp_20202 : R.combinatoricsGraphDef_30 (artinGaloisDef_278 s) = artinGaloisDef_278 fun i => R.combinatoricsGraphDef_30 (s i) := hxr
  have h_step_hyp_12628 : R.combinatoricsGraphDef_30 (artinGaloisDef_1564 s) = artinGaloisDef_1564 fun i => R.combinatoricsGraphDef_30 (s i) := hyr
  have h_nat_deg_eq_hyp_28 : (G.map (mapRingHom R.polynomialRingsDef_1218)).natDegree =
      (G.map (mapRingHom (algebraMap R.matrixLinearDef_1540 k))).natDegree := by
    have h1 := hc.coeff_nat_deg_eq_lem
    rw [deg_le_lem] at h1
    exact_mod_cast h1.trans hG.coeff_nat_deg_eq_lem.symm
  have diff_deriv_eq_lem_12 := R.artin_galois_mem_lem_418 h_eq_hyp_3306 h_mem_hyp_2238 (derivative G)
  have hres : R.combinatoricsGraphDef_30 (derivNatDegDef s (G.map (mapRingHom (algebraMap R.matrixLinearDef_1540 k)))) =
      derivNatDegDef (fun i => R.combinatoricsGraphDef_30 (s i)) (G.map (mapRingHom R.polynomialRingsDef_1218)) := by
    unfold derivNatDegDef
    rw [derivative_map, artin_galois_eq_lem_8688, R.polynomial_rings_eq_lem_2366 (pow_mem (hW 0) _) diff_deriv_eq_lem_12.1, R.abs_ne_zero_lem_310,
      diff_deriv_eq_lem_12.2, derivative_map, h_nat_deg_eq_hyp_28, h_step_hyp_20202, h_step_hyp_12628]
  rw [← hG.nat_deg_iff_lem_16]
  rw [← hc.nat_deg_iff_lem_16] at hP
  refine mvpoly_poly_submodule_exists_lem_6.artin_galois_prop_lem_1530 hG.nat_deg_mem_lem_4 ?_
  rw [hres, Finsupp.mapDomain_smul, ← h_nat_deg_eq_hyp_28]
  exact hP

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L]

variable (F) in
theorem ArtinGaloisNs1092.coeff_mem_lem_32 [CharZero k] (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) {s : Fin 3 → K}
    (hs : ∀ i, algebraMap K L (s i) ∈ matrixDef_200 A) (hW : ∀ i, algebraMap K L (s i) ∈ R.W) {IsNatDegLePred24 : coreArithmeticDef_352[X][Y]}
    (hc : ArtinGaloisNs2528 (A.mapDomain sp) (fun i => R.combinatoricsGraphDef_30 (algebraMap K L (s i))) IsNatDegLePred24) :
    ∃ G : F[X][Y], ArtinGaloisNs2528 A (fun i => algebraMap K L (s i)) (G.map (mapRingHom (algebraMap F k))) ∧
      (∀ j i, algebraMap F L ((G.coeff j).coeff i) ∈ R.W ∧
        R.submoduleDef_212 (algebraMap F k ((G.coeff j).coeff i)) = (IsNatDegLePred24.coeff j).coeff i) ∧
      (R.IsFrame (algebraMap K L (s 1 / s 0)) fun j : Fin G.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ)) ∧
      algebraMap K L (s 2 / s 0) ∈ R.W ∧ R.ArtinGaloisNs92 (algebraMap K L (s 1 / s 0)) ∧
      R.artinGaloisDef_2 (algebraMap K L (aevalAeval (s 1 / s 0) (s 2 / s 0) (derivative G))) = 1 := by
  obtain ⟨G, hG, h_eq_hyp_696, hprim, core_arithmetic_eq_lem_15176⟩ := mvpoly_poly_submodule_exists_lem_6.deriv_eq_lem_278 hs hW hc
  obtain ⟨-, h_step_hyp_4652, -, -, hfr⟩ := mvpoly_poly_submodule_exists_lem_6.finrank_eq_lem_172 hs hW hc.toIsChart
  obtain ⟨IsPolynomialRingsEqPred380, h_le_hyp_10348⟩ : ∃ IsPolynomialRingsEqPred380, G.map (mapRingHom (algebraMap R.matrixLinearDef_1540 k)) = IsPolynomialRingsEqPred380 := ⟨_, rfl⟩
  rw [h_le_hyp_10348] at hG
  have hx : algebraMap K L (s 1 / s 0) = artinGaloisDef_278 fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have hy : algebraMap K L (s 2 / s 0) = artinGaloisDef_1564 fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have h_step_hyp_18768 : IsPolynomialRingsEqPred380.Monic := hG.CombinatoricsGraphNs350.monic
  have matrix_linear_eq_lem_8968 : ArtinGaloisNs1122 (algebraMap K L (s 1 / s 0)) (algebraMap K L (s 2 / s 0)) IsPolynomialRingsEqPred380 := by
    rw [hx, hy]
    exact hG.CombinatoricsGraphNs350
  have h_sum_eq_hyp_18 : R.IsFrame (algebraMap K L (s 1 / s 0))
      fun j : Fin IsPolynomialRingsEqPred380.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ) := by
    rw [hx, hy, hG.CombinatoricsGraphNs350.natDegree_eq]
    exact hfr
  obtain ⟨q₀, hq₀, -⟩ := h_sum_eq_hyp_18.artin_galois_eq_of_deg_lem_2 F (deg_nat_deg_lt_lem h_step_hyp_18768)
    (f := (s 2 / s 0) ^ IsPolynomialRingsEqPred380.natDegree)
    (by rw [map_sub, matrix_linear_eq_lem_8968.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y, map_pow])
  have hG₀ : (X ^ IsPolynomialRingsEqPred380.natDegree - q₀).map (mapRingHom (algebraMap F k)) = IsPolynomialRingsEqPred380 := by
    rw [Polynomial.map_sub, hq₀, Polynomial.map_pow, map_X, sub_sub_cancel]
  have IsPolyCoeffNatDegLePred6 : (X ^ IsPolynomialRingsEqPred380.natDegree - q₀).natDegree = IsPolynomialRingsEqPred380.natDegree :=
    (natDegree_map_eq_of_injective (map_injective _ (algebraMap F k).injective) _).symm.trans
      (congrArg natDegree hG₀)
  have h_step_hyp_40776 : ∀ j i, algebraMap F k (((X ^ IsPolynomialRingsEqPred380.natDegree - q₀).coeff j).coeff i) = ((G.coeff j).coeff i : k) :=
    fun j i => by
      have h := congrArg (fun p : k[X][Y] => (p.coeff j).coeff i) (hG₀.trans h_le_hyp_10348.symm)
      simp only [coeff_map, coe_mapRingHom] at h
      exact h
  refine ⟨X ^ IsPolynomialRingsEqPred380.natDegree - q₀, hG₀ ▸ hG, fun j i => ⟨?_, ?_⟩, ?_, hy ▸ h_step_hyp_4652, hx ▸ hprim, ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, h_step_hyp_40776]
    exact ((G.coeff j).coeff i).2
  · rw [h_step_hyp_40776, artin_galois_eq_zero_lem_194, ← h_eq_hyp_696]
    simp only [coeff_map, coe_mapRingHom]
  · rw [IsPolyCoeffNatDegLePred6]
    exact h_sum_eq_hyp_18
  · rw [artin_galois_eq_lem_4080, hx, hy, ← artin_galois_eq_lem_8688 (B := k), ← derivative_map, hG₀, ← h_le_hyp_10348,
      derivative_map, artin_galois_eq_lem_8688]
    exact core_arithmetic_eq_lem_15176

end MatrixLinearNs112

end Arithmetic2.CurveReduction
