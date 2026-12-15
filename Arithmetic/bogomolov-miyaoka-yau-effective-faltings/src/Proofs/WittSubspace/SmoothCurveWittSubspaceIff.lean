import Proofs.CoreArithmetic.SmoothCurvePolynomialRingsStruct232

noncomputable section

namespace Arithmetic2.SmoothCurve



section
open MilnorWood CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain
open scoped LaurentSeries

theorem witt_subspace_iff_lem_4
    {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} (m : ℕ)
    (χ : Fin 0 → A →ₐ[F] F) (η : F⸨X⸩) : IsPolarForm m χ η ↔ IsPluriform m A η := by
  unfold IsPolarForm IsPluriform
  refine and_congr Iff.rfl ⟨fun ⟨N, hN⟩ => ?_, fun h => ⟨0, fun c _ => ?_⟩⟩
  · simpa using hN 1 (fun i => i.elim0)
  · simpa using h

theorem witt_subspace_iff_lem_98
    {F : Type} [Field F] [NumberField F] {A : Subalgebra F F⸨X⸩} (m : ℕ)
    (χ : Fin 0 → A →ₐ[F] F) (h : ℝ) : PolarFormsLe m χ h ↔ FormsLe m A h := by
  unfold PolarFormsLe FormsLe
  simp only [witt_subspace_iff_lem_4]

theorem witt_subspace_iff_lem_30 {F : Type} [Field F] [NumberField F] {n m : ℕ}
    {A A' : Subalgebra F F⸨X⸩} (e : A = A') (χ : Fin n → A' →ₐ[F] F) (h : ℝ) :
    PolarFormsLe m (fun i => (χ i).comp (Subalgebra.equivOfEq A A' e).toAlgHom) h ↔
      PolarFormsLe m χ h := by
  subst e
  have : (fun i => (χ i).comp (Subalgebra.equivOfEq A A rfl).toAlgHom) = χ :=
    funext fun i => AlgHom.ext fun c => rfl
  rw [this]

theorem witt_subspace_prop_of_prime_spectrum_lem_2 {F : Type} [Field F] [NumberField F] {P : Pair F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : P.IsPolyPrimeSpectrumIdealMemPred S) : P.C.IsPolyPrimeSpectrumIdealMemPred S :=
  fun l hl => by
    obtain ⟨𝒳, Z, t, i, z, hs, hp, hpb, -⟩ := hS l hl
    exact ⟨𝒳, t, i, hs, hp, hpb⟩

theorem fin_place_val_iff_of_prime_spectrum_lem_6
    {F : Type} [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (a : F) :
    a ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  rw [NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff]
  exact HeightOneSpectrum.one_lt_absNorm_nnreal l

theorem witt_subspace_prop_of_prime_spectrum_lem
    (G : PolynomialRingsStruct232) {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (x : C.CoreArithmeticNs62)
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : C.IsPolyPrimeSpectrumIdealMemPred S) :
    (⟨C, x, ∅, by simp, by simp⟩ : Pair F).IsPolyPrimeSpectrumIdealMemPred S := fun l hl => by
  have := ((G.schemesCurvesDef_848 F C x (FinitePlace.mk l) _ (fin_place_val_iff_of_prime_spectrum_lem_6 l)).1).mp
    (hS l hl)
  simpa [Pair.IsMvpolyPolyPropPred52] using this

theorem witt_subspace_eq_lem_1748
    (matrix_linear_exists_lem_470 : InjStruct60) {E : Type} [Field E] {C' : SmoothCurve E}
    {x' z : C'.CoreArithmeticNs62} (h : x'.polynomial_rings_prop_lem_22 = z.polynomial_rings_prop_lem_22) : x' = z :=
  (matrix_linear_exists_lem_470 E ⟨C', x', ∅, by simp, by simp⟩ 0).1 h

theorem witt_subspace_eq_lem_1048
    {F E : Type} [Field F] [Field E] {C : SmoothCurve F} {C' : SmoothCurve E}
    {p : C'.X ⟶ C.X} {e : C.CoreArithmeticNs62 → C'.CoreArithmeticNs62} (hpe : ∀ x, p ⁻¹' {x.polynomial_rings_prop_lem_22} = {(e x).polynomial_rings_prop_lem_22})
    (x : C.CoreArithmeticNs62) : p (e x).polynomial_rings_prop_lem_22 = x.polynomial_rings_prop_lem_22 := by
  have h : (e x).polynomial_rings_prop_lem_22 ∈ p ⁻¹' {x.polynomial_rings_prop_lem_22} := by rw [hpe]; rfl
  simpa using h

theorem witt_subspace_eq_lem_3052
    {F E : Type} [Field F] [Field E] {C : SmoothCurve F} {C' : SmoothCurve E}
    {p : C'.X ⟶ C.X} {e : C.CoreArithmeticNs62 → C'.CoreArithmeticNs62} (hpe : ∀ x, p ⁻¹' {x.polynomial_rings_prop_lem_22} = {(e x).polynomial_rings_prop_lem_22})
    (x : C.CoreArithmeticNs62) {z : C'.X} (hz : p z = x.polynomial_rings_prop_lem_22) : z = (e x).polynomial_rings_prop_lem_22 := by
  have h : z ∈ p ⁻¹' {x.polynomial_rings_prop_lem_22} := hz
  rw [hpe] at h
  exact h

theorem witt_subspace_eq_lem_1020
    {F E : Type} [Field F] [Field E] {C : SmoothCurve F} {C' : SmoothCurve E}
    {p : C'.X ⟶ C.X} {e : C.CoreArithmeticNs62 → C'.CoreArithmeticNs62} (hpe : ∀ x, p ⁻¹' {x.polynomial_rings_prop_lem_22} = {(e x).polynomial_rings_prop_lem_22})
    {n : ℕ} (y : Fin n → C.CoreArithmeticNs62) :
    p ⁻¹' Set.range (fun i => (y i).polynomial_rings_prop_lem_22) = Set.range fun i => (e (y i)).polynomial_rings_prop_lem_22 := by
  rw [← Set.iUnion_singleton_eq_range, ← Set.iUnion_singleton_eq_range, Set.preimage_iUnion]
  simp only [hpe]

theorem witt_subspace_eq_lem_1244 {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩} (hA : A' = extend_2 A E)
    (χ : Fin n → A →ₐ[F] F) (h_step_hyp_20420 : Fin n → A' →ₐ[E] E)
    (h : ∀ i (c : A) (c' : A'), c'.1 = c.1.map (algebraMap F E) →
      h_step_hyp_20420 i c' = algebraMap F E (χ i c)) :
    SamePoints χ (fun i => (h_step_hyp_20420 i).comp (Subalgebra.equivOfEq _ _ hA.symm).toAlgHom) := by
  intro i a a' ha
  exact h i a _ ha

theorem witt_subspace_eq_lem_2186
    {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩} (hA : A' = extend_2 A E)
    (χ : Fin n → A →ₐ[F] F) (χ' : Fin n → extend_2 A E →ₐ[E] E) (hs : SamePoints χ χ') (i : Fin n)
    (c : A) (c' : A') (hc : c'.1 = c.1.map (algebraMap F E)) :
    (χ' i).comp (Subalgebra.equivOfEq _ _ hA).toAlgHom c' = algebraMap F E (χ i c) :=
  hs i c _ hc

theorem witt_subspace_prop_lem_486
    (G : PolynomialRingsStruct232) (h_step_hyp_40040 : InjStruct60) (mvpolyPolyDef_574 : SchemesCurvesStruct40)
    (matrix_linear_eq_lem_2540 : SchemesCurvesStruct120) {g r : ℕ} {a b B : ℝ}
    (hc : CanonicalHeightWith g 0 r a b B) : HeightWith g r a b B := by
  intro F E _ _ _ _ _ C x j S hr hg hj hS m hm
  obtain ⟨⟨C', p, hbc⟩, h_prod_mem_hyp_4⟩ := mvpolyPolyDef_574 F E C
  obtain ⟨-, e, hpe, matrix_linear_eq_lem_5150⟩ := h_prod_mem_hyp_4 C' p hbc
  obtain ⟨j', hj', hreg, -⟩ := matrix_linear_eq_lem_5150 x j hj
  have key := hc F E ⟨C, x, ∅, by simp, by simp⟩ C' p (e x) S hr hg rfl
    (by simp [Pair.degree_2]) hbc (witt_subspace_eq_lem_1048 hpe x)
      (witt_subspace_prop_of_prime_spectrum_lem G C x hS) m hm
  rw [← hreg, ← witt_subspace_iff_lem_98 m (fun i => i.elim0)]
  refine (matrix_linear_eq_lem_2540 E C' (e x) j' 0 m (fun i => i.elim0) (fun i => i.elim0) _ hj' hm
    (fun i => i.elim0)).mp ?_
  have hT : p ⁻¹' ((∅ : Finset C.X) : Set C.X) =
      Set.range (fun i : Fin 0 => (i.elim0 : C'.CoreArithmeticNs62).polynomial_rings_prop_lem_22) := by
    simp
  rw [hT] at key
  exact key

theorem witt_subspace_prop_lem_434
    (G : PolynomialRingsStruct232) (matrix_linear_exists_lem_470 : InjStruct60) (mvpolyPolyDef_574 : SchemesCurvesStruct40) (matrix_linear_eq_lem_2540 : SchemesCurvesStruct120)
    {g r : ℕ} {a b B : ℝ}
    (hw : HeightWith g r a b B) : CanonicalHeightWith g 0 r a b B := by
  intro F E _ _ _ _ _ P C' p x' S hr hg hcard IsPolyCoeffNatDegLePred6 hbc hx hS m hm
  have hΔ : P.Δ = ∅ := Finset.card_eq_zero.mp hcard
  obtain ⟨j, hj⟩ := (G.val_fld_3682 F P.C).1 P.x
  obtain ⟨-, e, hpe, matrix_linear_eq_lem_5150⟩ := (mvpolyPolyDef_574 F E P.C).2 C' p hbc
  obtain ⟨j', hj', hreg, -⟩ := matrix_linear_eq_lem_5150 P.x j hj
  obtain rfl : x' = e P.x := witt_subspace_eq_lem_1748 matrix_linear_exists_lem_470
    (witt_subspace_eq_lem_3052 hpe P.x hx)
  have key := hw F E P.C P.x j S hr hg hj (witt_subspace_prop_of_prime_spectrum_lem_2 hS) m hm
  rw [← hreg, ← witt_subspace_iff_lem_98 m (fun i => i.elim0)] at key
  have := (matrix_linear_eq_lem_2540 E C' (e P.x) j' 0 m (fun i => i.elim0) (fun i => i.elim0) _ hj' hm
    (fun i => i.elim0)).mpr key
  have hT : p ⁻¹' (P.Δ : Set P.C.X) =
      Set.range (fun i : Fin 0 => (i.elim0 : C'.CoreArithmeticNs62).polynomial_rings_prop_lem_22) := by
    simp [hΔ]
  rw [hT]
  exact this

theorem witt_subspace_prop_lem_1002
    (G : PolynomialRingsStruct232) (matrix_linear_exists_lem_470 : InjStruct60) (mvpolyPolyDef_574 : SchemesCurvesStruct40) (matrix_linear_eq_lem_2540 : SchemesCurvesStruct120)
    {g r : ℕ} {n : ℕ} {a B : ℝ}
    (hc : CanonicalHeightWith g n r (1 + a) (1 + a) B) : FinrankInjStruct g n r a B := by
  intro F E _ _ _ _ _ P j y χ S hr hg hj h_inj_hyp_86 hΔ hχ hS
  obtain ⟨⟨C', p, hbc⟩, h_prod_mem_hyp_4⟩ := mvpolyPolyDef_574 F E P.C
  obtain ⟨-, e, hpe, matrix_linear_eq_lem_5150⟩ := h_prod_mem_hyp_4 C' p hbc
  obtain ⟨j', hj', hreg, zmodDef_48⟩ := matrix_linear_eq_lem_5150 P.x j hj
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := G.values E C' (e P.x) j' hj'
  have coeff_ne_zero_of_val_lem : ∀ i, e (y i) ≠ e P.x := by
    intro i h
    have h1 := witt_subspace_eq_lem_1048 hpe (y i)
    rw [h, witt_subspace_eq_lem_1048 hpe P.x] at h1
    apply P.off
    have h2 : P.x.polynomial_rings_prop_lem_22 ∈ (P.Δ : Set P.C.X) := by rw [hΔ, h1]; exact ⟨i, rfl⟩
    exact h2
  have hχ' : ∀ i, CombinatoricsGraphAnalyticNs j' (e (y i)) (ev ⟨e (y i), coeff_ne_zero_of_val_lem i⟩) := fun i =>
    (matrix_linear_eq_of_mvpoly_poly_lem_12 ⟨e (y i), coeff_ne_zero_of_val_lem i⟩ _).mpr rfl
  refine ⟨fun i => (ev ⟨e (y i), coeff_ne_zero_of_val_lem i⟩).comp (Subalgebra.equivOfEq _ _ hreg.symm).toAlgHom,
    witt_subspace_eq_lem_1244 hreg χ _ fun i => (zmodDef_48 (y i) (χ i) _ (hχ i)).mp (hχ' i),
      fun m hm => ?_⟩
  rw [witt_subspace_iff_lem_30]
  refine (matrix_linear_eq_lem_2540 E C' (e P.x) j' n m (fun i => e (y i)) _ _ hj' hm hχ').mp ?_
  have hcd := ((matrix_linear_exists_lem_470 F P n).2).mpr ⟨y, h_inj_hyp_86, hΔ⟩
  have key := hc F E P C' p (e P.x) S hr hg hcd.1 hcd.2 hbc
    (witt_subspace_eq_lem_1048 hpe P.x) hS m hm
  rw [hΔ, witt_subspace_eq_lem_1020 hpe] at key
  exact key

theorem witt_subspace_prop_lem_520
    (G : PolynomialRingsStruct232) (matrix_linear_exists_lem_470 : InjStruct60) (mvpolyPolyDef_574 : SchemesCurvesStruct40) (matrix_linear_eq_lem_2540 : SchemesCurvesStruct120)
    {g r : ℕ} {n : ℕ} {a B : ℝ}
    (hp : FinrankInjStruct g n r a B) : CanonicalHeightWith g n r (1 + a) (1 + a) B := by
  intro F E _ _ _ _ _ P C' p x' S hr hg hcard IsPolyCoeffNatDegLePred6 hbc hx hS m hm
  obtain ⟨y, h_inj_hyp_86, hΔ⟩ := ((matrix_linear_exists_lem_470 F P n).2).mp ⟨hcard, IsPolyCoeffNatDegLePred6⟩
  obtain ⟨j, hj⟩ := (G.val_fld_3682 F P.C).1 P.x
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := G.values F P.C P.x j hj
  have coeff_ne_zero_of_val_lem : ∀ i, y i ≠ P.x := by
    intro i h
    apply P.off
    have h2 : P.x.polynomial_rings_prop_lem_22 ∈ (P.Δ : Set P.C.X) := by rw [hΔ, ← h]; exact ⟨i, rfl⟩
    exact h2
  have hχ : ∀ i, CombinatoricsGraphAnalyticNs j (y i) (ev ⟨y i, coeff_ne_zero_of_val_lem i⟩) := fun i =>
    (matrix_linear_eq_of_mvpoly_poly_lem_12 ⟨y i, coeff_ne_zero_of_val_lem i⟩ _).mpr rfl
  obtain ⟨χ', h_step_hyp_50286, hle⟩ := hp F E P j y _ S hr hg hj h_inj_hyp_86 hΔ hχ hS
  obtain ⟨-, e, hpe, matrix_linear_eq_lem_5150⟩ := (mvpolyPolyDef_574 F E P.C).2 C' p hbc
  obtain ⟨j', hj', hreg, zmodDef_48⟩ := matrix_linear_eq_lem_5150 P.x j hj
  obtain rfl : x' = e P.x := witt_subspace_eq_lem_1748 matrix_linear_exists_lem_470
    (witt_subspace_eq_lem_3052 hpe P.x hx)
  have hχ' : ∀ i, CombinatoricsGraphAnalyticNs j' (e (y i))
      ((χ' i).comp (Subalgebra.equivOfEq _ _ hreg).toAlgHom) := fun i =>
    (zmodDef_48 (y i) _ _ (hχ i)).mpr
      (witt_subspace_eq_lem_2186 hreg (fun i => ev ⟨y i, coeff_ne_zero_of_val_lem i⟩) χ' h_step_hyp_50286 i)
  have := (matrix_linear_eq_lem_2540 E C' (e P.x) j' n m (fun i => e (y i)) _ _ hj' hm hχ').mpr
    ((witt_subspace_iff_lem_30 hreg χ' _).mpr (hle m hm))
  rw [hΔ, witt_subspace_eq_lem_1020 hpe]
  exact this

end

theorem witt_subspace_eq_lem_1158 : IsCoreArithmeticEqPred2472 := fun G matrix_linear_exists_lem_470 mvpolyPolyDef_574 matrix_linear_eq_lem_2540 _ _ _ _ _ =>
  ⟨⟨witt_subspace_prop_lem_486 G matrix_linear_exists_lem_470 mvpolyPolyDef_574 matrix_linear_eq_lem_2540,
      witt_subspace_prop_lem_434 G matrix_linear_exists_lem_470 mvpolyPolyDef_574 matrix_linear_eq_lem_2540⟩,
    fun _ => ⟨witt_subspace_prop_lem_1002 G matrix_linear_exists_lem_470 mvpolyPolyDef_574 matrix_linear_eq_lem_2540,
      witt_subspace_prop_lem_520 G matrix_linear_exists_lem_470 mvpolyPolyDef_574 matrix_linear_eq_lem_2540⟩⟩

end Arithmetic2.SmoothCurve
