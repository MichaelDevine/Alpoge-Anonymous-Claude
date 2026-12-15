import Proofs.ArtinGalois.Data2ArtinGalois50

noncomputable section

namespace Arithmetic2.Parshin.Data2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

section

variable {K : Type} [Field K] {A : Subfield K} (tr : LogStruct34 A) {f g : ConvexMeasureNs42 K → ℝ}

theorem ArtinGaloisClosureNs.convexMeasureDef_16 (h : MatrixLinearRingNs2 A f) : ArtinGaloisClosureNs A f := ⟨1, one_ne_zero, by simpa using h⟩

include tr

theorem ArtinGaloisClosureNs.all {ι : Type} [Finite ι] {f : ι → ConvexMeasureNs42 K → ℝ} (h : ∀ i, ArtinGaloisClosureNs A (f i)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i, MatrixLinearRingNs2 A fun τ => n * f i τ := by
  have := Fintype.ofFinite ι
  choose n h0 h using h
  refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.mpr fun i _ => h0 i, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  convert tr.int _ c (h i) using 2
  rw [hc]
  push_cast
  ring

theorem ArtinGaloisClosureNs.IsCoreArithmeticEqPred2 (hf : ArtinGaloisClosureNs A f) (hg : ArtinGaloisClosureNs A g) :
    ∃ n : ℕ, n ≠ 0 ∧ (MatrixLinearRingNs2 A fun τ => n * f τ) ∧ MatrixLinearRingNs2 A fun τ => n * g τ :=
  (ArtinGaloisClosureNs.all tr (f := ![f, g]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)).imp fun _ h => ⟨h.1, h.2 0, h.2 1⟩

theorem ArtinGaloisClosureNs.add (hf : ArtinGaloisClosureNs A f) (hg : ArtinGaloisClosureNs A g) : ArtinGaloisClosureNs A fun τ => f τ + g τ :=
  (hf.IsCoreArithmeticEqPred2 tr hg).imp fun _ h => ⟨h.1, by simpa only [mul_add] using tr.add _ _ h.2.1 h.2.2⟩

theorem ArtinGaloisClosureNs.core_arithmetic_prop_lem_12 (hf : ArtinGaloisClosureNs A f) (hg : ArtinGaloisClosureNs A g) : ArtinGaloisClosureNs A fun τ => f τ - g τ := (hf.IsCoreArithmeticEqPred2 tr hg).imp fun _ h =>
  ⟨h.1, by simpa only [sub_eq_add_neg, mul_add, mul_neg] using tr.add _ _ h.2.1 (tr.neg _ h.2.2)⟩

theorem ArtinGaloisClosureNs.abs_eq_lem_14 (hf : ArtinGaloisClosureNs A f) (hg : ArtinGaloisClosureNs A g) : ArtinGaloisClosureNs A fun τ => max (f τ) (g τ) := (hf.IsCoreArithmeticEqPred2 tr hg).imp fun n h =>
  ⟨h.1, by simpa only [mul_max_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) n)] using tr.max _ _ h.2.1 h.2.2⟩

theorem ArtinGaloisClosureNs.convex_measure_prop_lem_8 (hf : ArtinGaloisClosureNs A f) (hg : ArtinGaloisClosureNs A g) : ArtinGaloisClosureNs A fun τ => min (f τ) (g τ) := (hf.IsCoreArithmeticEqPred2 tr hg).imp fun n h =>
  ⟨h.1, by simpa only [mul_min_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) n)] using tr.min _ _ h.2.1 h.2.2⟩

theorem ArtinGaloisClosureNs.submodule_lt_lem {ι : Type} [Finite ι] {f : ι → ConvexMeasureNs42 K → ℝ} (h : ∀ i, ArtinGaloisClosureNs A (f i)) : ArtinGaloisClosureNs A fun τ => ⨅ i, f i τ :=
  (ArtinGaloisClosureNs.all tr h).imp fun n h =>
    ⟨h.1, by simpa only [Real.mul_iInf_of_nonneg (Nat.cast_nonneg n)] using tr.inf _ _ h.2⟩

theorem ArtinGaloisClosureNs.linear_recurrence_le_lem (hf : ArtinGaloisClosureNs A f) (q : ℚ) {c : ℝ} (e : c = q) : ArtinGaloisClosureNs A fun τ => c * f τ := by
  obtain ⟨n, h0, h⟩ := hf
  refine ⟨q.den * n, mul_ne_zero q.den_ne_zero h0, ?_⟩
  convert tr.int _ q.num h using 2
  rw [e, Rat.cast_def]
  push_cast
  field_simp

end

theorem artin_galois_eq_lem_894 (core_arithmetic_eq_lem_17194 : LinearRecurrenceNs8.CoreArithmeticNs134) {S : WittSubspaceNs8} {K : Type} [Field K] {A : Subfield K} {z : PolynomialRingsNs50 K S} (ν : ℕ)
    (m : ℕ → ℕ) (hz : z.IsSumExistsPred2 A) : MatrixLinearRingNs2 A fun τ => (z.map τ.φ).IsConvexMeasureLePred100 τ.v ν m := by
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106, val_fld_2816, -⟩ := hz
  have al := core_arithmetic_eq_lem_17194.alg K A
  have mvpolyPolyDef_182 := core_arithmetic_eq_lem_17194.mon K A
  have a0 : WittSubspaceNs1056 A fun _ => 0 := by simpa using al.nat 0
  have h1 (i t) : WittSubspaceNs1056 A fun τ => (z.map τ.φ).complex_analytic_eq_lem_98 ν i t := by
    rcases t with t | t | t
    · exact al.mul _ _ (al.sub _ _ (al.mul _ _ (al.atom _ (abelian_heights_eq_lem_2914 _ _).1) (al.atom _ (abelian_heights_eq_lem_2914 _ _).2))
        (al.mul _ _ (al.atom _ (abelian_heights_eq_lem_2914 _ _).1) (al.atom _ (abelian_heights_eq_lem_2914 _ _).2))) (al.atom _ (val_fld_1812 _ _))
    · simp only [PolynomialRingsNs50.complex_analytic_eq_lem_98, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (log_sum_prod_exists_lem _ _)) (al.atom _ (val_fld_5106 _ _)), a0]
    · exact al.mul _ _ (al.atom _ m1) (al.atom _ (val_fld_2816 _ _))
  refine (core_arithmetic_eq_lem_17194.trop K A).log _ (mvpolyPolyDef_182.max _ _ mvpolyPolyDef_182.one (mvpolyPolyDef_182.sup _ _ fun ⟨t, j⟩ => mvpolyPolyDef_182.mul _ _ (mvpolyPolyDef_182.atom _ (al.div _ _
    (al.det _ _ fun i l => ?_) (al.det _ _ fun i l => al.atom _ (val_fld_2816 _ _)))) ?_))
  · simp only [Matrix.updateRow_apply]
    split_ifs
    exacts [h1 _ _, al.atom _ (val_fld_2816 _ _)]
  · rcases t with t | t | t
    exacts [mvpolyPolyDef_182.inv _ (mvpolyPolyDef_182.pow _ _ (mvpolyPolyDef_182.atom _ (al.atom _ m1))), mvpolyPolyDef_182.inv _ (mvpolyPolyDef_182.atom _ (al.atom _ m1)), mvpolyPolyDef_182.zero]

theorem artin_galois_eq_lem_3738 (core_arithmetic_eq_lem_17194 : LinearRecurrenceNs8.CoreArithmeticNs134) (ce : IsArtinGaloisEqPred768) (matrix_linear_le_lem_368 : ArtinGaloisStruct340) : ArtinGaloisStruct578 := by
  intro K _ A S z J ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106, val_fld_2816, val_fld_4138, val_fld_5732⟩
  have al := core_arithmetic_eq_lem_17194.alg K A
  have mvpolyPolyDef_182 := core_arithmetic_eq_lem_17194.mon K A
  have tr := core_arithmetic_eq_lem_17194.trop K A
  have h1 := (matrix_linear_le_lem_368 K A).1
  have h2 (n) : ArtinGaloisClosureNs A fun τ => artin_galois_exists_lem_16 τ.v (z.map τ.φ).b (z.map τ.φ).u n := .convexMeasureDef_16 <|
    tr.log _ (mvpolyPolyDef_182.sup _ _ fun q => mvpolyPolyDef_182.sup _ _ fun σ => mvpolyPolyDef_182.atom _ (al.det _ _ fun i j => al.div _ _
      (al.sub _ _ (al.atom _ (log_sum_prod_exists_lem _ _)) (al.atom _ (log_sum_prod_exists_lem _ _))) (al.sub _ _ (al.atom _ (m1 _)) (al.atom _ (m1 _)))))
  have h3 (x) : ArtinGaloisClosureNs A fun τ => (z.map τ.φ).artinGaloisDef_322 J τ.v x := by
    obtain ⟨ν, κ⟩ := x
    obtain ⟨c1, c2⟩ := ce S K A (z.c ν) κ.ν (fun τ => wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ) (val_fld_5732 ν)
      fun w j => h1 _ _ w _ _ m1 abelian_heights_eq_lem_2914 j
    have matrix_linear_eq_lem_12938 : ArtinGaloisClosureNs A fun τ => tau_2 τ.v ((z.map τ.φ).c ν).q :=
      .convexMeasureDef_16 (tr.max _ _ tr.zero (tr.neg _ (tr.log _ (mvpolyPolyDef_182.atom _ (al.atom _ (val_fld_5732 ν).1)))))
    have combinatoricsGraphDef_634 := matrix_linear_eq_lem_12938.linear_recurrence_le_lem tr ((κ.2.2 : ℕ) / (J + 1)) (c := κ.α) (by simp [WittSubspaceNs18.α])
    have combinatoricsGraphDef_290 := matrix_linear_eq_lem_12938.linear_recurrence_le_lem tr (3 * (((κ.2.2 : ℕ) / (J + 1)) ^ 2 * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℚ))) (c := 3 * κ.z)
      (by simp [WittSubspaceNs18.z, WittSubspaceNs18.α])
    exact ((((((ArtinGaloisClosureNs.convexMeasureDef_16 c1).abs_eq_lem_14 tr ((h2 1).core_arithmetic_prop_lem_12 tr combinatoricsGraphDef_634)).add tr (h2 _)).core_arithmetic_prop_lem_12 tr (h2 1)).linear_recurrence_le_lem tr (2 * S.g - 2)
      (by simp)).add tr combinatoricsGraphDef_290).add tr ((ArtinGaloisClosureNs.convexMeasureDef_16 (tr.add _ _ c2 (artin_galois_eq_lem_894 core_arithmetic_eq_lem_17194 κ.ν κ.m (val_fld_5732 ν)))).linear_recurrence_le_lem tr S.A (by simp))
  have h4 : ArtinGaloisClosureNs A fun τ => (z.map τ.φ).artinGaloisDef_808 J τ.v := ((h2 _).linear_recurrence_le_lem tr (2 * S.g - 2) (by simp)).convex_measure_prop_lem_8 tr (.submodule_lt_lem tr h3)
  exact ⟨h4, ((h4.linear_recurrence_le_lem tr (S.m * (S.m - 1) / 2) (by simp)).add tr (.convexMeasureDef_16
    (tr.log _ (core_arithmetic_eq_lem_17194.mat K _ A _ (fun τ => z.V.map τ.φ) _ (fun i j => al.atom _ (val_fld_2816 i j)) (h1 _ _ _ _ _ m1 val_fld_1812)).1))).core_arithmetic_prop_lem_12 tr
    (.convexMeasureDef_16 (tr.log _ (core_arithmetic_eq_lem_17194.mat K _ A _ (fun τ => z.V₁.map τ.φ) _ (fun i j => al.atom _ (val_fld_4138 i j)) (h1 _ _ _ _ _ m1 val_fld_5106)).1))⟩

theorem tot_deg_ne_zero_lem_2 (ad : DegStruct10) (IsMatrixLinearExistsPred212 : LinearRecurrenceNs8.CoreArithmeticNs134) (sp : CoreArithmeticNs48.CoreArithmeticNs134) (mvpoly_poly_ideal_mem_lem_34 : IsFinrankLePred) (matrix_linear_le_lem_368 : ArtinGaloisStruct578) (ta : Tangent2) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs1034)
    (polynomial_rings_eq_lem_4466 : IsArtinGaloisEventuallyPred16) : ArtinGaloisDegreeNs := by
  intro I U K _ _ _ φ κ _ a hφ halg S F _ _ _ D J n' p A hD hn htan hmem ε hε
  obtain ⟨h0, n, n0, h⟩ := matrix_linear_le_lem_368 K A S D.abelian_heights_le_lem_14 J hmem
  have n1 : (0 : ℝ) < n := by positivity
  obtain ⟨C, Z, IsConvexMeasureExistsPred82, hC⟩ := IsMatrixLinearExistsPred212.transfer I U K φ κ a hφ halg A _ h (fun L Ω _ _ _ t hB i => by
    have := hB.closed
    have artin_galois_le_lem_818 := ad.mean L Ω t hB
    have sum_eq_lem_636 {f} (h : ArtinGaloisClosureNs A f) : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => f ⟨Ω, i, IsIntegralExistsPred b.1⟩ := by
      obtain ⟨n, n0, h⟩ := h
      have := (IsMatrixLinearExistsPred212.artin_galois_eq_lem_4804 K L Ω t hB i).1 A _ h
      simpa [n0] using artin_galois_le_lem_818.map₂ (fun a _ => (n : ℝ)⁻¹ * a) _ _ (by simp) this this
    obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend K F).1 Ω i
    obtain ⟨X, hX⟩ := sp.frames _ _ K F Ω _ _ _ hl D.X
    obtain ⟨σ, hσ⟩ := sp.card_le_lem_860 _ _ K F Ω _ _ _ hl
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((polynomial_rings_eq_lem_4466 _ _ K F Ω _ _ _ hl D.X X σ hX hσ S D rfl hD).and
      ((ta K S.s S.r n' p D.b D.u).2 _ Ω _ _ hl.const)).exists
    have h4 := polynomial_rings_eq_lem_2166 S Ω F' _ h1 L t J n' p hB hn (h3.mpr htan)
    rw [h2] at h4
    exact (mul_nonneg n1.le (h4 (sum_eq_lem_636 h0))).trans_eq (artin_galois_le_lem_818.val_fld_2324.smul n _ (sum_eq_lem_636 ⟨n, n0, h⟩)).symm) (n * ε) (by positivity)
  refine ⟨C / n, Z, IsConvexMeasureExistsPred82, hC.mono fun i hi E _ _ _ T hT => ?_⟩
  obtain ⟨h1, h2⟩ := hi E T hT
  have h3 : mvpolyPolyDef_48 T fun v => (D.abelian_heights_le_lem_14.map (φ i)).artinGaloisDef_1260 J v := h1.subset fun v core_arithmetic_eq_lem_15176 => mul_ne_zero n1.ne' core_arithmetic_eq_lem_15176
  refine ⟨h3, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h2.trans_eq ((mvpoly_poly_ideal_mem_lem_34 E T).2.2.1 _ n h3).2)) n1⟩
  field_simp

end Arithmetic2.Parshin.Data2.ArtinGaloisNs1314
