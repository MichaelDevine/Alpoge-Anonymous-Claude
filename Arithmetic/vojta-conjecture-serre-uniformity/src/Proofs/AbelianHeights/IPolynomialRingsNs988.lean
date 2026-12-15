module
public import Proofs.PolynomialRings.IWittSubspaceLe
public import Proofs.ArtinGalois.ICoreArithmetic80
public import Proofs.CoreArithmetic.CorollariesLogLe1584
public import Proofs.AbelianHeights.CorollariesLogHeightFinrankPart5
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumAbs
public import Proofs.WittSubspace.CorollariesInfPlaceProdPart2

@[expose] public section

open Corollaries AbcStatement UpperHalfPlane Matrix Finset Real Module NumberField IsDedekindDomain
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.I
open H A
noncomputable section
variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L]

def PolynomialRingsNs988 (p : ℕ) (τ : ℍ) : Set ℂ := {z | z ^ 3 = discrMatrixDef τ} ∪ {z | z ^ 2 = discrMatrixDef τ - 1728} ∪ (matrixDerivDef_4 p · τ) '' {a | a ≠ 0}

theorem abs_eq_lem_1448 (τ : ℍ) : (PolynomialRingsNs988 p τ).Finite :=
  have h : ∀ (n : ℕ) (t : ℂ), {z | z ^ (n + 1) = t}.Finite := fun n t =>
    (Polynomial.nthRoots (n + 1) t).finite_toSet.subset fun _ => (Polynomial.mem_nthRoots n.succ_pos).2
  ((h 2 _).union (h 1 _)).union (Set.toFinite _)

theorem abs_mem_lem_310 {τ : ℍ} (h : IsIntegral ℚ (discrMatrixDef τ)) : ∀ z ∈ PolynomialRingsNs988 p τ, IsIntegral ℚ z := fun z hz => artin_galois_mem_lem_454 fun O o => by
  rcases hz with (e | e) | ⟨a, ha, rfl⟩
  · exact val_ne_zero_lem_8 (n := 3) (by simp) (e.out ▸ o _ h)
  · exact val_ne_zero_lem_8 (n := 2) (by simp) (e.out ▸ sub_mem (o _ h) (natCast_mem O 1728))
  · exact polynomial_rings_mem_of_zmod_lem (o _ (by simpa using isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (6 * p)⁻¹))) (o _ h) ha

theorem polynomial_rings_eq_lem_3886 {F : Subfield ℂ} {τ : ℍ} (h : PolynomialRingsNs988 p τ ⊆ F) {Q : MatrixLinearNs718} (c : WithoutComplexMultiplication Q.τ) (e : discrMatrixDef Q.τ = discrMatrixDef τ) :
    Q.c₄ ∈ F ∧ Q.c₆ ∈ F ∧ discrMatrixDef τ ∈ F ∧ ∀ a b, b ≠ 0 → matrixDerivDef_4 p a Q.τ = matrixDerivDef_4 p b τ → Q.x p a ∈ F := by
  have polynomial_rings_le_lem_1128 : Q.c₄ ∈ F := h (.inl (.inl ((core_arithmetic_eq_lem_8390 Q).symm.trans e)))
  have polynomial_rings_exists_lem_148 : Q.c₆ ∈ F := h (.inl (.inr (e ▸ (core_arithmetic_eq_lem_692 Q).symm)))
  refine ⟨polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_148, e ▸ core_arithmetic_eq_lem_8390 Q ▸ pow_mem polynomial_rings_le_lem_1128 3, fun a b hb x => ?_⟩
  have polynomial_rings_le_lem_1608 : Q.c₄ ≠ 0 := fun z => (artin_galois_ne_zero_lem_398 c).1 (by simp [core_arithmetic_eq_lem_8390, z])
  have polynomial_rings_le_lem_1080 : Q.c₆ ≠ 0 := fun z => (artin_galois_ne_zero_lem_398 c).2 (sub_eq_zero.1 (by simp [core_arithmetic_eq_lem_692, z]))
  have := coreArithmeticDef_1432 (N := p)
  convert div_mem (h (.inr ⟨b, hb, x.symm⟩)) (mul_mem (mul_mem (natCast_mem F (12 * p)) polynomial_rings_le_lem_1128) polynomial_rings_exists_lem_148) using 1
  rw [abelian_heights_eq_lem_1064]; push_cast; field_simp

theorem zeta {O : ValuationSubring ℂ} (h : O.valuation p = 1) {a b : ZMod p}
    (n : O.valuation (ZMod.stdAddChar a - ZMod.stdAddChar b) < 1) : a = b := by
  by_contra c
  have m : ∀ x : ZMod p, O.valuation (ZMod.stdAddChar x) ≤ 1 := fun x => witt_subspace_le_of_fin_place_ideal_lem_2 (val_ne_zero_lem_8 (Fact.out : p.Prime).ne_zero (by
    rw [← AddChar.map_nsmul_eq_pow]; simp [one_mem]))
  have k : ∀ i : ℕ, O.valuation (ZMod.stdAddChar ((i : ZMod p) * (a - b)) - 1) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := core_arithmetic_prop_lem_1956 ((map_mul _ _ _).trans_le (mul_le_one' (m _) (m _))) (m (-b)) (core_arithmetic_prop_lem_1956 (m _) (m b) ih n)
        (show O.valuation (ZMod.stdAddChar (-b) - _) < 1 by simp)
      simp only [one_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one] at this
      convert this using 4
      push_cast; ring
  have := Valuation.map_sum_lt O.valuation one_ne_zero fun (x : ZMod p) (_ : x ∈ univ) => k x.val
  simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), sub_eq_zero, c, h] at this

theorem artin_galois_eq_zero_lem_4 {w : HeightOneSpectrum (𝓞 L)} {x : L} (h : x ≠ 0) : w.valuation L x = WithZero.exp (-valPrimeSpectrumDef_6 w x) := by
  rw [valPrimeSpectrumDef_6, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 h)]

theorem val_eq_lem_368 (w : HeightOneSpectrum (𝓞 L)) {n : ℕ} (h : ¬F.matrixMatrixDef_14 w ∣ n) : w.valuation L n = 1 := by
  simpa using F.val_eq_lem w (mt (F.polynomial_rings_mem_of_log_lem w n).1 h)

abbrev ConvexMeasureSitesNs2 (p : ℕ) (ι : L →+* ℂ) (j j' : L) (P : MatrixLinearNs718) (w : HeightOneSpectrum (𝓞 L)) (s : Finset MatrixLinearNs718) (k : MatrixLinearNs718 → ℕ) : Prop :=
  P ∉ s ∧ Set.InjOn (fun Q : MatrixLinearNs718 => (Q.c₄, Q.c₆)) (insert P s : Finset MatrixLinearNs718) ∧ ∀ Q ∈ s,
    valPrimeSpectrumDef_6 w (6 * p : L) = 0 ∧ 0 ≤ valPrimeSpectrumDef_6 w j ∧ 0 ≤ valPrimeSpectrumDef_6 w j' ∧ 1 ≤ k Q ∧ TensorLiouvilleNs68 ι w (k Q) Q.c₄ P.c₄ ∧
      TensorLiouvilleNs68 ι w (k Q) Q.c₆ P.c₆ ∧ ∀ a, a ≠ 0 → TensorLiouvilleNs68 ι w 1 (Q.x p a) (P.x p a)

theorem norm_iff_lem [IsGalois ℚ L] (hW : TensorLiouvilleNs200) (hE : Ext) (hC : ArtinGaloisNs4) (Φ : MatrixLinearNs1182) (hp : 37 ≤ p) (ι : L →+* ℂ) {τ : ℍ} (c : WithoutComplexMultiplication τ)
    {j : L} (hj : ι j = discrMatrixDef τ) {T : Type} {Q : T → MatrixLinearNs718} {U : T → Sub p} {j' : T → L} (hj' : ∀ t, ι (j' t) = discrMatrixDef (Q t).τ)
    (polynomial_rings_iff_lem_290 : ∀ ρ : ℂ ≃+* ℂ, ∃ t N, N ∈ U t ∧ ρ (discrMatrixDef τ) = discrMatrixDef (Q t).τ ∧
      (∀ a, a ≠ 0 → ρ (matrixDerivDef_4 p a τ) = matrixDerivDef_4 p (N *ᵥ a) (Q t).τ) ∧ ρ (zmodDef_408 p) = zmodDef_408 p ^ N.det.val)
    (w : HeightOneSpectrum (𝓞 L)) {y : ℕ} (ly : F.matrixMatrixDef_14 w ^ 2 ≤ y) (core_arithmetic_eq_lem_23628 : ¬F.matrixMatrixDef_14 w ∣ 6 * p)
    (abelianHeightsDef_526 : zmodDef_408 p ∈ ι.fieldRange) (r1 : PolynomialRingsNs988 p τ ⊆ ι.fieldRange) (r2 : ∀ t, PolynomialRingsNs988 p (Q t).τ ⊆ ι.fieldRange)
    (matrix_linear_le_lem_238 : ∀ B, PolynomialRingsNs988 p (mvpolyPolyAbsDef_84 (F.matrixMatrixDef_14 w) B τ) ⊆ ι.fieldRange) (ex : ∀ t X, CoreArithmeticNs3616 X τ (Q t).τ → X.det ≠ F.matrixMatrixDef_14 w)
    (fx : ∀ ρ, IsCoreArithmeticLePred428 w ρ → ρ j = j) (v0 : w.valuation L j = 1) (v1 : w.valuation L (j - 1728) = 1) :
    ∃ t s k, ConvexMeasureSitesNs2 p ι j (j' t) (Q t) w s k ∧ (primeSpectrumIdealPrimeSpectrumDef_10 w : ℝ) ≤ ∑ R ∈ s, (lo y (U t) τ R.τ * k R : ℝ) := by
  have hl := F.ideal_prime_eq_lem_48 w
  obtain ⟨O, o⟩ := (hW L).2.2.2 ι w
  have lt : ∀ x, O.valuation (ι x) < 1 ↔ w.valuation L x < 1 := fun x => O.mem_nonunits_iff.symm.trans (o x).2
  have le : ∀ x z, z ≠ 0 → (O.valuation (ι x) ≤ O.valuation (ι z) ↔ w.valuation L x ≤ w.valuation L z) := fun x z h => by
    rw [← div_le_one₀ (by simpa [zero_lt_iff] using h), ← div_le_one₀ (b := w.valuation L z) (by simpa [zero_lt_iff] using h),
      ← map_div₀, ← map_div₀, ← map_div₀, O.valuation_le_one_iff, (o _).1]
  have eq : ∀ x, w.valuation L x = 1 → O.valuation (ι x) = 1 := fun x h =>
    le_antisymm (witt_subspace_le_of_fin_place_ideal_lem_2 ((o x).1.2 h.le)) (not_lt.1 (mt (lt x).1 h.not_lt))
  obtain ⟨σ, f1, f2⟩ := convexMeasureDef_12 w
  obtain ⟨ρ, hρ⟩ := (hE L ι).1 (ι.comp σ.toRingEquiv.toRingHom)
  have fr : ∀ z ∈ ι.fieldRange, z ∈ O → O.valuation (ρ z - z ^ F.matrixMatrixDef_14 w) < 1 := by
    rintro _ ⟨x, rfl⟩ h
    simpa [hρ] using (lt _).2 (f1 x ((o x).1.1 h))
  obtain ⟨t, N, hN, e, ex', ζ⟩ := polynomial_rings_iff_lem_290 ρ
  obtain ⟨P, rfl⟩ := core_arithmetic_eq_lem_3526 τ
  have v6 := val_eq_lem_368 w core_arithmetic_eq_lem_23628
  have h : (6 * p : ℂ)⁻¹ ∈ O := by simpa [map_ofNat] using (o (6 * p : ℕ)⁻¹).1.2 (by rw [map_inv₀, v6, inv_one])
  have u0 := eq _ v0
  have u1 := eq _ v1
  have core_arithmetic_eq_lem_20322 := core_arithmetic_eventually_of_cont_lem (by rw [map_pow, u0, one_pow]) (fr _ ⟨_, rfl⟩ (val_ne_zero_lem_46 u0.le))
  have wittMvpolyPolyDef_84 := core_arithmetic_eventually_of_cont_lem (by rw [map_pow, u1, one_pow]) (fr _ ⟨_, rfl⟩ (val_ne_zero_lem_46 u1.le))
  simp only [map_sub, map_ofNat, hj, e] at u0 u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
  have h_mem_hyp_1760 := val_ne_zero_lem_46 u0.le
  have artinGaloisDef_1574 : w.valuation L (j' t) = 1 := le_antisymm ((o _).1.1 (val_ne_zero_lem_46 (hj' t ▸ core_arithmetic_eq_lem_20322.le))) (not_lt.1 fun z =>
    core_arithmetic_eq_lem_20322.not_lt (hj' t ▸ (lt _).2 z))
  rw [core_arithmetic_eq_lem_8390, map_pow, pow_eq_one_iff_left (by simp)] at u0 core_arithmetic_eq_lem_20322
  rw [core_arithmetic_eq_lem_692, map_pow, pow_eq_one_iff_left (by simp)] at u1 wittMvpolyPolyDef_84
  have convexMeasureDef_642 : (F.matrixMatrixDef_14 w : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have cont_eq_lem_108 : N.det = F.matrixMatrixDef_14 w := zeta (matrix_linear_le_lem_16 h).2.2 (by
    have := fr _ abelianHeightsDef_526 (combinatorics_graph_mem_lem_222 (N := p) (Subring.subset_closure rfl))
    rwa [ζ, zmodDef_408, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_one, nsmul_one,
      ZMod.natCast_zmod_val] at this)
  obtain ⟨S, s1, s2⟩ := core_arithmetic_eq_lem_236 Φ hl core_arithmetic_eq_lem_23628 (by simpa using (lt _).2 (F.val_ne_zero_lem_36 w)) h u0 u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 cont_eq_lem_108
    (fun a ha => ex' a ha ▸ fr _ (r1 (.inr ⟨a, ha, rfl⟩)) (polynomial_rings_mem_of_zmod_lem h h_mem_hyp_1760 ha))
    (by simpa [← e, ← hj, hρ] using (le _ _ convexMeasureDef_642).2 (f2 j v0.le fx))
  have : Nonempty MatrixLinearNs718 := ⟨P⟩
  choose! R X x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 core_arithmetic_le_lem_2382 core_arithmetic_le_lem_2118 core_arithmetic_le_lem_1870 using fun B b => (s2 B b).2
  have ne : ∀ B ∈ S, discrMatrixDef (R B).τ ≠ discrMatrixDef (Q t).τ := fun B b z => by
    obtain ⟨g, z⟩ := (core_arithmetic_eq_lem_20694.1.2 _ _).1 z
    exact ex t _ (z ▸ det_eq_lem_206 (matrix_linear_eq_lem_12986 g _) (x1 B b)) (by rw [det_mul, g.2, one_mul, core_arithmetic_le_lem_5742 B b])
  have inj : ∀ B ∈ S, ∀ B' ∈ S, discrMatrixDef (R B).τ = discrMatrixDef (R B').τ → B = B' := fun B b B' b' z =>
    inj_eq_of_prime_lem_2 hl c ((core_arithmetic_le_lem_306 B b).symm.trans (z.trans (core_arithmetic_le_lem_306 B' b')))
  have g1 := fun B b => polynomial_rings_eq_lem_3886 (matrix_linear_le_lem_238 B) (D.core_arithmetic_eq_lem_17518 c (x1 B b)) (core_arithmetic_le_lem_306 B b)
  have g2 := polynomial_rings_eq_lem_3886 (r2 t) (D.core_arithmetic_eq_lem_13136 hC c e) rfl
  obtain ⟨d, hd⟩ : ∃ d : MatrixLinearNs718 → L, ∀ B ∈ S, ι (d (R B)) = discrMatrixDef (R B).τ - discrMatrixDef (Q t).τ :=
    ⟨fun R => Function.invFun ι (discrMatrixDef R.τ - discrMatrixDef (Q t).τ), fun B b =>
      Function.invFun_eq (sub_mem (core_arithmetic_le_lem_306 B b ▸ (g1 B b).2.2.1) g2.2.2.1)⟩
  have d0 : ∀ B ∈ S, d (R B) ≠ 0 := fun B b z => ne B b (sub_eq_zero.1 (by rw [← hd B b, z, map_zero]))
  have d1 : ∀ B ∈ S, 0 < valPrimeSpectrumDef_6 w (d (R B)) := fun B b => by
    have := (lt _).1 (hd B b ▸ core_arithmetic_le_lem_306 B b ▸ (s2 B b).1)
    rwa [artin_galois_eq_zero_lem_4 (d0 B b), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero] at this
  have cg : ∀ B ∈ S, ∀ z z', z - z' ∈ ι.fieldRange → O.valuation (z - z') = O.valuation (discrMatrixDef (R B).τ - discrMatrixDef (Q t).τ) →
      TensorLiouvilleNs68 ι w (valPrimeSpectrumDef_6 w (d (R B))).toNat z z' := fun B b z z' ⟨a, ha⟩ k => ⟨a, ha, by
    rw [Int.toNat_of_nonneg (d1 B b).le, ← artin_galois_eq_zero_lem_4 (d0 B b), ← le _ _ (d0 B b), hd B b, ← k]
    exact (congrArg _ ha).le⟩
  refine ⟨t, S.image R, fun R => (valPrimeSpectrumDef_6 w (d R)).toNat, ⟨fun z => ?_, fun a ha b hb z => ?_, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨B, b, z⟩ := mem_image.1 z
    exact ne B b (by rw [z])
  · have z : discrMatrixDef a.τ = discrMatrixDef b.τ := by rw [core_arithmetic_eq_lem_8390, core_arithmetic_eq_lem_8390, (Prod.mk.inj z).1]
    simp only [coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, mem_coe] at ha hb
    rcases ha with rfl | ⟨B, x, rfl⟩ <;>      rcases hb with rfl | ⟨B', x', rfl⟩
    exacts [rfl, absurd z.symm (ne _ x'),     absurd z (ne _ x), congrArg R (inj _ x _ x' z)]
  · obtain ⟨B, b, rfl⟩ := mem_image.1 ha
    refine ⟨by simpa [valPrimeSpectrumDef_6] using congrArg WithZero.log v6, by simp [valPrimeSpectrumDef_6, v0], by simp [valPrimeSpectrumDef_6, artinGaloisDef_1574],
      Int.lt_toNat.2 (d1 B b), cg B b _ _ (sub_mem (g1 B b).1 g2.1) (core_arithmetic_le_lem_2382 B b),
      cg B b _ _ (sub_mem (g1 B b).2.1 g2.2.1) (core_arithmetic_le_lem_2118 B b), fun a ha => ?_⟩
    obtain ⟨k, a', n, z⟩ := core_arithmetic_le_lem_1870 B b a ha
    obtain ⟨x, hx⟩ := sub_mem ((g1 B b).2.2.2 a a' n z) (g2.2.2.2 a a ha rfl)
    refine ⟨x, hx, ?_⟩
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    have := (lt x).1 (hx ▸ k)
    rw [artin_galois_eq_zero_lem_4 x0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    rw [artin_galois_eq_zero_lem_4 x0, WithZero.exp_le_exp]; omega
  · rw [prod_congr rfl fun B b => by rw [← core_arithmetic_le_lem_306 B b, ← hd B b], ← map_prod, ← map_prod, ← map_natCast ι, le _ _ convexMeasureDef_642,
      artin_galois_eq_zero_lem_4 convexMeasureDef_642, artin_galois_eq_zero_lem_4 (prod_ne_zero_iff.2 d0), WithZero.exp_le_exp, neg_le_neg_iff, F.sum_prod_mem_lem_44 _ _ _ d0] at s1
    rw [sum_image fun B b B' b' z => inj B b B' b' (by rw [z])]
    refine (Int.cast_le.2 s1).trans ?_
    push_cast
    refine sum_le_sum fun B b => ?_
    rw [← Int.cast_natCast (Int.toNat _), Int.toNat_of_nonneg (d1 B b).le]
    refine le_mul_of_one_le_left (Int.cast_nonneg (d1 B b).le) (Nat.one_le_cast.2 (matrix_linear_le_of_det_lem_4 c (x1 B b) (fun z => core_arithmetic_eq_lem_23628 ?_)
      (core_arithmetic_le_lem_5916 B b ▸ hN) (by omega) (by rw [core_arithmetic_le_lem_5742 B b]; exact_mod_cast (by simpa using ly))))
    rw [← core_arithmetic_le_lem_5916 B b, z, det_zero, eq_comm, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out hl] at cont_eq_lem_108
    exact cont_eq_lem_108 ▸ dvd_mul_left _ _

theorem sum_mem_of_prime_spectrum_supp_lem {ι : Type} (s : Finset ι) (b : ι → HeightOneSpectrum (𝓞 L) → ℝ) (h : ∀ i ∈ s, (b i).support.Finite) :
    card_le_lem_14 (∑ i ∈ s, b i) = ∑ i ∈ s, card_le_lem_14 (b i) := by
  simp only [card_le_lem_14, Finset.sum_apply, sum_mul, ← sum_div]
  rw [finsum_sum_comm]
  exact fun i hi => (h i hi).subset fun w => left_ne_zero_of_mul

theorem log_height_finrank_le_lem_58 (x : L) : card_le_lem_14 (fun w => max 0 (valPrimeSpectrumDef_6 w x : ℝ)) ≤ ht x := by
  rw [card_le_lem_14, div_le_iff₀' (Nat.cast_pos.2 finrank_pos), show ht x = ht x⁻¹ by rw [ht, ht, Height.logHeight₁_inv],
    log_height_finrank_ne_zero_lem_8]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => posLog_nonneg) (le_of_eq ?_)
  simp [valPrimeSpectrumDef_6]

end
end AbelianHeightsNs304.I
