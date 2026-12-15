module
public import Proofs.AbelianHeights.AbelianHeightsNs526ConvexMeasureNs764
public import Proofs.MatrixLinear.AbelianHeightsNs340PolynomialRingsIdeal
public import Proofs.AbelianHeights.MatrixLinearNs1212IdealMem256
public import Proofs.AbelianHeights.ArtinGaloisNs2892AbelianHeights132

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Dual

open NumberField IsDedekindDomain Neron
open scoped NNReal

namespace AbelianHeightsNs526

section CoreArithmeticNs2054

variable {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {g : ℕ}

def AbelianHeightsConstantsNs (v : Valuation F ℝ≥0) (T : Fin g → F) (f : F) : Prop :=
  ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧
    KaehlerDifferential.D ArtinGaloisStruct462 F f = ∑ i, a i • KaehlerDifferential.D ArtinGaloisStruct462 F (T i)

theorem abelian_heights_prop_lem_540 (v : Valuation F ℝ≥0) (T : Fin g → F) (c : ArtinGaloisStruct462) :
    AbelianHeightsConstantsNs v T (algebraMap ArtinGaloisStruct462 F c) :=
  ⟨0, fun _ => by simp, by simp⟩

variable {v : Valuation F ℝ≥0} {T : Fin g → F} {x y : F}

theorem AbelianHeightsConstantsNs.add (hx : AbelianHeightsConstantsNs v T x) (hy : AbelianHeightsConstantsNs v T y) : AbelianHeightsConstantsNs v T (x + y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a + b, fun i => (Valuation.map_add _ _ _).trans (max_le (ha i) (hb i)), ?_⟩
  rw [map_add, hxa, hyb, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_smul]

theorem AbelianHeightsConstantsNs.mul (hx : AbelianHeightsConstantsNs v T x) (hy : AbelianHeightsConstantsNs v T y) (hx1 : v x ≤ 1) (hy1 : v y ≤ 1) :
    AbelianHeightsConstantsNs v T (x * y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨fun i => x * b i + y * a i, fun i => (Valuation.map_add _ _ _).trans (max_le ?_ ?_), ?_⟩
  · rw [map_mul]; exact mul_le_one' hx1 (hb i)
  · rw [map_mul]; exact mul_le_one' hy1 (ha i)
  · rw [Derivation.leibniz, hxa, hyb, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    simp only [smul_smul, add_smul]

theorem AbelianHeightsConstantsNs.core_arithmetic_eq_lem_90 (hx : AbelianHeightsConstantsNs v T x) (h1 : v x = 1) : AbelianHeightsConstantsNs v T x⁻¹ := by
  obtain ⟨a, ha, hxa⟩ := hx
  refine ⟨fun i => -x⁻¹ ^ 2 * a i, fun i => ?_, ?_⟩
  · rw [map_mul, Valuation.map_neg, map_pow, map_inv₀, h1, inv_one, one_pow, one_mul]
    exact ha i
  · rw [Derivation.leibniz_inv, hxa, Finset.smul_sum]
    simp only [smul_smul]

theorem abelian_heights_prop_of_prime_spectrum_lem_38 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {a : L →+* ArtinGaloisStruct462}
    {ψ : K →+* F} (polynomial_rings_eq_lem_148 : SchemesCurvesNs520 a ψ) {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K}
    {T : Fin g → K} (hch : IsChart w O T) (core_arithmetic_eq_lem_15176 : ∀ z ∈ O, v (ψ z) ≤ 1) {z : K} (hz : z ∈ O) :
    AbelianHeightsConstantsNs v (ψ ∘ T) (ψ z) := by
  obtain ⟨c, hc, hD⟩ := hch.span z hz
  letI : Algebra L ArtinGaloisStruct462 := a.toAlgebra
  letI : Algebra K F := ψ.toAlgebra
  letI : Algebra L F := (ψ.comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L ArtinGaloisStruct462 F := IsScalarTower.of_algebraMap_eq fun y => RingHom.congr_fun polynomial_rings_eq_lem_148.1 y
  exact ⟨fun i => ψ (c i), fun i => core_arithmetic_eq_lem_15176 _ (hc i),
    ArtinGaloisNs2892.sum_eq_lem_360 (L₄ := ArtinGaloisStruct462) (val_fld_1698 := F) T z c hD⟩

end CoreArithmeticNs2054

section Constants

theorem abelian_heights_le_lem_412 (s : ArtinGaloisDefsNs6) {L : Type} [Field L] [NumberField L] (a : L →+* ArtinGaloisStruct462) (r : 𝓞 L) :
    s.v (a r) ≤ 1 := by
  have hint : IsIntegral ℤ (a r) := (RingOfIntegers.isIntegral_coe r).map a.toIntAlgHom
  exact (Valuation.integer.integers s.v).mem_of_integral (hint.tower_top (A := s.v.integer))

theorem abelian_heights_iff_lem_78 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)
    {x : K} (hx : x ≠ 0) : u x < 1 ↔ ¬ u x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff u).2 hx)), not_le]

theorem val_iff_of_prime_spectrum_lem_32 {s : ArtinGaloisDefsNs6} {L : Type} [Field L] [NumberField L] {a : L →+* ArtinGaloisStruct462}
    {w : HeightOneSpectrum (𝓞 L)} (hw : s.WittSubspaceWeightNs2 a w) (c : L) : s.v (a c) < 1 ↔ w.valuation L c < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [abelian_heights_iff_lem_78 _ ((map_ne_zero a).2 hc), abelian_heights_iff_lem_78 _ hc, ← map_inv₀, hw]

theorem convex_measure_le_lem_4236 (s : ArtinGaloisDefsNs6) {L : Type} [Field L] [NumberField L] (a : L →+* ArtinGaloisStruct462) :
    ∃ w : HeightOneSpectrum (𝓞 L), s.WittSubspaceWeightNs2 a w := by
  classical
  let f : 𝓞 L →+* ArtinGaloisStruct462 := a.comp (algebraMap (𝓞 L) L)
  have hle : ∀ r, s.v (f r) ≤ 1 := abelian_heights_le_lem_412 s a
  let P : Ideal (𝓞 L) :=
    { carrier := {r | s.v (f r) < 1}
      add_mem' := fun {x y} (hx : s.v (f x) < 1) (hy : s.v (f y) < 1) => show s.v (f (x + y)) < 1 by
        rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
      zero_mem' := show s.v (f 0) < 1 by simp
      smul_mem' := fun c x (hx : s.v (f x) < 1) => show s.v (f (c * x)) < 1 by
        rw [map_mul, map_mul]; exact (mul_le_of_le_one_left' (hle c)).trans_lt hx }
  have hmem : ∀ r, r ∈ P ↔ s.v (f r) < 1 := fun _ => Iff.rfl
  have hP : P.IsPrime := by
    refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
    · have h1 := (hmem 1).1 (h ▸ Submodule.mem_top)
      simp at h1
    · by_contra coeff_ne_zero_of_val_lem
      simp only [not_or, hmem, not_lt] at coeff_ne_zero_of_val_lem
      have h2 := (hmem _).1 hxy
      rw [map_mul, map_mul, le_antisymm (hle x) coeff_ne_zero_of_val_lem.1, le_antisymm (hle y) coeff_ne_zero_of_val_lem.2, one_mul] at h2
      exact lt_irrefl _ h2
  have hp : (s.p : ArtinGaloisStruct462) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
  have coeff_ne_zero_of_val_lem : P ≠ ⊥ := by
    intro h
    have hpP : (s.p : 𝓞 L) ∈ P := (hmem _).2 (by rw [map_natCast]; exact s.lt)
    rw [h, Ideal.mem_bot] at hpP
    have := congrArg f hpP
    rw [map_natCast, map_zero] at this
    exact hp this
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hP, coeff_ne_zero_of_val_lem⟩
  refine ⟨w, fun c => ?_⟩
  have key := MatrixLinearNs1212.ideal_mem_lem_256 L w (s.v.comap a).valuationSubring (fun r => hle r)
    (fun r hr x hx h1 => by
      have h2 : s.v (a ((r : L) * x)) < 1 := by
        rw [map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le ((hmem r).1 hr) hx
      rw [h1, map_one, map_one] at h2
      exact lt_irrefl _ h2) c
  exact key

theorem abelian_heights_prop_of_prime_spectrum_lem_20 {s : ArtinGaloisDefsNs6} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {a : L →+* ArtinGaloisStruct462} {a' : L' →+* ArtinGaloisStruct462} (hb : a'.comp (algebraMap L L') = a)
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (hw : s.WittSubspaceWeightNs2 a w) (hw' : s.WittSubspaceWeightNs2 a' w') :
    IsAbovePlace w w' := fun c => by
  rw [← val_iff_of_prime_spectrum_lem_32 hw', ← val_iff_of_prime_spectrum_lem_32 hw, ← RingHom.comp_apply, hb]

theorem abelian_heights_prop_lem_182 {L : Type} [Field L] [NumberField L] (a : L →+* ArtinGaloisStruct462) :
    (letI := a.toAlgebra; Algebra.IsAlgebraic L ArtinGaloisStruct462) := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L ArtinGaloisStruct462 := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ ArtinGaloisStruct462) (a.comp (algebraMap ℚ L))) q
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

end Constants

end AbelianHeightsNs526

open AbelianHeightsNs526 in
theorem abelian_heights_eq_lem_1392 (hA : AbelianHeightsNs398) (hB : AbelianHeightsNs340) : IsCoreArithmeticEqPred2734 := by
  intro _ h_measurable_hyp_14 _ h_step_hyp_6240 primeDef_116 L K F _ _ _ _ _ _ a ψ polynomial_rings_eq_lem_148 g s w O T h_step_hyp_14074 hch artin_galois_eq_lem_1764
  classical
  obtain ⟨wK, hwK, h_step_hyp_10938⟩ := hA L K w O (s.v.comap a) hch.smooth hch.above fun c => h_step_hyp_14074 c
  obtain ⟨v, hvc, h_step_hyp_7030⟩ := h_measurable_hyp_14 L ArtinGaloisStruct462 K F a (algebraMap L K) (algebraMap ArtinGaloisStruct462 F) ψ s.v wK polynomial_rings_eq_lem_148
    (abelian_heights_prop_lem_182 a) fun x => (h_step_hyp_10938 x).symm
  have h_step_hyp_49218 : ∀ x, v (ψ x) ≤ 1 ↔ x ∈ O := fun x => by rw [h_step_hyp_7030]; exact hwK x
  obtain ⟨hfin, mvpoly_poly_ideal_exists_lem_42⟩ := primeDef_116 L K F a ψ polynomial_rings_eq_lem_148
  have h_step_hyp_33556 : ∀ S : Finset F, ∃ (K₁ : Subfield F) (π : ArtinGaloisStruct462), (S : Set F) ⊆ K₁ ∧
      algebraMap ArtinGaloisStruct462 F π ∈ K₁ ∧ π ≠ 0 ∧ s.v π < 1 ∧ (∀ x ∈ K₁, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n) ∧
      ∀ x ∈ K₁, v x ≤ 1 → AbelianHeightsConstantsNs v (ψ ∘ T) x := by
    intro S
    obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin S ∅
    haveI : FiniteDimensional ℚ L₁ := hL₁
    haveI : NumberField L₁ := ⟨⟩
    let b : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
    let a' : L₁ →+* ArtinGaloisStruct462 := algebraMap L₁ ArtinGaloisStruct462
    have hab : a'.comp b = a := RingHom.ext fun _ => rfl
    obtain ⟨⟨K', _, _, _, hK'⟩, core_arithmetic_eq_lem_7230⟩ := mvpoly_poly_ideal_exists_lem_42 L₁ b a' hab
    obtain ⟨ψ', h_step_hyp_48136, h_step_hyp_60018, hrange⟩ := core_arithmetic_eq_lem_7230 K' hK'
    obtain ⟨w', hw'⟩ := convex_measure_le_lem_4236 s a'
    letI : Algebra L L₁ := b.toAlgebra
    have h_step_hyp_28640 : IsAbovePlace w w' := abelian_heights_prop_of_prime_spectrum_lem_20 hab h_step_hyp_14074 hw'
    have h_step_hyp_7498 : ∀ x : K, v (ψ' (algebraMap K K' x)) = v (ψ x) := fun x => by
      rw [← RingHom.comp_apply, h_step_hyp_60018]
    have h_step_hyp_16782 : ∀ c : L₁, v (ψ' (algebraMap L₁ K' c)) = s.v (a' c) := fun c => by
      rw [← RingHom.comp_apply, h_step_hyp_48136.1, RingHom.comp_apply, hvc]
    obtain ⟨r, hr1, h_step_hyp_30842, h_eq_hyp_7502⟩ := hB L K L₁ K' w w' O (v.comap ψ') hch.smooth hch.above hK' h_step_hyp_28640
      (fun x => by rw [Valuation.comap_apply, h_step_hyp_7498]; exact h_step_hyp_49218 x)
      (fun c => by rw [Valuation.comap_apply, h_step_hyp_16782]; exact hw' c)
    rw [Valuation.comap_apply, h_step_hyp_16782] at hr1
    simp only [Valuation.comap_apply, h_step_hyp_16782] at h_step_hyp_30842
    have hr0 : a' (r : L₁) ≠ 0 := by
      intro h0
      have hp : (s.p : L₁) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
      obtain ⟨n, hn⟩ := h_step_hyp_30842 (algebraMap L₁ K' s.p) ((map_ne_zero _).2 hp)
      rw [h_step_hyp_16782, h0, map_zero, map_natCast] at hn
      rcases eq_or_ne n 0 with rfl | core_arithmetic_le_lem_1142
      · rw [zpow_zero] at hn
        exact (ne_of_lt s.lt) hn
      · rw [zero_zpow n core_arithmetic_le_lem_1142] at hn
        exact (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 s.prime.ne_zero) hn
    have hA : ∀ z ∈ Algebra.adjoin (𝓞 L₁) (algebraMap K K' '' O),
        v (ψ' z) ≤ 1 ∧ AbelianHeightsConstantsNs v (ψ ∘ T) (ψ' z) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨o, ho, rfl⟩ := hx
        rw [← RingHom.comp_apply, h_step_hyp_60018]
        exact ⟨(h_step_hyp_49218 o).2 ho, abelian_heights_prop_of_prime_spectrum_lem_38 polynomial_rings_eq_lem_148 hch (fun z hz => (h_step_hyp_49218 z).2 hz) ho⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply (𝓞 L₁) L₁ K', ← RingHom.comp_apply, h_step_hyp_48136.1,
          RingHom.comp_apply]
        exact ⟨by rw [hvc]; exact (hw' _).2 (w'.valuation_le_one c), abelian_heights_prop_lem_540 v _ _⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1), hx.2.add hy.2⟩
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
    have h_le_hyp_518 : Set.range a' = (L₁ : Set ArtinGaloisStruct462) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    refine ⟨ψ'.fieldRange, a' r, ?_, RingHom.mem_fieldRange.2 ⟨algebraMap L₁ K' r, ?_⟩, hr0, hr1, ?_, ?_⟩
    · rw [hrange, h_le_hyp_518]
      exact hS
    · rw [← RingHom.comp_apply, h_step_hyp_48136.1]
      rfl
    · intro x hx hx0
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact h_step_hyp_30842 y fun h => hx0 (by rw [h, map_zero])
    · intro x hx hx1
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨z, hz, t, ht, hvt, polynomial_rings_le_lem_1006⟩ := h_eq_hyp_7502 y hx1
      simp only [Valuation.comap_apply] at hvt
      have matrix_linear_exists_lem_1318 : ψ' t ≠ 0 := fun h => by
        rw [h, map_zero] at hvt
        exact zero_ne_one hvt
      have log_height_le_lem_26 : ψ' y = ψ' z * (ψ' t)⁻¹ := by
        rw [← polynomial_rings_le_lem_1006, map_mul, mul_inv_cancel_right₀ matrix_linear_exists_lem_1318]
      rw [log_height_le_lem_26]
      exact (hA z hz).2.mul ((hA t ht).2.core_arithmetic_eq_lem_90 hvt) (hA z hz).1 (by rw [map_inv₀, hvt, inv_one])
  refine ⟨v, ⟨hvc, fun S => ?_⟩, ⟨((h_step_hyp_6240 L K F a ψ polynomial_rings_eq_lem_148 g 1 T).1).1 artin_galois_eq_lem_1764, fun i => (h_step_hyp_49218 _).2 (hch.mem i),
    fun f hf => ?_⟩, fun x => (h_step_hyp_49218 x).symm⟩
  · obtain ⟨K₁, π, hS, hπ, nat_deg_lt_fld_2, h_step_hyp_15080, h_step_hyp_30842, -⟩ := h_step_hyp_33556 S
    exact ⟨K₁, π, hS, hπ, nat_deg_lt_fld_2, h_step_hyp_15080, h_step_hyp_30842⟩
  · obtain ⟨K₁, -, hS, -, -, -, -, hfr⟩ := h_step_hyp_33556 {f}
    exact hfr f (hS (by simp)) hf

public theorem abelian_heights_eq_lem_1824 : IsCoreArithmeticEqPred2734 := abelian_heights_eq_lem_1392 AbelianHeightsNs526.abelian_heights_exists_lem_62 AbelianHeightsNs526.AbelianHeightsNs340.matrix_linear_eq_lem_6106

end Arithmetic2.AbelianHeights.Dual
