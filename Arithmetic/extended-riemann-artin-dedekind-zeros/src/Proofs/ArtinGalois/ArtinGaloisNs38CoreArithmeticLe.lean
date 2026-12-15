module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart105
public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmodEventually
public import Proofs.ArtinGalois.ArtinGaloisNs38ConvexMeasure794
public import Proofs.ArtinGalois.ArtinGaloisNs38ArtinGaloisPrime
public import Proofs.ArtinGalois.ArtinGaloisNs38PolynomialRingsMem
public import Proofs.ArtinGalois.ArtinGaloisNs38LogExpLe
public import Proofs.ArtinGalois.ArtinGaloisNs38ArtinGaloisCard
public import Proofs.ArtinGalois.ArtinGaloisNs38Exit
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisNs408
public import Proofs.ArtinGalois.ArtinGaloisNs1340ArtinGaloisLog
public import Proofs.ArtinGalois.ArtinGaloisNs1340Matrix10
public import Proofs.ArtinGalois.ArtinGaloisNs1340CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ArtinGaloisNs1340ConvexMeasurePrime
public import Proofs.ArtinGalois.QuantitativeCardLt12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def core_arithmetic_le_lem_14 (n : ℕ) : ℕ := 50 * n

def card_le_lem_296 (N n M : ℕ) : ℝ≥0 := Real.toNNReal (((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))

def artinGaloisDef_1004 (q g : ℕ) (S : ℝ) : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * g)

def artinGaloisDef_1146 (q g : ℕ) (S m : ℝ) : ℕ := artinGaloisDef_1004 q g S * ⌈m⌉₊ * ⌈m⌉₊

def artinGaloisDef_126 (d n : ℕ) : ℕ := d * (core_arithmetic_le_lem_14 n * (core_arithmetic_le_lem_14 n + 1) / 2 + (core_arithmetic_le_lem_14 n + 1) * n)

def logDef_66 (d n : ℕ) (c₀ PolynomialRingsStruct336 S h ν CoreArithmeticNs966 : ℝ) (eL : ℝ) : ℝ :=
  artinGaloisDef_126 d n * (c₀ * PolynomialRingsStruct336) + S ^ 30 + S ^ 31 +
    CoreArithmeticNs966 * (h / c₀ * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40

def artinGaloisDef_388 (d n : ℕ) (h_step_hyp_42936 S : ℝ) : ℝ := artinGaloisDef_126 d n * (h_step_hyp_42936 + 1 / S) + 1 / S + 1 / S + 1 / S + 1 / S

def artinGaloisDef_254 (g : ℕ) (Θ c₀ MatrixLinearStruct158 S : ℝ) : ℝ := (2 : ℝ) ^ g / Θ * (MatrixLinearStruct158 + g * S ^ 46) / c₀

def artinGaloisDef_1186 (g : ℕ) (Θ c₀ eL S ρ : ℝ) : ℝ := 3 * ((2 : ℝ) ^ g / Θ * (eL + 3 * g / S) + 1 / S) / c₀ + ρ + 1

open Classical in
def IsArtinGaloisNePred22 (w₀ : CombinatoricsGraphNs232 L) (ϖ : 𝓞 L) : ℝ :=
  if hϖ : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧ (∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) ∧
      ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L) then
    Classical.choose (polynomial_rings_mem_of_has_deriv_deriv_lem w₀ hϖ.1 hϖ.2.1 hϖ.2.2)
  else 0

open Classical in
def IsArtinGaloisNePred12 (w₀ : CombinatoricsGraphNs232 L) (ϖ : 𝓞 L) : ℝ :=
  if hϖ : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧ ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ then
    Classical.choose (log_exp_le_lem_94 w₀ hϖ.1 hϖ.2)
  else 0

abbrev ArtinGaloisStruct386 (n g : ℕ) : Type := {x : Fin (core_arithmetic_le_lem_14 n + 1) × Fin (2 ^ g) // x ∈ IsCardLePred96 n (core_arithmetic_le_lem_14 n) (2 ^ g) (64 * n)}

abbrev ArtinGaloisStruct356 (n g : ℕ) : Type := {x : Fin (core_arithmetic_le_lem_14 n + 1) × Fin (2 ^ g) // x ∉ IsCardLePred96 n (core_arithmetic_le_lem_14 n) (2 ^ g) (64 * n)}

def cardDef_112 (N n M g : ℕ) : ℕ := Fintype.card ((Fin N × Fin n × Fin M) × ArtinGaloisStruct386 n g)

def cardDef_24 (N n M g : ℕ) : ℕ := Fintype.card ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)

def artinGaloisDef_1032 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) : Fin (cardDef_112 N n M g) → ℤ → ℕ := fun t k =>
  f ((Fintype.equivFin _).symm t).1.1 k - ((Fintype.equivFin _).symm t).1.2.1

def artinGaloisDef_1230 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (η x : ℝ) : Fin (cardDef_24 N n M g) → Bool → ℤ → ℕ :=
  fun t b =>
    IsExpCardLePred (slice (2 ^ g) (64 * n) (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 ((Fintype.equivFin _).symm t).1
        (if b then ((Fintype.equivFin _).symm t).2.1.1 else Fin.rev ((Fintype.equivFin _).symm t).2.1.1))
      ((Fintype.equivFin _).symm t).2.1.2) 1 η ⌈x⌉₊

structure SchemesCurvesNs180 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (h : ℝ) (n N M : ℕ) (f : Fin N → ℤ → ℕ) (β₀ η : ℝ) (q g : ℕ)
    (S G : ℝ) (w₀ : CombinatoricsGraphNs232 L) (ϖ : 𝓞 L) (m : ℝ) : Prop where
  host : w.toConvexMeasureReductionNs = w₀.toConvexMeasureReductionNs
  reg : w.ConvexMeasureNs2052 sc.ω S G
  ST : S ≤ sc.T
  mvpoly_poly_eq_lem_1530 : sc.e ≤ S⁻¹ ^ 14
  prop_fld_2244 : sc.τ ≤ tau_2 S
  prop_fld_2230 : w.artinGaloisDef_1328 ≤ sc.T
  coreArithmeticDef_804 : ConvexMeasureNs1968 sc.ω sc.n n f β₀ h η
  hS : S ^ 12 ≤ h
  hG : h / (card_le_lem_296 N n M : ℝ) ≤ G
  card : ((N * n * M * (core_arithmetic_le_lem_14 n + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) ≤ S
  matrix_linear_mem_lem_962 : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4)
  prop_fld_1818 : 10 ≤ g
  prop_fld_2322 : η ≤ 1 / (2 : ℝ) ^ g
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear sc.ω S sc.n q
  prop_fld_1194 : ∀ P ∈ sc.ω.S, (Fintype.card w.D : ℝ) * Real.log (artinGaloisDef_1146 q g S m) ≤ S
  prop_fld_1036 : ∀ P ∈ sc.ω.S, max (IsArtinGaloisNePred22 w₀ ϖ) (IsArtinGaloisNePred12 w₀ ϖ) ≤ (P : ℝ) ∧ core_arithmetic_le_lem_14 n < (P : ℕ)
  prop_fld_986 : IsArtinGaloisNePred12 w₀ ϖ ^ core_arithmetic_le_lem_14 n * S ^ 30 ≤ m ∧ (4 : ℝ) ^ core_arithmetic_le_lem_14 n * S ^ 30 ≤ m
  gen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤
  conj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ
  node : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)

def artinGaloisDef_1144 (N n M g : ℕ) :
    ((Fin N × Fin n × Fin M) × Fin (core_arithmetic_le_lem_14 n + 1)) × Fin (2 ^ g) ≃ Fin (cardDef_112 N n M g) ⊕ Fin (cardDef_24 N n M g) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _)
    (Equiv.sumCompl (· ∈ IsCardLePred96 n (core_arithmetic_le_lem_14 n) (2 ^ g) (64 * n))).symm).trans
    ((Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct386 n g))
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)))))

theorem artin_galois_eq_lem_6288 {N n M g : ℕ} (y : ((Fin N × Fin n × Fin M) × Fin (core_arithmetic_le_lem_14 n + 1)) × Fin (2 ^ g))
    (hy : (y.1.2, y.2) ∈ IsCardLePred96 n (core_arithmetic_le_lem_14 n) (2 ^ g) (64 * n)) :
    artinGaloisDef_1144 N n M g y =
      Sum.inl (Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct386 n g) (y.1.1, ⟨(y.1.2, y.2), hy⟩)) := by
  simp only [artinGaloisDef_1144, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ IsCardLePred96 n (core_arithmetic_le_lem_14 n) (2 ^ g) (64 * n))) hy,
    Equiv.prodSumDistrib_apply_left, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

theorem artin_galois_eq_lem_3422 {N n M g : ℕ} (y : ((Fin N × Fin n × Fin M) × Fin (core_arithmetic_le_lem_14 n + 1)) × Fin (2 ^ g))
    (hy : (y.1.2, y.2) ∉ IsCardLePred96 n (core_arithmetic_le_lem_14 n) (2 ^ g) (64 * n)) :
    artinGaloisDef_1144 N n M g y =
      Sum.inr (Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g) (y.1.1, ⟨(y.1.2, y.2), hy⟩)) := by
  simp only [artinGaloisDef_1144, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ IsCardLePred96 n (core_arithmetic_le_lem_14 n) (2 ^ g) (64 * n))) hy,
    Equiv.prodSumDistrib_apply_right, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

set_option maxHeartbeats 800000 in
open Classical in
theorem IsCombinatoricsGraphIffPred16 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (h : ℝ) {n N M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (q g : ℕ)
    [NeZero q] {S G : ℝ} (w₀ : CombinatoricsGraphNs232 L) (ϖ : 𝓞 L) {m : ℝ}
    [NeZero (artinGaloisDef_1146 q g S m)] (hr : SchemesCurvesNs180 w sc h n N M f β₀ η q g S G w₀ ϖ m) (τ : L ≃ₐ[ℚ] L)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 1 ≤ n)
    {SubmoduleMatrixStruct PolynomialRingsStruct336 h_step_hyp_42936 ν : ℝ} (val_fld_3994 : SubmoduleMatrixStruct ≤ S ^ 7) (matrix_linear_eq_zero_lem_110 : 0 ≤ h_step_hyp_42936) (h_le_hyp_10820 : h_step_hyp_42936 ≤ 1) (h_submodule_eq_hyp_14 : 0 ≤ PolynomialRingsStruct336) (h_le_hyp_11134 : PolynomialRingsStruct336 ≤ G)
    (hν : 0 ≤ ν)
    (he : (2 : ℝ) ^ g * (artinGaloisDef_388 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_hyp_42936 S + 3 * g / S) ≤ 1)
    (h_le_hyp_7698 : logDef_66 (Fintype.card (L ≃ₐ[ℚ] L)) n (card_le_lem_296 N n M) PolynomialRingsStruct336 S h ν (IsArtinGaloisNePred22 w₀ ϖ)
        (artinGaloisDef_388 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_hyp_42936 S) + g * S ^ 46 ≤ G)
    (h_le_hyp_2024 : (2 : ℝ) ^ g / (64 * n) * (logDef_66 (Fintype.card (L ≃ₐ[ℚ] L)) n (card_le_lem_296 N n M) PolynomialRingsStruct336 S h ν (IsArtinGaloisNePred22 w₀ ϖ)
        (artinGaloisDef_388 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_hyp_42936 S) + g * S ^ 46) ≤ G)
    (h_step_hyp_42862 : ∀ P ∈ sc.ω.S, ∀ (s : ZMod ((P : ℕ) ^ sc.n))
      (E : ((Fin N × Fin n × Fin M) × Fin (core_arithmetic_le_lem_14 n + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n)),
      MatrixLinearNs1134 (fun o i => E i o) →
        norm_integral_eq_of_measurable_lem (primeZmodDef_52 w P sc.n (fun β i => card_le_lem_296 N n M • CoreArithmeticNs1442 (n := n) f h η (core_arithmetic_le_lem_14 n) β i) (fun _ => s) E) ≤ ν)
    (sc' : CoreArithmeticNs3364) (h_step_hyp_25444 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hT' : S ≤ sc'.T) (matrix_linear_eq_zero_lem_1192 : sc'.e ≤ S⁻¹ ^ 14)
    (hτ' : sc'.τ ≤ tau_2 S)
    (h_eq_hyp_8388 : ∀ J : ∀ α : Fin N × Fin n × Fin M, w.combinatoricsGraphDef_32.ConvexMeasureNs1206 sc' (artinGaloisDef_1146 q g S m)
        (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f α.1 k - α.2.1) h η),
      w.combinatoricsGraphDef_32.CoreArithmeticNs3442 J SubmoduleMatrixStruct PolynomialRingsStruct336 h_step_hyp_42936)
    (coeff_ne_zero_of_val_lem : Nonempty (∀ α : Fin N × Fin n × Fin M, w.combinatoricsGraphDef_32.ConvexMeasureNs1206 sc' (artinGaloisDef_1146 q g S m)
        (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f α.1 k - α.2.1) h η)))
    (x : ℝ) (hnx : sc.n = ⌈x⌉₊)
    (J : ∀ ν : Fin (cardDef_112 N n M g) ⊕ Fin (cardDef_24 N n M g),
      w.PolynomialRingsNs1196 sc q fun τ' => AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (ArtinDedekindLSeries.IsAbsPropPred20 L (artinGaloisDef_1032 f g) (artinGaloisDef_1230 f g η x) τ ν τ')) h η) :
    ArtinGaloisNs408 w J (S ^ 3 / card_le_lem_296 N n M)
      (artinGaloisDef_254 g (64 * n) (card_le_lem_296 N n M)
        (logDef_66 (Fintype.card (L ≃ₐ[ℚ] L)) n (card_le_lem_296 N n M) PolynomialRingsStruct336 S h ν (IsArtinGaloisNePred22 w₀ ϖ) (artinGaloisDef_388 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_hyp_42936 S))
        S)
      (artinGaloisDef_1186 g (64 * n) (card_le_lem_296 N n M) (artinGaloisDef_388 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_hyp_42936 S) S
          (Real.sqrt (N * n * M * (core_arithmetic_le_lem_14 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) * 4 * n)) /
        Real.sqrt (cardDef_112 N n M g + cardDef_24 N n M g)) := by
  classical
  obtain ⟨infPlaceFinPlaceDiscrDef, h_lt_hyp_1032, h_step_hyp_28974, h_step_hyp_19718, h_step_hyp_9418, hβ₀, h_step_hyp_26740, h_step_hyp_50948⟩ := hr.coreArithmeticDef_804
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hr.reg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have h_mem_hyp_3632 : (0 : ℝ) ≤ 1 / S := div_nonneg zero_le_one hS0.le
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have h_le_hyp_4568 : Fintype.card w.D = Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [← Nat.card_eq_fintype_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis w.b]
  have core_arithmetic_eq_lem_3242 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_eq_zero_hyp_128 : IsArtinGaloisNePred22 w₀ ϖ = Classical.choose (polynomial_rings_mem_of_has_deriv_deriv_lem w₀ hr.gen hr.conj hr.node) := by
    rw [IsArtinGaloisNePred22, dif_pos ⟨hr.gen, hr.conj, hr.node⟩]
  have prop_fld_2202 : IsArtinGaloisNePred12 w₀ ϖ = Classical.choose (log_exp_le_lem_94 w₀ hr.gen hr.conj) := by
    rw [IsArtinGaloisNePred12, dif_pos ⟨hr.gen, hr.conj⟩]
  have h_le_hyp_12582 : 0 ≤ IsArtinGaloisNePred22 w₀ ϖ := by rw [h_eq_zero_hyp_128]; exact (Classical.choose_spec (polynomial_rings_mem_of_has_deriv_deriv_lem w₀ hr.gen hr.conj hr.node)).1.le
  have h3 : artinGaloisDef_1146 q g S m ≠ 0 := NeZero.ne _
  have h1 : artinGaloisDef_1004 q g S ≠ 0 := fun h0 => h3 (by simp [artinGaloisDef_1146, h0])
  have hm0 : ⌈m⌉₊ ≠ 0 := fun h0 => h3 (by simp [artinGaloisDef_1146, h0])
  haveI : NeZero (artinGaloisDef_1004 q g S) := ⟨h1⟩
  haveI : NeZero ⌈m⌉₊ := ⟨hm0⟩
  haveI : NeZero (q * ⌈S ^ 20⌉₊ ^ (2 * g)) := ⟨h1⟩
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hc1 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) ^ (2 * g) :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h0 => h1 (by simp [artinGaloisDef_1004, h0, zero_pow (show 2 * g ≠ 0 by have := hr.prop_fld_1818; omega)])))
  have hm1 : (1 : ℝ) ≤ (⌈m⌉₊ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  have h_step_hyp_12294 : ((artinGaloisDef_1004 q g S : ℕ) : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * g) := by simp [artinGaloisDef_1004]
  have h_eq_hyp_5488 : ((artinGaloisDef_1146 q g S m : ℕ) : ℝ) = (artinGaloisDef_1004 q g S : ℝ) * ⌈m⌉₊ * ⌈m⌉₊ := by simp [artinGaloisDef_1146]
  have h_le_hyp_3920 : (q : ℝ) ≤ artinGaloisDef_1004 q g S := by rw [h_step_hyp_12294]; nlinarith
  have h_le_hyp_3656 : (artinGaloisDef_1004 q g S : ℝ) ≤ artinGaloisDef_1146 q g S m := by
    rw [h_eq_hyp_5488]; have : (0 : ℝ) ≤ artinGaloisDef_1004 q g S := Nat.cast_nonneg _; nlinarith [mul_le_mul hm1 hm1 zero_le_one (by linarith)]
  have h_step_hyp_53852 := hr.prop_fld_1194 P₀ hP₀
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by rw [h_le_hyp_4568]; exact_mod_cast core_arithmetic_eq_lem_3242
  have h_log_le_hyp_96 : Real.log (artinGaloisDef_1146 q g S m) ≤ S := by
    have : 0 ≤ Real.log (artinGaloisDef_1146 q g S m) := Real.log_nonneg (by linarith)
    nlinarith
  have h_log_hyp_500 : (Fintype.card w.D : ℝ) * Real.log (artinGaloisDef_1004 q g S) ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_le_hyp_3656) (by linarith)) h_step_hyp_53852
  have h_le_hyp_13516 : 4 * S ^ 20 ≤ S ^ 80 := by
    have : (4 : ℝ) ≤ S ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_1344 60)
    have h_le_hyp_11598 : 0 ≤ S ^ 20 := by positivity
    calc 4 * S ^ 20 ≤ S ^ 60 * S ^ 20 := mul_le_mul_of_nonneg_right this h_le_hyp_11598
      _ = S ^ 80 := by ring
  have h_step_hyp_58766 : ContainsSpecialLinear sc.ω S sc.n (artinGaloisDef_1004 q g S) := fun P hP => le_trans (hr.matrix_linear_mem_of_mvpoly_poly_lem_134 P hP) h_le_hyp_3920
  have h_step_hyp_6858 : ∀ P ∈ sc.ω.S, 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 ≤ artinGaloisDef_1146 q g S m := by
    intro P hP
    have h_mem_hyp_3346 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have := hr.matrix_linear_mem_of_mvpoly_poly_lem_134 P hP
    calc 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 = ((P : ℕ) : ℝ) ^ sc.n * (4 * S ^ 20) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * S ^ 80 := mul_le_mul_of_nonneg_left h_le_hyp_13516 h_mem_hyp_3346
      _ ≤ q := this
      _ ≤ artinGaloisDef_1004 q g S := h_le_hyp_3920
      _ ≤ artinGaloisDef_1146 q g S m := h_le_hyp_3656
  have h_le_hyp_9308 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos hN hn) hM)
  have h_eq_hyp_4330 : ((card_le_lem_296 N n M : ℝ≥0) : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h_le_hyp_3858 : 0 < card_le_lem_296 N n M := by
    have : (0 : ℝ) < (card_le_lem_296 N n M : ℝ) := by rw [h_eq_hyp_4330]; exact Real.rpow_pos_of_pos (by linarith) _
    exact_mod_cast this
  have h_le_hyp_5550 : card_le_lem_296 N n M ≤ 1 := by
    have : (card_le_lem_296 N n M : ℝ) ≤ 1 := by
      rw [h_eq_hyp_4330]; exact Real.rpow_le_one_of_one_le_of_nonpos h_le_hyp_9308 (by norm_num)
    exact_mod_cast this
  have h_le_hyp_14854 : (card_le_lem_296 N n M : ℝ)⁻¹ ≤ ((N * n * M : ℕ) : ℝ) := by
    rw [h_eq_hyp_4330, ← Real.rpow_neg (by linarith), neg_neg]
    calc ((N * n * M : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h_le_hyp_9308 (by norm_num)
      _ = _ := Real.rpow_one _
  have hX : ((N * n * M * (core_arithmetic_le_lem_14 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * (2 ^ g * 2 ^ (g + 1)) ≤ S := by
    have e : ((N * n * M * (core_arithmetic_le_lem_14 n + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) =
        ((N * n * M * (core_arithmetic_le_lem_14 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ g := by push_cast; ring
    have := hr.card
    rw [e] at this
    calc _ = ((N * n * M * (core_arithmetic_le_lem_14 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ g * 2 ^ (g + 1) := by ring
      _ ≤ S := this
  have hgg : (26 : ℝ) ≤ 2 ^ g * 2 ^ (g + 1) := by
    have a : (2 : ℝ) ^ 10 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hr.prop_fld_1818
    have b : (1 : ℝ) ≤ 2 ^ (g + 1) := one_le_pow₀ (by norm_num)
    calc (26 : ℝ) ≤ 2 ^ 10 * 1 := by norm_num
      _ ≤ 2 ^ g * 2 ^ (g + 1) := mul_le_mul a b (by norm_num) (by positivity)
  have h_step_hyp_61424 : (0 : ℝ) ≤ ((N * n * M * (core_arithmetic_le_lem_14 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_2262 : ((N * n * M * (core_arithmetic_le_lem_14 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 26 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left hgg h_step_hyp_61424) hX
  have h_mem_hyp_1612 : ((N * n * M * (core_arithmetic_le_lem_14 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) ≤ S :=
    le_trans (le_mul_of_one_le_right h_step_hyp_61424 (by norm_num)) h_le_hyp_2262
  have h_card_le_hyp_8 : ((N * n * M : ℕ) : ℝ) ≤ ((N * n * M * (core_arithmetic_le_lem_14 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity) |>.trans' (Nat.le_mul_of_pos_right _ (by omega))
  have h_eq_zero_hyp_4 : ((Fintype.card w.D * (core_arithmetic_le_lem_14 n * (core_arithmetic_le_lem_14 n + 1) / 2 + (core_arithmetic_le_lem_14 n + 1) * n) : ℕ) : ℝ) =
      (artinGaloisDef_126 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) := by rw [h_le_hyp_4568]; rfl
  have h_step_hyp_21410 : (0 : ℝ) ≤ artinGaloisDef_126 (Fintype.card (L ≃ₐ[ℚ] L)) n := Nat.cast_nonneg _
  have h_lt_hyp_1376 : (0 : ℝ) < (card_le_lem_296 N n M : ℝ) := h_le_hyp_3858
  have h2g : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have h_le_hyp_9348 : (0 : ℝ) ≤ 3 * g / S := by positivity
  have h_step_hyp_20612 := mul_nonneg h_step_hyp_21410 (add_nonneg matrix_linear_eq_zero_lem_110 h_mem_hyp_3632)
  have h_le_hyp_442 : 0 ≤ artinGaloisDef_388 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_hyp_42936 S := by unfold artinGaloisDef_388; linarith
  have h_le_hyp_7368 : artinGaloisDef_388 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_hyp_42936 S ≤ 1 := by
    linarith [mul_nonneg (sub_nonneg.2 h2g) (add_nonneg h_le_hyp_442 h_le_hyp_9348)]
  have h_card_le_hyp_258 : 0 ≤ Real.log (2 * h * S ^ 5 / (card_le_lem_296 N n M : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_lt_hyp_1376]
    have val_fld_2704 : (1 : ℝ) ≤ S ^ 5 := one_le_pow₀ (by linarith)
    have := mul_le_mul h_step_hyp_26740 val_fld_2704 zero_le_one (by linarith)
    have h_le_hyp_746 : (card_le_lem_296 N n M : ℝ) ≤ 1 := by exact_mod_cast h_le_hyp_5550
    linarith
  have hsq : (ν + 3 * ((artinGaloisDef_126 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (h_step_hyp_42936 + 1 / S) + 1 / S + 1 / S) + 2) ^ 2 ≤
      (ν + 3 * artinGaloisDef_388 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_hyp_42936 S + 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by unfold artinGaloisDef_388; linarith) 2
  have h_eq_hyp_5360 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsq
    (div_nonneg infPlaceFinPlaceDiscrDef.le h_lt_hyp_1376.le)) (le_refl (S ^ 5 * Real.log (2 * h * S ^ 5 / (card_le_lem_296 N n M : ℝ))))) h_le_hyp_12582
  have h_eq_hyp_7842 : 0 ≤ IsArtinGaloisNePred22 w₀ ϖ * (h / (card_le_lem_296 N n M : ℝ) * (ν + 3 * artinGaloisDef_388 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_hyp_42936 S + 2) ^ 2 +
      S ^ 5 * Real.log (2 * h * S ^ 5 / (card_le_lem_296 N n M : ℝ))) :=
    mul_nonneg h_le_hyp_12582 (add_nonneg (mul_nonneg (div_nonneg infPlaceFinPlaceDiscrDef.le h_lt_hyp_1376.le) (sq_nonneg _))
      (mul_nonneg (by positivity) h_card_le_hyp_258))
  have h_le_hyp_6924 : 0 ≤ S ^ 31 := by positivity
  have h_le_hyp_3982 : 0 ≤ S ^ 40 := by positivity
  have h_le_hyp_1742 : 0 ≤ (g : ℝ) * S ^ 46 := by positivity
  have h_eq_hyp_5346 := h_le_hyp_7698
  unfold logDef_66 at h_eq_hyp_5346
  have hfe : (artinGaloisDef_126 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (h_step_hyp_42936 + 1 / S) + 1 / S + 3 / S ≤ 1 := by
    have := h_le_hyp_7368; unfold artinGaloisDef_388 at this
    have h3 : (3 : ℝ) / S = 1 / S + 1 / S + 1 / S := by ring
    linarith
  haveI : Nonempty w.D := Fintype.card_pos_iff.1 (by rw [h_le_hyp_4568]; exact core_arithmetic_eq_lem_3242)
  have hQ := ArtinGaloisNs1340.artin_galois_prop_of_log_card_lem_2 (w := w.combinatoricsGraphDef_32) (k := n) (r := core_arithmetic_le_lem_14 n) (D := w.D) (q := artinGaloisDef_1146 q g S m)
    hr.reg.1 hr.ST hr.mvpoly_poly_eq_lem_1530 hr.prop_fld_2244 hN hM hn rfl f hr.coreArithmeticDef_804 (by rw [h_le_hyp_4568]; exact h_le_hyp_2262) h_log_le_hyp_96 h_step_hyp_6858 h_eq_hyp_4330
    sc' h_step_hyp_25444 hn' hT' matrix_linear_eq_zero_lem_1192 hτ' val_fld_3994 matrix_linear_eq_zero_lem_110 h_le_hyp_10820 h_submodule_eq_hyp_14 h_le_hyp_11134 (by rw [h_eq_zero_hyp_4]; linarith)
    (by rw [h_eq_zero_hyp_4]; unfold artinGaloisDef_388 at h_le_hyp_7368; linarith) h_eq_hyp_8388 coeff_ne_zero_of_val_lem
  have hF := ArtinGaloisNs1340.matrixDef_10 w₀ hr.gen hr.conj hr.node w hr.host hr.reg (k := n) (r := core_arithmetic_le_lem_14 n) f h η h_le_hyp_3858 h_le_hyp_5550
    (fun P hP => by rw [← h_eq_zero_hyp_128, ← prop_fld_2202]; exact hr.prop_fld_1036 P hP)
    (by have := h_mem_hyp_1612; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast at this ⊢; linarith)
    hr.coreArithmeticDef_804 hr.hS hr.hG (q₁ := artinGaloisDef_1004 q g S) (m := ⌈m⌉₊)
    (by rw [← prop_fld_2202]; exact hr.prop_fld_986.1.trans (Nat.le_ceil m)) (hr.prop_fld_986.2.trans (Nat.le_ceil m)) h_step_hyp_58766
    (by have := h_step_hyp_53852; rw [h_eq_hyp_5488] at this; exact_mod_cast this)
    (by rw [h_eq_zero_hyp_4]; linarith [mul_nonneg h_step_hyp_21410 (mul_nonneg h_lt_hyp_1376.le h_submodule_eq_hyp_14), pow_nonneg hS0.le 30]) (by rw [h_eq_zero_hyp_4]; linarith) hν
    (by rw [h_eq_zero_hyp_4]; exact hfe) (by rw [h_eq_zero_hyp_4, ← h_eq_zero_hyp_128]; exact le_trans (add_le_add (add_le_add le_rfl h_eq_hyp_5360) le_rfl) (le_trans (le_add_of_nonneg_right h_le_hyp_1742) h_eq_hyp_5346)) h_step_hyp_42862 hQ τ
  rw [h_eq_zero_hyp_4, ← h_eq_zero_hyp_128, show (artinGaloisDef_126 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (h_step_hyp_42936 + 1 / S) + 1 / S + 3 / S =
      artinGaloisDef_388 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_hyp_42936 S by unfold artinGaloisDef_388; ring] at hF
  have hcard0 : (0 : ℝ) < (cardDef_112 N n M g : ℝ) + cardDef_24 N n M g := by
    have h0 : 0 < cardDef_112 N n M g + cardDef_24 N n M g := by
      have := Fintype.card_pos_iff.2 ⟨(artinGaloisDef_1144 N n M g) ((⟨⟨0, hN⟩, ⟨0, hn⟩, ⟨0, hM⟩⟩, 0), ⟨0, by positivity⟩)⟩
      simpa [Fintype.card_sum] using this
    exact_mod_cast h0
  unfold ArtinGaloisNs408
  intro X hX
  have hfin : ((Fintype.card (Fin (cardDef_112 N n M g) ⊕ Fin (cardDef_24 N n M g)) : ℕ) : ℝ) =
      cardDef_112 N n M g + cardDef_24 N n M g := by simp [Fintype.card_sum]
  rw [hfin, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 hcard0)]
  refine AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs14.mono (h := ArtinGaloisNs1340.core_arithmetic_eq_zero_lem_8 (k := n) (r := core_arithmetic_le_lem_14 n) hr.reg hr.prop_fld_2230 hr.ST hr.mvpoly_poly_eq_lem_1530 hr.prop_fld_2244 hN hM hn rfl hr.matrix_linear_mem_lem_962 hr.card f hr.coreArithmeticDef_804
    h_le_hyp_3858 h_le_hyp_5550 (h_le_hyp_14854.trans (h_card_le_hyp_8.trans h_mem_hyp_1612)) hr.matrix_linear_mem_of_mvpoly_poly_lem_134
    (by have := h_log_hyp_500; rw [h_step_hyp_12294] at this; exact_mod_cast this) h_le_hyp_442 he (by linarith)
    (le_trans (mul_le_mul_of_nonneg_left (by unfold logDef_66; linarith) (by positivity)) h_le_hyp_2024) τ hF (artinGaloisDef_1144 N n M g) J
    (Real.sqrt_nonneg _) (fun P hP => ?_) X hX) (hR := le_rfl) (hB := ?_) (he := le_rfl)
  · rw [Real.sq_sqrt (by positivity), ← Equiv.sum_comp ((artinGaloisDef_1144 N n M g).prodCongr (Equiv.refl (L ≃ₐ[ℚ] L)))]
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Equiv.symm_apply_apply]
    exact ArtinGaloisNs1340.convex_measure_prop_of_prime_lem_2 (k := n) (r := core_arithmetic_le_lem_14 n) f h_step_hyp_9418 hβ₀ infPlaceFinPlaceDiscrDef h_lt_hyp_1032 rfl hn (by positivity)
      (by exact_mod_cast hr.prop_fld_2322) (P : ℕ) sc.n h_step_hyp_19718 τ
      (fun y τ' => AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (ArtinDedekindLSeries.IsAbsPropPred20 L (artinGaloisDef_1032 f g) (artinGaloisDef_1230 f g η x) τ ((artinGaloisDef_1144 N n M g) y) τ')) h η)
      (fun y hy => by simp only [artin_galois_eq_lem_6288 y hy, ArtinDedekindLSeries.IsAbsPropPred20, ↓reduceIte]; unfold artinGaloisDef_1032 artinGaloisDef_1354; simp)
      (fun y τ' hy coeff_ne_zero_of_val_lem => by simp [artin_galois_eq_lem_6288 y hy, ArtinDedekindLSeries.IsAbsPropPred20, coeff_ne_zero_of_val_lem])
      (fun y τ' hy => by rw [artin_galois_prop_lem_1028 (η := η) f infPlaceFinPlaceDiscrDef, hnx]; simp [artin_galois_eq_lem_3422 y hy, ArtinDedekindLSeries.IsAbsPropPred20, artinGaloisDef_1230])
  · unfold artinGaloisDef_254
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by unfold logDef_66; linarith) (by positivity))
      h_lt_hyp_1376.le

end ArtinDedekindLSeries.ArtinGaloisNs38
