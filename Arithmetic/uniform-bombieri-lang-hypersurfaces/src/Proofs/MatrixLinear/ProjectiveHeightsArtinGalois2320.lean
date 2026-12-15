import Proofs.ArtinGalois.ProjectiveHeightsSpanArtinGaloisExists
import Proofs.MatrixLinear.AbelianHeightsNs264PolynomialRingsLe

noncomputable section

namespace Arithmetic2.ProjectiveHeights

open IntermediateField Module HeightTransfer

theorem artin_galois_prop_lem_2320 {K : Type} [Field K] [CharZero K] {x : K}
    (hx : ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → x ∈ O) : IsAlgebraic ℚ x := by
  have hmem : x ∈ ⨅ V : {V : ValuationSubring K // Set.range (algebraMap ℚ K) ⊆ V.toSubring},
      V.1.toSubring := by
    rw [Subring.mem_iInf]
    intro V
    exact hx V.1 fun q => V.2 ⟨q, by simp⟩
  rw [iInf_valuationSubring_superset] at hmem
  obtain ⟨p, hp, hpx⟩ := hmem
  have hle : Subring.closure (Set.range (algebraMap ℚ K)) ≤ (algebraMap ℚ K).range :=
    Subring.closure_le.2 (by rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩)
  have h_step_hyp_40776 : ∀ n, (p.map (algebraMap (Subring.closure (Set.range (algebraMap ℚ K))) K)).coeff n ∈
      Set.range (algebraMap ℚ K) := fun n => by
    rw [Polynomial.coeff_map]
    exact hle (p.coeff n).2
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 h_step_hyp_40776)
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    exact (hp.map _).ne_zero hq.symm
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_map, hpx]

variable {M : ℕ} (X : ConvexMeasureIncNs M)

abbrev matrixLinearDef_232 : IntermediateField ℚ X.K := algebraicClosure ℚ X.K

theorem matrix_linear_eq_zero_lem_738 (δ : Derivation ℚ X.K X.K) : ∀ a ∈ matrixLinearDef_232 X, δ a = 0 :=
  fun _ ha => artin_galois_eq_zero_lem_914 δ (mem_algebraicClosure_iff.1 ha)

def matrixLinearDef_1144 (δ : Derivation ℚ X.K X.K) : Derivation (matrixLinearDef_232 X) X.K X.K :=
  matrixLinearDef_1460 _ δ (matrix_linear_eq_zero_lem_738 X δ)

@[simp]
theorem matrix_linear_mem_lem_2232 (δ : Derivation ℚ X.K X.K) (a : X.K) : matrixLinearDef_1144 X δ a = δ a := rfl

theorem matrix_linear_mem_lem_820 (a : X.K) (ha : IsAlgebraic (matrixLinearDef_232 X) a) :
    a ∈ (⊥ : IntermediateField (matrixLinearDef_232 X) X.K) := by
  have ha' : IsAlgebraic ℚ a := by
    by_contra h
    exact Transcendental.algebraicClosure h ha
  exact IntermediateField.mem_bot.2 ⟨⟨a, mem_algebraicClosure_iff.2 ha'⟩, rfl⟩

theorem matrix_linear_prop_lem_348 {ι : Type} {z : ι → X.K} (hz : IsTranscendenceBasis ℚ z) :
    IsTranscendenceBasis (matrixLinearDef_232 X) z :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (matrixLinearDef_232 X)).1 hz

theorem matrix_linear_mem_lem_2014 : (⊤ : IntermediateField (matrixLinearDef_232 X) X.K).FG := by
  classical
  refine ⟨Finset.univ.image X.x, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  intro y _
  have hy : y ∈ adjoin ℚ (Set.range X.x) := X.top ▸ mem_top
  exact (adjoin_le_iff (T := (adjoin (matrixLinearDef_232 X) (Set.range X.x)).restrictScalars ℚ)).2
    (subset_adjoin (matrixLinearDef_232 X) (Set.range X.x)) hy

theorem matrix_linear_mem_lem_60 {O : ValuationSubring X.K}
    (hk : ∀ c : matrixLinearDef_232 X, algebraMap (matrixLinearDef_232 X) X.K c ∈ O) (q : ℚ) : (q : X.K) ∈ O := by
  simpa using hk (q : matrixLinearDef_232 X)

theorem matrix_linear_mem_lem_1006 {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O)
    (c : matrixLinearDef_232 X) : algebraMap (matrixLinearDef_232 X) X.K c ∈ O :=
  matrix_linear_mem_lem_1818 O (fun q => by simpa using hO q) (mem_algebraicClosure_iff.1 c.2)

theorem matrix_linear_prop_lem_1930 (hn : 0 < X.n) {m : ℕ} (hm : 0 < m) {g : X.K} (hg : g ≠ 0)
    (h : IsMatrixDetExistsPred76 (fun i => matrixLinearDef_1144 X (X.D i)) m g) : AbelianHeightsNs264.Regular2 X m g := by
  intro O hO
  obtain ⟨a, u, hu⟩ := h O (artin_galois_prop_lem_1344 X hn hO) (matrix_linear_mem_lem_1006 X hO.1)
  have hj : AbelianHeightsNs264.matrixDetDerivDef X (fun l => (u l : X.K)) =
      (Matrix.of fun i j => matrixLinearDef_1144 X (X.D i) (u j)).det := by
    rw [← Matrix.det_transpose]
    rfl
  have hj0 : AbelianHeightsNs264.matrixDetDerivDef X (fun l => (u l : X.K)) ≠ 0 := by
    rw [hj]
    intro h0
    exact hg (by rw [hu, h0, zero_pow hm.ne', mul_zero])
  refine ⟨fun l => u l, fun l => (u l).2, hj0, ?_⟩
  rw [hu, ← hj, mul_div_cancel_right₀ _ (pow_ne_zero _ hj0)]
  exact a.2

theorem matrix_linear_eq_lem_9098 (hn : 0 < X.n) (hG : SearchHeights.General X.K) : ArtinGaloisStruct210 (matrixLinearDef_232 X) X.K := by
  obtain ⟨m, f, hind, hf⟩ := hG X.n X.D hn
  have matrix_linear_mem_lem_1702 := hind.transcendental ⟨0, hn⟩
  have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := fun h0 => matrix_linear_mem_lem_1702 (by simp [h0, isAlgebraic_zero])
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso
      have hO : ∀ i, IsAlgebraic ℚ (f i) := fun i => artin_galois_prop_lem_2320 fun O hO => by
        have h := hf i O hO
        have h_closed_hyp_32 : {w | ∃ z : Fin 0 → Fin X.n → O, w = ∏ e, SearchHeights.matrixDetDerivDef X.D fun a => (z e a : X.K)} =
            {1} := by
          ext w
          simp
        rw [h_closed_hyp_32] at h
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
        rw [← ha, Algebra.smul_def, mul_one]
        exact a.2
      apply matrix_linear_mem_lem_1702
      exact mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (hO _))
        (mem_algebraicClosure_iff.2 (hO 0)))
    · exact hm
  set z : Fin X.n → X.K := fun i => f i.succ / f 0 with h_step_hyp_5108
  have hz : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.symm.le
  set J := matrixDetDef_58 X.D z
  have matrix_eq_zero_lem_168 : J.det ≠ 0 := det_ne_zero_lem_22 X.D hz
  have hreg : ∀ i, IsMatrixDetExistsPred76 (fun l => matrixLinearDef_1144 X (det_sum_exists_lem X.D z l)) m (f i / J.det ^ m) := by
    intro i O _ hk
    have : Inhabited (Fin X.n → O) := ⟨0⟩
    have hψ : ∀ u : Fin X.n → O, SearchHeights.matrixDetDerivDef X.D (fun a => (u a : X.K)) =
        J.det * (Matrix.of fun i j => matrixLinearDef_1144 X (det_sum_exists_lem X.D z i) (u j)).det := by
      intro u
      have h1 := det_eq_lem_96 X.D z (fun a => (u a : X.K))
      have h2 : SearchHeights.matrixDetDerivDef X.D (fun a => (u a : X.K)) = (matrixDetDef_58 X.D fun a => (u a : X.K)).det := by
        rw [← Matrix.det_transpose]
        rfl
      change _ = J.det * (matrixDetDef_58 (det_sum_exists_lem X.D z) fun a => (u a : X.K)).det
      rw [h2, h1, ← mul_assoc, mul_inv_cancel₀ matrix_eq_zero_lem_168, one_mul]
    obtain ⟨a, ha, u, hu⟩ := mvpoly_poly_eq_lem_396 O (fun u : Fin X.n → O =>
      (Matrix.of fun i j => matrixLinearDef_1144 X (det_sum_exists_lem X.D z i) (u j)).det) hm _ hψ
      (hf i O (matrix_linear_mem_lem_60 X hk))
    refine ⟨⟨a, ha⟩, u, ?_⟩
    rw [hu, mul_div_cancel_left₀ _ (pow_ne_zero _ matrix_eq_zero_lem_168)]
  refine ⟨matrix_linear_mem_lem_2014 X, X.n, z, fun l => matrixLinearDef_1144 X (det_sum_exists_lem X.D z l), m, f 0 / J.det ^ m,
    matrix_linear_prop_lem_348 X hz, artin_galois_eq_lem_2830 X.D hz, hm,
    div_ne_zero core_arithmetic_eq_zero_lem_46 (pow_ne_zero _ matrix_eq_zero_lem_168), hreg 0, fun i => ?_⟩
  have : f 0 / J.det ^ m * z i = f i.succ / J.det ^ m := by
    rw [h_step_hyp_5108]
    field_simp
  rw [this]
  exact hreg _

def matrixDef_888 : Fin X.n → Derivation (matrixLinearDef_232 X) X.K X.K := fun i => matrixLinearDef_1144 X (X.D i)

theorem matrix_abs_exists_lem_2 : (Matrix.of fun i j => matrixDef_888 X i (X.x (X.T j))) = 1 := by
  ext i j
  simp [matrixDef_888, X.dual, Matrix.one_apply]

theorem artin_galois_mem_of_mvpoly_poly_lem_30 {m : ℕ} (h : adjoin (matrixLinearDef_232 X) {a | ∃ g g', IsMatrixDetExistsPred76 (matrixDef_888 X) m g ∧
    IsMatrixDetExistsPred76 (matrixDef_888 X) m g' ∧ a = g / g'} = ⊤) :
    ∃ g g' : Fin X.n → X.K, (∀ i, IsMatrixDetExistsPred76 (matrixDef_888 X) m (g i)) ∧
      (∀ i, IsMatrixDetExistsPred76 (matrixDef_888 X) m (g' i)) ∧ AlgebraicIndependent ℚ fun i => g i / g' i := by
  set S := {a | ∃ g g', IsMatrixDetExistsPred76 (matrixDef_888 X) m g ∧ IsMatrixDetExistsPred76 (matrixDef_888 X) m g' ∧ a = g / g'}
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (matrixLinearDef_232 X) S) X.K := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ adjoin (matrixLinearDef_232 X) S := h ▸ mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hy
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h0 => hs0 ?_, ?_⟩
    · have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa using congrArg Subtype.val this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring
  obtain ⟨t, primeSpectrumIdealPrimeDef, ht⟩ := exists_isTranscendenceBasis_subset (R := matrixLinearDef_232 X) S
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq (matrix_linear_prop_lem_348 X X.basis))
  have hind : AlgebraicIndependent ℚ fun i => ((e.symm i : t) : X.K) :=
    (ht.1.comp _ e.symm.injective).restrictScalars (FaithfulSMul.algebraMap_injective ℚ (matrixLinearDef_232 X))
  have hS : ∀ i, ((e.symm i : t) : X.K) ∈ S := fun i => primeSpectrumIdealPrimeDef (e.symm i).2
  choose g g' hg hg' hgg' using hS
  refine ⟨g, g', hg, hg', ?_⟩
  have : (fun i => g i / g' i) = fun i => ((e.symm i : t) : X.K) := funext fun i => (hgg' i).symm
  rw [this]
  exact hind

theorem polynomial_rings_eq_lem_2376 : IsPolynomialRingsLtPred92 := by
  intro m₀ hm₀ hB M X hn hG
  have hgen := hB X.n (matrixLinearDef_232 X) X.K (X.x ∘ X.T) (matrixDef_888 X) (matrix_linear_mem_lem_820 X) (matrix_linear_eq_lem_9098 X hn hG)
    (matrix_linear_prop_lem_348 X X.basis) (matrix_abs_exists_lem_2 X)
  obtain ⟨g, g', hg, hg', hind⟩ := artin_galois_mem_of_mvpoly_poly_lem_30 X hgen
  have coeff_ne_zero_of_val_lem : ∀ i, g i ≠ 0 ∧ g' i ≠ 0 := fun i => by
    have := hind.transcendental i
    constructor <;> intro h0 <;> exact this (by simp [h0, isAlgebraic_zero])
  have hr : ∀ i, AbelianHeightsNs264.Regular2 X (m₀ X.n) (g i) := fun i =>
    matrix_linear_prop_lem_1930 X hn (hm₀ _) (coeff_ne_zero_of_val_lem i).1 (hg i)
  have hr' : ∀ i, AbelianHeightsNs264.Regular2 X (m₀ X.n) (g' i) := fun i =>
    matrix_linear_prop_lem_1930 X hn (hm₀ _) (coeff_ne_zero_of_val_lem i).2 (hg' i)
  have key : ∀ a : Fin X.n → X.K, (∀ j, AbelianHeightsNs264.Regular2 X (m₀ X.n) (a j)) →
      AbelianHeightsNs264.Regular2 X (X.n * m₀ X.n) (∏ j, a j) := fun a ha => by
    simpa using AbelianHeightsNs264.Regular2.sum_prod_mem_of_mvpoly_poly_lem (ha ⟨0, hn⟩) ha Finset.univ
  let f : Fin (X.n + 1) → X.K := Fin.cons (∏ j, g' j) fun i => ∏ j, if j = i then g j else g' j
  refine ⟨f, fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact key _ hr'
    | succ i => exact key _ fun j => by split_ifs; exacts [hr j, hr' j]
  · have : (fun i : Fin X.n => f i.succ / f 0) = fun i => g i / g' i := by
      funext i
      simp only [f, Fin.cons_succ, Fin.cons_zero]
      rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj, (coeff_ne_zero_of_val_lem j).2]
      · simp
    rw [this]
    exact hind

end Arithmetic2.ProjectiveHeights
