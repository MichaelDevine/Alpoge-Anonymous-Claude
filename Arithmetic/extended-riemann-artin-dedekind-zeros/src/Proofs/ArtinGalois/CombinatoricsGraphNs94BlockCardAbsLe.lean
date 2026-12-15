module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ArtinGalois.SchemesCurvesNs564IdealNormIdeal

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs498.CombinatoricsGraphNs94

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem card_abs_le_lem_60 (u s a l : ℝ) (hs : 0 < s) (K : ℕ) :
    ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).card ≤ ⌈l / s⌉₊ := by
  classical
  rcases ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).eq_empty_or_nonempty
    with h | h
  · rw [h]; simp
  · have hi₀ := Finset.min'_mem _ h
    have hsub : (Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l) ⊆
        Finset.Ico (Finset.min' _ h) (Finset.min' _ h + ⌈l / s⌉₊) := by
      intro i hi
      have h1 := Finset.min'_le _ i hi
      have hi' := (Finset.mem_filter.1 hi).2
      have h_deriv_hyp_28 := (Finset.mem_filter.1 hi₀).2
      rw [Finset.mem_Ico]
      refine ⟨h1, ?_⟩
      have he : ((i : ℝ) - (Finset.min' _ h : ℕ)) * s = (u + i * s) - (u + (Finset.min' _ h : ℕ) * s) := by ring
      have h2 : ((i : ℝ) - (Finset.min' _ h : ℕ)) * s < l := by rw [he]; linarith [hi'.2, h_deriv_hyp_28.1]
      have h3 : (i : ℝ) - (Finset.min' _ h : ℕ) < l / s := by rw [lt_div_iff₀ hs]; linarith
      have h4 : (i : ℝ) < (Finset.min' _ h : ℕ) + (⌈l / s⌉₊ : ℕ) := by linarith [Nat.le_ceil (l / s)]
      exact_mod_cast h4
    calc _ ≤ (Finset.Ico (Finset.min' _ h) (Finset.min' _ h + ⌈l / s⌉₊)).card := Finset.card_le_card hsub
      _ = ⌈l / s⌉₊ := by simp

theorem sum_le_lem_882 (u s a l M : ℝ) (hs : 0 < s) (K : ℕ) (f : ℕ → ℝ) (hM : 0 ≤ M)
    (hf : ∀ i, f i ≤ M) (hz : ∀ i : ℕ, ¬ (a ≤ u + i * s ∧ u + i * s < a + l) → f i = 0) :
    ∑ i ∈ Finset.range K, f i ≤ ⌈l / s⌉₊ * M := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)
    (fun i _ hi => by by_contra h; exact hi (hz i h))]
  calc _ ≤ ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).card • M :=
        Finset.sum_le_card_nsmul _ _ _ (fun i _ => hf i)
    _ ≤ ⌈l / s⌉₊ * M := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_abs_le_lem_60 u s a l hs K) hM

theorem sum_le_lem_58 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hle : ∀ i ∈ s, f i ≤ M) (matrix_linear_le_lem_796 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → f j = 0) : ∑ i ∈ s, f i ≤ M := by
  classical
  by_cases core_arithmetic_eq_lem_7230 : ∀ i ∈ s, f i = 0
  · rw [Finset.sum_eq_zero core_arithmetic_eq_lem_7230]; exact hM
  · push_neg at core_arithmetic_eq_lem_7230
    obtain ⟨i, hi, coeff_ne_zero_of_val_lem⟩ := core_arithmetic_eq_lem_7230
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => matrix_linear_le_lem_796 i hi j hj (Ne.symm hji) coeff_ne_zero_of_val_lem)]
    exact hle i hi

theorem sqrt_eq_lem_22 (η : ℝ) (ψ : ℕ → ℝ) (s M₀ : ℕ) (hη : 0 < η) (hM : 0 < M₀) (v : ℝ) :
    coreArithmeticDef_2130 η ψ s v = if ((s * M₀ : ℕ) : ℤ) ≤ ⌊v / (η / M₀)⌋ then
      ψ ((⌊v / (η / M₀)⌋.toNat - s * M₀) / M₀) else 0 := by
  have hM' : (0 : ℝ) < M₀ := by exact_mod_cast hM
  have h_eq_hyp_7886 : v / (η / M₀) = v * M₀ / η := by field_simp
  unfold coreArithmeticDef_2130
  have hiff : (s : ℝ) * η ≤ v ↔ ((s * M₀ : ℕ) : ℤ) ≤ ⌊v / (η / M₀)⌋ := by
    rw [Int.le_floor, h_eq_hyp_7886, le_div_iff₀ hη]; push_cast
    constructor <;> intro h <;> nlinarith
  by_cases h : (s : ℝ) * η ≤ v
  · rw [if_pos h, if_pos (hiff.1 h)]
    congr 1
    have h1 : (v - s * η) / η = (v / (η / M₀) - ((s * M₀ : ℕ) : ℝ)) / (M₀ : ℝ) := by
      push_cast; field_simp
    rw [h1, Nat.floor_div_natCast, ← Int.floor_toNat, Int.floor_sub_natCast]
    congr 1
    generalize s * M₀ = k
    omega
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

theorem artin_galois_prop_lem_2668 (η : ℝ) (ψ : ℕ → ℝ) (s M₀ : ℕ) (hη : 0 < η) (hM : 0 < M₀) :
    IsConvexMeasureExistsPred66 (η / M₀) (coreArithmeticDef_2130 η ψ s) := by
  intro u
  have he : 0 < η / M₀ := div_pos hη (by exact_mod_cast hM)
  rw [sqrt_eq_lem_22 η ψ s M₀ hη hM u, sqrt_eq_lem_22 η ψ s M₀ hη hM, mul_div_cancel_left₀ _ he.ne',
    Int.floor_intCast]

theorem artin_galois_exists_lem_26 (η β₀ : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (hη : 0 < η)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) (u : ℝ) (h : coreArithmeticDef_2130 η ψ s u ≠ 0) :
    (s : ℝ) * η ≤ u ∧ u < s * η + β₀ ∧ ∃ j, ψ j ≠ 0 := by
  unfold coreArithmeticDef_2130 at h
  split_ifs at h with hs
  swap
  · exact absurd rfl h
  refine ⟨hs, ?_, ⟨_, h⟩⟩
  have h1 : ¬ β₀ < ((⌊(u - s * η) / η⌋₊ : ℕ) + 1) * η := fun h' => h (hz _ h')
  have h2 := Nat.lt_floor_add_one ((u - s * η) / η)
  rw [div_lt_iff₀ hη] at h2
  push_neg at h1
  linarith

section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {β₀ A a : ℝ} {c : ℕ} {B : ℝ}

theorem log_eq_zero_lem_14 (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (b : Fin ArtinGaloisNs846.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) : 0 ≤ ArtinGaloisNs846.CoreArithmeticNs2796 b τ u := by
  unfold ArtinGaloisNs692.CoreArithmeticNs2796 artinGaloisDef_1222
  refine Finset.sum_nonneg fun ν _ => ?_
  unfold coreArithmeticDef_2130; split_ifs <;> positivity

theorem artin_galois_eq_zero_of_log_lem (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (hη : 0 < ArtinGaloisNs846.η) (b : Fin ArtinGaloisNs846.I) (τ : L ≃ₐ[ℚ] L) {u : ℝ}
    (hu : u < 0 ∨ Real.log ArtinGaloisNs846.x ≤ u) : ArtinGaloisNs846.CoreArithmeticNs2796 b τ u = 0 := by
  unfold ArtinGaloisNs692.CoreArithmeticNs2796 artinGaloisDef_1222
  refine Finset.sum_eq_zero fun ν _ => ?_
  by_contra h
  obtain ⟨h1, h2, -⟩ := artin_galois_exists_lem_26 ArtinGaloisNs846.η β₀ _ _ hη (fun j hj => by simp [ArtinGaloisNs846.ψ_zero ν τ j hj]) u h
  have h3 := ArtinGaloisNs846.abelian_heights_le_lem_1134 ν
  have h4 : (0 : ℝ) ≤ (ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η := by positivity
  rcases hu with hu | hu <;> linarith

theorem artin_galois_le_lem_2156 (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (hη : 0 < ArtinGaloisNs846.η) (hx : 0 ≤ ArtinGaloisNs846.x) (b : Fin ArtinGaloisNs846.I) (τ : L ≃ₐ[ℚ] L)
    (u : ℝ) : ArtinGaloisNs846.CoreArithmeticNs2796 b τ u ≤ ArtinGaloisNs846.x := by
  unfold ArtinGaloisNs692.CoreArithmeticNs2796 artinGaloisDef_1222
  refine sum_le_lem_58 _ _ _ hx (fun ν _ => ?_) (fun ν hν ν' hν' coeff_ne_zero_of_val_lem h0 => ?_)
  · unfold coreArithmeticDef_2130; split_ifs
    · exact le_trans (Nat.cast_le.2 (ArtinGaloisNs846.prop_fld_628 ν τ _)) (ArtinGaloisNs846.num_le ν)
    · exact hx
  · by_contra h1
    obtain ⟨a1, a2, a3⟩ := artin_galois_exists_lem_26 ArtinGaloisNs846.η β₀ _ _ hη (fun j hj => by simp [ArtinGaloisNs846.ψ_zero ν τ j hj]) u h0
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := artin_galois_exists_lem_26 ArtinGaloisNs846.η β₀ _ _ hη (fun j hj => by simp [ArtinGaloisNs846.ψ_zero ν' τ j hj]) u h1
    have hb : ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν' := by rw [(Finset.mem_filter.1 hν).2, (Finset.mem_filter.1 hν').2]
    obtain ⟨j, hj⟩ := a3
    obtain ⟨j', hj'⟩ := polynomial_rings_eq_lem_3516
    rcases ArtinGaloisNs846.IsMatrixLePred24 ν ν' coeff_ne_zero_of_val_lem hb τ ⟨j, fun h => hj (by simp [h])⟩ ⟨j', fun h => hj' (by simp [h])⟩ with h | h <;>
      linarith

theorem artin_galois_prop_lem_300 (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (hη : 0 < ArtinGaloisNs846.η) (M₀ : ℕ) (hM : 0 < M₀) (b : Fin ArtinGaloisNs846.I)
    (τ : L ≃ₐ[ℚ] L) : IsConvexMeasureExistsPred66 (ArtinGaloisNs846.η / M₀) (ArtinGaloisNs846.CoreArithmeticNs2796 b τ) := by
  intro u
  unfold ArtinGaloisNs692.CoreArithmeticNs2796 artinGaloisDef_1222
  exact Finset.sum_congr rfl fun ν _ => artin_galois_prop_lem_2668 ArtinGaloisNs846.η _ _ M₀ hη hM u

theorem artin_galois_eq_of_sum_lem_34 {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant)
    (hη : 0 < R.coreArithmeticDef_826) (h_le_hyp_6070 : R.coreArithmeticDef_826 ≤ 1 / 10) (hL : 0 ≤ R.schemeSchemeDef_22) (b : Fin ArtinGaloisNs846.I) (τ : L ≃ₐ[ℚ] L) (v : ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k => R.absDef_362 k = b), R.S k τ v =
      ArtinGaloisNs846.CoreArithmeticNs2796 b τ v + IsWittSubspaceLtPred2 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b) τ v := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold ArtinGaloisNs692.CoreArithmeticNs2796 artinGaloisDef_1222
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b <;> simp [h, ArtinGaloisNs1672.absDef_362, ArtinGaloisNs1672.S]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun j _ => by simp [ArtinGaloisNs1672.absDef_362, hb'])
      (by simp)]
    simp only [ArtinGaloisNs1672.absDef_362, ArtinGaloisNs1672.S, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun i => IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b) i τ v) R.poly_coeff_mem_of_mvpoly_lem]
    exact sum_mem_lem_1676 hη h_le_hyp_6070 hL τ v

end Block

section CoreArithmeticNs872

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {β₀ A a : ℝ} {c : ℕ} {B : ℝ}
  {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B}

theorem artin_galois_prop_of_card_lem_72 {X : Type*} (S T : X → Prop)
    (h : (Nat.card {x // S x ∧ T x} : ℝ) / Nat.card {x // S x} = 1) (x : X) (hx : S x) : T x := by
  have hden : Nat.card {x // S x} ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  have heq : Nat.card {x // S x ∧ T x} = Nat.card {x // S x} := by
    have h1 := (div_eq_one_iff_eq (by exact_mod_cast hden)).1 h
    exact_mod_cast h1
  haveI : Finite {x // S x} := Nat.finite_of_card_ne_zero hden
  have hinj : Function.Injective (fun y : {x // S x ∧ T x} => (⟨y.1, y.2.1⟩ : {x // S x})) :=
    fun y z hyz => Subtype.ext (congrArg (fun w : {x // S x} => w.1) hyz)
  obtain ⟨y, hy⟩ := (hinj.bijective_of_nat_card_le heq.ge).2 ⟨x, hx⟩
  have : y.1 = x := congrArg Subtype.val hy
  exact this ▸ y.2.2

theorem artin_galois_eq_lem_5556 (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) (p : R.supp) (hp : (p.1.1.P : ℕ) = R.q₀) :
    (R.L' p).MatrixLinearNs718 = 1 := by
  have : Fact ((p.1.1.P : ℕ)).Prime := ⟨p.1.1.P.2⟩
  have hs := R.prop_fld_272
  rw [← hp] at hs
  unfold idealDiscrPrimeDef at hs
  split_ifs at hs with hc
  swap
  · norm_num at hs
  have det_exists_lem_30 := ideal_prop_of_zmod_lem (p.1.1.P : ℕ) p.1.1.ι
  have h_prime_eq_hyp_8 := artin_galois_prop_of_card_lem_72 _ _ hs (RingHom.ker p.1.1.ι) ⟨det_exists_lem_30.1.isPrime, det_exists_lem_30.2⟩
  have h1 := (artin_galois_iff_of_zmod_lem (p.1.1.P : ℕ) p.1.1.ι 1).2 h_prime_eq_hyp_8
  obtain ⟨σ, -, huniq⟩ := artin_galois_eq_of_galois_discr_lem (L := L) (p.1.1.P : ℕ) hc.2 p.1.1.ι
  rw [huniq _ (R.L' p).frob, huniq 1 h1]

theorem log_sum_le_of_exp_abs_lem (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant)
    (hx : Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))) ≤ ArtinGaloisNs846.x)
    (p : R.supp) (b : Fin ArtinGaloisNs846.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ i ∈ Finset.range ((R.L' p).CoreArithmeticNs2718 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.absDef_362 k = b),
      R.S k ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2 := by
  set E' := (|a| + 12) * (cH : ℝ) + 10 * (|a| + 8) with h_exp_le_hyp_114
  have h_le_hyp_206 : 0 ≤ E' := by positivity
  have hx1 : 1 ≤ ArtinGaloisNs846.x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have ht : 12 + 4 * E' ≤ Real.log ArtinGaloisNs846.x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hη : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) ArtinGaloisNs846.prop_fld_2004
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.val_fld_2190
  have h_step_hyp_23306 : 0 < R.coreArithmeticDef_826 := div_pos hη (by linarith)
  have h_le_hyp_4180 : R.coreArithmeticDef_826 ≤ 1 / 10 := by
    have : R.coreArithmeticDef_826 ≤ ArtinGaloisNs846.η := div_le_self hη.le hM
    linarith [ArtinGaloisNs846.prop_fld_1322]
  have hq₀ : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.two_le
  have h_coeff_eq_hyp_48 : 0 ≤ R.schemeSchemeDef_22 := Real.log_nonneg (by linarith)
  have h_step_hyp_29356 : (5 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast (R.pl p.1 p.2).core_arithmetic_le_lem_6742
  have h_mem_hyp_1610 : 1 < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  set s := Real.log ((R.L' p).P : ℝ) with hs
  have hs1 : 1 < s := lt_of_lt_of_le h_mem_hyp_1610 (Real.log_le_log (by norm_num) h_step_hyp_29356)
  have hs0 : 0 < s := by linarith
  rw [Finset.sum_congr rfl (fun i _ => artin_galois_eq_of_sum_lem_34 R h_step_hyp_23306 h_le_hyp_4180 h_coeff_eq_hyp_48 b _ _), Finset.sum_add_distrib]
  have hA := sum_le_lem_882 u s 0 (Real.log ArtinGaloisNs846.x) ArtinGaloisNs846.x hs0 ((R.L' p).CoreArithmeticNs2718 + 1)
    (fun i => ArtinGaloisNs846.CoreArithmeticNs2796 b ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + i * s)) hx0.le
    (fun i => artin_galois_le_lem_2156 ArtinGaloisNs846 hη hx0.le b _ _)
    (fun i hi => artin_galois_eq_zero_of_log_lem ArtinGaloisNs846 hη b _ (by
      by_contra h; push_neg at h; exact hi ⟨by linarith [h.1], by linarith [h.2]⟩))
  have hB := sum_le_lem_882 u s R.schemeSchemeDef_22 R.schemeSchemeDef_22 (ArtinGaloisNs846.sc.n : ℝ) hs0 ((R.L' p).CoreArithmeticNs2718 + 1)
    (fun i => IsWittSubspaceLtPred2 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b) ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + i * s)) (by positivity)
    (fun i => convex_measure_eq_zero_lem_352 (fun τ u => log_eq_zero_lem_14 ArtinGaloisNs846 b τ u) _ _)
    (fun i hi => convex_measure_eq_zero_lem_818 h_step_hyp_23306 _ (by
      by_contra h; push_neg at h; exact hi ⟨h.1, by linarith [h.2]⟩))
  have hceil : ∀ l : ℝ, 0 ≤ l → (⌈l / s⌉₊ : ℝ) ≤ l + 1 := fun l hl => by
    have h1 := (Nat.ceil_lt_add_one (div_nonneg hl hs0.le)).le
    have h2 : l / s ≤ l := div_le_self hl hs1.le
    linarith
  have h_log_le_hyp_442 : R.schemeSchemeDef_22 ≤ 1 + E' * Real.log ArtinGaloisNs846.x := by
    unfold ArtinGaloisNs1672.schemeSchemeDef_22
    have h1 := R.prop_fld_2394
    have hE : (a + 12) * cH + 10 * (a + 8) ≤ E' := by
      have : a ≤ |a| := le_abs_self a
      have : (0 : ℝ) ≤ cH := Nat.cast_nonneg _
      nlinarith
    have h2 : ArtinGaloisNs846.x ^ ((a + 12) * cH + 10 * (a + 8)) ≤ ArtinGaloisNs846.x ^ E' := Real.rpow_le_rpow_of_exponent_le hx1 hE
    have h3 : Real.log R.q₀ ≤ Real.log (2 * ArtinGaloisNs846.x ^ E') := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0] at h3
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hn : (ArtinGaloisNs846.sc.n : ℝ) ≤ ArtinGaloisNs846.x + 1 := by rw [ArtinGaloisNs846.prime_val_lt_lem_2.n_eq]; exact (Nat.ceil_lt_add_one hx0.le).le
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ ArtinGaloisNs846.sc.n := Nat.cast_nonneg _
  have hm : ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) := Nat.le_ceil _
  have h_step_hyp_61688 := hceil (Real.log ArtinGaloisNs846.x) (by linarith)
  have h_eq_hyp_5226 := hceil R.schemeSchemeDef_22 h_coeff_eq_hyp_48
  have matrix_linear_exists_lem_1318 : 0 ≤ Real.log ArtinGaloisNs846.x := by linarith
  have key : Real.log ArtinGaloisNs846.x + 1 + 2 * (2 + E' * Real.log ArtinGaloisNs846.x) ≤ Real.log ArtinGaloisNs846.x ^ 2 / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) matrix_linear_exists_lem_1318, mul_nonneg h_le_hyp_206 matrix_linear_exists_lem_1318]
  calc _ ≤ (⌈Real.log ArtinGaloisNs846.x / s⌉₊ : ℝ) * ArtinGaloisNs846.x + ⌈R.schemeSchemeDef_22 / s⌉₊ * (ArtinGaloisNs846.sc.n : ℝ) := by
        simpa using add_le_add hA hB
    _ ≤ (Real.log ArtinGaloisNs846.x + 1) * ArtinGaloisNs846.x + (2 + E' * Real.log ArtinGaloisNs846.x) * (2 * ArtinGaloisNs846.x) := by
        refine add_le_add (mul_le_mul_of_nonneg_right h_step_hyp_61688 hx0.le) ?_
        exact mul_le_mul (by linarith) (by linarith) core_arithmetic_le_lem_1142 (by positivity)
    _ ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left key hx0.le]
    _ ≤ _ := by linarith

theorem log_sum_le_of_exp_abs_lem_2 (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant)
    (hx : Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))) ≤ ArtinGaloisNs846.x)
    (p : R.supp) (hp : (p.1.1.P : ℕ) = R.q₀) (b : Fin ArtinGaloisNs846.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ i ∈ Finset.range ((R.L' p).CoreArithmeticNs2718 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.absDef_362 k = b),
      R.S k ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ ArtinGaloisNs846.sc.n := by
  have hx1 : 1 ≤ ArtinGaloisNs846.x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hη : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) ArtinGaloisNs846.prop_fld_2004
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.val_fld_2190
  have h_step_hyp_23306 : 0 < R.coreArithmeticDef_826 := div_pos hη (by linarith)
  have h_le_hyp_4180 : R.coreArithmeticDef_826 ≤ 1 / 10 := by
    have : R.coreArithmeticDef_826 ≤ ArtinGaloisNs846.η := div_le_self hη.le hM
    linarith [ArtinGaloisNs846.prop_fld_1322]
  have hq₀ : (1 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt
  have h_coeff_eq_hyp_48 : 0 ≤ R.schemeSchemeDef_22 := Real.log_nonneg hq₀.le
  have h_lt_hyp_998 : 0 < R.schemeSchemeDef_22 := Real.log_pos hq₀
  have hxq : ArtinGaloisNs846.x ≤ R.q₀ := by
    have ha := R.prop_fld_306
    have hE : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ cH := Nat.cast_nonneg _
      nlinarith
    have h2 := Real.rpow_le_rpow_of_exponent_le hx1 hE
    rw [Real.rpow_one] at h2
    exact h2.trans R.prop_fld_724
  have h_log_hyp_534 : Real.log ArtinGaloisNs846.x ≤ R.schemeSchemeDef_22 := Real.log_le_log hx0 hxq
  have hxn : ArtinGaloisNs846.x ≤ ArtinGaloisNs846.sc.n := by rw [ArtinGaloisNs846.prime_val_lt_lem_2.n_eq]; exact Nat.le_ceil _
  have hFn : ∀ τ u, ArtinGaloisNs846.CoreArithmeticNs2796 b τ u ≤ ArtinGaloisNs846.sc.n := fun τ u => (artin_galois_le_lem_2156 ArtinGaloisNs846 hη hx0.le b τ u).trans hxn
  have h_step_hyp_39358 := artin_galois_eq_lem_5556 R p hp
  have hPL : Real.log ((R.L' p).P : ℝ) = R.schemeSchemeDef_22 := by
    rw [show (R.L' p).P = R.q₀ from hp]; rfl
  rw [h_step_hyp_39358, hPL]
  simp only [one_pow, one_mul]
  rw [Finset.sum_congr rfl (fun i _ => artin_galois_eq_of_sum_lem_34 R h_step_hyp_23306 h_le_hyp_4180 h_coeff_eq_hyp_48 b _ _), Finset.sum_add_distrib]
  have hg := sum_le_lem_882 (u - R.schemeSchemeDef_22) R.schemeSchemeDef_22 0 R.schemeSchemeDef_22 (ArtinGaloisNs846.sc.n : ℝ) h_lt_hyp_998 ((R.L' p).CoreArithmeticNs2718 + 2)
    (fun i => ArtinGaloisNs846.CoreArithmeticNs2796 b τ (u - R.schemeSchemeDef_22 + i * R.schemeSchemeDef_22) +
      IsWittSubspaceLtPred2 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b) τ (u - R.schemeSchemeDef_22 + i * R.schemeSchemeDef_22 + R.schemeSchemeDef_22)) (by positivity)
    (fun i => convex_measure_le_lem_2140 h_step_hyp_23306 hFn (fun τ => artin_galois_prop_lem_300 ArtinGaloisNs846 hη R.M₀ R.val_fld_2190 b τ) τ _)
    (fun i hi => by
      have h1 : ArtinGaloisNs846.CoreArithmeticNs2796 b τ (u - R.schemeSchemeDef_22 + i * R.schemeSchemeDef_22) = 0 := artin_galois_eq_zero_of_log_lem ArtinGaloisNs846 hη b τ (by
        by_contra h; push_neg at h; exact hi ⟨h.1, by linarith [h.2]⟩)
      have h2 : IsWittSubspaceLtPred2 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b) τ (u - R.schemeSchemeDef_22 + i * R.schemeSchemeDef_22 + R.schemeSchemeDef_22) = 0 :=
        convex_measure_eq_zero_lem_818 h_step_hyp_23306 τ (by
          by_contra h; push_neg at h; exact hi ⟨by linarith [h.1], by linarith [h.2]⟩)
      simp only [h1, h2, add_zero])
  rw [div_self h_lt_hyp_998.ne', Nat.ceil_one, Nat.cast_one, one_mul, Finset.sum_add_distrib] at hg
  have hA : ∑ i ∈ Finset.range ((R.L' p).CoreArithmeticNs2718 + 1), ArtinGaloisNs846.CoreArithmeticNs2796 b τ (u + i * R.schemeSchemeDef_22) ≤
      ∑ i ∈ Finset.range ((R.L' p).CoreArithmeticNs2718 + 2), ArtinGaloisNs846.CoreArithmeticNs2796 b τ (u - R.schemeSchemeDef_22 + i * R.schemeSchemeDef_22) := by
    rw [Finset.sum_range_succ' (fun i : ℕ => ArtinGaloisNs846.CoreArithmeticNs2796 b τ (u - R.schemeSchemeDef_22 + i * R.schemeSchemeDef_22))]
    have e : ∀ i : ℕ, u - R.schemeSchemeDef_22 + ((i + 1 : ℕ) : ℝ) * R.schemeSchemeDef_22 = u + i * R.schemeSchemeDef_22 := fun i => by push_cast; ring
    simp only [e]
    linarith [log_eq_zero_lem_14 ArtinGaloisNs846 b τ (u - R.schemeSchemeDef_22 + ((0 : ℕ) : ℝ) * R.schemeSchemeDef_22)]
  have hB : ∑ i ∈ Finset.range ((R.L' p).CoreArithmeticNs2718 + 1), IsWittSubspaceLtPred2 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b) τ (u + i * R.schemeSchemeDef_22) ≤
      ∑ i ∈ Finset.range ((R.L' p).CoreArithmeticNs2718 + 2),
        IsWittSubspaceLtPred2 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b) τ (u - R.schemeSchemeDef_22 + i * R.schemeSchemeDef_22 + R.schemeSchemeDef_22) := by
    rw [Finset.sum_range_succ _ ((R.L' p).CoreArithmeticNs2718 + 1)]
    have e : ∀ i : ℕ, u - R.schemeSchemeDef_22 + (i : ℝ) * R.schemeSchemeDef_22 + R.schemeSchemeDef_22 = u + i * R.schemeSchemeDef_22 := fun i => by ring
    simp only [e]
    linarith [convex_measure_le_lem_3752 (η' := R.coreArithmeticDef_826) (L := R.schemeSchemeDef_22) hFn τ (u + (((R.L' p).CoreArithmeticNs2718 + 1 : ℕ) : ℝ) * R.schemeSchemeDef_22)]
  linarith

end CoreArithmeticNs872

end ArtinDedekindLSeries.ArtinGaloisNs498.CombinatoricsGraphNs94
