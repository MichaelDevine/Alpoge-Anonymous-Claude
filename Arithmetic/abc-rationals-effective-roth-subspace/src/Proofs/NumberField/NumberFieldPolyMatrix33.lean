import Proofs.NumberField.NumberFieldPolyTrace3
import Proofs.Norm.ComplexNormExp5
import Proofs.Matrix.MatrixFinsetCard11

noncomputable section

namespace aux_sym_4781.aux_sym_5681.aux_sym_309

open NumberField Module Polynomial
open aux_sym_4781.AuxNs3872 (aux_le_lem_1580 aux_le_lem_6634 aux_eq_lem_4033 aux_lem_30658 aux_le_lem_2234 aux_sym_3995)
open AuxNs4956 (auxDef_2466 NumberFieldPolyFinrankStruct)

variable {F : Type} [Field F] [NumberField F]

def auxDef_6349 {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

def auxDef_7205 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem sum_eq_lem_735 {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    auxDef_6349 θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

omit [NumberField F] in
theorem aux_iff_lem_1140 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ auxDef_7205 y w ↔
      ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  simp [auxDef_7205, funext_iff]

theorem le_of_exp_lem_2 {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ}
    (hE : 0 ≤ E) (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_6349 θ m i) ≤ E + d * aux_sym_5167.aux_sym_349.aux_sym_2211 θ + d := by
  have h := card_sum_le_lem_12 Finset.univ (fun a : Fin d => m (i, a) • θ ^ (a : ℕ))
    (add_nonneg hE (mul_nonneg d.cast_nonneg (aux_le_lem_8466 θ))) fun a _ => by
      have := mul_le_mul_of_nonneg_right (Nat.cast_le.2 a.isLt.le) (aux_le_lem_8466 θ)
      linarith [aux_le_lem_1212 (m (i, a)) (θ ^ (a : ℕ)), le_of_exp_lem_43 hE (hm a),
        aux_le_lem_2234 θ a]
  rwa [Finset.card_univ, Fintype.card_fin] at h

private theorem le_of_poly_lem_38 {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumberFieldPolyFinrankStruct F d θ f Δ co) (a : ℕ) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 (polyCoeffSumDef_3 f θ a) ≤
      (d + 1) * auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F + d := by
  have hθ : aux_sym_5167.aux_sym_349.aux_sym_2211 θ ≤ auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F := hT.aux_sym_2870
  have hK : 0 ≤ (d + 1) * (auxDef_2466 d : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
    mul_nonneg (by positivity) (by linarith [aux_le_lem_4573 (F := F)])
  have h := card_sum_le_lem_12 (Finset.range (f.natDegree - a)) (fun i => f.coeff (a + 1 + i) • θ ^ i)
    (B := (d + 1) * auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F) hK fun i hi => by
      rw [Finset.mem_range, hT.natDegree_eq] at hi
      have := mul_le_mul (Nat.cast_le.2 (by omega : i ≤ d)) hθ (aux_le_lem_8466 θ) d.cast_nonneg
      have : aux_sym_5167.aux_sym_17 (f.coeff (a + 1 + i)) ≤ auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
        hT.coeff_fld_3 (a + 1 + i)
      linarith [aux_le_lem_1212 (f.coeff (a + 1 + i)) (θ ^ i), aux_le_lem_2234 θ i]
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.natDegree_eq]; exact_mod_cast d.sub_le a
  rw [Finset.card_range] at h
  exact h.trans (by linarith)

theorem comap_of_poly_exp_lem {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumberFieldPolyFinrankStruct F d θ f Δ co) {μ : Type} [Fintype μ]
    (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B) (hY : ∀ i, aux_sym_5167.aux_sym_349.aux_sym_2211 (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B *
        Real.exp (Y + (d + 1) * auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F) < w)
    (h_step_41736 : Real.log B + (d + 1) * auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, aux_sym_5167.aux_sym_349.aux_sym_2211 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    sumDef_126 ((auxDef_7205 y w).comap (auxDef_6349 (d := d) θ)) w B := by
  classical
  intro l hl aux_sym_2075
  have hD := aux_le_lem_4573 (F := F)
  have hθ : aux_sym_5167.aux_sym_349.aux_sym_2211 θ ≤ auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F := hT.aux_sym_2870
  have h_step_49886 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : 0 ≤ (d + 1) * (auxDef_2466 d : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
    mul_nonneg (by positivity) (by linarith)
  have aux_sym_8282 : ∀ (j : Fin d) (p : μ × Fin d),
      |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤
        Real.exp (Y + (d + 1) * auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F) := by
    intro j p
    refine (exp_le_lem_201 _).trans (Real.exp_le_exp.2 ?_)
    have : aux_sym_5167.aux_sym_17 (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 (θ ^ (j : ℕ) * y p.1) +
        auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
      hT.log_le_of_number_field_poly_lem _ _
    have := mul_le_mul (Nat.cast_le.2 j.isLt.le) hθ (aux_le_lem_8466 θ) d.cast_nonneg
    linarith [aux_le_lem_1580 (θ ^ (j : ℕ)) (y p.1), aux_le_lem_2234 θ j, hY p.1]
  have h_step_17180 : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    refine Int.eq_zero_of_abs_lt_dvd (aux_sym_2075 _ ?_) ?_
    · rw [AddSubgroup.mem_comap, aux_iff_lem_1140]
      refine ⟨Δ * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [sum_eq_lem_735, Pi.zero_apply, mul_zero, add_zero, mul_assoc, hT.aux_sym_684]
    · have : |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| < w := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ hsize)
        calc ∑ p, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
            ≤ ∑ _p : μ × Fin d, (B : ℝ) *
                Real.exp (Y + (d + 1) * auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F) := by
              gcongr with p
              rw [abs_mul]
              exact mul_le_mul (by exact_mod_cast hl p) (aux_sym_8282 j p) (abs_nonneg _) (by positivity)
          _ = _ := by simp [mul_assoc]
      exact_mod_cast this
  obtain ⟨hsum, aux_sym_8036⟩ := sum_ne_zero_of_poly_lem_2 hT y l h_step_17180
  by_contra h_step_17229
  refine aux_sym_8036 h_step_17229 (hrel _ (fun i => ?_) hsum)
  have h := card_sum_le_lem_12 Finset.univ (fun a : Fin d => l (i, a) • polyCoeffSumDef_3 f θ a)
    (B := Real.log B + ((d + 1) * auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F + d))
    (by linarith [Real.log_nonneg h_step_49886, (d.cast_nonneg : (0 : ℝ) ≤ d)]) fun a _ => by
      linarith [aux_le_lem_1212 (l (i, a)) (polyCoeffSumDef_3 f θ a), le_of_poly_lem_38 hT a,
        log_le_lem_758 h_step_49886 (by exact_mod_cast hl (i, a))]
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

theorem det_ne_zero_lem_39 {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ)
    (aux_sym_6589 : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => auxDef_6349 θ (v (e k)) i).det ≠ 0 := by
  classical
  let φ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have hφ : ∀ m i, φ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := fun m i => by simp [φ]
  have hinj : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot'.2 fun m hm => funext fun p => by
    have h := congrFun hm p.1
    rw [hφ, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.1 hind (fun a => m (p.1, a)) h p.2
  let r : μ × Fin d → (μ → F) := fun b => φ fun p => (v b p : ℚ)
  have hr : LinearIndependent ℚ r := by
    refine LinearIndependent.map' ?_ φ hinj
    have h : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.2 aux_sym_6589
    exact Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    simp [Module.finrank_pi_fintype, hd, Fintype.card_prod, mul_comm]
  have h_step_26873 : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := fun z =>
    Submodule.span_le_restrictScalars ℚ F _
      (by rw [hr.span_eq_top_of_card_eq_finrank' hcard]; trivial)
  obtain ⟨s, hs, h_step_27437, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) :=
    Basis.mk hli (by rw [Subtype.range_coe, h_step_27437]; exact fun z _ => h_step_26873 z)
  let e₀ : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  choose e he using fun k : μ => hs (e₀.symm k).2
  have aux_sym_6395 := (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp _ e₀.symm.injective))
  refine ⟨e, fun h0 => aux_sym_6395.ne_zero ?_⟩
  have h_step_47478 : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => auxDef_6349 θ (v (e k)) i) =
      Matrix.of fun k => ((e₀.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp [sum_eq_lem_735, r, hφ, Rat.smul_def, zsmul_eq_mul]
  have h1 := congrArg (algebraMap (𝓞 F) F) h0
  rw [RingHom.map_det, h_step_47478, map_zero] at h1
  exact h1

theorem number_field_matrix_ne_zero_lem (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
      0 ≤ L → (∀ i, aux_sym_5167.aux_sym_349.aux_sym_2211 (y i) ≤ Y) → L + Y + C * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ Real.log w →
      (∀ c : μ → 𝓞 F, (∀ i, aux_sym_5167.aux_sym_349.aux_sym_2211 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
          aux_sym_5167.aux_sym_349.aux_sym_2211 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧
          aux_sym_5167.aux_sym_349.aux_sym_2211 (t b) ≤ 2 * Real.log w ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 (v b i) ≤ 2 * Real.log w := by
  classical
  obtain ⟨aux_sym_2857, h_step_2826⟩ := number_field_finrank_ne_zero_lem_9 d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (auxDef_2466 d : ℝ)
  set C₁ : ℝ := (d + 1) * K + 2 * d + M + 2 with hC₁
  set C₂ : ℝ := max aux_sym_2857 0
  refine ⟨C₁ + d * K + 3 * M + 2 * d + C₂ + 3, fun F _ _ hd y w L Y hL hY hw hrel => ?_⟩
  set C : ℝ := C₁ + d * K + 3 * M + 2 * d + C₂ + 3 with hC
  set D : ℝ := aux_sym_5167.aux_sym_349.aux_sym_7133 F
  have hD1 : 1 ≤ D := aux_le_lem_4573
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have aux_sym_7333 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCD : C * D = C₁ * D + d * K * D + 3 * M * D + 2 * d * D + C₂ * D + 3 * D := by
    rw [hC]; ring
  have h_step_4109 : (d + 1) * K * D + (2 * d + M + 2) ≤ C₁ * D := by
    rw [hC₁]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * d + M + 2) (sub_nonneg.2 hD1)]
  have h_step_27193 : 0 ≤ C₁ * D := le_trans (by positivity) h_step_4109
  have h_step_38491 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right aux_sym_7333 hD1
  have h_step_45764 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right aux_sym_6653 hD1
  have h_step_6551 : 0 ≤ d * K * D := by positivity
  have h_step_25580 : aux_sym_2857 * D ≤ C₂ * D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h_step_8921 : 0 ≤ C₂ * D := mul_nonneg (le_max_right _ _) (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i₀⟩⟩
  · exact ⟨0, 0, by simp, isEmptyElim⟩
  have h_step_33655 : 0 ≤ Y := (aux_le_lem_8466 (y i₀)).trans (hY i₀)
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.2 fun h => by simp [h] at hw; linarith
  have h_step_25227 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have aux_sym_5417 : 0 ≤ Real.log w := Real.log_nonneg h_step_25227
  set B : ℕ := ⌊Real.exp (L - C₁ * D)⌋₊
  obtain hB0 | hB1 := Nat.eq_zero_or_pos B
  ·
    have h_step_15425 : L < C₁ * D := by
      have := Nat.floor_eq_zero.1 hB0
      rw [← Real.exp_zero, Real.exp_lt_exp] at this
      linarith
    have h_step_45958 : aux_sym_5167.aux_sym_349.aux_sym_2211 (w : 𝓞 F) = Real.log w := by
      have := aux_sym_3995 (F := F) w
      rwa [Int.cast_natCast, log_eq_lem_24 hw1] at this
    refine ⟨0, fun b i => (1 : Matrix μ μ (𝓞 F)) b i, ?_, fun b i => ?_⟩
    · have : (Matrix.of fun b i => (0 : μ → 𝓞 F) b * y i + w * (1 : Matrix μ μ (𝓞 F)) b i) =
          (w : 𝓞 F) • (1 : Matrix μ μ (𝓞 F)) := by
        ext b i
        simp
      rw [this, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (by exact_mod_cast (by omega : w ≠ 0))
    · obtain rfl | h := eq_or_ne b i
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_eq, mul_one, h_step_45958, aux_eq_zero_lem_513,
          aux_lem_30658]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_ne h, mul_zero, aux_eq_zero_lem_513]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h_step_49886 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have h_step_50523 : (B : ℝ) ≤ Real.exp (L - C₁ * D) := Nat.floor_le (Real.exp_pos _).le
  have h_step_6695 : Real.exp (L - C₁ * D) < B + 1 := Nat.lt_floor_add_one _
  obtain ⟨θ, f, Δ, co, hT⟩ := poly_exists_of_number_field_finrank_lem_2 F d hd
  have hθ : aux_sym_5167.aux_sym_349.aux_sym_2211 θ ≤ K * D := hT.aux_sym_2870
  have hsize : (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) < w := calc
    _ ≤ Real.exp M * Real.exp (L - C₁ * D) * Real.exp (Y + (d + 1) * K * D) := by
        gcongr
        linarith [Real.add_one_le_exp (M : ℝ)]
    _ = Real.exp (M + (L - C₁ * D) + (Y + (d + 1) * K * D)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp (Real.log w) := Real.exp_lt_exp.2 (by linarith)
    _ = w := Real.exp_log (by linarith)
  have h_step_41736 : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by
    linarith [(Real.log_le_iff_le_exp (by linarith)).2 h_step_50523]
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (auxDef_7205 y w).comap (auxDef_6349 (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, aux_iff_lem_1140, map_zsmul]
    exact ⟨0, auxDef_6349 θ m, fun i => by simp⟩
  obtain ⟨v, h_step_54734, aux_sym_6395, h_step_8084⟩ := aux_lem_17018
    aux_lem_11671 (μ × Fin d) _ w B (by omega) hB1 hU
    (comap_of_poly_exp_lem hT y w B hB1 hY hsize h_step_41736 hrel)
  rw [← hM] at h_step_8084
  obtain ⟨e, he⟩ := det_ne_zero_lem_39 (AuxNs6657.lin_indep_lem_3 d θ
      hT.linearIndependent) hd v aux_sym_6395
  choose P U hP using fun k => (aux_iff_lem_1140 y w _).1 (AddSubgroup.mem_comap.1 (h_step_54734 (e k)))
  choose T h_step_18768 h_step_43149 using fun k => h_step_2826 F hd (P k) w (by exact_mod_cast (by omega : w ≠ 0))
  choose Q hQ using h_step_18768
  have hentry : ∀ k i, T k * y i + w * (U k i + Q k * y i) = auxDef_6349 θ (v (e k)) i := by
    intro k i
    rw [← hP k i]
    linear_combination (-(y i)) * (by simpa using hQ k : P k - T k = w * Q k)
  have hsq : √((M : ℝ) / B) ≤ Real.exp (M + (C₁ * D - L) / 2) := by
    rw [show (M : ℝ) + (C₁ * D - L) / 2 = (2 * M + (C₁ * D - L)) / 2 by ring, Real.exp_half]
    gcongr
    rw [div_le_iff₀ (by linarith), Real.exp_add]
    have hu := Real.exp_pos (C₁ * D - L)
    have huv : Real.exp (C₁ * D - L) * Real.exp (L - C₁ * D) = 1 := by rw [← Real.exp_add]; simp
    have h2 : 1 ≤ 2 * (Real.exp (C₁ * D - L) * B) := by
      linarith [mul_lt_mul_of_pos_left h_step_6695 hu, mul_le_mul_of_nonneg_left h_step_49886 hu.le]
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * (M : ℝ)))
      (by positivity : 0 ≤ Real.exp (C₁ * D - L) * B), mul_le_mul_of_nonneg_left h2 aux_sym_7333]
  have h_step_44342 : ∀ k i,
      aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_6349 θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have h_step_20144 : ∀ p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C₁ * D - L) / 2) := by
      intro p
      refine (h_step_8084 (e k) p).trans ?_
      rw [show Real.log w + 2 * M + (C₁ * D - L) / 2 = Real.log w + M + (M + (C₁ * D - L) / 2)
        by ring, Real.exp_add, Real.exp_add, Real.exp_log (by linarith), mul_assoc]
      gcongr
      exact Real.add_one_le_exp _
    have := le_of_exp_lem_2 θ (v (e k)) i (by linarith) fun a => h_step_20144 (i, a)
    have := mul_le_mul_of_nonneg_left hθ aux_sym_6653
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, by simpa only [hentry] using he, fun k i => ?_⟩
  have aux_sym_9572 : aux_sym_5167.aux_sym_349.aux_sym_2211 (T k) ≤ Real.log w + aux_sym_2857 * D := by simpa only [log_eq_lem_24 hw1] using h_step_43149 k
  have h_step_4636 : aux_sym_5167.aux_sym_349.aux_sym_2211 (T k * y i) ≤ Real.log w + aux_sym_2857 * D + Y := by
    linarith [aux_le_lem_1580 (T k) (y i), hY i]
  refine ⟨by rw [hentry]; linarith [h_step_44342 k i], by linarith, ?_⟩
  have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = auxDef_6349 θ (v (e k)) i + -(T k * y i) := by
    rw [← hentry]; ring
  have h1 := aux_le_lem_6202 hw1 (U k i + Q k * y i)
  have h2 := aux_le_lem_6634 (auxDef_6349 θ (v (e k)) i) (-(T k * y i))
  rw [aux_eq_lem_4033, ← hsub] at h2
  have h3 : max (aux_sym_5167.aux_sym_349.aux_sym_2211 (auxDef_6349 θ (v (e k)) i)) (aux_sym_5167.aux_sym_349.aux_sym_2211 (T k * y i)) ≤
      2 * Real.log w - 1 :=
    max_le (by linarith [h_step_44342 k i]) (by linarith)
  linarith

end aux_sym_4781.aux_sym_5681.aux_sym_309
