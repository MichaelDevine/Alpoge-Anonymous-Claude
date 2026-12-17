module
public import Proofs.NumberField.NumberFieldPolyTrace

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309.AuxNs6666
open NumberField Module Polynomial
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

variable {F : Type} [Field F] [NumberField F]

def auxDef_6349 {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

omit [NumberField F] in
theorem sum_eq_lem_735 {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    auxDef_6349 θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

def auxDef_7205 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem aux_iff_lem_1140 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ auxDef_7205 y w ↔ ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  unfold auxDef_7205
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨t, v⟩, h⟩
    exact ⟨t, v, fun i => congrFun h i⟩
  · rintro ⟨t, v, h⟩
    exact ⟨⟨t, v⟩, funext h⟩

theorem le_of_exp_lem_43 {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) : aux_sym_17 n ≤ E := by
  have := log_le_lem_758 (Real.one_le_exp hE) h
  rwa [Real.log_exp] at this

section Laws
variable (aux_sym_8186 : numberFieldPlaceDef_4)
include aux_sym_8186

theorem aux_le_lem_6202 {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) : aux_sym_2211 x ≤ aux_sym_2211 ((w : 𝓞 F) * x) := by
  have h0 := aux_le_lem_8466 aux_sym_8186 ((w : 𝓞 F) * x)
  rw [place_exp_iff_lem aux_sym_8186 x h0]
  intro σ
  have h1 := (place_exp_iff_lem aux_sym_8186 ((w : 𝓞 F) * x) h0).mp le_rfl σ
  have h2 : σ (((w : 𝓞 F) * x : 𝓞 F) : F) = w * σ (x : F) := by
    rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have h3 : 0 ≤ σ (x : F) := by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have h4 : σ (x : F) ≤ w * σ (x : F) := le_mul_of_one_le_left h3 (by exact_mod_cast hw)
  linarith

theorem le_of_exp_lem_2 {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ} (hE : 0 ≤ E)
    (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) : aux_sym_2211 (auxDef_6349 θ m i) ≤ E + d * aux_sym_2211 θ + d := by
  rw [sum_eq_lem_735]
  have h_step_54337 := aux_le_lem_8466 aux_sym_8186 θ
  have h_step_12338 : ∀ a ∈ (Finset.univ : Finset (Fin d)), aux_sym_2211 (m (i, a) • θ ^ (a : ℕ)) ≤ E + d * aux_sym_2211 θ := by
    intro a _
    have h1 := aux_le_lem_1212 aux_sym_8186 (m (i, a)) (θ ^ (a : ℕ))
    have h2 := le_of_exp_lem_43 hE (hm a)
    have h3 := aux_le_lem_2234 aux_sym_8186 θ a
    have h4 : (a : ℝ) * aux_sym_2211 θ ≤ d * aux_sym_2211 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) h_step_54337
    linarith
  have hnn : 0 ≤ E + d * aux_sym_2211 θ := by
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) h_step_54337
    linarith
  have h := card_sum_le_lem_12 aux_sym_8186 Finset.univ _ hnn h_step_12338
  rwa [Finset.card_univ, Fintype.card_fin] at h

theorem le_of_poly_lem_38 {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : NumberFieldPolyFinrankStruct2 F d θ f Δ co) (a : ℕ) : aux_sym_2211 (polyCoeffSumDef_3 f θ a) ≤ (d + 1) * aux_sym_1105 d * aux_sym_7133 F + d := by
  unfold polyCoeffSumDef_3
  have hD : 1 ≤ aux_sym_7133 F := aux_le_lem_4573 aux_sym_8186
  have hθ : aux_sym_2211 θ ≤ aux_sym_1105 d * aux_sym_7133 F := hT.hθ
  have h_step_54337 := aux_le_lem_8466 aux_sym_8186 θ
  have h_step_12338 : ∀ i ∈ Finset.range (f.natDegree - a),
      aux_sym_2211 (f.coeff (a + 1 + i) • θ ^ i) ≤ (d + 1) * aux_sym_1105 d * aux_sym_7133 F := by
    intro i hi
    rw [Finset.mem_range, hT.poly_fld_7] at hi
    have h1 := aux_le_lem_1212 aux_sym_8186 (f.coeff (a + 1 + i)) (θ ^ i)
    have h2 : aux_sym_17 (f.coeff (a + 1 + i)) ≤ aux_sym_1105 d * aux_sym_7133 F := hT.coeff_fld_4 (a + 1 + i)
    have h3 := aux_le_lem_2234 aux_sym_8186 θ i
    have h4 : (i : ℝ) * aux_sym_2211 θ ≤ d * (aux_sym_1105 d * aux_sym_7133 F) :=
      mul_le_mul (by exact_mod_cast (by omega : i ≤ d)) hθ h_step_54337 (Nat.cast_nonneg _)
    linarith
  have hnn : 0 ≤ (d + 1) * (aux_sym_1105 d : ℝ) * aux_sym_7133 F :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
  have h := card_sum_le_lem_12 aux_sym_8186 _ _ hnn h_step_12338
  rw [Finset.card_range] at h
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.poly_fld_7]; exact_mod_cast Nat.sub_le d a
  linarith

theorem comap_of_poly_exp_lem {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : NumberFieldPolyFinrankStruct2 F d θ f Δ co) {μ : Type} [Fintype μ] (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B)
    (hY : ∀ i, aux_sym_2211 (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * aux_sym_1105 d * aux_sym_7133 F) < w)
    (h_step_41736 : Real.log B + (d + 1) * aux_sym_1105 d * aux_sym_7133 F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, aux_sym_2211 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    aux_sym_10678.Core.sumDef_126 ((auxDef_7205 y w).comap (auxDef_6349 (d := d) θ)) w B := by
  classical
  intro l hl aux_sym_2075
  have hD : 1 ≤ aux_sym_7133 F := aux_le_lem_4573 aux_sym_8186
  have hθ : aux_sym_2211 θ ≤ aux_sym_1105 d * aux_sym_7133 F := hT.hθ
  have h_step_54337 := aux_le_lem_8466 aux_sym_8186 θ
  have h_step_49886 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h_step_17180 : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    have hmem : (fun p : μ × Fin d => co (θ ^ (j : ℕ) * y p.1) p.2) ∈
        (auxDef_7205 y w).comap (auxDef_6349 (d := d) θ) := by
      rw [AddSubgroup.mem_comap, aux_iff_lem_1140]
      refine ⟨(Δ : 𝓞 F) * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [sum_eq_lem_735, Pi.zero_apply, mul_zero, add_zero]
      show (Δ : 𝓞 F) * θ ^ (j : ℕ) * y i = ∑ a : Fin d, co (θ ^ (j : ℕ) * y i) a • θ ^ (a : ℕ)
      rw [← hT.coord]
      ring
    have h_step_37899 := aux_sym_2075 _ hmem
    apply Int.eq_zero_of_abs_lt_dvd h_step_37899
    have hm : ∀ p : μ × Fin d,
        |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤ Real.exp (Y + (d + 1) * aux_sym_1105 d * aux_sym_7133 F) := by
      intro p
      refine (exp_le_lem_201 _).trans (Real.exp_le_exp.mpr ?_)
      have h1 : aux_sym_17 (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ aux_sym_2211 (θ ^ (j : ℕ) * y p.1) + aux_sym_1105 d * aux_sym_7133 F :=
        hT.log_fld_19 (θ ^ (j : ℕ) * y p.1) p.2
      have h2 := aux_le_lem_1580 aux_sym_8186 (θ ^ (j : ℕ)) (y p.1)
      have h3 := aux_le_lem_2234 aux_sym_8186 θ j
      have h4 : (j : ℝ) * aux_sym_2211 θ ≤ d * (aux_sym_1105 d * aux_sym_7133 F) :=
        mul_le_mul (by exact_mod_cast j.isLt.le) hθ h_step_54337 (Nat.cast_nonneg _)
      have h5 := hY p.1
      linarith
    have hsum : |((∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 : ℤ) : ℝ)| < w := by
      push_cast
      refine lt_of_le_of_lt ?_ hsize
      calc |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
          ≤ ∑ p : μ × Fin d, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : μ × Fin d, (B : ℝ) * Real.exp (Y + (d + 1) * aux_sym_1105 d * aux_sym_7133 F) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast hl p) (hm p) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * aux_sym_1105 d * aux_sym_7133 F) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    exact_mod_cast hsum
  obtain ⟨h_step_1239, aux_sym_8036⟩ := sum_ne_zero_of_poly_lem_2 hT y l h_step_17180
  by_contra h_step_17229
  apply aux_sym_8036 h_step_17229
  apply hrel _ _ h_step_1239
  intro i
  have h_step_12338 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      aux_sym_2211 (l (i, a) • polyCoeffSumDef_3 f θ a) ≤ Real.log B + ((d + 1) * aux_sym_1105 d * aux_sym_7133 F + d) := by
    intro a _
    have h1 := aux_le_lem_1212 aux_sym_8186 (l (i, a)) (polyCoeffSumDef_3 f θ a)
    have h2 : aux_sym_17 (l (i, a)) ≤ Real.log B := log_le_lem_758 h_step_49886 (by exact_mod_cast hl (i, a))
    have h3 := le_of_poly_lem_38 aux_sym_8186 hT a
    linarith
  have hnn : 0 ≤ Real.log B + ((d + 1) * aux_sym_1105 d * aux_sym_7133 F + d) := by
    have h1 := Real.log_nonneg h_step_49886
    have h2 : 0 ≤ (d + 1) * (aux_sym_1105 d : ℝ) * aux_sym_7133 F :=
      mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
    have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h := card_sum_le_lem_12 aux_sym_8186 Finset.univ _ hnn h_step_12338
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

end Laws

theorem det_ne_zero_lem_39 {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ) (aux_sym_6589 : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => auxDef_6349 θ (v (e k)) i).det ≠ 0 := by
  classical
  let φQ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have h_step_55423 : ∀ m i, φQ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := by
    intro m i
    simp [φQ]
  have hinj : Function.Injective φQ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    funext p
    have h := congrFun hm p.1
    rw [h_step_55423, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.mp hind (fun a => m (p.1, a)) h p.2
  let q : μ × Fin d → μ × Fin d → ℚ := fun b p => (v b p : ℚ)
  have hq : LinearIndependent ℚ q := by
    have h1 : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.mpr aux_sym_6589
    exact Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h1))
  let r : μ × Fin d → (μ → F) := fun b => φQ (q b)
  have hr : LinearIndependent ℚ r := hq.map' φQ (LinearMap.ker_eq_bot.mpr hinj)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hd, Fintype.card_prod,
      Fintype.card_fin]
  have h_step_18499 : Submodule.span ℚ (Set.range r) = ⊤ := hr.span_eq_top_of_card_eq_finrank' hcard
  have h_step_48141 : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := by
    intro z
    have hz : z ∈ Submodule.span ℚ (Set.range r) := by rw [h_step_18499]; trivial
    exact Submodule.span_le_restrictScalars ℚ F (Set.range r) hz
  obtain ⟨s, hs, h_step_26873, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) := Basis.mk hli (by
    rw [Subtype.range_coe, h_step_26873]
    intro z _
    exact h_step_48141 z)
  let e0 : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  have hmem : ∀ k : μ, ∃ b, r b = ((e0.symm k : s) : μ → F) := fun k => hs (e0.symm k).2
  choose e he using hmem
  refine ⟨e, ?_⟩
  have h_step_21558 : LinearIndependent F (fun k : μ => ((e0.symm k : s) : μ → F)) := hli.comp _ e0.symm.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp h_step_21558
  have h_step_46286 := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have h_step_47478 : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => auxDef_6349 θ (v (e k)) i) =
      Matrix.of fun k => ((e0.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, sum_eq_lem_735, map_sum,
      map_pow, r, h_step_55423, q, Rat.smul_def, Rat.cast_intCast, zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap,
      map_mul, map_intCast]
  intro h0
  apply h_step_46286.ne_zero
  have h1 : (algebraMap (𝓞 F) F) (Matrix.of fun k i => auxDef_6349 θ (v (e k)) i).det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det, h_step_47478] at h1
  exact h1

theorem aux_lem_32444 (aux_sym_8186 : numberFieldPlaceDef_4) (indep : aux_sym_10678.Core.matrixDetCardDef)
    (residue : numberFieldFinrankDef_29) : numberFieldMatrixDetDef_20 := by
  intro d μ _ _
  classical
  obtain ⟨aux_sym_2857, h_step_2826⟩ := residue d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (aux_sym_1105 d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with aux_sym_9197
  set h_step_4882 : ℝ := max aux_sym_2857 0 with h_step_3423
  refine ⟨C1 + d * K + 3 * M + 2 * d + h_step_4882 + 3, ?_⟩
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + h_step_4882 + 3 with hC
  set D : ℝ := aux_sym_7133 F with h_step_7547
  have hD : 1 ≤ D := aux_le_lem_4573 aux_sym_8186
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have aux_sym_7333 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_step_48201 : 0 ≤ h_step_4882 := le_max_right _ _
  have h_step_16826 : aux_sym_2857 ≤ h_step_4882 := le_max_left _ _
  have h_step_49659 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [aux_sym_9197]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D - 1 by linarith)]
  have h_step_44364 : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D by linarith)
    linarith
  have h_step_15272 : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + h_step_4882 * D + 3 * D := by rw [hC]; ring
  have h_step_38491 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right aux_sym_7333 hD
  have h_step_45764 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right aux_sym_6653 hD
  have h_step_6551 : 0 ≤ d * K * D := mul_nonneg (mul_nonneg aux_sym_6653 hK0) (by linarith)
  have h_step_25580 : aux_sym_2857 * D ≤ h_step_4882 * D := mul_le_mul_of_nonneg_right h_step_16826 (by linarith)
  have h_step_15202 : 0 ≤ h_step_4882 * D := mul_nonneg h_step_48201 (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have h_step_33655 : 0 ≤ Y := (aux_le_lem_8466 aux_sym_8186 (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have h_step_25227 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have h_step_40886 : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_step_45958 : aux_sym_2211 (w : 𝓞 F) = Real.log w := by
    have := aux_sym_3995 aux_sym_8186 (F := F) (w : ℤ)
    rwa [Int.cast_natCast, log_eq_lem_24 hw1] at this
  have h_step_46413 : 0 ≤ Real.log w := Real.log_nonneg h_step_25227
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with h_step_18648
  rcases Nat.eq_zero_or_pos B with hB0 | h_step_35682
  ·
    have h_step_15425 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag : (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases aux_sym_6026 : b = i
        · simp [aux_sym_6026]
        · simp [aux_sym_6026, Matrix.diagonal_apply_ne _ aux_sym_6026]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases aux_sym_6026 : b = i
        · rw [if_pos aux_sym_6026, zero_mul, zero_add, mul_one, h_step_45958]
          linarith
        · rw [if_neg aux_sym_6026, zero_mul, zero_add, mul_zero, aux_eq_zero_lem_513 aux_sym_8186]
          linarith
      · rw [aux_eq_zero_lem_513 aux_sym_8186]
        linarith
      · by_cases aux_sym_6026 : b = i
        · rw [if_pos aux_sym_6026, aux_lem_30658 aux_sym_8186]
          linarith
        · rw [if_neg aux_sym_6026, aux_eq_zero_lem_513 aux_sym_8186]
          linarith
  have hB1 : 1 ≤ B := h_step_35682
  have h_step_49886 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have h_step_50523 : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have h_step_6695 : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have h_step_47213 : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr h_step_50523
  obtain ⟨θ, f, Δ, co, hT⟩ := aux_lem_18985 F d hd
  have hθ : aux_sym_2211 θ ≤ K * D := hT.hθ
  have h_step_54337 := aux_le_lem_8466 aux_sym_8186 θ
  have hind := NumberFieldPolyNs9.lin_indep_lem_7 d θ hT.indep
  have h_step_41736 : Real.log B + (d + 1) * aux_sym_1105 d * aux_sym_7133 F + 2 * d ≤ L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * aux_sym_1105 d * aux_sym_7133 F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 h_step_50523 (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * aux_sym_1105 d * aux_sym_7133 F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := h_step_40886
  have h_step_36899 := comap_of_poly_exp_lem aux_sym_8186 hT y w B hB1 hY hsize h_step_41736 hrel
  have hU : ∀ m : μ × Fin d → ℤ, (w : ℤ) • m ∈ (auxDef_7205 y w).comap (auxDef_6349 (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, aux_iff_lem_1140]
    refine ⟨0, auxDef_6349 θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, sum_eq_lem_735, sum_eq_lem_735, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, h_step_54734, aux_sym_6395, h_step_8084⟩ := indep (μ × Fin d) ((auxDef_7205 y w).comap (auxDef_6349 (d := d) θ)) w B
    (by omega) (by omega) hU h_step_36899
  rw [← hM] at h_step_8084
  obtain ⟨e, he⟩ := det_ne_zero_lem_39 hind hd v aux_sym_6395
  have h_step_44394 : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * u i = auxDef_6349 θ (v (e k)) i := by
    intro k
    have := h_step_54734 (e k)
    rwa [AddSubgroup.mem_comap, aux_iff_lem_1140] at this
  choose P U hP using h_step_44394
  have hres : ∀ k : μ, ∃ t : 𝓞 F, ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ aux_sym_2211 t ≤ aux_sym_17 (w : ℤ) + aux_sym_2857 * D :=
    fun k => h_step_2826 F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T h_step_18768 h_step_43149 using hres
  choose Q hQ using h_step_18768
  have hentry : ∀ k i, T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = auxDef_6349 θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have h_step_20144 : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (h_step_8084 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have aux_sym_7858 : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have h_step_50676 : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have h_step_47032 := mul_le_mul_of_nonneg_right h_step_50676 hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have aux_sym_10106 : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right aux_sym_7333 h5
      have h_step_21241 : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤ Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right aux_sym_7858 h_step_21241
      have aux_sym_755 : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have aux_sym_6595 : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [aux_sym_6595]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [h_step_40886]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have h_step_44342 : ∀ k i, aux_sym_2211 (auxDef_6349 θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have h_step_4308 : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := le_of_exp_lem_2 aux_sym_8186 θ (v (e k)) i h_step_4308 (fun a => h_step_20144 k (i, a))
    have h2 : (d : ℝ) * aux_sym_2211 θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ aux_sym_6653
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have h_step_47478 : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => auxDef_6349 θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [h_step_47478]
    exact he
  · intro k i
    have aux_sym_9572 : aux_sym_2211 (T k) ≤ Real.log w + aux_sym_2857 * D := by
      have := h_step_43149 k
      rwa [log_eq_lem_24 hw1] at this
    have h_step_4636 : aux_sym_2211 (T k * y i) ≤ Real.log w + aux_sym_2857 * D + Y := by
      linarith [aux_le_lem_1580 aux_sym_8186 (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := h_step_44342 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := aux_le_lem_6202 aux_sym_8186 hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = auxDef_6349 θ (v (e k)) i + -(T k * y i) := by
        rw [← hentry]
        ring
      have h1 := aux_le_lem_6634 aux_sym_8186 (auxDef_6349 θ (v (e k)) i) (-(T k * y i))
      rw [aux_eq_lem_4033 aux_sym_8186] at h1
      have h2 := h_step_44342 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (aux_sym_2211 (auxDef_6349 θ (v (e k)) i)) (aux_sym_2211 (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + aux_sym_2857 * D + Y) := max_le_max h2 h_step_4636
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + aux_sym_2857 * D + Y) + 1 ≤ 2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + aux_sym_2857 * D + Y) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

end aux_sym_5167.V.aux_sym_309.AuxNs6666

namespace aux_sym_5167.V.aux_sym_309
open AuxNs6666

theorem aux_lem_6829 : auxDef_7418 := fun aux_sym_8186 indep =>
  ⟨aux_lem_23337 aux_sym_8186, aux_lem_32444 aux_sym_8186 indep (aux_lem_23337 aux_sym_8186)⟩

end aux_sym_5167.V.aux_sym_309
