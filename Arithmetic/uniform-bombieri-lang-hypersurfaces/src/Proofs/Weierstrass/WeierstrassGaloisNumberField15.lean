module
public import Proofs.NumberField.NumberFieldPolyMatrixEq12
public import Proofs.NumberField.NumberFieldValuationPolyIff
public import Proofs.Weierstrass.WeierstrassNumberFieldValuation5
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq16
public import Proofs.NumberField.NumberFieldMatrixDetLe16
public import Proofs.Topology.ComplexFilterEq3
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq4
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq19

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private lemma aux_lem_9719 (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : aux_sym_9908 g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have aux_sym_6739 := congrArg Complex.im h0
    have aux_sym_8919 := congrArg Complex.re h0
    simp at aux_sym_6739 aux_sym_8919
    have hc : g 1 0 = 0 := by
      rcases aux_sym_6739 with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using aux_sym_8919
    have aux_sym_6395 := g.2
    rw [Matrix.det_fin_two] at aux_sym_6395
    simp [hc, hd] at aux_sym_6395
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma aux_lem_3749 {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : aux_sym_9908 X τ σ)
    (hY : aux_sym_9908 Y σ ρ) : aux_sym_9908 (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma of_matrix_lem_51 (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : aux_sym_9908 A τ τ) : aux_sym_9908 (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  aux_lem_3749 (aux_lem_3749 (aux_lem_9719 g⁻¹ (inv_smul_smul g τ)) h) (aux_lem_9719 g rfl)

private lemma of_matrix_lem_49 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ σ : ℍ} (h : aux_sym_9908 X τ σ) {k : ℤ}
    (hk : 0 < k) : aux_sym_9908 (k • X) τ σ := by
  refine ⟨by rw [Matrix.det_smul, Fintype.card_fin]; exact mul_pos (pow_pos hk 2) h.1, ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  linear_combination (k : ℂ) * h.2

variable {F : Type} [Field F] [NumberField F]

private lemma aux_eq_lem_3400 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : aux_sym_7900 v x = 0) : v.valuation F x = 1 := by
  unfold aux_sym_7900 at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma aux_le_lem_8337 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : v.valuation F x ≤ 1) : 0 ≤ aux_sym_7900 v x := by
  unfold aux_sym_7900
  rcases eq_or_ne (v.valuation F x) 0 with h0 | h0
  · rw [h0, WithZero.log_zero]; simp
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private lemma alg_hom_eq_zero_of_number_field_comap_lem {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) {x : K} (h : aux_sym_7900 q x = 0) :
    aux_sym_7900 w (algebraMap K L x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_7900]
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  unfold aux_sym_7900
  rw [← HeightOneSpectrum.valuation_liesOver L q w x, aux_eq_lem_3400 hx h, one_pow,
    WithZero.log_one, neg_zero]

private lemma aux_eq_lem_4226 {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ w' : HeightOneSpectrum (𝓞 M), w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal := by
  obtain ⟨⟨Q, hQp, hQl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 M)))
  exact ⟨⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, hQl.over.symm⟩

private lemma aux_lem_6237 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] (q : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ ϖ : K, aux_sym_7900 q ϖ = 1 ∧ w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
  obtain ⟨u, hu⟩ := q.intValuation_exists_uniformizer
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have aux_sym_6589 : q.valuation K (algebraMap (𝓞 K) K u) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hu]
  refine ⟨algebraMap (𝓞 K) K u, by simp [aux_sym_7900, aux_sym_6589], ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w, aux_sym_6589]
  have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

end Helpers

open Classical in
theorem alg_hom_of_weierstrass_galois_lem_2 (hT : AuxStruct167) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, weierstrassComplexDef_10 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (h_step_8417 : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (h_step_20083 : 5 ≤ l) (aux_sym_2101 : l ≠ p)
    (h_step_27671 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l)
    (hj : ∀ i, (aux_sym_4971 (W i) = 0 ∧ l % 3 = 1) ∨ (aux_sym_4971 (W i) = 1728 ∧ l % 4 = 1) ∨
      (aux_sym_4971 (W i) ≠ 0 ∧ aux_sym_4971 (W i) ≠ 1728 ∧ aux_sym_7900 q (aux_sym_4971 (W i)) = 0 ∧ aux_sym_7900 q (aux_sym_4971 (W i) - 1728) = 0))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (h_step_28688 : ∃ i, aux_sym_4971 (W i) = 0 ∨ aux_sym_4971 (W i) = 1728) (σ : L ≃ₐ[K] L) (hσ : algHomDef_140 l w σ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
      e i ((M i).mulVec v))
    (h_step_19888 : ψ * M 0 = M 1 * ψ ∨ (W 0 = W 1 ∧ τ 0 = τ 1 ∧ (∀ v : Fin 2 → ZMod p, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧ J.trace = 0 ∧ J ≠ 0 ∧
        M 0 * J = c • (J * M 0))) :
    auxDef_1744 p A N ρ (algebraMap K L (aux_sym_4971 (W 0))) (algebraMap K L (aux_sym_4971 (W 1))) w
      (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) := by
  set K₀ := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ with h_step_30588
  have h_step_17229 : (0 : ℝ) < 3 * l := by have := hl.pos; positivity
  have hK₀ : 1 ≤ K₀ := Nat.le_floor (by rw [Nat.cast_one, one_le_div h_step_17229]; exact h_step_27671.le)
  have h_step_43690 : ψ.det ≠ 0 := hψ ▸ ht
  have h_step_47315 : ∀ i, (aux_sym_4971 (W i) = 0 ∨ aux_sym_4971 (W i) = 1728) →
      (aux_sym_4971 (W i) = 0 ∧ l % 3 = 1) ∨ (aux_sym_4971 (W i) = 1728 ∧ l % 4 = 1) := fun i hi => by
    rcases hj i with h | h | h
    exacts [Or.inl h, Or.inr h, (hi.elim h.1 h.2.1).elim]
  have h_step_24780 : ∀ i, ¬ (aux_sym_4971 (W i) = 0 ∨ aux_sym_4971 (W i) = 1728) →
      aux_sym_4971 (W i) ≠ 0 ∧ aux_sym_4971 (W i) ≠ 1728 ∧ aux_sym_7900 q (aux_sym_4971 (W i)) = 0 ∧
        aux_sym_7900 q (aux_sym_4971 (W i) - 1728) = 0 := fun i hi => by
    rcases hj i with h | h | h
    exacts [(hi (Or.inl h.1)).elim, (hi (Or.inr h.1)).elim, h]
  have hint : ∀ i, 0 ≤ aux_sym_7900 w (algebraMap K L (aux_sym_4971 (W i))) := fun i => by
    by_cases hi : aux_sym_4971 (W i) = 0 ∨ aux_sym_4971 (W i) = 1728
    · refine aux_le_lem_8337 ?_
      rcases hi with h | h
      · rw [h, map_zero, map_zero]; exact zero_le_one
      · rw [h, map_ofNat, show (1728 : L) = algebraMap (𝓞 L) L 1728 from (map_ofNat _ 1728).symm]
        exact w.valuation_le_one _
    · exact (alg_hom_eq_zero_of_number_field_comap_lem q w hw (h_step_24780 i hi).2.2.1).ge
  have hFs : ∀ i, (aux_sym_4971 (W i) = 0 ∨ aux_sym_4971 (W i) = 1728) → ∃ A' : Matrix (Fin 2) (Fin 2) ℤ,
      A'.det = l ∧ aux_sym_9908 A' (τ i) (τ i) ∧ A'.map ((↑) : ℤ → ZMod p) = M i := fun i hi =>
    matrix_det_eq_of_weierstrass_lem_3 hT ι p hp (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) l hl
      h_step_20083 aux_sym_2101 q hq w hw (h_step_47315 i hi) σ hσ (M i) (hM i)
  have key : (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ aux_sym_7900 w ρ := by
    have h_step_972 : ∀ k : ℕ, k ≤ K₀ → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) := fun k hk =>
      (Nat.cast_le.2 hk).trans (Nat.floor_le (by positivity))
    have h_step_47190 : ∀ X₀ : Matrix (Fin 2) (Fin 2) ℤ, aux_sym_9908 X₀ (τ 0) (τ 1) →
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → AuxNs1222 ψ ((k : ℤ) • X₀)) →
          False := by
      intro X₀ h_step_36059 h_step_34893
      set S := (Finset.Icc 1 K₀).image (fun k : ℕ => (k : ℤ) • X₀) with hS
      have h_step_54353 : X₀ ≠ 0 := by
        rintro rfl
        have := h_step_36059.1
        simp at this
      have hmem : ∀ X ∈ S, AuxNs1222 ψ X ∧ aux_sym_9908 X (τ 0) (τ 1) ∧ -X ∉ S := by
        intro X hX
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
        obtain ⟨aux_sym_6640, h_step_54400⟩ := Finset.mem_Icc.1 hk
        refine ⟨h_step_34893 k aux_sym_6640 (h_step_972 k h_step_54400), of_matrix_lem_49 h_step_36059 (by omega), fun hneg => ?_⟩
        obtain ⟨k', hk', h_step_14487⟩ := Finset.mem_image.1 hneg
        have h1 := (Finset.mem_Icc.1 hk').1
        have h2 : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, h_step_14487, neg_add_cancel]
        rcases smul_eq_zero.1 h2 with h | h
        · omega
        · exact h_step_54353 h
      obtain ⟨C, δ, hδ, hbound⟩ := hR.order ψ (τ 0) (τ 1) S hψ hmem
      have hcard : 0 < S.card :=
        Finset.card_pos.2 ⟨X₀, Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hK₀⟩, by simp⟩⟩
      have h0 := hbound (τ 0) (τ 1) 0 hδ (by simp) (by simp)
      rw [zero_pow (Nat.mul_pos hR.pos.1 hcard).ne', mul_zero, norm_le_zero_iff, ← hρ] at h0
      exact h_step_8417 (ι.injective (by rw [h0, map_zero]))
    have hfin : ∀ i s g : Fin 2, i ≠ s → s ≠ g → i = g := by decide
    have h_step_29460 : ∀ s g : Fin 2, s ≠ g → (aux_sym_4971 (W s) = 0 ∨ aux_sym_4971 (W s) = 1728) →
        ¬ (aux_sym_4971 (W g) = 0 ∨ aux_sym_4971 (W g) = 1728) →
          (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ aux_sym_7900 w ρ := by
      intro s g hsg hs hg
      have hgen := h_step_24780 g hg
      obtain ⟨As, hAs, h_step_6248, h_step_47591⟩ := hFs s hs
      obtain ⟨Mf, _, _, _, ιM, h_step_54900, hζ, aux_sym_7610⟩ := number_field_matrix_ne_zero_of_prime_lem hT ι p l hl
      obtain ⟨w', hw'⟩ := aux_eq_lem_4226 (M := Mf) w
      obtain ⟨ϖ, hϖ, h_step_40442⟩ := aux_lem_6237 q w hw w' hw'
      obtain ⟨τ₁, A₁, j₀, hA₁, h_step_21339, aux_sym_1391, h_step_18966⟩ := matrix_det_le_of_number_field_lem hT ι l hl h_step_20083 ιM h_step_54900
        (fun τ₀ A hA h => (aux_sym_7610 τ₀ A hA h).1) q hq w hw w' hw' ϖ hϖ (aux_sym_4971 (W g))
        (Or.inr (Or.inr ⟨hgen.2.2.1, hgen.2.2.2⟩))
      have h_step_20929 : w'.valuation Mf (algebraMap L Mf (algebraMap K L (aux_sym_4971 (W g))) - j₀) < 1 := by
        have h2 := h_step_18966.trans_lt h_step_40442
        rwa [map_pow, pow_lt_one_iff two_ne_zero] at h2
      have h_step_33973 : q.valuation K (aux_sym_4971 (W g)) ≤ 1 :=
        (aux_eq_lem_3400 hgen.1 hgen.2.2.1).le
      obtain ⟨g', h_step_8903⟩ := alg_hom_zmod_ne_zero_of_weierstrass_lem hT ι p (W g) (e g) (he g) (τ g) (hτ g) (hΔ g) l hl h_step_20083 aux_sym_2101
        ιM h_step_54900 hζ (fun τ₀ A hA h => (aux_sym_7610 τ₀ A hA h).2) q hq w hw w' hw' h_step_33973 τ₁ A₁ hA₁ h_step_21339 j₀ aux_sym_1391
        h_step_20929
      have hA₂ : (g'.1 * (A₁ * (g'⁻¹).1)).det = l := by
        rw [Matrix.det_mul, Matrix.det_mul, hA₁, Matrix.SpecialLinearGroup.det_coe,
          Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
      have h_step_20876 := of_matrix_lem_51 g' h_step_21339
      have aux_sym_2290 : ιM j₀ = aux_sym_10519 (g' • τ₁) := by rw [aux_eq_lem_5892, aux_sym_1391]
      obtain ⟨aux_sym_9214, h_step_46096, h_step_29932, h_step_45224⟩ := matrix_det_eq_of_weierstrass_lem_2 hT ι p hp (W g) (e g) (he g)
        (τ g) (hτ g) (hΔ g) l hl h_step_20083 aux_sym_2101 ιM h_step_54900 q hq w hw w' hw' hgen σ hσ (M g) (hM g) (g' • τ₁) _
        hA₂ h_step_20876 j₀ aux_sym_2290 h_step_20929 h_step_8903
      obtain ⟨τ₀, h_step_28711, h_step_44649⟩ : ∃ τ₀ : Fin 2 → ℍ, τ₀ s = τ s ∧ τ₀ g = g' • τ₁ :=
        ⟨fun i => if i = s then τ s else g' • τ₁, by simp, by simp [Ne.symm hsg]⟩
      obtain ⟨B, hB⟩ : ∃ B : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ, ∀ i, (B i).det = l ∧
          aux_sym_9908 (B i) (τ₀ i) (τ₀ i) ∧ (B i).map ((↑) : ℤ → ZMod p) = M i := by
        refine ⟨fun i => if i = s then As else aux_sym_9214, fun i => ?_⟩
        by_cases hi : i = s
        · subst hi
          simp only [↓reduceIte, h_step_28711]
          exact ⟨hAs, h_step_6248, h_step_47591⟩
        · have hig := hfin i s g hi hsg
          simp only [hi, ↓reduceIte]
          rw [hig, h_step_44649]
          exact ⟨h_step_46096, h_step_29932, h_step_45224⟩
      have hint' : ψ * (B 0).map ((↑) : ℤ → ZMod p) = (B 1).map ((↑) : ℤ → ZMod p) * ψ := by
        rw [(hB 0).2.2, (hB 1).2.2]
        rcases h_step_19888 with h | ⟨hW, -⟩
        · exact h
        · exfalso
          have h_step_26812 : ∀ i, W i = W 0 := by
            intro i
            fin_cases i
            exacts [rfl, hW.symm]
          have h_step_22007 : W s = W g := (h_step_26812 s).trans (h_step_26812 g).symm
          exact hg (h_step_22007 ▸ hs)
      obtain ⟨X₀, h_step_36059, h_step_34893⟩ := matrix_le_of_det_trace_lem hT p l hl h_step_27671 (τ₀ 0) (τ₀ 1) (B 0) (B 1)
        (hB 0).1 (hB 1).1 (hB 0).2.1 (hB 1).2.1 ψ h_step_43690 (Or.inl hint')
      have h_step_19821 : aux_sym_9908 (g'.1 * (A₁ * (g'⁻¹).1)) (τ₀ g) (τ₀ g) := by rw [h_step_44649]; exact h_step_20876
      have h_step_2100 : ιM j₀ = aux_sym_10519 (τ₀ g) := by rw [h_step_44649]; exact aux_sym_2290
      have h_step_19719 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : Mf,
          ιM x = aux_sym_3180 k p * zmodComplexDef_17 k p v (τ₀ g) ∧
          w'.valuation Mf (algebraMap L Mf (weierstrassAlgHomDef_6 k p (W g) (e g v)) - x) < 1 := by
        rw [h_step_44649]; exact h_step_8903
      exact le_of_weierstrass_galois_lem_2 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_step_8417 l hl h_step_20083 aux_sym_2101 ιM
        h_step_54900 hζ aux_sym_7610 q hq w hw w' hw' ϖ hϖ s g hsg hs τ₀ h_step_28711 _ hA₂ h_step_19821 j₀ h_step_2100 h_step_19719 X₀ h_step_36059 K₀
        (fun k aux_sym_6640 h_step_54400 => h_step_34893 k aux_sym_6640 (h_step_972 k h_step_54400)) hgen h_step_18966
    by_cases h0 : aux_sym_4971 (W 0) = 0 ∨ aux_sym_4971 (W 0) = 1728 <;>
      by_cases h1 : aux_sym_4971 (W 1) = 0 ∨ aux_sym_4971 (W 1) = 1728
    ·
      exfalso
      obtain ⟨aux_sym_2105, h_step_37854, h_step_50819, h_step_13958⟩ := hFs 0 h0
      obtain ⟨A1, hA1, h_step_6185, h_step_13453⟩ := hFs 1 h1
      obtain ⟨X₀, h_step_36059, h_step_34893⟩ : ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, aux_sym_9908 X₀ (τ 0) (τ 1) ∧
          ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → AuxNs1222 ψ ((k : ℤ) • X₀) := by
        rcases h_step_19888 with h | ⟨-, h_step_27399, -, a, c, J, h_step_10191, hJt, h_step_35628, h_step_6228⟩
        · exact matrix_le_of_det_trace_lem hT p l hl h_step_27671 (τ 0) (τ 1) aux_sym_2105 A1 h_step_37854 hA1 h_step_50819 h_step_6185 ψ h_step_43690
            (Or.inl (by rw [h_step_13958, h_step_13453]; exact h))
        · exact matrix_le_of_det_trace_lem hT p l hl h_step_27671 (τ 0) (τ 1) aux_sym_2105 aux_sym_2105 h_step_37854 h_step_37854 h_step_50819 (h_step_27399 ▸ h_step_50819) ψ h_step_43690
            (Or.inr ⟨h_step_27399, rfl, a, c, J, h_step_10191, hJt, h_step_35628, by rw [h_step_13958]; exact h_step_6228⟩)
      exact h_step_47190 X₀ h_step_36059 h_step_34893
    · exact h_step_29460 0 1 (by decide) h0 h1
    · exact h_step_29460 1 0 (by decide) h1 h0
    · exfalso
      obtain ⟨i, hi⟩ := h_step_28688
      fin_cases i
      exacts [h0 hi, h1 hi]
  unfold auxDef_1744 auxDef_9287
  rw [min_eq_left (by exact_mod_cast hint 0), min_eq_left (by exact_mod_cast hint 1)]
  calc (A / p : ℝ) * (0 + 0) + N * (K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6)
      = N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6 := by ring
    _ ≤ aux_sym_7900 w ρ := key

end AuxNs3019
