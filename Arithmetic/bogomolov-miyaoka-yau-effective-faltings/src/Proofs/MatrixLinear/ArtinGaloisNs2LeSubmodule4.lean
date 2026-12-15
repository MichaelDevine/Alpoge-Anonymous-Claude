import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662
open scoped NNReal Classical Matrix

namespace CoreArithmeticNs206

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem val_le_of_submodule_lem_4 (V : ValuationSubring F) (φ : IsMultiplicativeSpectrumPoint F ρ →ₗ[F] F) {S : Set (IsMultiplicativeSpectrumPoint F ρ)} {M : V.ValueGroup}
    (h : ∀ s ∈ S, V.valuation (φ s) ≤ M) {w : IsMultiplicativeSpectrumPoint F ρ} (hw : w ∈ Submodule.span V S) : V.valuation (φ w) ≤ M := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (V.valuation.map_add _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hx

theorem matrix_linear_mem_of_submodule_lem_38 (V : ValuationSubring F) (κ : Fin ρ → Ω) {S : Set (IsMultiplicativeSpectrumPoint F ρ)} {T : Submodule V (F × F)}
    (h : ∀ s ∈ S, rho κ s ∈ T) {w : IsMultiplicativeSpectrumPoint F ρ} (hw : w ∈ Submodule.span V S) : rho κ w ∈ T := by
  rw [← artin_galois_eq_lem_6238]
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact T.add_mem hx hy
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul]
    exact T.smul_mem c hx

def matrixLinearDef_1226 (c : F) (j : Fin ρ) : IsMultiplicativeSpectrumPoint F ρ →ₗ[F] F where
  toFun g := g.1 j - g.2 * c
  map_add' g g' := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' a g := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem matrix_linear_exists_lem_728 {d : Finset (MatrixLinearBaseNs Ω F ρ)} {s : IsMultiplicativeSpectrumPoint F ρ} (h : s ∈ (subsetLogPrice d : Set (IsMultiplicativeSpectrumPoint F ρ))) : ∃ i ∈ d, i.g = s := by
  simpa [subsetLogPrice] using h

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem matrix_linear_subset_lem_74 {d d' : Finset (MatrixLinearBaseNs Ω F ρ)} (hs : d ⊆ d') : (subsetLogPrice d : Set (IsMultiplicativeSpectrumPoint F ρ)) ⊆ subsetLogPrice d' :=
  Finset.coe_subset.2 (Finset.image_subset_image hs)

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem matrix_linear_mem_lem_1516 {d d' : Finset (MatrixLinearBaseNs Ω F ρ)} (hs : d ⊆ d') : (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) ⊆ sum_eq_lem_1098 d' :=
  Finset.coe_subset.2 (Finset.image_subset_image hs)

variable {b : Valuation Ω ℝ≥0} {d d' : Finset (MatrixLinearBaseNs Ω F ρ)} (hs : d ⊆ d') (hd : ∀ i ∈ d', i ∈ d ∨ CombinatoricsGraphNs12 b d i)
include hs hd

theorem matrix_linear_eq_lem_7382 {V : ValuationSubring F} (hH : MatrixLinearNs622 b V) : mvpoly_poly_ideal_mem_lem_34 d' V = mvpoly_poly_ideal_mem_lem_34 d V := by
  unfold mvpoly_poly_ideal_mem_lem_34
  exact le_antisymm (Finset.sup_le fun i hi => (hd i hi).elim
    (fun h => Finset.le_sup (f := fun i : MatrixLinearBaseNs Ω F ρ => V.valuation i.s) h) fun h => (h.1 V hH).2)
    (Finset.sup_mono hs)

theorem abs_le_lem_1964 {V : ValuationSubring F} (hH : MatrixLinearNs622 b V) : sumDef_8 d' V = sumDef_8 d V := by
  unfold sumDef_8
  refine le_antisymm (Finset.sup_le fun i hi => (hd i hi).elim
    (fun h => Finset.le_sup (f := fun i : MatrixLinearBaseNs Ω F ρ => V.valuation i.g.2) h) fun h => ?_) (Finset.sup_mono hs)
  have := val_le_of_submodule_lem_4 V (LinearMap.snd F (Fin ρ → F) F) (M := d.sup fun i => V.valuation i.g.2)
    (S := subsetLogPrice d) (fun s hs' => by
      obtain ⟨i', hi', rfl⟩ := matrix_linear_exists_lem_728 hs'
      exact Finset.le_sup (f := fun i : MatrixLinearBaseNs Ω F ρ => V.valuation i.g.2) hi') (h.1 V hH).1
  simpa using this

theorem submodule_eq_lem_304 {V : ValuationSubring F} (hH : MatrixLinearNs622 b V) :
    Submodule.span V (subsetLogPrice d' : Set (IsMultiplicativeSpectrumPoint F ρ)) = Submodule.span V (subsetLogPrice d : Set (IsMultiplicativeSpectrumPoint F ρ)) := by
  refine le_antisymm (Submodule.span_le.2 fun s hs' => ?_) (Submodule.span_mono (matrix_linear_subset_lem_74 hs))
  obtain ⟨i, hi, rfl⟩ := matrix_linear_exists_lem_728 hs'
  rcases hd i hi with h | h
  · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
  · exact (h.1 V hH).1

theorem submodule_exists_lem_42 : Submodule.span b.integer (sum_eq_lem_1098 d' : Set (Fin ρ → Ω)) = Submodule.span b.integer (sum_eq_lem_1098 d) := by
  refine le_antisymm (Submodule.span_le.2 fun e he => ?_) (Submodule.span_mono (matrix_linear_mem_lem_1516 hs))
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ d', i.e = e := by simpa [sum_eq_lem_1098] using he
  rcases hd i hi with h | h
  · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
  · exact h.2.1

omit hs hd [Field F] [Algebra Ω F] in
theorem matrix_linear_mem_of_submodule_lem_226 {U : Submodule b.integer (Fin ρ → Ω)} {v : Fin ρ → Ω} (h : ∀ i ∈ d, i.c • v ∈ U) {c : Ω}
    (hc : b c ≤ d.sup fun i => b i.c) : c • v ∈ U := by
  rcases d.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · have : c = 0 := by simpa using hc
    simp [this]
  obtain ⟨i, hi, e⟩ := d.exists_mem_eq_sup coeff_ne_zero_of_val_lem fun i => b i.c
  rw [e] at hc
  by_cases h0 : i.c = 0
  · have : c = 0 := by simpa [h0] using hc
    simp [this]
  have hmem : c / i.c ∈ b.integer := by
    rw [Valuation.mem_integer_iff, map_div₀]
    exact div_le_one_of_le₀ hc (by simp)
  have key := U.smul_mem (⟨c / i.c, hmem⟩ : b.integer) (h i hi)
  have e2 : (⟨c / i.c, hmem⟩ : b.integer) • (i.c • v) = c • v := by
    change (c / i.c) • (i.c • v) = c • v
    rw [smul_smul, div_mul_cancel₀ _ h0]
  rwa [e2] at key

theorem abs_eq_lem_4 : core_arithmetic_mem_lem_4 b d' = core_arithmetic_mem_lem_4 b d := by
  ext v
  simp only [core_arithmetic_mem_lem_4, Set.mem_ofPred_eq, submodule_exists_lem_42 hs hd]
  refine ⟨fun h i hi => h i (hs hi), fun h i hi => ?_⟩
  rcases hd i hi with hi' | hD
  · exact h i hi'
  · exact matrix_linear_mem_of_submodule_lem_226 h hD.2.2

variable (E : Ext Ω F ρ r) (n : ℕ)

theorem matrix_linear_eq_lem_858 (h : ConvexMeasureNs1540 E n d) : ConvexMeasureNs1540 E n d' := by
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, hc⟩ := h.base.1
    exact ⟨i, hs hi, hc⟩
  · exact top_unique (h.base.2 ▸ Submodule.span_mono (matrix_linear_mem_lem_1516 hs))
  · have hH : MatrixLinearNs622 b V := fun a _ => hV a
    obtain ⟨h1, h2, h3⟩ := h.sec V hV
    rw [matrix_linear_eq_lem_7382 hs hd hH, abs_le_lem_1964 hs hd hH]
    refine ⟨h1, h2, fun i hi j => ?_⟩
    rcases hd i hi with hi' | hD
    · exact h3 i hi' j
    · have := val_le_of_submodule_lem_4 V (matrixLinearDef_1226 (E.complexAnalyticDef_2 V j) j) (S := subsetLogPrice d) (fun s hs' => by
        obtain ⟨i', hi', rfl⟩ := matrix_linear_exists_lem_728 hs'
        exact h3 i' hi' j) (hD.1 V hH).1
      exact this

theorem witt_subspace_mem_lem_436 (t : Ω) {V : ValuationSubring F} (hH : MatrixLinearNs622 b V) (h : ConvexMeasureNs1206 t E b d V) : ConvexMeasureNs1206 t E b d' V := by
  obtain ⟨u, x, σ, hu, hx, hσ, core_arithmetic_eq_lem_15176, hxV, ⟨p, hp, ⟨c, p₀, hp₀, hpc⟩, w, hw⟩, he⟩ := h
  refine ⟨u, x, σ, hu, hx, hσ, by rw [matrix_linear_eq_lem_7382 hs hd hH]; exact core_arithmetic_eq_lem_15176, hxV,
    ⟨p, by rw [abs_eq_lem_4 hs hd]; exact hp, ⟨c, p₀, matrix_linear_mem_lem_1516 hs hp₀, hpc⟩, w, ?_⟩, he⟩
  rw [submodule_eq_lem_304 hs hd hH, abs_eq_lem_4 hs hd]
  exact hw

theorem submodule_abs_exists_lem_14 {V : ValuationSubring F} (hH : MatrixLinearNs622 b V) (h : IsSubmoduleAbsExistsPred42 E d V) : IsSubmoduleAbsExistsPred42 E d' V := by
  intro i hi
  have hsub : Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • matrixDef_2 E.a E.X.D i''.φ} ≤
      Submodule.span V {ω | ∃ i' ∈ d', ∃ i'' ∈ d', ω = i'.s • matrixDef_2 E.a E.X.D i''.φ} :=
    Submodule.span_mono fun ω hω => by
      obtain ⟨i', hi', i'', hi'', e⟩ := hω
      exact ⟨i', hs hi', i'', hs hi'', e⟩
  rcases hd i hi with hi' | hD
  · exact hsub (h i hi')
  · refine hsub (matrix_linear_mem_of_submodule_lem_38 V E.κ (S := subsetLogPrice d) (fun s hs' => ?_) (hD.1 V hH).1)
    obtain ⟨i', hi', rfl⟩ := matrix_linear_exists_lem_728 hs'
    exact h i' hi'

theorem matrix_linear_prop_lem_1856 (t : Ω) (h : PolynomialRingsNs232 L t E n b d) : PolynomialRingsNs232 L t E n b d' where
  adm := matrix_linear_eq_lem_858 hs hd E n h.adm
  coreArithmeticDef_826 V hV := witt_subspace_mem_lem_436 hs hd E t hV (h.coreArithmeticDef_826 V hV)
  log V hV := submodule_abs_exists_lem_14 hs hd E hV (h.log V hV)
  prop_fld_1032 := by rw [abs_eq_lem_4 hs hd]; exact h.prop_fld_1032

theorem matrix_linear_iff_lem_840 {z y : ℝ} (h : IsSubmoduleMatrixDetExistsPred4 E b d z y) : IsSubmoduleMatrixDetExistsPred4 E b d' z y := by
  unfold IsSubmoduleMatrixDetExistsPred4 at h ⊢
  rw [abs_eq_lem_4 hs hd]
  exact h

omit hs hd in
theorem matrix_linear_prop_lem_2546 [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) (y : Place Ω F) {V : ValuationSubring F}
    (hV : ∀ f, f ∈ V ↔ y.suppSumProdDef 0 f ∧ b (y.val f) ≤ 1) : MatrixLinearNs622 b V := by
  intro a ha
  rw [hV, y.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
  exact ⟨y.artin_galois_eq_lem_1500 hC.val_fld_270 a, ha⟩

theorem matrix_linear_prop_lem_2178 [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) (t : Ω) {μ : Place Ω F → ℝ} (h : IsValIffPred2 t E b d μ) :
    IsValIffPred2 t E b d' μ := fun y V hV => by
  have hH := matrix_linear_prop_lem_2546 hC y hV
  rw [matrix_linear_eq_lem_7382 hs hd hH, abs_le_lem_1964 hs hd hH]
  exact h y V hV

theorem sum_le_lem_6 [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) (t : Ω) {μ : Place Ω F → ℝ} {𝒱 : Finset (ValuationSubring F)}
    {z : ℝ} (h : Count2 t E n b d μ 𝒱 z) : Count2 t E n b d' μ 𝒱 z where
  conjecture_proved_entry := h.conjecture_proved_entry
  depth := matrix_linear_prop_lem_2178 hs hd E hC t h.depth
  top q hq h0 hV := h.top q hq h0 fun V hV' => (hV V hV').trans (abs_le_lem_1964 hs hd (h.conjecture_proved_entry V hV'))
  twist q hq h0 hV := h.twist q hq h0 fun V hV' => (hV V hV').trans (matrix_linear_eq_lem_7382 hs hd (h.conjecture_proved_entry V hV'))
  can := h.can

end CoreArithmeticNs206

theorem artin_galois_subset_lem_60 : IsArtinGaloisEqPred438 := by
  intro k L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE b n d d' y hG hs hd
  obtain ⟨hF, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨CoreArithmeticNs206.matrix_linear_prop_lem_1856 hs hd E n t hF, z, μ, 𝒱, CoreArithmeticNs206.matrix_linear_iff_lem_840 hs hd E hP,
    CoreArithmeticNs206.sum_le_lem_6 hs hd E n k.polynomial_rings_mem_of_has_deriv_deriv_lem t hC⟩

end Arithmetic2.Parshin.ArtinGaloisNs2
