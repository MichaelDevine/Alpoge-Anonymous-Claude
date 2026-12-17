import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

namespace AuxNs5753

theorem aux_lem_358 {c ε L D aux_sym_5884 d a a0 H aux_sym_8993 V h aux_sym_8442 h_step_24967 h_step_43180 aux_sym_6930 T κ e1 e2 : ℝ}
    (hc : 1 ≤ c) (hε : 0 < ε) (hL : 0 ≤ L) (hD : 0 ≤ D) (h_step_23571 : 0 < aux_sym_5884) (h_step_47789 : aux_sym_5884 ≤ d)
    (ha : 0 ≤ a) (ha0 : 0 ≤ a0)
    (he1 : e1 * (a + 1) = ε / 4) (aux_sym_5187 : e2 * ((a0 + 1) * (a + 1)) = ε / 4)
    (h_step_3207 : 0 ≤ e1) (h_step_3433 : 0 ≤ e2)
    (hQ : aux_sym_5884 * H ≤ a * (L + D + 1)) (hb : aux_sym_8993 ≤ a0 * (H + 1))
    (hV : aux_sym_5884 * V ≤ h + aux_sym_5884 * (e2 * aux_sym_8993 + aux_sym_8442)) (hR : h_step_43180 ≤ aux_sym_6930) (hT : T = aux_sym_6930 + ε * L) :
    aux_sym_5884 * (V + c * ((h_step_43180 + (κ + e1) * D) / aux_sym_5884 + e1 * H) + h_step_24967) ≤
      h + (c * (T + (κ + ε) * D) + (c * ε + ε * d + d * |aux_sym_8442| + d * |h_step_24967|)) := by
  have key : aux_sym_5884 * (V + c * ((h_step_43180 + (κ + e1) * D) / aux_sym_5884 + e1 * H) + h_step_24967) =
      aux_sym_5884 * V + c * (h_step_43180 + (κ + e1) * D) + c * e1 * (aux_sym_5884 * H) + aux_sym_5884 * h_step_24967 := by
    field_simp
    ring
  rw [key, hT]
  have hc0 : 0 ≤ c := by linarith
  have h_step_6363 : 0 ≤ L + D + 1 := by linarith
  have h_step_19374 : e1 * a ≤ ε / 4 := by nlinarith
  have h_step_38886 : e1 ≤ ε / 4 := by nlinarith
  have h_step_13077 : e2 * a0 * a ≤ ε / 4 := by
    have : a0 * a ≤ (a0 + 1) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this h_step_3433]
  have h_step_1295 : e2 * a0 ≤ ε / 4 := by
    have : a0 ≤ (a0 + 1) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this h_step_3433]
  have aux_sym_918 : aux_sym_5884 * e2 * aux_sym_8993 ≤ aux_sym_5884 * e2 * (a0 * (H + 1)) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have aux_sym_3199 : e2 * a0 * (aux_sym_5884 * H) ≤ e2 * a0 * (a * (L + D + 1)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have aux_sym_7320 : e2 * a0 * a * (L + D + 1) ≤ ε / 4 * (L + D + 1) :=
    mul_le_mul_of_nonneg_right h_step_13077 h_step_6363
  have aux_sym_2948 : e2 * a0 * aux_sym_5884 ≤ ε / 4 * d := mul_le_mul h_step_1295 h_step_47789 h_step_23571.le (by positivity)
  have aux_sym_2651 : c * e1 * (aux_sym_5884 * H) ≤ c * e1 * (a * (L + D + 1)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have aux_sym_9809 : c * (e1 * a) * (L + D + 1) ≤ c * (ε / 4) * (L + D + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_19374 hc0) h_step_6363
  have aux_sym_4887 : c * e1 * D ≤ c * (ε / 4) * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_38886 hc0) hD
  have aux_sym_10220 : aux_sym_5884 * aux_sym_8442 ≤ d * |aux_sym_8442| := (mul_le_mul_of_nonneg_left (le_abs_self aux_sym_8442) h_step_23571.le).trans
    (mul_le_mul_of_nonneg_right h_step_47789 (abs_nonneg _))
  have aux_sym_3064 : aux_sym_5884 * h_step_24967 ≤ d * |h_step_24967| := (mul_le_mul_of_nonneg_left (le_abs_self h_step_24967) h_step_23571.le).trans
    (mul_le_mul_of_nonneg_right h_step_47789 (abs_nonneg _))
  have h_step_41333 : c * h_step_43180 ≤ c * aux_sym_6930 := mul_le_mul_of_nonneg_left hR hc0
  have h_step_46493 : ε / 4 * (L + D + 1) ≤ c * (ε / 4) * (L + D + 1) :=
    mul_le_mul_of_nonneg_right (by nlinarith) h_step_6363
  have h_step_32503 : 0 ≤ ε * d := mul_nonneg hε.le (h_step_23571.le.trans h_step_47789)
  have aux_sym_763 : 0 ≤ c * ε * L := by positivity
  have h_step_32668 : 0 ≤ c * ε * D := by positivity
  have h_step_43495 : 0 ≤ c * ε := by positivity
  linarith

theorem aux_sym_226 {v aux_sym_9634 aux_sym_5884 aux_sym_8653 X Y : ℝ} (aux_sym_6589 : v ≤ aux_sym_9634 * X) (hE : aux_sym_9634 = aux_sym_5884 * aux_sym_8653) (heF : 0 ≤ aux_sym_8653)
    (hk : aux_sym_5884 * X ≤ Y) : v ≤ aux_sym_8653 * Y := by
  rw [hE] at aux_sym_6589
  have := mul_le_mul_of_nonneg_left hk heF
  linarith

theorem aux_mem_lem_32 {E K : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787] [Field K] [Algebra aux_sym_7787 K]
    (C : AuxNs2369 E) (j : C.field →+* K) (hl : aux_sym_5838 C j) {N : ℕ} (c : Fin N → E)
    (f : Fin N → K) (hf : ∀ k, f k ∈ Set.range j) : (∑ k, up (c k) • f k) ∈ Set.range j := by
  rw [← RingHom.coe_range]
  refine Subring.sum_mem _ fun k _ => ?_
  obtain ⟨y, hy⟩ := hf k
  rw [Algebra.smul_def, ← hy, ← hl.1]
  exact j.range.mul_mem (j.mem_range_self _) (j.mem_range_self _)

theorem aux_lem_149 {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : (v.valuation F).valuationSubring ≠ ⊤ := by
  intro htop
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hmem : π⁻¹ ∈ (v.valuation F).valuationSubring := htop ▸ ValuationSubring.mem_top _
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
    WithZero.exp_le_one_iff] at hmem
  norm_num at hmem

theorem fin {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F) (m : ℕ) (B : ℝ)
    (hB : BddBelow (aux_sym_5639 C m)) (hN : (aux_sym_5639 C 1).Nonempty)
    (hmem : ∀ h ∈ aux_sym_5639 C 1, h + B ∈ aux_sym_5639 C m) : aux_sym_327 C m - aux_sym_327 C 1 ≤ B := by
  have : aux_sym_327 C m - B ≤ aux_sym_327 C 1 := by
    apply le_csInf hN
    intro h hh
    have := csInf_le hB (hmem h hh)
    unfold aux_sym_327
    linarith
  linarith

theorem aux_sym_7738 {F : Type} [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (r : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → ℕ) : ∃ R : FinitePlace F →₀ ℕ,
      (∀ l, R l = if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) ∧
      R.sum (fun l k => (k : ℝ) * aux_sym_225 l) =
        ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal) := by
  let emb : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↪ FinitePlace F :=
    ⟨FinitePlace.mk, fun a a' h => by
      simpa [FinitePlace.maximalIdeal_mk] using congrArg FinitePlace.maximalIdeal h⟩
  let f : FinitePlace F → ℕ := fun l => if l.maximalIdeal ∈ S then r l.maximalIdeal else 0
  have hf : ∀ l, f l ≠ 0 → l ∈ S.map emb := by
    intro l hl
    by_cases h : l.maximalIdeal ∈ S
    · exact Finset.mem_map.2 ⟨_, h, FinitePlace.mk_maximalIdeal l⟩
    · simp [f, h] at hl
  refine ⟨Finsupp.onFinset _ f hf, fun l => Finsupp.onFinset_apply, ?_⟩
  rw [Finsupp.onFinset_sum hf (fun _ => by simp), Finset.sum_map]
  refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
  have he : emb v = FinitePlace.mk v := rfl
  rw [he]
  simp [f, aux_sym_225, FinitePlace.maximalIdeal_mk, aux_sym_6589]

end AuxNs5753

theorem AuxNs5753 : schemeDef_127 := by
  intro h_step_14612 h_step_27925 h_step_45346 h_step_19766 h_step_39148 h_step_15425 h_step_14043 h_step_39847 hDF hSP h_step_43326 g d m ε hg hm hε
  obtain ⟨n, h_step_7104, aux_sym_2720⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hfb⟩ := h_step_43326 g n hg
  have hpa : |h_step_7104| + 1 ≠ 0 := by positivity
  have h_step_38817 : (|A₀| + 1) * (|h_step_7104| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|h_step_7104| + 1)) * (|h_step_7104| + 1) = ε / 4 := by field_simp
  have aux_sym_5187 : ε / (4 * ((|A₀| + 1) * (|h_step_7104| + 1))) * ((|A₀| + 1) * (|h_step_7104| + 1)) = ε / 4 := by
    field_simp
  have h_step_3207 : 0 < ε / (4 * (|h_step_7104| + 1)) := by positivity
  have h_step_3433 : 0 < ε / (4 * ((|A₀| + 1) * (|h_step_7104| + 1))) := by positivity
  obtain ⟨h_step_24967, h_step_5610⟩ := hfb d m _ hm h_step_3207
  obtain ⟨aux_sym_8442, hc⟩ := h_step_39847 N₀ g _ h_step_3433
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |aux_sym_8442| + d * |h_step_24967|, ?_⟩
  intro F _ _ C S r hd hgen h_step_52168 hS
  obtain ⟨z, G, aux_sym_7039, h_step_43670⟩ := aux_sym_2720 F C S hd hgen h_step_52168
  obtain ⟨K, _, _, _, _, j, P, h_step_54397, h_step_38034, hH, h_step_8519, aux_sym_8683⟩ := h_step_39148 F C n z G aux_sym_7039
  have hg' : aux_sym_2928 aux_sym_7787 K = g := h_step_38034.trans hgen
  obtain ⟨Y, s, b, V, h_step_52623, h_step_28774, h_step_4412, hvol⟩ := h_step_5610 F K P hd hg'
  have h_step_52333 : P.AuxNs243 F Y.x := h_step_52623.rat
  have hcmp := hc F K C j h_step_54397 n P Y s b V aux_sym_8683 h_step_52623 h_step_4412
  have h_step_46364 : 2 ≤ C.aux_sym_2928 := hgen ▸ hg
  have hg2 : 2 ≤ aux_sym_2928 aux_sym_7787 K := hg' ▸ hg
  have h_step_23571 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_47789 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, h_step_24145, h_step_41954⟩ := AuxNs5753.aux_sym_7738 S r
  have h_step_44942 : ∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, auxDef_2616 P Y g l ν ∧ 3 * ν ≤ R l := by
    intro l
    by_cases hl : l.maximalIdeal ∈ S
    · have h_step_49139 : R l = r l.maximalIdeal := by simp [h_step_24145, hl]
      rw [h_step_49139]
      rcases hS _ hl with h | ⟨ν, hν, h3⟩
      · exact Or.inl h
      · refine Or.inr ⟨ν, ?_, h3⟩
        rw [← hg']
        exact h_step_15425 F K C j h_step_54397 n P Y l ν hg2 aux_sym_8683 h_step_52333 hν
    · refine Or.inr ⟨0, ?_, by simp [h_step_24145, hl]⟩
      rw [← hg']
      exact h_step_15425 F K C j h_step_54397 n P Y l 0 hg2 aux_sym_8683 h_step_52333
        (h_step_27925 F C _ (AuxNs5753.aux_lem_149 _) (h_step_52168 _ hl))
  apply AuxNs5753.fin C m _ (hDF F C m h_step_46364 (by omega)).2 (hDF F C 1 h_step_46364 one_pos).1
  intro h hh E _ _ _ C' p hp
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] aux_sym_7787 := IsAlgClosed.lift
  let _ : Algebra E aux_sym_7787 := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', h_step_36683, h_step_32952⟩ := h_step_14043 F K C j h_step_54397 n P aux_sym_8683 E C' p hcomp hp
  have h_step_32655 : ∀ y, P.AuxNs243 F y → P.AuxNs243 E y := fun y hy γ _ => hy γ fun a => γ.commutes a
  have h_step_28428 : ∀ y, P.AuxNs243 F y → y ∈ Set.range j' := fun y hy => (h_step_32952 y).1 (h_step_32655 y hy)
  refine (h_step_19766 E K C' j' h_step_36683 Y m _ (h_step_28428 _ h_step_52333) (by omega)).2 ?_
  intro N f γ γ' hF
  have hIn : AuxStruct101 F ≤ AuxStruct101 E := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap F E c, hcomp c⟩
  have hN : AuxNs9.norm_aux P Y m f γ γ' := by
    refine ⟨fun v => ⟨(hF.inf v).1, fun i σ hσ => ?_⟩,
      fun v => ⟨(hF.fin v).1, fun i v' V hv' hV => ?_⟩, hF.unit⟩
    · exact (h_step_45346 E K C' j' h_step_36683 F n P Y σ m h_step_28428 h_step_52333 _
        (AuxNs5753.aux_mem_lem_32 C' j' h_step_36683 _ _ hF.mem) ((hF.inf v).2 i σ hσ)).1 hm
    · obtain ⟨c, hc, u, -, he⟩ := (hF.fin v).2 i v' V hv' hV
      exact ⟨c, hc, u, he⟩
  have aux_sym_6589 := hvol E Y R N f γ γ' hIn h_step_52333 h_step_44942 hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h_step_15217 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine AuxNs5753.aux_sym_226 aux_sym_6589 hEF (Nat.cast_nonneg _) ?_
  refine AuxNs5753.aux_lem_358 hc1 hε hL hD h_step_23571 h_step_47789 (abs_nonneg _) (abs_nonneg _) he1 aux_sym_5187
    h_step_3207.le h_step_3433.le ?_ ?_ (hcmp h hh) h_step_41954.le ?_
  · unfold AuxNs2369.bound at h_step_43670
    try simp only [AuxNs9.aux_decl_142]
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h_step_7104) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self h_step_7104) hD
    have h3 := le_abs_self h_step_7104
    nlinarith
  · exact h_step_28774.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring

end aux_sym_5167.AuxNs6225.aux_sym_3661
