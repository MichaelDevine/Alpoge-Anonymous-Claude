import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.Scheme.SchemeNumberFieldPlace5
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq12
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEqZero2
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq12
import Proofs.Scheme.MeasureSchemeIntermediateFieldEq
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldMem4

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661.SchemeNumberFieldNs2
open Module AuxNs6291 NumberField AuxNs5946 AuxNs9 IsDedekindDomain aux_sym_7037
open scoped Classical

theorem aux_decl_82 {g : ℕ} (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) {J : ℕ} (aux_sym_5952 : (2 * g - 2 + 3 * dim g 2) / ε ≤ J)
    (ν : ℕ) (m : ℕ → ℕ) (s : ℝ) (hν : ν ≤ dim g 2) (hm : ∀ i, 0 < m i)
    (hs : ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s) : ∃ κ : AuxNs75 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j ≤ m j) ∧
      κ.aux_sym_2102 ≤ aux_sym_2102 g s + ε := by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨α, a0, a1, e⟩ := aux_lem_16373 hg s
  have aux_sym_9461 : (0 : ℝ) < J + 1 := by positivity
  have f1 := Nat.floor_le (mul_nonneg a0 aux_sym_9461.le)
  have f2 := Nat.lt_floor_add_one (α * (J + 1))
  obtain ⟨κ, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ : ∃ κ : AuxNs75 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j = min (m j) (J + 1)) ∧
      κ.α * (J + 1) = ⌊α * (J + 1)⌋₊ := by
    refine ⟨(⟨ν, by omega⟩, fun j => ⟨min (m j - 1) J, by omega⟩, ⟨⌊α * (J + 1)⌋₊, ?_⟩), rfl, fun j hj => ?_,
      div_mul_cancel₀ _ aux_sym_9461.ne'⟩
    · have : (⌊α * (J + 1)⌋₊ : ℝ) < J + 2 := by nlinarith
      exact_mod_cast this
    · have := hm j
      simp only [AuxNs75.m, dif_pos (hj.trans_le hν)]
      omega
  refine ⟨κ, aux_sym_5336, fun j hj => aux_sym_5555 j hj ▸ min_le_left _ _, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (J + 1) := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ one_div_pos.2 aux_sym_9461
  have aux_sym_8407 : κ.α ≤ α := le_of_mul_le_mul_right (aux_sym_3657 ▸ f1) aux_sym_9461
  have aux_sym_6691 : α - κ.α ≤ δ := by rw [hδ, le_div_iff₀ aux_sym_9461]; linarith
  have aux_sym_5404 : ∑ i ∈ Finset.range ν, (1 / κ.m i : ℝ) ≤ s + dim g 2 * δ := by
    refine (Finset.sum_le_sum (g := fun i => 1 / (m i : ℝ) + δ) fun i hi => ?_).trans ?_
    · rw [aux_sym_5555 i (Finset.mem_range.1 hi)]
      rcases min_choice (m i) (J + 1) with h | h <;> rw [h]
      · linarith
      · rw [hδ, Nat.cast_succ]
        exact le_add_of_nonneg_left (by positivity)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add hs (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hν) d0.le)
  have aux_sym_9087 : κ.z ≤ α ^ 2 * (s + dim g 2 * δ) :=
    mul_le_mul (pow_le_pow_left₀ κ.aux_le_lem_980 aux_sym_8407 2) (aux_sym_5336 ▸ aux_sym_5404) (by positivity) (by positivity)
  have aux_sym_7089 : α ^ 2 * (dim g 2 * δ) ≤ dim g 2 * δ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ a0 a1)
  have aux_sym_4226 : (2 * g - 2 + 3 * dim g 2) * δ ≤ ε := by
    rw [hδ, mul_one_div, div_le_iff₀' aux_sym_9461]
    rw [div_le_iff₀ hε] at aux_sym_5952
    linarith
  have aux_sym_3940 := mul_le_mul_of_nonneg_left aux_sym_6691 (by linarith : (0 : ℝ) ≤ 2 * g - 2)
  rw [e, AuxNs75.aux_sym_2102]
  linarith

def numberFieldFinrankIdealDef_5 : Prop := ∃ c : ℕ × ℕ × ℕ × AuxNs4607 → ℝ, AuxNs5212 c ∧ ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε →
  ∃ A : ℝ, A = c (g, d, m, aux_decl_401 ε) ∧ ∀ (F : Type) [Field F]
  [NumberField F] (C : AuxNs2369 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.aux_sym_2928 = g → C.finsetDef_191 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, schemeLocalRingFinsetDef C (l.valuation F).valuationSubring s ∧ aux_sym_2102 g s ≤ r l) → ∃ V : ℝ,
    (∀ h ∈ aux_sym_5639 C 1, V ≤ h) ∧
    V + (m * (m - 1) / 2 * (∑ l ∈ S, (r l + 2 * ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A) ∈ aux_sym_5639 C m

theorem aux_lem_348 (h_step_27925 : Scheme.numberFieldDef_41) (h_step_45346 : ringHomComplexDef_55) (h_step_19766 : auxDef_82) (h_step_39148 : Base)
    (h_step_15425 : placeFinsetSumDef) (h_step_14043 : AuxNs447) (h_step_39847 : finrankDef_58) (hSP : numberFieldMvpolyFinrankDef_83) (h_step_43326 : numberFieldPlaceMatrixDef_21) : numberFieldFinrankIdealDef_5 := by
  obtain ⟨cn, aux_sym_741, aux_sym_5630, ta, hSP⟩ := hSP
  obtain ⟨cN, c₀, cf, aux_sym_10779, t₀, aux_sym_6746, h_step_43326⟩ := h_step_43326
  obtain ⟨cc, aux_sym_6077, h_step_39847⟩ := h_step_39847
  obtain ⟨aux_sym_2291, aux_sym_8307, h_step_38518⟩ : ∃ c : ℕ × ℕ × ℕ × AuxNs4607 → ℕ, AuxNs5212 c ∧ ∀ p,
      c p = ⌈(2 * p.1 - 2 + 3 * ((2 * 2 - 1) * (p.1 - 1) : ℕ) : ℝ) / p.2.2.2.val⌉₊ :=
    ⟨_, (AuxNs5212.aux_lem_10263 (by fun_prop) (by fun_prop)).aux_sym_145, fun _ => rfl⟩
  obtain ⟨c1, t1, e1⟩ : ∃ c : ℕ × ℕ × ℕ × AuxNs4607 → AuxNs4607, AuxNs5212 c ∧ ∀ p,
      c p = aux_decl_401 (p.2.2.2.val / (4 * (|aux_sym_741 (p.1, p.2.1)| + 1))) :=
    ⟨_, AuxNs5212.aux_lem_29364 (by fun_prop) (by fun_prop) fun p => by linarith [abs_nonneg (aux_sym_741 (p.1, p.2.1))], fun _ => rfl⟩
  obtain ⟨c2, t2, e2⟩ : ∃ c : ℕ × ℕ × ℕ × AuxNs4607 → AuxNs4607, AuxNs5212 c ∧ ∀ p,
      c p = aux_decl_401 (p.2.2.2.val / (4 * ((|c₀ (p.1, cn (p.1, p.2.1))| + 1) * (|aux_sym_741 (p.1, p.2.1)| + 1)))) :=
    ⟨_, AuxNs5212.aux_lem_29364 (by fun_prop) (by fun_prop) fun p => by
      nlinarith [abs_nonneg (aux_sym_741 (p.1, p.2.1)), abs_nonneg (c₀ (p.1, cn (p.1, p.2.1)))], fun _ => rfl⟩
  refine ⟨fun p => (p.2.2.1 : ℝ) * ((p.2.2.1 : ℝ) - 1) / 2 * p.2.2.2.val + p.2.2.2.val * p.2.1 +
    p.2.1 * |cc (cN (p.1, cn (p.1, p.2.1)), p.1, c2 p)| +
    p.2.1 * |cf (p.1, cn (p.1, p.2.1), aux_sym_2291 p, p.2.1, p.2.2.1, c1 p)|, by fun_prop, fun g d m ε hg hm hε => ?_⟩
  obtain ⟨n, h_step_7104, en, aux_sym_10896, aux_sym_2720⟩ := hSP g d hg
  obtain ⟨N₀, A₀, aux_sym_2971, e₀, hfb⟩ := h_step_43326 g n hg
  obtain ⟨J, h_step_19118⟩ : ∃ J, J = aux_sym_2291 (g, d, m, aux_decl_401 ε) := ⟨_, rfl⟩
  have aux_sym_5952 := aux_decl_82 hg hε (J := J) (by rw [h_step_19118, h_step_38518]; exact Nat.le_ceil _)
  have hpa : |h_step_7104| + 1 ≠ 0 := by positivity
  have h_step_38817 : (|A₀| + 1) * (|h_step_7104| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|h_step_7104| + 1)) * (|h_step_7104| + 1) = ε / 4 := by field_simp
  have aux_sym_5187 : ε / (4 * ((|A₀| + 1) * (|h_step_7104| + 1))) * ((|A₀| + 1) * (|h_step_7104| + 1)) = ε / 4 := by
    field_simp
  have h_step_3207 : 0 < ε / (4 * (|h_step_7104| + 1)) := by positivity
  have h_step_3433 : 0 < ε / (4 * ((|A₀| + 1) * (|h_step_7104| + 1))) := by positivity
  obtain ⟨h_step_24967, aux_sym_2110, h_step_5610⟩ := hfb J d m _ hm h_step_3207
  obtain ⟨aux_sym_8442, aux_sym_4538, hc⟩ := h_step_39847 N₀ g _ h_step_3433
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |aux_sym_8442| + d * |h_step_24967|, by
    simp only [e1, e2, aux_sym_2110, aux_sym_4538, h_step_19118, aux_sym_2971, e₀, en, aux_sym_10896], ?_⟩
  clear aux_sym_2110 aux_sym_4538 h_step_19118 aux_sym_2971 e₀ en aux_sym_10896 e1 e2 h_step_38518
  intro F _ _ C S r hd hgen h_step_52168 hS
  obtain ⟨z, G, aux_sym_7039, h_step_43670⟩ := aux_sym_2720 F C S hd hgen h_step_52168
  obtain ⟨K, _, _, _, _, j, P, h_step_54397, h_step_38034, hH, h_step_8519, aux_sym_8683⟩ := h_step_39148 F C n z G aux_sym_7039
  have hg' : aux_sym_2928 aux_sym_7787 K = g := h_step_38034.trans hgen
  obtain ⟨Y, s, b, V, h_step_52623, h_step_28774, h_step_4412, hvol⟩ := h_step_5610 F K P hd hg'
  have h_step_52333 : P.AuxNs243 F Y.x := h_step_52623.rat
  have hcmp := hc F K C j h_step_54397 n P Y s b V aux_sym_8683 h_step_52623 h_step_4412
  have hg2 : 2 ≤ aux_sym_2928 aux_sym_7787 K := hg' ▸ hg
  have h_step_23571 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_47789 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, h_step_24145, h_step_41954⟩ := aux_sym_7738 S fun l => r l + ε
  have h_step_44942 : ∀ l, AuxNs1701 P Y g l J (R l) := fun l => by
    have link := fun s h => hg' ▸ h_step_15425 F K C j h_step_54397 n P Y l s hg2 aux_sym_8683 h_step_52333 h
    rw [h_step_24145]
    split_ifs with hl
    · rcases hS _ hl with h | ⟨s, hs, h⟩
      · exact .inl (by linarith)
      · obtain ⟨ν, m, h1, h2, h3, h4⟩ := link s hs
        obtain ⟨κ, rfl, aux_sym_5555, aux_sym_3657⟩ := aux_sym_5952 ν m s h1 h2 h3
        exact .inr ⟨κ, aux_lem_7680 h4 aux_sym_5555, by linarith⟩
    · obtain ⟨ν, m, -, h2, h3, h4⟩ := link _ (aux_lem_21781 (h_step_27925 F C _ (AuxNs5753.aux_lem_149 _) (h_step_52168 _ hl)))
      exact of_finset_sum_lem_6 J h4 h2 (by simpa using h3)
  have hQ : finrank ℚ F * P.H ≤ |h_step_7104| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| + 1) := by
    unfold AuxNs2369.bound at h_step_43670
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h_step_7104) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self h_step_7104) hD
    have h3 := le_abs_self h_step_7104
    linarith
  have hb := h_step_28774.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  refine ⟨_, fun h hh => sub_le_iff_le_add.2 (hcmp h hh), ?_⟩
  intro E _ _ _ C' p hp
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
  have aux_sym_6589 := hvol E R N f γ γ' hIn h_step_44942 hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h_step_15217 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine AuxNs5753.aux_sym_226 aux_sym_6589 hEF (Nat.cast_nonneg _) ?_
  refine AuxNs5753.aux_lem_358 hc1 hε hL hD h_step_23571 h_step_47789 (abs_nonneg _) (abs_nonneg _) he1 aux_sym_5187
    h_step_3207.le h_step_3433.le hQ hb (sub_add_cancel _ _).ge h_step_41954.le ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem aux_lem_5892 (h : numberFieldFinrankIdealDef_5) (hF : numberFieldDef_165) : numberFieldFinrankIdealDef_30 := by
  obtain ⟨c, aux_sym_6077, h⟩ := h
  have t : AuxNs5212 fun p : ℕ × ℕ × ℕ × AuxNs4607 => aux_decl_401 (p.2.2.2.val / 2) :=
    AuxNs5212.aux_lem_29364 (by fun_prop) (by fun_prop) fun _ => one_le_two
  refine ⟨fun p => c (p.1, p.2.1, p.2.2.1, aux_decl_401 (p.2.2.2.val / 2)),
    aux_sym_6077.comp (.aux_sym_352 (by fun_prop) (.aux_sym_352 (by fun_prop) (.aux_sym_352 (by fun_prop) t))), fun g d m ε hg hm hε => ?_⟩
  obtain ⟨A, eA, h⟩ := h g d m (ε / 2) hg hm (half_pos hε)
  refine ⟨A, eA, fun F _ _ C S r hd hgen h_step_52168 hS => ?_⟩
  obtain ⟨V, h1, h2⟩ := h F C S r hd hgen h_step_52168 hS
  have e1 : V ≤ aux_sym_327 C 1 := le_csInf (hF F C 1 (hgen ▸ hg) one_pos).1 h1
  have e2 : aux_sym_327 C m ≤ _ := csInf_le (hF F C m (hgen ▸ hg) (by omega)).2 h2
  have h_step_15217 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have aux_sym_7858 := mul_nonneg (show (0 : ℝ) ≤ m * (m - 1) / 2 by nlinarith) (mul_nonneg (half_pos hε).le (log_le_lem_395 F))
  rw [mul_div_cancel₀ _ two_ne_zero] at e2
  linarith

end aux_sym_5167.AuxNs6225.aux_sym_3661.SchemeNumberFieldNs2

namespace aux_sym_5167.aux_sym_7037
open AuxNs6225 aux_sym_3661

theorem aux_sym_2036 : auxDef_13366 := fun g l f c p b =>
  have aux_sym_5495 := AuxNs2118 g.aux_sym_6791
  SchemeNumberFieldNs2.aux_lem_5892 (SchemeNumberFieldNs2.aux_lem_348 g.aux_sym_7155 (aux_lem_2983 g.aux_sym_5632 g.aux_sym_6791 g.aux_sym_9971 g.fld_1750 aux_sym_5495)
    (AuxNs2431 g.aux_sym_5632 g.place g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_2496 g.fld_2239 g.aux_sym_7349 g.aux_sym_8957 g.fld_2952 aux_sym_5495)
    (AuxNs624 g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_2496 g.aux_sym_7349 g.aux_sym_8856 g.aux_sym_8097) l (AuxNs5182 g.aux_sym_6791 g.place) c p b) f

end aux_sym_5167.aux_sym_7037
