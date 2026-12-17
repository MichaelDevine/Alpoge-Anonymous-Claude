import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.Scheme.SchemeNumberFieldFinrankLe2
import Proofs.Scheme.SchemeNumberFieldKaehler11

noncomputable section

namespace aux_sym_5167.AuxNs6225.NumberFieldFinrankNs9
open CategoryTheory Module NumberField IsDedekindDomain AuxNs2369 aux_sym_7037

theorem comp₂ {f : ℕ × ℕ → ℝ} (h : AuxNs5212 f) : ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ p, f p ≤ A p :=
  let ⟨B, c, _, b⟩ := h
  ⟨fun p => B (p.1 + p.2), c.comp (Primrec.nat_add.to_comp.comp Computable.fst Computable.snd),
    fun p => (le_abs_self _).trans (aux_iff_lem_1272.1 (b p))⟩

theorem aux_lem_12478 {α : Type} [AuxNs32 α] {f : α → ℕ} (h : AuxNs5212 f) : AuxNs5212 fun a => aux_decl_401 (1 / (f a + 1)) :=
  AuxNs5212.aux_lem_29364 (.const (aux_decl_401 1)) (by fun_prop) fun a => le_add_of_nonneg_left (f a).cast_nonneg

theorem computable_le_lem_7 {f : ℕ × ℕ × AuxNs4607 → ℝ} (h : AuxNs5212 f) :
    ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ g d n : ℕ, f (g, d, aux_decl_401 (1 / (n + 1))) ≤ A (g, d, n) := by
  obtain ⟨B, c, -, b⟩ : AuxNs5212 fun p : ℕ × ℕ × ℕ => f (p.1, p.2.1, aux_decl_401 (1 / (p.2.2 + 1))) :=
    h.comp (.aux_sym_352 (by fun_prop) (.aux_sym_352 (by fun_prop) (aux_lem_12478 (by fun_prop))))
  exact ⟨fun p => B (p.1 + (p.2.1 + p.2.2)), c.comp (Primrec.nat_add.to_comp.comp Computable.fst
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))),
    fun g d n => (le_abs_self _).trans (aux_iff_lem_1272.1 (b (g, d, n)))⟩

theorem aux_lem_21059 (f : numberFieldDef_9) (h : numberFieldFinrankIdealDef_30) : ∃ c : ℕ × ℕ × AuxNs4607 → ℝ, AuxNs5212 c ∧ ∀ (g d : ℕ) (ε : ℝ),
    2 ≤ g → 0 < ε → ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F), finrank ℚ F ≤ d → C.aux_sym_2928 = g →
      aux_sym_327 C 2 - aux_sym_327 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
        ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), (auxDef_7554 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + c (g, d, aux_decl_401 ε) := by
  obtain ⟨c, aux_sym_6077, h⟩ := h
  have t : AuxNs5212 fun p : ℕ × ℕ × AuxNs4607 => aux_decl_401 (p.2.2.val / 2) :=
    AuxNs5212.aux_lem_29364 (by fun_prop) (by fun_prop) fun _ => one_le_two
  refine ⟨fun p => c (p.1, p.2.1, 2, aux_decl_401 (p.2.2.val / 2)),
    aux_sym_6077.comp (.aux_sym_352 (by fun_prop) (.aux_sym_352 (by fun_prop) (.aux_sym_352 (by fun_prop) t))), fun g d ε hg hε F _ _ C hd e => ?_⟩
  obtain ⟨A, rfl, hA⟩ := h g d 2 (ε / 2) hg le_rfl (half_pos hε)
  obtain ⟨f1, f2⟩ := f F C
  choose r hr hr' using fun l : HeightOneSpectrum (𝓞 F) => Real.lt_sInf_add_pos (Set.insert_nonempty
    (2 * C.aux_sym_2928 - 2 : ℝ) (aux_sym_2102 C.aux_sym_2928 '' {s | schemeLocalRingFinsetDef C (l.valuation F).valuationSubring s})) (half_pos hε)
  have h1 := hA F C f1.toFinset r hd e (fun l hl => (f2 l).1 (by simpa using hl)) fun l _ =>
    e ▸ (hr l).imp Eq.ge fun ⟨s, hs, t⟩ => ⟨s, hs, t.le⟩
  have h2 : ∑ l ∈ f1.toFinset, (r l + ε / 2) * Real.log (Ideal.absNorm l.asIdeal) ≤
      ∑ l ∈ f1.toFinset, (auxDef_7554 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (by linarith [show r l < auxDef_7554 C l + ε / 2 from hr' l]) (Real.log_natCast_nonneg _)
  have h3 : 0 ≤ ε * Real.log |(discr F : ℝ)| :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [← finsum_mem_eq_finite_toFinset_sum (fun l => (auxDef_7554 C l + ε) * Real.log (Ideal.absNorm l.asIdeal)) f1] at h2
  push_cast at h1
  change _ ≤ _ + ∑ᶠ l ∈ {l | aux_decl_114 C l ≠ 0}, _ + _
  linarith

theorem le_of_number_field_lem_46 {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F) {g : ℕ} (hg : 2 ≤ g) (e : C.aux_sym_2928 = g)
    (l : HeightOneSpectrum (𝓞 F)) (hl : aux_decl_114 C l ≠ 0) : (1 : ℝ) ≤ aux_sym_4185 C l ∧ (aux_sym_4185 C l : ℝ) ≤ 2 * g - 2 := by
  have : 1 ≤ aux_sym_4185 C l ∧ aux_sym_4185 C l + 2 ≤ 2 * g := by
    obtain t | ⟨ν, -, s⟩ := AuxNs1384.aux_sym_2388 C l
    · rw [aux_sym_4185, t, e, ENat.mul_top (by simp), min_eq_left le_top, ENat.toNat_coe]
      omega
    · have : ν ≠ 0 := fun z => hl (by rw [s, z, Nat.cast_zero])
      rw [show aux_sym_4185 C l = min (2 * g - 2) (3 * ν) by
        rw [aux_sym_4185, s, e, ← ENat.toNat_coe (min _ _), Nat.mono_cast.map_min, Nat.cast_mul, Nat.cast_ofNat]]
      omega
  exact ⟨by exact_mod_cast this.1, le_sub_iff_add_le.2 (by exact_mod_cast this.2)⟩

theorem aux_sym_5639 (f : numberFieldDef_9) (s : numberFieldDef_220) (h : numberFieldFinrankIdealDef_30) (h' : AuxNs1758) : ∃ c : ℕ × ℕ × AuxNs4607 → ℝ, AuxNs5212 c ∧
    ∀ (g d : ℕ) (ε A : ℝ) (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F), 2 ≤ g → 0 < ε →
      c (g, d, aux_decl_401 ε) ≤ A → finrank ℚ F ≤ d → C.aux_sym_2928 = g → AuxNs377 C g ε A := by
  obtain ⟨c₁, t₁, h⟩ := aux_lem_21059 f h
  obtain ⟨c₂, t₂, h'⟩ := h'
  obtain ⟨u, aux_sym_8463, aux_sym_538⟩ : ∃ u : ℕ × ℕ × AuxNs4607 → AuxNs4607, AuxNs5212 u ∧ ∀ p, u p = aux_decl_401 (p.2.2.val / 6) :=
    ⟨_, AuxNs5212.aux_lem_29364 (by fun_prop) (by fun_prop) fun _ => by norm_num, fun _ => rfl⟩
  refine ⟨fun p => 5 * |c₁ (p.1, p.2.1, u p)| + |c₂ (p.1, p.2.1, u p)|, by fun_prop,
    fun g d ε A F _ _ C hg hε hA hd e => ?_⟩
  simp only [aux_sym_538] at hA
  have δ0 : 0 < ε / 6 := by positivity
  obtain ⟨f1, f2⟩ := f F C
  have h1 := h g d _ hg δ0 F C hd e
  obtain ⟨_, rfl, h'⟩ := h' g d _ hg δ0
  have h2 := (h' F C f1.toFinset _ hd e (fun l hl => (f2 l).1 (by simpa using hl)) rfl).1
  generalize c₁ _ = A₁ at hA h1
  generalize c₂ _ = A₂ at hA h2
  obtain ⟨c, aux_sym_4538, c0, aux_sym_4544, c1⟩ := AuxNs1402.AuxNs336 hg
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  have sp (a b : ℝ) : ∑ l ∈ f1.toFinset, (a * auxDef_7554 C l + b) * Real.log (Ideal.absNorm l.asIdeal) =
      a * ∑ l ∈ f1.toFinset, auxDef_7554 C l * Real.log (Ideal.absNorm l.asIdeal) +
        b * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have aux_sym_1116 := fun b => by simpa only [one_mul] using sp 1 b
  have hT : ∑ l ∈ f1.toFinset, auxDef_7554 C l * Real.log (Ideal.absNorm l.asIdeal) ≤
      (2 * g - 2) * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ((AuxNs1384.aux_lem_28400 F C l (e ▸ hg)).2.1.trans
      (le_of_number_field_lem_46 C hg e l (f1.mem_toFinset.1 hl)).2) (Real.log_natCast_nonneg _)
  have hC : ∑ l ∈ f1.toFinset, (auxDef_7554 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) ≤
      (1 + ε) * ∑ᶠ l, aux_sym_4185 C l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [finsum_eq_sum_of_support_subset (s := f1.toFinset) _ fun l hl => by
      simpa using fun z : aux_decl_114 C l = 0 => left_ne_zero_of_mul hl (by simp [aux_sym_4185, z]), Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    linarith [(AuxNs1384.aux_lem_28400 F C l (e ▸ hg)).2.1,
      mul_le_mul_of_nonneg_left (le_of_number_field_lem_46 C hg e l (f1.mem_toFinset.1 hl)).1 hε.le]
  have hL : 0 ≤ ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD := AuxNs1402.aux_sym_8326 F
  have eL := mul_nonneg hε.le hL
  have aux_sym_1682 := mul_nonneg hε.le hD
  have a1 := le_abs_self A₁
  have a2 := le_abs_self A₂
  have a3 := abs_nonneg A₁
  have aux_sym_6438 := abs_nonneg A₂
  rw [fs, aux_sym_1116] at h1
  rw [aux_sym_1116] at hC
  rw [aux_sym_4538] at h2
  have aux_sym_8407 := mul_le_mul_of_nonneg_left h1 c0.le
  have aux_sym_6691 := mul_le_mul_of_nonneg_right aux_sym_4544 eL
  have aux_sym_5404 := mul_le_mul_of_nonneg_right aux_sym_4544 aux_sym_1682
  have aux_sym_9087 := (mul_le_mul_of_nonneg_left a1 c0.le).trans (mul_le_mul_of_nonneg_right aux_sym_4544 a3)
  have aux_sym_7089 := congrArg (· * Real.log |(discr F : ℝ)|) c1
  have aux_sym_4226 := mul_le_mul_of_nonneg_left hT c0.le
  have aux_sym_3940 := congrArg (· * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal)) c1
  refine ⟨by linarith, ?_, AuxNs99.le s (AuxNs1402.mono h2 ?_), AuxNs99.le s (AuxNs1402.mono h2 ?_)⟩
  · rw [fs, aux_sym_1116]
    linarith
  · rw [fs]
    linarith
  · rw [fs, aux_sym_4538, sp]
    linarith

theorem aux_decl_171 (f : numberFieldDef_9) (s : numberFieldDef_220) (h : AuxNs1758) : numberFieldFinrankIdealDef_11 := by
  obtain ⟨c, t, h⟩ := h
  obtain ⟨A, aux_sym_10311, hA⟩ := computable_le_lem_7 t
  refine ⟨A, aux_sym_10311, fun g d n F _ _ C e hg hd hC he => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  obtain ⟨_, rfl, h⟩ := h g d (1 / (n + 1)) hg (by positivity)
  obtain ⟨h1, h2⟩ := h F C f1.toFinset _ hd hC (fun l hl => (f2 l).1 (by simpa using hl)) rfl
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  rw [fs, div_eq_mul_one_div] at he
  have := hA g d n
  exact ⟨AuxNs99.le s (AuxNs1402.mono h1 (by linarith)), by linarith⟩

theorem aux_sym_2476 {g m : ℕ} (hg : 2 ≤ g) (hm : 3 * (2 * g + 1) < m ^ 2 * (g - 1)) :
    (1 / 4 : ℝ) ≤ (g - 1) * m - (2 * g + 1) * 3 / m := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by simp [h] at hm)
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hm)
  push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at this
  rw [le_sub_comm, div_le_iff₀ m0]
  rcases le_total (m : ℝ) 4 with h | h
  · linarith
  · have h1 : 4 * (g - 1 : ℝ) - 1 / 4 ≤ (g - 1) * m - 1 / 4 := by nlinarith
    have h2 := mul_le_mul h1 h (by norm_num) (by linarith)
    linarith

theorem aux_sym_8070 (f : numberFieldDef_9) {c : ℕ × ℕ × AuxNs4607 → ℝ} (t : AuxNs5212 c)
    (h : ∀ (g d : ℕ) (ε A : ℝ) (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F), 2 ≤ g → 0 < ε →
      c (g, d, aux_decl_401 ε) ≤ A → finrank ℚ F ≤ d → C.aux_sym_2928 = g → AuxNs377 C g ε A) : numberFieldFinrankIdealDef_44 := by
  obtain ⟨u, aux_sym_8463, aux_sym_538⟩ : ∃ u : ℕ × ℕ → AuxNs4607, AuxNs5212 u ∧ ∀ p, u p = aux_decl_401 (1 / ((8 * p.1 : ℕ) + 1)) :=
    ⟨_, aux_lem_12478 (by fun_prop), fun _ => rfl⟩
  obtain ⟨A, aux_sym_10311, hA⟩ := comp₂ (f := fun p => (8 * p.1 + 1) * (4 * p.1 + 3 + |c (p.1, p.2, u p)|)) (by fun_prop)
  refine ⟨A, aux_sym_10311, fun g d m F _ _ C hg hd hC hm hν => ?_⟩
  have hA := hA (g, d)
  simp only [aux_sym_538] at hA
  obtain ⟨ε, h_step_52731⟩ : ∃ ε : ℝ, ε = 1 / ((8 * g : ℕ) + 1) := ⟨_, rfl⟩
  rw [← h_step_52731] at hA
  have ε0 : 0 < ε := by rw [h_step_52731]; positivity
  have h_step_49238 : ε * (8 * g + 1) = 1 := by rw [h_step_52731]; push_cast; field_simp
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have g1 : (0 : ℝ) < g - 1 := by linarith
  have aux_sym_5940 := aux_sym_2476 hg hm
  have mp : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hm
  obtain ⟨κ, e, -, -, c1⟩ := AuxNs1402.AuxNs336 hg
  have hk : ∀ l, aux_decl_114 C l ≠ 0 → ∃ k : ℕ, schemeFinsetSumDef C (l.valuation F).valuationSubring k ∧
      κ * auxDef_7554 C l + ε + ε ≤ k := fun l hl => by
    obtain ⟨ν, h1, h2⟩ := AuxNs99.aux_sym_10093 mp (hν l hl)
    have aux_sym_5277 : (1 : ℝ) ≤ ν := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => hl
      (le_antisymm (iInf₂_le 0 (AuxNs1402.aux_lem_5860 (by simpa [h] using h1))) bot_le))
    have a1 := ((AuxNs1384.aux_lem_28400 F C l (hC ▸ hg)).2.2 _ h1).trans (AuxNs1384.aux_le_lem_1750 (hC ▸ hg) (by positivity)).2
    have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
    have a3 := mul_le_mul_of_nonneg_left aux_sym_5277 (le_trans (by norm_num) aux_sym_5940)
    refine ⟨_, h2, le_of_mul_le_mul_left ?_ g1⟩
    simp only [div_eq_mul_inv _ (m : ℝ)] at a2 a3 aux_sym_5940
    push_cast
    linarith [congrArg (· * auxDef_7554 C l) c1]
  choose! k h1 h2 using hk
  obtain ⟨f1, -⟩ := f F C
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  have a1 := (h g d ε _ F C hg ε0 (le_abs_self _) hd hC).aux_sym_9133 F C (𝟙 _) f1.toFinset k AuxNs1402.self
    fun l hl => h1 l (f1.mem_toFinset.1 hl)
  rw [fs, e, finrank_self, Nat.cast_one, one_mul] at a1
  have a3 : ∑ l ∈ f1.toFinset, (κ * auxDef_7554 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + ε * ∑ l ∈ f1.toFinset,
      Real.log (Ideal.absNorm l.asIdeal) ≤ ∑ l ∈ f1.toFinset, k l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (h2 l (f1.mem_toFinset.1 hl)) (Real.log_natCast_nonneg _)
  have hD := AuxNs1402.aux_sym_8326 F
  have a0 := abs_nonneg (c (g, d, aux_decl_401 ε))
  rw [fs]
  refine le_trans (le_of_mul_le_mul_left ?_ ε0) (mul_le_mul_of_nonneg_right hA (by linarith))
  rw [← mul_assoc, ← mul_assoc, h_step_49238, one_mul]
  have aux_sym_6438 := mul_le_mul_of_nonneg_right (show ε ≤ 1 by nlinarith) hD
  linarith [mul_nonneg a0 hD]

end aux_sym_5167.AuxNs6225.NumberFieldFinrankNs9

namespace aux_sym_5167.aux_sym_7037
open AuxNs6225 NumberFieldFinrankNs9

theorem aux_sym_10042 : auxDef_3506 := fun f s h h' => by
  obtain ⟨c, t, b⟩ := NumberFieldFinrankNs9.aux_sym_5639 f s h h'
  obtain ⟨A, aux_sym_10311, hA⟩ := computable_le_lem_7 t
  exact ⟨⟨A, aux_sym_10311, fun g d n F _ _ C hg hd e => b g d _ _ F C hg (by positivity) (hA g d n) hd e⟩, aux_decl_171 f s h',
    aux_sym_8070 f t b⟩

end aux_sym_5167.aux_sym_7037
