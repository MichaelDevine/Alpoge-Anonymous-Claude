import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical

namespace AuxNs3114

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem aux_mem_lem_200 (k : AuxStruct41) [AuxNs699 Ω F] (hB : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F) {X : Frame Ω F}
    {b : aux_sym_3292 L t} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} (hM : AuxNs6188 X b.1 M) {m : ℕ} (hm : 1 ≤ m) {q : F}
    (hq : q ∈ X.R m 0) (h1 : ∀ i, M.aux_sym_4658 X m i q ≤ 1) (β : S.aux_sym_10325) : q * M.gen X β ^ m ∈ M.AuxStruct4 β := by
  obtain ⟨-, h_step_26621, hgen, -, -⟩ := k.form.aux_sym_4531 L Ω F t hB hg X b S M hM
  have aux_sym_1515 : ∀ i, M.v i (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) = 1 → M.v i (q * M.gen X β ^ m) ≤ 1 := by
    intro i hi
    have hD : X.D (M.z i) ≠ 0 := by
      intro h0
      rw [h0] at hi
      simp at hi
    have e : q * M.gen X β ^ m = q / X.D (M.z i) ^ (m : ℤ) * (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) ^ m := by
      rw [zpow_neg_one, zpow_natCast]
      field_simp
      ring
    rw [e, map_mul, map_pow, hi, one_pow, mul_one]
    exact h1 i
  refine ⟨fun x hx => ?_, aux_sym_1515 _ (hgen β).1, aux_sym_1515 _ (hgen β).2.1⟩
  have h_step_14307 : x.aux_decl_218 (-(m * X.K x)) q := by
    have := (k.aux_sym_5632.aux_sym_3971 Ω F _ q).1 hq x
    simpa [Frame.R] using this
  have hgx : x.aux_decl_218 (m * X.K x) (M.gen X β ^ m) := by
    by_cases h0 : M.gen X β = 0
    · exact Or.inl (by simp [h0, show m ≠ 0 by omega])
    · exact Or.inr (by rw [x.aux_lem_108 k.aux_sym_5632.aux_sym_7194 h0, h_step_26621 β x hx])
  simpa using x.aux_sym_1014 k.aux_sym_5632.aux_sym_7194 h_step_14307 hgx

theorem le_of_finset_lem_127 (k : AuxStruct41) (aux_sym_3262 : AuxStruct222) (hca : AuxNs2266) [AuxNs699 Ω F] (hB : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F)
    {X : Frame Ω F} {l : Finset F} {aux_sym_2730 : ℕ} (hcan : AuxNs5102 L t X l aux_sym_2730) (hl : l.Nonempty) (b : aux_sym_3292 L t)
    {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} (hP : AuxStruct266 X b.1 M ∅) {n : ℕ} (hn : 1 ≤ n) {v : F}
    (aux_sym_6589 : v ∈ X.R ((3 * n : ℕ) : ℤ) 0) :
    aux_sym_2135 (fun q : l => q.1) n b.1 v ≤ (max 1 (b.1 t))⁻¹ ^ (aux_sym_2730 * n) * aux_sym_5384 X ((3 * n : ℕ) : ℤ) b.1 v := by
  have hM := hP.model
  obtain ⟨-, -, -, aux_sym_7077, -⟩ := k.form.aux_sym_4531 L Ω F t hB hg X b S M hM
  have h_step_8070 := aux_sym_7077 ((3 * n : ℕ) : ℤ) (by omega) v aux_sym_6589
  set t0 : Ω := if 1 < b.1 t then t else 1 with aux_sym_9449
  have h_step_29478 : b.1 t0 = max 1 (b.1 t) := by
    by_cases h : 1 < b.1 t
    · simp [aux_sym_9449, h, h.le]
    · simp [aux_sym_9449, h, not_lt.1 h]
  have h_step_22764 : t0 ≠ 0 := by
    intro h0
    have := h_step_29478
    rw [h0, map_zero] at this
    exact absurd this.symm (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
  have h_step_15521 : ∀ V : ValuationSubring F, AuxNs1608 b.1 V →
      max 1 (V.valuation (algebraMap Ω F t)) = V.valuation (algebraMap Ω F t0) := by
    intro V hV
    by_cases h : 1 < b.1 t
    · have htne : t ≠ 0 := by
        rintro rfl
        simp at h
      have hinv : algebraMap Ω F t⁻¹ ∈ V := hV _ (by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ h).le)
      rw [← V.valuation_le_one_iff, map_inv₀, map_inv₀] at hinv
      have h1 : 1 ≤ V.valuation (algebraMap Ω F t) := by
        have aux_sym_8036 : V.valuation (algebraMap Ω F t) ≠ 0 := by simp [htne]
        exact (inv_le_one₀ (zero_lt_iff.2 aux_sym_8036)).1 hinv
      simp [aux_sym_9449, h, h1]
    · have ht : algebraMap Ω F t ∈ V := hV _ (not_lt.1 h)
      rw [← V.valuation_le_one_iff] at ht
      simp [aux_sym_9449, h, ht]
  have key : ∀ c : Ω, c ≠ 0 → aux_sym_5384 X ((3 * n : ℕ) : ℤ) b.1 v ≤ b.1 c * max 1 (b.1 t) ^ (aux_sym_2730 * n) →
      aux_sym_2135 (fun q : l => q.1) n b.1 v ≤ b.1 c := by
    intro c hc hle
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨c, hc, rfl, fun V hV => ?_⟩
    obtain ⟨β, hβ⟩ := aux_sym_3262.centre L Ω F t hB X b S M hM.pre V hV
    have h_step_26302 := hca L Ω F t hB hg X l aux_sym_2730 hcan b S M ∅ hP β V hβ
    obtain ⟨q, h_step_18431, hqs⟩ := l.exists_mem_eq_sup hl V.valuation
    rw [h_step_15521 V hV, hqs] at h_step_26302
    have h_step_41154 : V.valuation (algebraMap Ω F t0) ≠ 0 := by simp [h_step_22764]
    have aux_sym_2439 : q ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul] at h_step_26302
      exact pow_ne_zero _ h_step_41154 h_step_26302.symm
    have hg0 : M.gen X β ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow (by norm_num), mul_zero] at h_step_26302
      exact pow_ne_zero _ h_step_41154 h_step_26302.symm
    set c1 : Ω := c * t0 ^ (aux_sym_2730 * n) with hc1
    have h_step_25428 : c1 ≠ 0 := mul_ne_zero hc (pow_ne_zero _ h_step_22764)
    have hw : (c1⁻¹ • v) * M.gen X β ^ (3 * n) ∈ M.AuxStruct4 β := by
      refine aux_mem_lem_200 k hB hg hM (by omega) ((X.R _ 0).smul_mem _ aux_sym_6589) (fun i => ?_) β
      simp only [AuxStruct121.aux_sym_4658, smul_div_assoc]
      rw [hM.toAuxStruct159.aux_eq_lem_1998, map_inv₀]
      have h1 : M.aux_sym_4658 X ((3 * n : ℕ) : ℤ) i v ≤ b.1 c1 := by
        rw [hc1, map_mul, map_pow, h_step_29478]
        exact (h_step_8070 ▸ Finset.le_sup (f := fun i => M.aux_sym_4658 X ((3 * n : ℕ) : ℤ) i v) (Finset.mem_univ i)).trans hle
      have hb1 : b.1 c1 ≠ 0 := by simp [h_step_25428]
      calc (b.1 c1)⁻¹ * M.v i (v / X.D (M.z i) ^ ((3 * n : ℕ) : ℤ)) ≤ (b.1 c1)⁻¹ * b.1 c1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ hb1
    refine ⟨⟨q, h_step_18431⟩, v / (algebraMap Ω F c * q ^ n), ?_, ?_⟩
    · have ha : v / (algebraMap Ω F c * q ^ n) = ((c1⁻¹ • v) * M.gen X β ^ (3 * n)) *
          (algebraMap Ω F t0 ^ (aux_sym_2730 * n) / (q * M.gen X β ^ 3) ^ n) := by
        have : algebraMap Ω F t0 ≠ 0 := by simp [h_step_22764]
        have : algebraMap Ω F c ≠ 0 := by simp [hc]
        rw [hc1, Algebra.smul_def, map_inv₀, map_mul, map_pow]
        field_simp
        ring
      rw [ha]
      refine V.mul_mem _ _ (hβ _ hw) ?_
      rw [← V.valuation_le_one_iff, map_div₀, map_pow, map_pow, map_mul, map_pow, h_step_26302, pow_mul]
      exact (div_self (pow_ne_zero _ (pow_ne_zero _ h_step_41154))).le
    · have : algebraMap Ω F c ≠ 0 := by simp [hc]
      rw [Algebra.smul_def]
      field_simp
  by_cases h0 : aux_sym_5384 X ((3 * n : ℕ) : ℤ) b.1 v = 0
  · rw [h0, mul_zero]
    obtain ⟨c, hc0, hc1⟩ := b.aux_lem_6
    by_contra hpos
    rw [not_le] at hpos
    obtain ⟨N, hN⟩ := b.lt_of_nnreal_lem hpos hc1
    have := key (c ^ N) (pow_ne_zero _ hc0) (by rw [h0]; positivity)
    exact lt_irrefl _ (this.trans_lt hN)
  · have aux_sym_8036 : (Finset.univ : Finset S.ι).Nonempty := by
      by_contra aux_sym_8036
      rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
      exact h0 (by rw [h_step_8070, aux_sym_8036, Finset.sup_empty]; rfl)
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_mem_eq_sup aux_sym_8036 fun i => M.aux_sym_4658 X ((3 * n : ℕ) : ℤ) i v
    obtain ⟨c0, hc0⟩ := hM.group i (v / X.D (M.z i) ^ ((3 * n : ℕ) : ℤ))
    have h_step_47034 : aux_sym_5384 X ((3 * n : ℕ) : ℤ) b.1 v = b.1 c0 := by rw [h_step_8070, hi, AuxStruct121.aux_sym_4658, hc0]
    have h_step_34625 : c0 ≠ 0 := by
      rintro rfl
      exact h0 (by rw [h_step_47034, map_zero])
    have hT : max 1 (b.1 t) ^ (aux_sym_2730 * n) ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
    have := key (c0 / t0 ^ (aux_sym_2730 * n)) (div_ne_zero h_step_34625 (pow_ne_zero _ h_step_22764)) (by
      rw [map_div₀, map_pow, h_step_29478, div_mul_cancel₀ _ hT, h_step_47034])
    rw [map_div₀, map_pow, h_step_29478] at this
    rw [h_step_47034, inv_pow, mul_comm]
    exact this


theorem aux_le_lem_7616 {aux_sym_5702 la Q c a g aux_sym_2730 : ℝ} (h : ∀ n : ℕ, 1 ≤ n →
    la + (3 * n) * (3 * n - 1) / 2 * aux_sym_5702 + (3 * n * a + 1 - g) * (aux_sym_2730 * n) ≤ n ^ 2 / 2 * Q + c * (n + 1)) :
    9 * aux_sym_5702 + 6 * aux_sym_2730 * a ≤ Q := by
  by_contra hlt
  rw [not_le] at hlt
  set δ := 9 * aux_sym_5702 + 6 * aux_sym_2730 * a - Q with hδ
  have aux_sym_6035 : 0 < δ := by linarith
  set R := 4 * |c| + 2 * |la| + 3 * |aux_sym_5702| + 2 * |(1 - g) * aux_sym_2730| with hR
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  have h1 := h (N + 1) (by omega)
  push_cast at h1
  set x : ℝ := N + 1 with hx
  have hx1 : 1 ≤ x := by simp [hx]
  have hxR : R < x * δ := by
    rw [div_lt_iff₀ aux_sym_6035] at hN
    nlinarith
  have key : x ^ 2 * δ ≤ 2 * c * (x + 1) - 2 * la + 3 * x * aux_sym_5702 - 2 * ((1 - g) * aux_sym_2730) * x := by
    rw [hδ]; nlinarith
  have hb : 2 * c * (x + 1) - 2 * la + 3 * x * aux_sym_5702 - 2 * ((1 - g) * aux_sym_2730) * x ≤ x * R := by
    have e1 : c * (x + 1) ≤ |c| * (2 * x) := by
      have := le_abs_self c
      have := abs_nonneg c
      nlinarith
    have e2 : -la ≤ |la| * x := by
      have := neg_abs_le la
      have := abs_nonneg la
      nlinarith
    have aux_sym_7858 : x * aux_sym_5702 ≤ x * |aux_sym_5702| := mul_le_mul_of_nonneg_left (le_abs_self aux_sym_5702) (by linarith)
    have aux_sym_755 : -(((1 - g) * aux_sym_2730) * x) ≤ |(1 - g) * aux_sym_2730| * x := by
      have := neg_abs_le ((1 - g) * aux_sym_2730)
      nlinarith
    rw [hR]; nlinarith
  nlinarith


theorem aux_eq_lem_12488 (aux_sym_3262 : AuxStruct222) (hB : AuxNs311 L t) (aux_sym_6281 : GaloisFinrankAlgHomStruct L t) (j : ℕ) :
    AuxNs46 (fun b : aux_sym_3292 L t => aux_sym_6360 ((max 1 (b.1 t))⁻¹ ^ j)) ∧
      aux_sym_181 (fun b : aux_sym_3292 L t => aux_sym_6360 ((max 1 (b.1 t))⁻¹ ^ j)) = j := by
  obtain ⟨hS, hM, -⟩ := aux_sym_3262.fld_1828 L Ω t hB
  have e : (fun b : aux_sym_3292 L t => aux_sym_6360 ((max 1 (b.1 t))⁻¹ ^ j)) = (-(j : ℝ)) • fun b : aux_sym_3292 L t => aux_sym_6360 (max 1 (b.1 t)) := by
    funext b
    simp only [aux_lem_27474, aux_eq_lem_503, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine ⟨?_, by rw [aux_sym_6281.fld_1035.smul _ _ hS, hM]; ring⟩
  exact aux_sym_6281.map₂ (fun x _ => -(j : ℝ) * x) _ _ (by simp) hS hS

theorem submodule_eq_zero_of_nnreal_lem (aux_sym_6281 : GaloisFinrankAlgHomStruct L t) {V : Type} [AddCommGroup V] [Module Ω V] (ν : aux_sym_3292 L t → V → ℝ≥0) :
    aux_sym_2348 ν (⊥ : Submodule Ω V) = 0 := by
  have h : ∀ (r : ℕ) (e : Fin r → V), r = 0 → ∀ w : V → ℝ≥0, aux_sym_10069 Ω w e = 1 := by
    rintro r e rfl w
    simp [aux_sym_10069]
  have h0 : (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_sym_10069 Ω (ν b) (aux_sym_363 (⊥ : Submodule Ω V)))) = 0 := by
    funext b
    rw [h _ _ (finrank_bot Ω V), aux_sym_1385]
    rfl
  rw [aux_sym_2348, h0, aux_sym_6281.fld_1035.aux_sym_256]

end AuxNs3114

open AuxNs3114 in
theorem aux_sym_3733 : auxDef_13064 := by
  intro k aux_sym_3262 hca h_step_47666 h_step_41721 h_step_34474 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hI C hCX
  set s : E.l → F := fun q => q.1 with hs
  obtain ⟨⟨hs0, h_step_7629⟩, -⟩ := h_step_41721 L Ω F t hB hg ρ r E η ξ hE
  have h_step_27270 : aux_sym_6598 Ω s = (3 : ℤ) • E.X.K := h_step_7629
  have h_step_46450 := hI.aux_sym_5632 F E.X.x rfl E.l s hs0
  obtain ⟨hff, h_step_29554⟩ := (h_step_34474 L Ω F t hB hg ρ r E η ξ hE K hx B hI).2
  have h_step_10512 := k.aux_sym_5632.fld_1093 Ω F E.X
  set D : ℝ := (finrank Ω⟮E.X.x⟯ F : ℝ)
  set aux_sym_2679 := aux_sym_205 (algebraMap F K ∘ s) with h_step_54353
  have hsym := hI.symm (aux_sym_347 K t) aux_sym_2679
  have aux_sym_10160 : D * B (aux_sym_9065 t K E) (aux_sym_9065 t K E) = (D * B aux_sym_2679 aux_sym_2679 - 2 * E.k * (D * B (aux_sym_347 K t) aux_sym_2679)) / 9 := by
    simp only [aux_sym_9065, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Rat.smul_def] at h_step_29554 ⊢
    rw [← h_step_54353] at h_step_29554 ⊢
    rw [hsym] at *
    push_cast at h_step_29554 ⊢
    rw [hff] at h_step_29554 ⊢
    ring
  have hfX : D * B (aux_sym_347 K t) aux_sym_2679 = 3 * (2 * aux_sym_2928 Ω F - 2) := by
    simp only [aux_sym_9065, map_smul, map_sub, Rat.smul_def] at h_step_29554
    rw [← h_step_54353, hff] at h_step_29554
    push_cast at h_step_29554
    linarith
  have hK : (E.X.K.aux_sym_377 : ℝ) = 2 * aux_sym_2928 Ω F - 2 := by exact_mod_cast h_step_10512
  have aux_sym_8921 : 0 < (aux_sym_6598 Ω s).aux_sym_377 := by
    rw [h_step_27270, AuxNs84.aux_lem_9692, h_step_10512]
    have : (2 : ℤ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
    nlinarith
  obtain ⟨c, hc⟩ := h_step_46450.volume aux_sym_8921
  rw [aux_sym_10160, hfX]
  suffices h : 9 * C.aux_sym_5702 + 6 * E.k * (2 * aux_sym_2928 Ω F - 2) ≤ D * B aux_sym_2679 aux_sym_2679 by linarith
  refine aux_le_lem_7616 (la := C.la) (c := c) (g := aux_sym_2928 Ω F) fun n hn => ?_
  obtain ⟨h_step_39208, hvol⟩ := hc n
  set m : ℤ := ((3 * n : ℕ) : ℤ) with hm
  have aux_sym_3668 : (2 : ℤ) ≤ m := by omega
  have h_step_19057 := (k.fld_1364 L Ω F t hB hg C).2.2 m aux_sym_3668
  have h_step_24125 := (k.aux_sym_6983 L Ω F t hB hg C m aux_sym_3668).1
  simp only [hCX] at h_step_19057 h_step_24125
  have hW : aux_sym_2217 Ω (n • aux_sym_6598 Ω s) = E.X.R m 0 := by
    rw [h_step_27270, Frame.R, add_zero, ← natCast_zsmul, smul_smul]
    congr 1
    rw [hm]
    push_cast
    ring_nf
  have hdim := k.aux_sym_5632.fld_1690 Ω F (m • E.X.K) (by
    rw [AuxNs84.aux_lem_9692, h_step_10512]
    have : (2 : ℤ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
    nlinarith)
  rw [AuxNs84.aux_lem_9692, h_step_10512, ← add_zero (m • E.X.K), ← Frame.R] at hdim
  have hd : (finrank Ω (E.X.R m 0) : ℝ) = 3 * n * (2 * aux_sym_2928 Ω F - 2) + 1 - aux_sym_2928 Ω F := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hdim
    push_cast at this
    rw [this, hm]
    push_cast
    ring
  have aux_sym_6281 := k.aux_sym_5298 hB
  obtain ⟨h_step_46083, h_step_47938⟩ := aux_eq_lem_12488 aux_sym_3262 hB aux_sym_6281 (E.k * n)
  have hl : E.l.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h =>
    hs0 (funext fun q => absurd q.2 (by simp [h]))
  have hml := (k.fld_761.degree L Ω t hB F F F).map_le (C.ν m) (fun b => aux_sym_2135 s n b.1) LinearMap.id
    (E.X.R m 0) (fun b => (max 1 (b.1 t))⁻¹ ^ (E.k * n)) h_step_24125 (by rw [Submodule.map_id, ← hW]; exact h_step_39208)
    (fun b => pow_pos (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _))) _) h_step_46083 (fun b v aux_sym_6589 => by
      obtain ⟨S, M, hP⟩ := (h_step_47666 L Ω F t hB hg ρ r E η ξ hE).1 b
      have := le_of_finset_lem_127 k aux_sym_3262 hca hB hg hE.can hl b hP hn aux_sym_6589
      show aux_sym_2135 s n b.1 v ≤ _ * aux_sym_5384 C.X m b.1 v
      rw [hCX]
      exact this)
  rw [Submodule.map_id, LinearMap.ker_id, inf_bot_eq, submodule_eq_zero_of_nnreal_lem aux_sym_6281, h_step_47938, h_step_19057, hd] at hml
  rw [hW] at hvol
  have aux_sym_2239 : (m : ℝ) = 3 * n := by rw [hm]; push_cast; ring
  rw [aux_sym_2239] at hml
  push_cast at hml hvol ⊢
  linarith

end aux_sym_5167.AuxNs6225.AuxNs18
