import Proofs.NumberField.NumberFieldPlaceMatrix46
import Proofs.NumberField.NumberFieldPlaceFinrankLe72
import Proofs.NumberField.NumberFieldPlacePolyLe25
import Proofs.NumberField.NumberFieldPlaceMatrixLe51

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField aux_sym_5167

namespace AuxNs679

variable {F : Type} [Field F] [NumberField F]

theorem le_of_place_lem_39 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem le_of_place_lem_21 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem exp_le_of_place_lem_3 (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (aux_sym_349.aux_sym_2211 x) := by
  unfold aux_sym_349.aux_sym_2211
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact (le_of_place_lem_21 w _).trans (le_max_right _ _)

theorem le_of_place_exp_lem (x : 𝓞 F) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp A) : aux_sym_349.aux_sym_2211 x ≤ A := by
  unfold aux_sym_349.aux_sym_2211
  have hh := le_of_place_lem_39 (x : F) (Real.exp_pos A).le h
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp A) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (Real.one_le_exp hA) hh)
    _ = A := Real.log_exp A

theorem aux_le_lem_8466 (x : 𝓞 F) : 0 ≤ aux_sym_349.aux_sym_2211 x :=
  Real.log_nonneg (le_max_left _ _)

theorem aux_le_lem_939 (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem le_of_place_lem_74 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
theorem eq_of_place_lem_12 (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField F] in
theorem eq_zero_of_place_lem_3 {w : InfinitePlace F} (hw : w.IsReal) (x : F) :
    (w.embedding x).im = 0 := by
  have h := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw)
  have hx : (ComplexEmbedding.conjugate w.embedding) x = w.embedding x := by rw [h]
  rw [ComplexEmbedding.conjugate_coe_eq] at hx
  exact Complex.conj_eq_iff_im.1 hx

theorem of_place_lem_18 (w : InfinitePlace F) (α α' : F) {m : ℝ} (hm : 0 < m)
    (hmax : m ≤ max (w α) (w α')) {d j₁ j₂ : ℕ} (hlt : j₁ < j₂) (h₁ : j₁ ≤ d)
    (hb₁ : w (α' + j₁ * α) < m / (2 * d + 2)) (hb₂ : w (α' + j₂ * α) < m / (2 * d + 2)) :
    False := by
  set q := m / (2 * (d : ℝ) + 2) with hq
  have aux_sym_5488 : (0 : ℝ) < 2 * d + 2 := by positivity
  have aux_sym_1714 : m = (2 * d + 2) * q := by rw [hq]; field_simp
  have aux_sym_2439 : 0 < q := div_pos hm aux_sym_5488
  have hdiff : (((j₂ - j₁ : ℕ) : ℝ)) * w α ≤ w (α' + j₂ * α) + w (α' + j₁ * α) := by
    have e : ((j₂ - j₁ : ℕ) : F) * α = (α' + j₂ * α) - (α' + j₁ * α) := by
      rw [Nat.cast_sub hlt.le]; ring
    calc (((j₂ - j₁ : ℕ) : ℝ)) * w α = w (((j₂ - j₁ : ℕ) : F) * α) := by
          rw [map_mul, eq_of_place_lem_12]
      _ = w ((α' + j₂ * α) - (α' + j₁ * α)) := by rw [e]
      _ ≤ _ := le_of_place_lem_74 w _ _
  have aux_sym_3753 : (1 : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.sub_ne_zero_of_lt hlt)
  have hα0 : 0 ≤ w α := apply_nonneg w α
  have hαq : w α < 2 * q := by nlinarith
  have h_step_29890 : m ≤ w α' := by
    rcases le_total (w α) (w α') with h | h
    · rwa [max_eq_right h] at hmax
    · rw [max_eq_left h] at hmax
      nlinarith
  have h_step_35581 : w α' ≤ w (α' + j₁ * α) + j₁ * w α := by
    have e : α' = (α' + j₁ * α) - (j₁ : F) * α := by ring
    calc w α' = w ((α' + j₁ * α) - (j₁ : F) * α) := by rw [← e]
      _ ≤ w (α' + j₁ * α) + w ((j₁ : F) * α) := le_of_place_lem_74 w _ _
      _ = w (α' + j₁ * α) + j₁ * w α := by rw [map_mul, eq_of_place_lem_12]
  have hj : (j₁ : ℝ) * w α ≤ d * (2 * q) := by
    have : (j₁ : ℝ) ≤ d := by exact_mod_cast h₁
    nlinarith
  nlinarith

theorem aux_lem_3381 (d : ℕ) (hd : Module.finrank ℚ F = d) (α α' : F)
    (hpos : ∀ w : InfinitePlace F, 0 < max (w α) (w α')) :
    ∃ aux_sym_4775 : ℕ, aux_sym_4775 ≤ d ∧ ∀ w : InfinitePlace F, max (w α) (w α') / (2 * d + 2) ≤ w (α' + aux_sym_4775 * α) := by
  classical
  set B : InfinitePlace F → Finset ℕ := fun w => (Finset.range (d + 1)).filter
    (fun j => w (α' + j * α) < max (w α) (w α') / (2 * d + 2)) with hB
  have hB1 : ∀ w, (B w).card ≤ 1 := fun w => Finset.card_le_one.2 (fun j₁ hj₁ j₂ hj₂ => by
    simp only [hB, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact (of_place_lem_18 w α α' (hpos w) le_rfl h (by omega) hj₁.2 hj₂.2).elim
    · exact h
    · exact (of_place_lem_18 w α α' (hpos w) le_rfl h (by omega) hj₂.2 hj₁.2).elim)
  have h_step_6503 : Fintype.card (InfinitePlace F) ≤ d := by
    have hS : ∑ w : InfinitePlace F, w.mult = d := by rw [← hd]; exact InfinitePlace.sum_mult_eq
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ ∑ w : InfinitePlace F, w.mult := Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
      _ = d := hS
  have hU : (Finset.univ.biUnion B).card < (Finset.range (d + 1)).card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ w, (B w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w : InfinitePlace F, 1 := Finset.sum_le_sum fun w _ => hB1 w
      _ = Fintype.card (InfinitePlace F) := by simp
      _ < (Finset.range (d + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨aux_sym_4775, h_step_39101, h_step_18426⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨aux_sym_4775, by simpa [Nat.lt_succ_iff] using h_step_39101, fun w => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact h_step_18426 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨h_step_39101, hlt⟩⟩)

theorem le_of_place_finrank_lem (d : ℕ) (hd : Module.finrank ℚ F = d) (L : InfinitePlace F → ℝ) {h u : ℝ}
    (h_step_21538 : h ≤ u) (hsum : (d : ℝ) * h ≤ ∑ w, (w.mult : ℝ) * L w) (hle : ∀ w, L w ≤ u)
    (w : InfinitePlace F) : h - ((d : ℝ) - 1) * (u - h) ≤ L w := by
  classical
  have hS : ∑ w' : InfinitePlace F, (w'.mult : ℝ) = d := by
    rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 : ∑ w', (w'.mult : ℝ) * L w' ≤ (w.mult : ℝ) * L w + ((d : ℝ) - w.mult) * u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h2 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * L w' ≤
        ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u :=
      Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (hle w') (by positivity)
    have h3 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u = ((d : ℝ) - w.mult) * u := by
      rw [← Finset.sum_mul, ← hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
      ring
    linarith
  have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have key : (w.mult : ℝ) * (h - ((d : ℝ) - 1) * (u - h)) ≤ (w.mult : ℝ) * L w := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hm1) aux_sym_6653) (sub_nonneg.2 h_step_21538)]
  exact le_of_mul_le_mul_left key (by linarith)

omit [NumberField F] in
theorem eq_of_place_lem_96 (w : InfinitePlace F) (x : Fin 2 → F) : placeISupDef_2 w x = max (w (x 0)) (w (x 1)) := by
  unfold placeISupDef_2
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 0)
      (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 1)

theorem aux_lem_28653 (d : ℕ) (hd : Module.finrank ℚ F = d) (ξ₁ ξ₂ : 𝓞 F) (hξ : ξ₁ ≠ 0) :
    ∃ (μ : F) (a a' c₀ c₁ : 𝓞 F) (N : ℕ), μ ≠ 0 ∧ (a : F) = μ * ξ₁ ∧ (a' : F) = μ * ξ₂ ∧
      c₀ * a + c₁ * a' = (N : 𝓞 F) ∧ 1 ≤ N ∧
      Real.log N ≤ (2 * d + 2) * (1 + Real.log |(discr F : ℝ)|) ∧
      0 ≤ aux_decl_372 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ∧
      (∀ w : InfinitePlace F, max (w (a : F)) (w (a' : F)) ≤
        Real.exp (aux_decl_372 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + (2 * d + 2) * (1 + Real.log |(discr F
            : ℝ)|))) ∧
      (d : ℝ) * aux_decl_372 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' : F))) := by
  set X : Fin 2 → F := ![(ξ₁ : F), (ξ₂ : F)] with h_step_47152
  have h_step_18280 : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have hX : X ≠ 0 := fun h => h_step_18280 (by simpa [h_step_47152] using congrFun h 0)
  obtain ⟨μ, hμ, hint, aux_sym_10764, hfin⟩ := aux_lem_13854 2 d F hd X hX
  have hC : ((aux_decl_523 d : ℕ) : ℝ) = 2 * d + 2 := by simp [aux_decl_523]
  rw [hC] at aux_sym_10764 hfin
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  let a : 𝓞 F := ⟨μ * X 0, hint 0⟩
  let a' : 𝓞 F := ⟨μ * X 1, hint 1⟩
  have ha : (a : F) = μ * ξ₁ := rfl
  have ha' : (a' : F) = μ * ξ₂ := rfl
  have h_step_48595 : μ • X ≠ 0 := smul_ne_zero hμ hX
  have hY : (fun i => ((![a, a'] i : 𝓞 F) : F)) = μ • X := by
    funext i; fin_cases i <;> rfl
  have h_step_33655 : (![a, a'] : Fin 2 → 𝓞 F) ≠ 0 := by
    intro h
    have h0 : a = 0 := by simpa using congrFun h 0
    have h1 : (a : F) = 0 := by rw [h0]; simp
    rw [ha] at h1
    exact mul_ne_zero hμ h_step_18280 h1
  have aux_sym_8200 := NumberField.absNorm_mul_finprod_finitePlace_eq_one h_step_33655
  have hmem : ((Ideal.absNorm (Ideal.span (Set.range ![a, a'])) : ℕ) : 𝓞 F) ∈
      Ideal.span (Set.range ![a, a']) := Ideal.absNorm_mem _
  set N := Ideal.absNorm (Ideal.span (Set.range ![a, a'])) with h_step_50861
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  set P := ∏ᶠ v : FinitePlace F, placeISupDef v (μ • X) with h_step_45036
  have h_step_44488 : (∏ᶠ v : FinitePlace F, ⨆ i, v ((![a, a'] i : 𝓞 F) : F)) = P := by
    rw [h_step_45036]
    congr 1
    funext v
    unfold placeISupDef
    rw [← hY]
  rw [h_step_44488] at aux_sym_8200
  have hP0 : 0 ≤ P := finprod_nonneg fun v => AuxNs1305.le_of_place_lem_122 v _
  have aux_sym_6804 : N ≠ 0 := by
    intro h
    rw [h] at aux_sym_8200
    simp at aux_sym_8200
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 aux_sym_6804
  have h_step_45347 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h_step_23965 : (N : ℝ) ≤ Real.exp ((2 * d + 2) * s0) := by
    have h1 : (N : ℝ) * Real.exp (-((2 * d + 2) * s0)) ≤ 1 := by
      rw [← aux_sym_8200]
      exact mul_le_mul_of_nonneg_left hfin (Nat.cast_nonneg _)
    calc (N : ℝ) = ((N : ℝ) * Real.exp (-((2 * d + 2) * s0))) * Real.exp ((2 * d + 2) * s0) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp ((2 * d + 2) * s0) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((2 * d + 2) * s0) := one_mul _
  have h_step_33088 : Real.log N ≤ (2 * d + 2) * s0 := by
    rw [← Real.log_exp ((2 * d + 2) * s0)]
    exact Real.log_le_log (by linarith) h_step_23965
  have hP1 : P ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h_step_45347 hP0]
  have h_step_5230 : 0 < P := lt_of_le_of_ne hP0 (fun h => by rw [← h] at aux_sym_8200; simp at aux_sym_8200)
  have hrel := (aux_lem_5927.2.2.1 F 2 (μ • X) h_step_48595).1
  have aux_sym_8602 := (aux_lem_5927.2.2.1 F 2 X hX).2
  have h_step_7896 := aux_lem_5927.1 F 2 X μ hμ
  have h_step_21006 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have h_step_40453 : Real.log (auxDef_2074 (μ • X)) = d * aux_decl_372 X := by
    rw [← h_step_7896]
    unfold aux_decl_372
    rw [hd]
    field_simp
  have hm : ∀ w : InfinitePlace F, placeISupDef_2 w (μ • X) = max (w (a : F)) (w (a' : F)) := fun w => by
    rw [eq_of_place_lem_96]
    rfl
  have h_step_8699 : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (a' : F)) := fun w => by
    rw [← hm]
    exact AuxNs1305.lt_of_place_lem_13 w _ h_step_48595
  have h_step_39168 : auxDef_2074 (μ • X) = (∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^
      w.mult) * P := by
    unfold auxDef_2074
    rw [h_step_45036]
    congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [hm]
  refine ⟨μ, a, a', c 0, c 1, N, hμ, ha, ha', hc, hN1, h_step_33088, aux_sym_8602, fun w => by
      rw [← hm]; exact aux_sym_10764 w, ?_⟩
  have h_step_6397 : 0 < ∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (h_step_8699 w) _
  have hsplit : Real.log (auxDef_2074 (μ • X)) =
      (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' :
          F)))) + Real.log P := by
    rw [h_step_39168, Real.log_mul h_step_6397.ne' h_step_5230.ne',
      Real.log_prod (fun w _ => (pow_pos (h_step_8699 w) _).ne')]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]
  have h_step_660 : Real.log P ≤ 0 := Real.log_nonpos hP0 hP1
  linarith

end AuxNs679

set_option maxHeartbeats 1000000 in
open AuxNs679 in
theorem aux_lem_8439 : numberFieldFinrankNormDef_11 := by
  intro d F _ _ hd ξ₁ ξ₂ hξ
  obtain ⟨μ, a, a', c₀, c₁, N, hμ, ha, ha', hc, hN1, h_step_33088, aux_sym_8602, aux_sym_10764, hsum⟩ :=
    aux_lem_28653 d hd ξ₁ ξ₂ hξ
  set h := aux_decl_372 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) with h_step_41166
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  have h_step_23173 : 1 ≤ s0 := by
    have := Real.log_nonneg (AuxNs1305.aux_le_lem_7352 (K := F))
    linarith
  have aux_sym_1538 : (1 : ℝ) ≤ d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hS : numberFieldLogDef_27 F d = 16 * ((d : ℝ) + 1) ^ 2 * s0 := by
    simp only [numberFieldLogDef_27, aux_sym_1329]
    push_cast
    ring
  set C : ℝ := 2 * d + 2 with h_step_29206
  have h_step_9145 : 0 < C := by positivity
  have h_step_45347 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h_step_23965 : (N : ℝ) ≤ Real.exp (C * s0) := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < N)]
    exact Real.exp_le_exp.2 h_step_33088
  have h_step_18280 : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have h_step_51630 : (a : F) ≠ 0 := by rw [ha]; exact mul_ne_zero hμ h_step_18280
  set M : InfinitePlace F → ℝ := fun w => max (w (a : F)) (w (a' : F)) with h_step_20107
  have h_step_52482 : ∀ w, 0 < M w := fun w => lt_of_lt_of_le (w.pos_iff.2 h_step_51630) (le_max_left _ _)
  have h_step_29088 : ∀ w : InfinitePlace F, w (a : F) ≤ M w := fun w => le_max_left _ _
  have h_step_36017 : ∀ w : InfinitePlace F, w (a' : F) ≤ M w := fun w => le_max_right _ _
  have h_step_4270 : ∀ w, M w ≤ Real.exp (h + C * s0) := aux_sym_10764
  have aux_sym_8976 : ∀ w, h - ((d : ℝ) - 1) * (C * s0) ≤ Real.log (M w) := by
    intro w
    have hCs : 0 ≤ C * s0 := by positivity
    have key := le_of_place_finrank_lem d hd (fun w => Real.log (M w)) (u := h + C * s0) (by linarith) hsum
      (fun w => by
        rw [← Real.log_exp (h + C * s0)]
        exact Real.log_le_log (h_step_52482 w) (h_step_4270 w)) w
    have e : h + C * s0 - h = C * s0 := by ring
    rw [e] at key
    exact key
  have h_step_41940 : ∀ w, Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ M w := fun w => by
    rw [← Real.exp_log (h_step_52482 w)]
    exact Real.exp_le_exp.2 (aux_sym_8976 w)
  obtain ⟨aux_sym_4775, h_step_34372, h_step_52168⟩ := aux_lem_3381 d hd (a : F) (a' : F) h_step_52482
  set cc : 𝓞 F := a' + (aux_sym_4775 : 𝓞 F) * a with h_step_45189
  have h_step_10016 : (cc : F) = a' + (aux_sym_4775 : F) * a := by rw [h_step_45189]; push_cast; ring
  have h_step_474 : ∀ w : InfinitePlace F, M w / C ≤ w (cc : F) := fun w => by rw [h_step_10016]; exact h_step_52168 w
  have h_step_1868 : ∀ w : InfinitePlace F, 0 < w (cc : F) := fun w => lt_of_lt_of_le (div_pos (h_step_52482
      w) h_step_9145) (h_step_474 w)
  have h_step_43205 : (cc : F) ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact w.pos_iff.1 (h_step_1868 w)
  have h_step_37600 : cc ≠ 0 := fun h => h_step_43205 (by rw [h]; simp)
  have h_step_3924 : (aux_sym_4775 : ℝ) ≤ d := by exact_mod_cast h_step_34372
  have h_step_13006 : ∀ w : InfinitePlace F, w (cc : F) ≤ ((d : ℝ) + 1) * M w := by
    intro w
    rw [h_step_10016]
    calc w ((a' : F) + aux_sym_4775 * a) ≤ w (a' : F) + w ((aux_sym_4775 : F) * a) := aux_le_lem_939 w _ _
      _ = w (a' : F) + aux_sym_4775 * w (a : F) := by rw [map_mul, eq_of_place_lem_12]
      _ ≤ M w + d * M w := by nlinarith [apply_nonneg w (a : F), h_step_29088 w, h_step_36017 w]
      _ = ((d : ℝ) + 1) * M w := by ring
  obtain ⟨s, t, hst⟩ : ∃ s t : 𝓞 F, s * a + t * cc = (N : 𝓞 F) :=
    ⟨c₀ - c₁ * aux_sym_4775, c₁, by rw [← hc, h_step_45189]; ring⟩
  have h_step_46387 : (s : F) * a + t * cc = N := by
    have := congrArg (fun x : 𝓞 F => (x : F)) hst
    push_cast at this
    exact this
  obtain ⟨β, h_step_11827, hβ⟩ := aux_lem_24958 d F hd (fun w => w.embedding ((s : F) / cc))
    (fun w hw => eq_zero_of_place_lem_3 hw _)
  have hK : ((aux_decl_688 d : ℕ) : ℝ) = 2 * d * (d + 1) := by simp [aux_decl_688]
  rw [hK] at hβ
  set K : ℝ := 2 * d * (d + 1) with h_step_23840
  obtain ⟨β', hβ'⟩ : ∃ β' : 𝓞 F, (β' : F) = β := ⟨⟨β, h_step_11827⟩, rfl⟩
  have h_step_23599 : ∀ w : InfinitePlace F, w ((s : F) / cc - β) ≤ Real.exp (K * s0) := by
    intro w
    rw [← InfinitePlace.norm_embedding_eq, map_sub]
    exact hβ w
  obtain ⟨g, aux_sym_3576⟩ : ∃ g : 𝓞 F, (g : F) = ((s : F) + t * aux_sym_4775) * ξ₁ + t * ξ₂ :=
    ⟨(s + t * aux_sym_4775) * ξ₁ + t * ξ₂, by push_cast; ring⟩
  have hμg : μ * (g : F) = N := by
    rw [aux_sym_3576]
    rw [h_step_10016, ha, ha'] at h_step_46387
    linear_combination h_step_46387
  have h_step_50409 : ((s - β' * cc : 𝓞 F) : F) = ((s : F) / cc - β) * cc := by
    rw [show ((s - β' * cc : 𝓞 F) : F) = (s : F) - (β' : F) * cc from rfl, hβ', sub_mul,
      div_mul_cancel₀ _ h_step_43205]
  have htF : (t : F) = N / cc - (s : F) / cc * a := by
    field_simp
    linear_combination h_step_46387
  have h_step_1324 : ((t + β' * a : 𝓞 F) : F) = N / cc - ((s : F) / cc - β) * a := by
    rw [show ((t + β' * a : 𝓞 F) : F) = (t : F) + (β' : F) * a from rfl, hβ', htF]
    ring
  have h_step_42580 : ((d : ℝ) + 1) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have h_step_34895 : C * s0 ≤ numberFieldLogDef_27 F d := by rw [hS, h_step_29206]; nlinarith
  have h_step_34701 : C * s0 + d ≤ numberFieldLogDef_27 F d := by rw [hS, h_step_29206]; nlinarith
  have h_step_3560 : K * s0 + d + C * s0 ≤ numberFieldLogDef_27 F d := by rw [hS, h_step_29206, h_step_23840]; nlinarith
  have h_step_24106 : (K + C) * s0 + (2 * d + 2) ≤ numberFieldLogDef_27 F d := by rw [hS, h_step_29206, h_step_23840]; nlinarith
  have h_step_54075 : (d : ℝ) * (C * s0) ≤ numberFieldLogDef_27 F d := by rw [hS, h_step_29206]; nlinarith
  have hS0 : 0 ≤ numberFieldLogDef_27 F d := le_trans (by positivity) h_step_34895
  have hA : 0 ≤ h + numberFieldLogDef_27 F d := by linarith
  have h_step_51961 : ∀ w : InfinitePlace F, w (cc : F) ≤ Real.exp (h + C * s0 + d) := by
    intro w
    calc w (cc : F) ≤ ((d : ℝ) + 1) * M w := h_step_13006 w
      _ ≤ Real.exp d * Real.exp (h + C * s0) :=
          mul_le_mul h_step_42580 (h_step_4270 w) (h_step_52482 w).le (Real.exp_pos _).le
      _ = Real.exp (h + C * s0 + d) := by rw [← Real.exp_add]; ring_nf
  have h_step_34892 : ∀ x ∈ [a, cc, s - β' * cc, t + β' * a], aux_sym_349.aux_sym_2211 x ≤ h + numberFieldLogDef_27 F d := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine le_of_place_exp_lem _ hA fun w => ?_
      exact (h_step_29088 w).trans ((h_step_4270 w).trans (Real.exp_le_exp.2 (by linarith)))
    · refine le_of_place_exp_lem _ hA fun w => ?_
      exact (h_step_51961 w).trans (Real.exp_le_exp.2 (by linarith))
    · refine le_of_place_exp_lem _ hA fun w => ?_
      rw [h_step_50409, map_mul]
      calc w ((s : F) / cc - β) * w (cc : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0 + d) :=
            mul_le_mul (h_step_23599 w) (h_step_51961 w) (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (h + (K * s0 + d + C * s0)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + numberFieldLogDef_27 F d) := Real.exp_le_exp.2 (by linarith)
    · refine le_of_place_exp_lem _ hA fun w => ?_
      rw [h_step_1324]
      set E := Real.exp (h + (K + C) * s0 + (2 * d + 1)) with hE
      have aux_sym_10464 : w (((s : F) / cc - β) * a) ≤ E := by
        rw [map_mul]
        calc w ((s : F) / cc - β) * w (a : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0) :=
              mul_le_mul (h_step_23599 w) ((h_step_29088 w).trans (h_step_4270 w)) (apply_nonneg _ _) (Real.exp_pos _).le
          _ = Real.exp (h + (K + C) * s0) := by rw [← Real.exp_add]; ring_nf
          _ ≤ E := Real.exp_le_exp.2 (by linarith)
      have aux_sym_9572 : w ((N : F) / cc) ≤ E := by
        rw [map_div₀, eq_of_place_lem_12, div_le_iff₀ (h_step_1868 w)]
        have aux_sym_9197 : C ≤ Real.exp (2 * d + 1) := by
          have := Real.add_one_le_exp (2 * (d : ℝ) + 1)
          rw [h_step_29206]; linarith
        have h1 : C * N ≤ E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) :=
          calc C * N ≤ Real.exp (2 * d + 1) * Real.exp (C * s0) :=
                mul_le_mul aux_sym_9197 h_step_23965 (by linarith) (Real.exp_pos _).le
            _ = Real.exp (2 * d + 1 + C * s0) := by rw [← Real.exp_add]
            _ ≤ Real.exp ((h + (K + C) * s0 + (2 * d + 1)) + (h - ((d : ℝ) - 1) * (C * s0))) :=
                Real.exp_le_exp.2 (by rw [h_step_23840, h_step_29206]; nlinarith)
            _ = E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) := by rw [hE, ← Real.exp_add]
        have h2 : E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ E * (C * w (cc : F)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have := h_step_474 w
          rw [div_le_iff₀ h_step_9145] at this
          linarith [h_step_41940 w]
        have h3 : C * N ≤ C * (E * w (cc : F)) := by linarith [h1.trans h2]
        exact le_of_mul_le_mul_left h3 h_step_9145
      calc w ((N : F) / cc - ((s : F) / cc - β) * a) ≤ w ((N : F) / cc) + w (((s : F) / cc - β) *
             a) :=
            le_of_place_lem_74 w _ _
        _ ≤ E + E := add_le_add aux_sym_9572 aux_sym_10464
        _ ≤ Real.exp 1 * E := by
            nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (h + (K + C) * s0 + (2 * d + 1))]
        _ = Real.exp (h + ((K + C) * s0 + (2 * d + 2))) := by rw [hE, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + numberFieldLogDef_27 F d) := Real.exp_le_exp.2 (by linarith)
  have h_step_2978 : aux_sym_349.aux_sym_2211 g ≤ max (aux_sym_349.aux_sym_2211 ξ₁) (aux_sym_349.aux_sym_2211 ξ₂) + numberFieldLogDef_27 F d := by
    set L := max (aux_sym_349.aux_sym_2211 ξ₁) (aux_sym_349.aux_sym_2211 ξ₂) with hL
    have h_step_14704 : 0 ≤ L := le_trans (aux_le_lem_8466 ξ₁) (le_max_left _ _)
    refine le_of_place_exp_lem _ (by linarith) fun w => ?_
    have h_step_53648 : 0 < w μ := w.pos_iff.2 hμ
    have h_step_54348 : max (w (ξ₁ : F)) (w (ξ₂ : F)) ≤ Real.exp L := max_le
      ((exp_le_of_place_lem_3 w ξ₁).trans (Real.exp_le_exp.2 (le_max_left _ _)))
      ((exp_le_of_place_lem_3 w ξ₂).trans (Real.exp_le_exp.2 (le_max_right _ _)))
    have h_step_49038 : M w = w μ * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
      simp only [h_step_20107, ha, ha', map_mul]
      exact (mul_max_of_nonneg _ _ h_step_53648.le).symm
    have h_step_41195 : w (g : F) * M w ≤ Real.exp (C * s0) * Real.exp L := by
      have e : w (g : F) * M w = N * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
        rw [h_step_49038, ← mul_assoc, mul_comm (w (g : F)), ← map_mul, hμg, eq_of_place_lem_12]
      rw [e]
      exact mul_le_mul h_step_23965 h_step_54348 (le_trans (apply_nonneg _ _) (le_max_left _ _)) (Real.exp_pos _).le
    have h_step_7713 : Real.exp (-(((d : ℝ) - 1) * (C * s0))) ≤ M w :=
      (Real.exp_le_exp.2 (by linarith)).trans (h_step_41940 w)
    calc w (g : F) = w (g : F) * M w / M w := by field_simp [(h_step_52482 w).ne']
      _ ≤ Real.exp (C * s0) * Real.exp L / Real.exp (-(((d : ℝ) - 1) * (C * s0))) :=
          div_le_div₀ (by positivity) h_step_41195 (Real.exp_pos _) h_step_7713
      _ = Real.exp (L + (d : ℝ) * (C * s0)) := by
          rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
      _ ≤ Real.exp (L + numberFieldLogDef_27 F d) := Real.exp_le_exp.2 (by linarith)
  have h_step_52309 : (d : ℝ) * h - numberFieldLogDef_27 F d ≤ Real.log |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
    have h_step_16272 : ∏ w : InfinitePlace F, w (cc : F) ^ w.mult = |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [← h_step_16272, Real.log_prod (fun w _ => (pow_pos (h_step_1868 w) _).ne')]
    simp_rw [Real.log_pow]
    have hlc : ∀ w : InfinitePlace F, Real.log (M w) - Real.log C ≤ Real.log (w (cc : F)) := by
      intro w
      rw [← Real.log_div (h_step_52482 w).ne' h_step_9145.ne']
      exact Real.log_le_log (div_pos (h_step_52482 w) h_step_9145) (h_step_474 w)
    have h_step_50624 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
      rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (cc : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlc w) (by positivity)
    have h2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) =
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w)) - d * Real.log C := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_50624]
    have h_step_55170 : Real.log C ≤ 2 * d + 1 := by
      have := Real.log_le_sub_one_of_pos h_step_9145
      rw [h_step_29206] at this ⊢; linarith
    have h3 : (d : ℝ) * Real.log C ≤ numberFieldLogDef_27 F d := by
      rw [hS]
      nlinarith [mul_le_mul_of_nonneg_left h_step_55170 (Nat.cast_nonneg d)]
    have hsum' : (d : ℝ) * h ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) := hsum
    linarith
  refine ⟨a, cc, g, s - β' * cc, t + β' * a, (N : ℤ), aux_sym_4775, h_step_34372, by exact_mod_cast (by omega : N ≠ 0),
    ?_, ?_, ?_, ?_, h_step_37600, h_step_34892, h_step_2978, h_step_52309⟩
  · unfold aux_sym_5167.aux_sym_17
    have : |((N : ℤ) : ℝ)| = N := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg _)
    rw [this, max_eq_right h_step_45347]
    linarith
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * (ξ₁ : F) = (g : F) * (a : F) := by
      rw [ha]
      linear_combination (-(ξ₁ : F)) * hμg
    exact_mod_cast key
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * ((ξ₂ : F) + aux_sym_4775 * ξ₁) = (g : F) * cc := by
      rw [h_step_10016, ha, ha']
      linear_combination (-((ξ₂ : F) + aux_sym_4775 * ξ₁)) * hμg
    exact_mod_cast key
  · rw [Int.cast_natCast, ← hst]
    ring

end aux_sym_4781.AuxNs4098
