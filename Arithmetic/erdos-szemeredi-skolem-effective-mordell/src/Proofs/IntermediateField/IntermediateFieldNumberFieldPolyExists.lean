module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq14
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceMem4

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} (C : AuxNs3311 la X e) {f : auxDef_13761 s.σ.g → X.K}

theorem exists_of_norm_sum_lem_2 (hT : AuxStruct81) {Q : ℝ} {lam : auxDef_13761 s.σ.g → ℝ}
    (hf : ∀ k : AuxNs175 s.σ.g, AuxStruct253 (X.aux_sym_4787 k.1) ((C.aux_sym_2690 hT).aux_decl_422 (X.aux_sym_4787 k.1) k.1)
      ((C.aux_sym_2690 hT).norm s.aux_sym_4591 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hN : ∀ u ∈ (C.aux_sym_2690 hT).aux_decl_422 (X.aux_sym_4787 4) 4, ∃ c : Fin (auxDef_6044 s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∈ X.S) {r : X.F} (hr0 : r ≠ 0) (hr : l.valuation X.F r < 1) :
    ∃ t : aux_sym_6423 s, ∀ (A : ℕ) (aux_sym_8689 : auxDef_13761 s.σ.g → X.F) (aux_sym_4614 : X.F) pivot,
      C.AuxNs868 f t (t.aux_sym_226 A aux_sym_8689 aux_sym_4614) ((s.σ.auxDef_1669 * s.β.d).factorial * (N₀ : X.F) ^ (s.σ.auxDef_1669 * s.β.d) *
        r ^ (s.σ.auxDef_1669 * s.β.d - 1)) pivot l := by
  classical
  have h_step_47110 : ∀ i, f i ∈ X.aux_sym_4787 i.1.1 := fun i => AuxNs6782.aux_mem_lem_1398 ((hf i.1).mem i.2)
  have hat : (C.aux_sym_2690 hT).fld_2796 l = auxDef_6876 (C.placeDef_8 l) := by
    simp [AuxNs3311.aux_sym_2690, hl]
  have hb := hf (AuxNs175.aux_decl_324 s.σ.g s.σ.two_le)
  obtain ⟨c, γ, i, M, hc, hM, aux_sym_6589⟩ := AuxNs6782.matrix_sum_le_of_submodule_lem (C.aux_lem_24653 hT 4) hb.linearIndependent
    hb.span_eq hb.mem hN₀ hN hr0 hr
  obtain ⟨t, hinf, h_step_52168, h_step_42306, h_step_39849, hidx, h_step_41390⟩ := aux_sym_6423.prod_eq_of_sum_lem (s := s) false false
    (L := auxDef_6876 (C.placeDef_8 l)) (c := c) (fun e => hat ▸ (hc e).1) (γ := γ) (fun e => (hc e).2.1)
    (i := i) fun e => (hc e).2.2.trans s.aux_le_lem_1918.1
  refine ⟨t, fun A aux_sym_8689 aux_sym_4614 pivot => ?_⟩
  have aux_sym_9897 : ∀ a, t.aux_sym_226 A aux_sym_8689 aux_sym_4614 (s.auxDef_2542 a) = 1 := fun a => by simp [aux_sym_6423.aux_sym_226, hinf]
  refine ⟨hinf, fun η hη c' => ?_, ?_⟩
  · rw [h_step_42306] at hη
    rcases c' with i' | _ | _
    · simp only [aux_sym_6423.aux_sym_226, hinf, Bool.false_eq_true, ↓reduceIte, one_smul]
      exact (AuxNs6782.aux_iff_lem_59.1 ((hf i'.1).mem i'.2) l).2 η (hat ▸ hη)
    · simp only [aux_sym_6423.aux_sym_226, h_step_52168, Bool.false_eq_true, ↓reduceIte, zero_smul]
      exact zero_mem _
    · simp only [aux_sym_6423.aux_sym_226, one_smul]
      exact C.aux_mem_lem_1046 hη
  obtain ⟨N, hN1, hNM⟩ := C.eq_of_matrix_coeff_lem h_step_47110 t (sc := t.aux_sym_226 A aux_sym_8689 aux_sym_4614) (fun a => by rw [aux_sym_9897]; exact one_ne_zero) (M := M) (by
    have h_step_47478 : (Matrix.of fun e a => ((C.aux_sym_288 (t.line e)).polyTraceDef
        ((C.aux_sym_288 (t.line e)).triv 4 (f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩) *
          ∏ c, (t.aux_sym_226 A aux_sym_8689 aux_sym_4614 c • C.aux_decl_524 f (t.line e) c) ^ (t.aux_sym_10904 e c : ℕ))).coeff (t.index e)) =
        Matrix.of fun e a => ((C.aux_sym_2690 hT).frame (c e)).auxDef_6991 4 (fun a => f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩)
          (γ e) (i e) (f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩) := by
      ext e a
      simp only [Matrix.of_apply]
      rw [h_step_41390 X.K (fun c => t.aux_sym_226 A aux_sym_8689 aux_sym_4614 c • C.aux_decl_524 f (t.line e) c) e]
      simp only [aux_sym_9897, one_smul, hidx, h_step_39849, Frame.auxDef_6991]
      rfl
    rw [h_step_47478]
    exact hM)
  refine ⟨N, hN1, fun j => ?_⟩
  have h := hNM pivot j
  rw [aux_sym_9897, one_mul] at h
  rw [aux_sym_9897, mul_one, h]
  exact aux_sym_6589 pivot j

private theorem aux_sym_5099 (l : HeightOneSpectrum (𝓞 X.F)) (n : ℕ) : l.valuation X.F (n : X.F) ≤ 1 := by
  simpa using l.valuation_le_one (n : 𝓞 X.F)

private theorem AuxNs868.aux_lem_454 {t : aux_sym_6423 s} {sc : auxDef_12251 s.σ.g → X.F} {z w : X.F}
    {pivot : Fin (auxDef_6044 s.σ.g 4)} {l : HeightOneSpectrum (𝓞 X.F)} (h : C.AuxNs868 f t sc z pivot l)
    (hw : l.valuation X.F w ≤ 1) : C.AuxNs868 f t sc (w * z) pivot l := by
  obtain ⟨N, hN, aux_sym_6589⟩ := h.inverse
  exact ⟨h.finite, h.mem, N, hN, fun j => by
    rw [mul_assoc w z, mul_assoc w, map_mul]
    exact mul_le_one' hw (aux_sym_6589 j)⟩

private theorem exists_of_norm_sum_lem_3 {J : ℝ} (he : X.AuxNs63 J e) (hT : AuxStruct81) {Q : ℝ}
    {lam : auxDef_13761 s.σ.g → ℝ}
    (hf : ∀ k : AuxNs175 s.σ.g, AuxStruct253 (X.aux_sym_4787 k.1) ((C.aux_sym_2690 hT).aux_decl_422 (X.aux_sym_4787 k.1) k.1)
      ((C.aux_sym_2690 hT).norm s.aux_sym_4591 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hN : ∀ u ∈ (C.aux_sym_2690 hT).aux_decl_422 (X.aux_sym_4787 4) 4, ∃ c : Fin (auxDef_6044 s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) :
    ∃ t : aux_sym_6423 s, ∀ (A : ℕ) (aux_sym_8689 : auxDef_13761 s.σ.g → X.F) (aux_sym_4614 : X.F) pivot,
      C.AuxNs868 f t (t.aux_sym_226 A aux_sym_8689 aux_sym_4614) (N₀ : X.F) pivot l := by
  classical
  set c₀ : s.auxDef_1933 := .inl (C.pair l).1 with hc₀
  have hat : (C.aux_sym_2690 hT).fld_2796 l = {c₀} := by simp [AuxNs3311.aux_sym_2690, hl, c₀]
  have hW := C.aux_sym_2840 he hl
  have hb := hf (AuxNs175.aux_decl_324 s.σ.g s.σ.two_le)
  obtain ⟨j, i, M, hji, hM, aux_sym_6589⟩ := AuxNs6782.matrix_coeff_le_of_poly_lem (C.aux_lem_24653 hT 4) hb.linearIndependent
    hb.span_eq hb.mem hN₀ hN hat hW (C.aux_lem_18278 c₀)
  obtain ⟨t, hinf, h_step_52168, h_step_42306, h_step_39849, hidx, h_step_41390⟩ := aux_sym_6423.aux_sym_7249 (s := s) false true
    (L := {c₀}) (c := fun _ => c₀) (fun _ => rfl) (γ := j) (fun e => (hji e).1.trans_le (C.aux_le_lem_10172 c₀))
    (i := i) fun e => (hji e).2.trans s.aux_le_lem_1918.2.1
  refine ⟨t, fun A aux_sym_8689 aux_sym_4614 pivot => ?_⟩
  have aux_sym_9897 : ∀ c, t.aux_sym_226 A aux_sym_8689 aux_sym_4614 c = 1 := by
    rintro (c | _ | _) <;> simp [aux_sym_6423.aux_sym_226, hinf, h_step_52168]
  have h_step_47110 : ∀ i, f i ∈ X.aux_sym_4787 i.1.1 := fun i => AuxNs6782.aux_mem_lem_1398 ((hf i.1).mem i.2)
  refine ⟨hinf, fun η hη c' => ?_, ?_⟩
  · rw [h_step_42306, Set.mem_singleton_iff] at hη
    subst hη
    rw [aux_sym_9897, one_smul]
    rcases c' with i' | _ | _
    · exact (AuxNs6782.aux_iff_lem_59.1 ((hf i'.1).mem i'.2) l).2 _ (by rw [hat]; rfl)
    · exact hW.aux_mem_lem_2516
    · exact C.aux_mem_lem_779 he hl (l := l)
  obtain ⟨N, hN1, hNM⟩ := C.eq_of_matrix_coeff_lem h_step_47110 t (sc := t.aux_sym_226 A aux_sym_8689 aux_sym_4614)
    (fun a => by rw [aux_sym_9897]; exact one_ne_zero) (M := M) (by
    have h_step_47478 : (Matrix.of fun e a => ((C.aux_sym_288 (t.line e)).polyTraceDef
        ((C.aux_sym_288 (t.line e)).triv 4 (f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩) *
          ∏ c, (t.aux_sym_226 A aux_sym_8689 aux_sym_4614 c • C.aux_decl_524 f (t.line e) c) ^ (t.aux_sym_10904 e c : ℕ))).coeff (t.index e)) =
        Matrix.of fun e a => (((C.aux_sym_2690 hT).frame c₀).polyTraceDef (((C.aux_sym_2690 hT).frame c₀).triv 4
          (f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩) * C.aux_sym_2797 (C.pair l).1 ^ j e)).coeff (i e) := by
      ext e a
      simp only [Matrix.of_apply]
      rw [h_step_41390 X.K (fun c => t.aux_sym_226 A aux_sym_8689 aux_sym_4614 c • C.aux_decl_524 f (t.line e) c) e]
      simp only [aux_sym_9897, one_smul, hidx, h_step_39849]
      rfl
    rw [h_step_47478]
    exact hM)
  refine ⟨N, hN1, fun j => ?_⟩
  have h := hNM pivot j
  rw [aux_sym_9897, one_mul] at h
  rw [aux_sym_9897, mul_one, h]
  exact aux_sym_6589 pivot j

theorem exists_of_norm_sum_lem {J : ℝ} (he : X.AuxNs63 J e) (hT : AuxStruct81) {Q : ℝ} {lam : auxDef_13761 s.σ.g → ℝ}
    (hf : ∀ k : AuxNs175 s.σ.g, AuxStruct253 (X.aux_sym_4787 k.1) ((C.aux_sym_2690 hT).aux_decl_422 (X.aux_sym_4787 k.1) k.1)
      ((C.aux_sym_2690 hT).norm s.aux_sym_4591 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ}
    (hN : ∀ u ∈ (C.aux_sym_2690 hT).aux_decl_422 (X.aux_sym_4787 4) 4, ∃ c : Fin (auxDef_6044 s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) (n : ℕ) :
    ∃ t : aux_sym_6423 s, ∀ (A : ℕ) (aux_sym_8689 : auxDef_13761 s.σ.g → X.F) (aux_sym_4614 : X.F) pivot,
      C.AuxNs868 f t (t.aux_sym_226 A aux_sym_8689 aux_sym_4614) ((n * N₀ : ℕ) : X.F) pivot l := by
  by_cases hN₀ : N₀ = 0
  · obtain ⟨N', h_step_38428, -, hN'⟩ := (hf (AuxNs175.aux_decl_324 s.σ.g s.σ.two_le)).index
    obtain ⟨t, ht⟩ := C.exists_of_norm_sum_lem_3 he hT hf h_step_38428.ne' hN' hl
    refine ⟨t, fun A aux_sym_8689 aux_sym_4614 pivot => ?_⟩
    convert (ht A aux_sym_8689 aux_sym_4614 pivot).aux_lem_454 C (w := 0) (by simp) using 1
    simp [hN₀]
  · obtain ⟨t, ht⟩ := C.exists_of_norm_sum_lem_3 he hT hf hN₀ hN hl
    refine ⟨t, fun A aux_sym_8689 aux_sym_4614 pivot => ?_⟩
    convert (ht A aux_sym_8689 aux_sym_4614 pivot).aux_lem_454 C (aux_sym_5099 l n) using 1
    push_cast
    rfl

private theorem aux_le_lem_2738 (s : AuxNs1294) : 1 ≤ s.σ.auxDef_1669 * s.β.d := by
  have h := s.σ.two_le
  have : 0 < s.σ.auxDef_1669 := by unfold AuxNs38.auxDef_1669; omega
  exact Nat.mul_pos this s.β.d_pos

private theorem ideal_log_le_lem_14 (X : aux_sym_2482 s.σ.g d) :
    Real.log (∏ l ∈ X.S, Ideal.absNorm l.asIdeal : ℕ) ≤ d * X.size := by
  have aux_sym_8036 : ∀ l ∈ X.S, (Ideal.absNorm l.asIdeal : ℝ) ≠ 0 := fun l _ => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot
  have h_step_5468 : 0 ≤ Real.log |(discr X.F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr X.F| := Int.one_le_abs (discr_ne_zero X.F)
    exact_mod_cast h
  have hd : (0 : ℝ) < d := by
    rw [← X.finrank_eq]
    exact_mod_cast Module.finrank_pos
  rw [Nat.cast_prod, Real.log_prod aux_sym_8036]
  simp only [aux_sym_2482.size, conductorSize_2, X.finrank_eq]
  rw [mul_add, mul_add, mul_div_cancel₀ _ hd.ne']
  nlinarith

theorem log_le_of_norm_lem {J : ℝ} (he : X.AuxNs63 J e) (hT : AuxStruct81) {Q : ℝ} {lam : auxDef_13761 s.σ.g → ℝ}
    (hf : ∀ k : AuxNs175 s.σ.g, AuxStruct253 (X.aux_sym_4787 k.1) ((C.aux_sym_2690 hT).aux_decl_422 (X.aux_sym_4787 k.1) k.1)
      ((C.aux_sym_2690 hT).norm s.aux_sym_4591 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩) :
    ∃ U : ℕ, 0 < U ∧ Real.log U ≤ Real.log (s.σ.auxDef_1669 * s.β.d).factorial +
        (s.σ.auxDef_1669 * s.β.d : ℕ) * (Real.log Q + d * X.size) ∧
      ∀ l, ∃ t : aux_sym_6423 s, ∀ (A : ℕ) (aux_sym_8689 : auxDef_13761 s.σ.g → X.F) (aux_sym_4614 : X.F) pivot,
        C.AuxNs868 f t (t.aux_sym_226 A aux_sym_8689 aux_sym_4614) U pivot l := by
  classical
  have hb := hf (AuxNs175.aux_decl_324 s.σ.g s.σ.two_le)
  obtain ⟨N₀, hN₀, h_step_5103, hN⟩ := hb.index
  obtain ⟨m, hm⟩ : ∃ m, s.σ.auxDef_1669 * s.β.d = m + 1 := ⟨_, (Nat.sub_add_cancel (aux_le_lem_2738 s)).symm⟩
  set r : ℕ := ∏ l ∈ X.S, Ideal.absNorm l.asIdeal with hr
  have hr0 : 0 < r := Finset.prod_pos fun l _ => Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot)
  refine ⟨(s.σ.auxDef_1669 * s.β.d).factorial * N₀ ^ (s.σ.auxDef_1669 * s.β.d) * r ^ (s.σ.auxDef_1669 * s.β.d - 1),
    by positivity, ?_, fun l => ?_⟩
  · have h_step_33088 : Real.log N₀ ≤ Real.log Q := Real.log_le_log (by exact_mod_cast hN₀) h_step_5103
    have h_step_37280 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
    have h_step_23593 : Real.log r ≤ d * X.size := ideal_log_le_lem_14 X
    rw [hm, Nat.add_sub_cancel]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  by_cases hl : l ∈ X.S
  · have h_step_32379 : (r : 𝓞 X.F) ∈ l.asIdeal := by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun l => Ideal.absNorm l.asIdeal) hl
      rw [hr, hk, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have hrv : l.valuation X.F (r : X.F) < 1 := by
      simpa using (l.valuation_lt_one_iff_mem (r : 𝓞 X.F)).2 h_step_32379
    obtain ⟨t, ht⟩ := C.exists_of_norm_sum_lem_2 hT hf hN₀.ne' hN hl (Nat.cast_ne_zero.2 hr0.ne') hrv
    refine ⟨t, fun A aux_sym_8689 aux_sym_4614 pivot => ?_⟩
    convert ht A aux_sym_8689 aux_sym_4614 pivot using 1
    push_cast
    rfl
  · obtain ⟨t, ht⟩ := C.exists_of_norm_sum_lem he hT hf hN hl
      ((s.σ.auxDef_1669 * s.β.d).factorial * N₀ ^ m * r ^ m)
    refine ⟨t, fun A aux_sym_8689 aux_sym_4614 pivot => ?_⟩
    convert ht A aux_sym_8689 aux_sym_4614 pivot using 2
    rw [hm, Nat.add_sub_cancel, pow_succ]
    ring

end AuxNs3311

end aux_sym_5167.aux_sym_3096
