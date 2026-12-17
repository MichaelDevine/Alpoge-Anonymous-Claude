import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.NumberField.NumberFieldPlaceFinrankNeZero3
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq12
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402.AuxNs1758
open Module AuxNs6291 NumberField AuxNs5946 AuxNs9 IsDedekindDomain aux_sym_7037
open scoped Classical

theorem aux_sym_352 (pl : AuxNs1230) (h_step_39148 : aux_sym_3661.Base) (h_step_14043 : aux_sym_3661.AuxNs447) (hF : numberFieldDef_165)
    (hSP : numberFieldMvpolyFinrankDef_83) (hM : AuxNs1238) (hS : logDef_86) (hL : placeLogDef) (hD : finrankDef_68) : AuxNs6225.AuxNs1758 := by
  obtain ⟨cn, aux_sym_741, aux_sym_5630, ta, hSP⟩ := hSP
  obtain ⟨cN, c₀, cm, aux_sym_10779, t₀, tm, hM⟩ := hM
  obtain ⟨cs, aux_sym_7758, hS⟩ := hS
  obtain ⟨cd, aux_sym_7125, hD⟩ := hD
  obtain ⟨ce, aux_sym_7413, aux_sym_2758⟩ : ∃ c : ℕ × ℕ × AuxNs4607 → AuxNs4607, AuxNs5212 c ∧ ∀ p, c p = aux_decl_401 (p.2.2.val /
      ((2 * p.1 + 2) * ((|c₀ (p.1, cn (p.1, p.2.1))| + 1) * (|aux_sym_741 (p.1, p.2.1)| + 1)))) :=
    ⟨_, AuxNs5212.aux_lem_29364 (by fun_prop) (by fun_prop) fun p => one_le_mul_of_one_le_of_one_le
      (by linarith [p.1.cast_nonneg (α := ℝ)]) (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))), fun _ => rfl⟩
  obtain ⟨cl, aux_sym_4070, el⟩ : ∃ c : ℕ × ℕ × AuxNs4607 → ℝ, AuxNs5212 c ∧ ∀ p, c p = Real.log (cs (p.1, cN (p.1, cn (p.1, p.2.1)))) :=
    ⟨_, AuxNs5212.log_lem_52 (by fun_prop), fun _ => rfl⟩
  refine ⟨fun p => p.2.2.val * (1 + p.2.1) + (8 * p.1 + 2) * (p.2.1 * (|cm (p.1, cn (p.1, p.2.1), ce p)| +
    |cd (cN (p.1, cn (p.1, p.2.1)), 33 * cN (p.1, cn (p.1, p.2.1)) ^ 2, 1, p.1, ce p)| +
    |cd (cN (p.1, cn (p.1, p.2.1)), 33 * cN (p.1, cn (p.1, p.2.1)) ^ 2, 2, p.1, ce p)| + cl p)), by fun_prop,
    fun g d ε hg hε => ?_⟩
  obtain ⟨n, h_step_7104, en, aux_sym_10896, aux_sym_2720⟩ := hSP g d hg
  obtain ⟨N₀, A₀, aux_sym_2971, e₀, hm⟩ := hM g n hg
  obtain ⟨M, aux_sym_8077, aux_sym_7333, hs⟩ := hS g N₀
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (|A₀| + 1) * (|h_step_7104| + 1) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨η, eη, hη, h_step_29796⟩ : ∃ η : ℝ, η = ε / ((2 * g + 2) * c) ∧ 0 < η ∧ (2 * g + 2) * (η * c) = ε :=
    ⟨_, rfl, by positivity, by field_simp⟩
  obtain ⟨A, eA, hm⟩ := hm η hη
  have hN := Nat.le_self_pow two_ne_zero N₀
  obtain ⟨A₁, e₁, h₁⟩ := hD N₀ (33 * N₀ ^ 2) 1 g η hη (by omega) one_pos hg
  obtain ⟨A₂, e₂, h₂⟩ := hD N₀ (33 * N₀ ^ 2) 2 g η hη (by omega) two_pos hg
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have aux_sym_2908 := Real.log_natCast_nonneg M
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = d * (|A| + |A₁| + |A₂| + Real.log M) := ⟨_, rfl⟩
  refine ⟨ε * (1 + d) + (8 * g + 2) * B, by simp only [hB, aux_sym_2758, el, eA, e₁, e₂, aux_sym_8077, eη, hc, aux_sym_2971, e₀, en, aux_sym_10896],
    fun F _ _ C S N hd hgen h_step_52168 hNe => ?_⟩
  clear aux_sym_2758 el eA e₁ e₂ aux_sym_8077 eη aux_sym_2971 e₀ en aux_sym_10896
  obtain ⟨z, G, aux_sym_7039, h_step_43670⟩ := aux_sym_2720 F C S hd hgen h_step_52168
  obtain ⟨K, _, _, _, _, j, P, h_step_54397, h_step_38034, hH, h_step_8519, aux_sym_8683⟩ := h_step_39148 F C n z G aux_sym_7039
  have hg' : aux_sym_2928 aux_sym_7787 K = g := h_step_38034.trans hgen
  obtain ⟨X, s, b, V₁, V₂, Z, h_step_52623, hb, v1, v2, aux_sym_8119, hlo⟩ := hm F K P hg'
  obtain ⟨a1, -⟩ := h₁ F K C j h_step_54397 n P X s b V₁ hg' aux_sym_8683 h_step_52623 v1
  obtain ⟨-, a2⟩ := h₂ F K C j h_step_54397 n P X s b V₂ hg' aux_sym_8683 h_step_52623 v2
  have e1 : aux_sym_327 C 1 ≤ _ := csInf_le (hF F C 1 (hgen ▸ hg) one_pos).2 a1
  have e2 : _ ≤ aux_sym_327 C 2 := le_csInf (hF F C 2 (hgen ▸ hg) two_pos).1 fun h hh => sub_le_iff_le_add.2 (a2 h hh)
  have h_step_23571 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_47789 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_14704 : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD0 := aux_sym_3661.log_le_lem_395 F
  have aux_sym_3759 : 0 ≤ N := by linarith
  have hQ : finrank ℚ F * P.H ≤ |h_step_7104| * (N + 1) := by
    unfold AuxNs2369.bound at h_step_43670
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h_step_7104) h_step_14704
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self h_step_7104) hD0
    have h3 := le_abs_self h_step_7104
    rw [hNe]
    linarith
  have p0 := abs_nonneg A₀
  have p1 := abs_nonneg h_step_7104
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have aux_sym_1323 : finrank ℚ F * P.H ≤ c * (N + 1 + d) :=
    hQ.trans (mul_le_mul (by rw [hc]; nlinarith [mul_nonneg p0 p1]) (by linarith) (by linarith) c0.le)
  have aux_sym_1492 : finrank ℚ F * ht b ≤ c * (N + 1 + d) := by
    have h1 := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) h_step_23571.le
    have h2 := mul_le_mul_of_nonneg_left hQ p0
    have h3 := mul_le_mul_of_nonneg_left h_step_47789 p0
    have h4 := mul_nonneg p0 aux_sym_3759
    have h5 := mul_nonneg p1 aux_sym_3759
    have aux_sym_10106 := mul_nonneg p1 d0
    have h7 := mul_nonneg p0 aux_sym_10106
    rw [hc]
    linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = η * (c * (N + 1 + d)) := ⟨_, rfl⟩
  have aux_sym_5737 : 0 ≤ W := by rw [hW]; positivity
  have h_step_20971 : (2 * g + 2) * W = ε * N + ε * (1 + d) := by rw [hW, ← h_step_29796]; ring
  have aux_sym_4257 := hW ▸ mul_le_mul_of_nonneg_left aux_sym_1323 hη.le
  have aux_sym_9620 := hW ▸ mul_le_mul_of_nonneg_left aux_sym_1492 hη.le
  have aux_sym_2745 : ∀ x y : ℝ, x ≤ y → 0 ≤ y → y ≤ |A| + |A₁| + |A₂| + Real.log M → finrank ℚ F * x ≤ B := fun x y h h' h'' =>
    hB ▸ (mul_le_mul_of_nonneg_left h h_step_23571.le).trans (mul_le_mul h_step_47789 h'' h' d0)
  have aux_sym_6612 := abs_nonneg A
  have r1 := abs_nonneg A₁
  have r2 := abs_nonneg A₂
  have aux_sym_5270 := aux_sym_2745 _ _ (le_abs_self A) aux_sym_6612 (by linarith)
  have aux_sym_5336 := aux_sym_2745 _ _ (le_abs_self A₁) r1 (by linarith)
  have aux_sym_5555 := aux_sym_2745 _ _ (le_abs_self A₂) r2 (by linarith)
  have aux_sym_3657 := aux_sym_2745 _ _ le_rfl aux_sym_2908 (by linarith)
  have aux_sym_9577 : 0 ≤ B := (mul_nonneg h_step_23571.le aux_sym_2908).trans aux_sym_3657
  have aux_sym_3724 : finrank ℚ F * (V₂ - V₁) ≤ aux_sym_327 C 2 - aux_sym_327 C 1 + (W + 2 * B) := by linarith
  have aux_sym_3884 := mul_nonneg (show (0 : ℝ) ≤ g by linarith) aux_sym_5737
  have aux_sym_9892 := mul_nonneg (show (0 : ℝ) ≤ g by linarith) aux_sym_9577
  refine ⟨fun E _ _ _ C' p S' m hp hS' => ?_, ?_⟩
  swap
  · have h1 := mul_le_mul_of_nonneg_left aux_sym_8119 h_step_23571.le
    have h2 := mul_le_mul_of_nonneg_left aux_sym_3724 (show (0 : ℝ) ≤ g by linarith)
    have h3 := mul_le_mul_of_nonneg_left (show aux_sym_327 C 1 ≤ finrank ℚ F * V₁ + B by linarith)
      (show (0 : ℝ) ≤ 4 * (g - 1) by linarith)
    linarith
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] aux_sym_7787 := IsAlgClosed.lift
  let _ : Algebra E aux_sym_7787 := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', h_step_36683, h_step_32952⟩ := h_step_14043 F K C j h_step_54397 n P aux_sym_8683 E C' p hcomp hp
  have hx : X.x ∈ Set.range j' := (h_step_32952 _).1 fun γ _ => h_step_52623.rat γ fun a => γ.commutes a
  obtain ⟨E', _, _, _, hE, aux_sym_5944⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below E E' T hE
  obtain ⟨aux_sym_7730⟩ := pl.aux_sym_5528 E
  obtain ⟨R, hR, hRs⟩ := aux_sym_3661.aux_sym_7738 S' fun l => m l
  obtain ⟨S'', hS1, hS2⟩ := finrank_sum_of_place_lem pl D R aux_sym_7333
  have h1 := hlo E' T S'' _ aux_sym_5944 fun v aux_sym_6589 => by
    have hl : (D.fin v).maximalIdeal ∈ S' := by_contra fun h => hS1 v aux_sym_6589 (by rw [hR, if_neg h])
    have hq := aux_sym_7730.size (D.fin v)
    have hnm : 0 < aux_sym_225 (D.fin v) := (Real.log_pos (by exact_mod_cast (aux_sym_7730.prime _).one_lt)).trans_le (aux_sym_7730.le _)
    have h := hs F K n P X s b (T.fin v) _ h_step_52623 (hT.fin v) (hg' ▸ hL E K C' j' h_step_36683 X (D.fin v) _ (aux_sym_7730.π (D.fin v))
      (T.fin v) (hg' ▸ hg) hx ⟨hT.fin v, D.t v, one_pos.trans_le (D.pos v), D.aux_sym_5051 v⟩
      (fun h => by rw [h, map_zero] at hq; exact (Real.exp_pos _).ne hq)
      (by rw [hq]; exact Real.exp_lt_one_iff.2 (by linarith)) (aux_sym_7730.top _) (hS' _ hl))
    have e : T.fin v M = v M := by rw [← T.aux_sym_5051 v, up, map_natCast (algebraMap E' aux_sym_7787)]
    rw [D.aux_sym_5051, hq, ← Real.exp_mul, Real.log_exp, e] at h
    show AuxNs397 g (T.fin v) X b _ (D.t v * (R (D.fin v) * aux_sym_225 (D.fin v)) + Real.log (v M))
    convert h using 2
    rw [hR, if_pos hl]
    ring
  have h_step_42058 : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast Module.finrank_pos
  have hEF : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm.trans (mul_comm _ _)
  have g1 : (0 : ℝ) < g - 1 := by linarith
  have h2 : (g - 1) * (∑ l ∈ S', m l * Real.log (Ideal.absNorm l.asIdeal) - finrank ℚ E * Real.log M) ≤
      finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + η * P.H + A) := by
    refine le_of_mul_le_mul_left ?_ h_step_42058
    have h3 := mul_le_mul_of_nonneg_left hS2 g1.le
    have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
    rw [hRs] at h3
    linarith
  refine le_of_mul_le_mul_left ?_ g1
  have h3 := mul_le_mul_of_nonneg_left aux_sym_3724 (show (0 : ℝ) ≤ 2 * g + 1 by linarith)
  have h4 := mul_le_mul_of_nonneg_left aux_sym_3657 g1.le
  have h5 : 0 ≤ (g - 2) * (ε * N + (ε * (1 + d) + (8 * g + 2) * B)) := mul_nonneg (by linarith) (by positivity)
  have aux_sym_10106 : finrank ℚ F * ((2 * g + 1) * (V₂ - V₁) + η * P.H + A) + (g - 1) * (finrank ℚ F * Real.log M) ≤ (g - 1) *
      ((2 * g + 1) / (g - 1) * (aux_sym_327 C 2 - aux_sym_327 C 1) + (ε * N + (ε * (1 + d) + (8 * g + 2) * B))) := by
    rw [mul_add (g - 1 : ℝ) (_ * _), ← mul_assoc _ (_ / _), mul_div_cancel₀ _ g1.ne']
    linarith
  have h7 := mul_le_mul_of_nonneg_left aux_sym_10106 (Nat.cast_nonneg (α := ℝ) (finrank F E))
  rw [hEF] at h2
  linarith

end aux_sym_5167.AuxNs6225.AuxNs1402.AuxNs1758

namespace aux_sym_5167.aux_sym_7037
open AuxNs6225

theorem aux_sym_7927 : auxDef_3792 := fun g f l p m s d =>
  AuxNs1402.AuxNs1758.aux_sym_352 g.place (aux_sym_3661.AuxNs624 g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_2496 g.aux_sym_7349 g.aux_sym_8856 g.aux_sym_8097)
    (aux_sym_3661.AuxNs5182 g.aux_sym_6791 g.place) f p m s l d

end aux_sym_5167.aux_sym_7037
