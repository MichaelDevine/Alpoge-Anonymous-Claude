import Proofs.NumberField.NumberFieldMod27
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix43
import Proofs.NumberField.NumberFieldFinrankIdealLe8
import Proofs.Scheme.SchemeIntermediateFieldNumberField29

namespace aux_sym_5167.AuxNs2369
open Module NumberField Height

theorem aux_exists_lem_579 {g n : ℕ} (h : ∀ s, g + n ≤ s → ∃ B, finrankDef_22 g n s (1 / (s + 1)) B) (d : ℕ) (ε : ℝ)
    (hε : ε > 0) : ∃ B, finrankDef_22 g n d ε B := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨B, hB⟩ := h (k + g + n + d) (by omega)
  refine ⟨B, fun F E _ _ _ _ _ P σ S deg gen good m hm t s a s' a' h₁ h₂ h₃ h₄ =>
    (hB F E P σ S (by omega) gen good m hm t s a s' a' h₁ h₂ h₃ h₄).trans
      (mul_le_mul_of_nonneg_left (aux_lem_1077 S ?_ le_rfl) (by positivity))⟩
  refine add_le_add_right (le_trans ?_ hk.le) _
  gcongr
  omega

theorem AuxNs68.irreducible {A : ℕ → ℕ} (h : AuxNs68 A) {g : ℕ} (two : 2 ≤ g) : numberFieldMvpolyFinrankDef_6 g := fun d => by
  refine ⟨8 * g - 8, d * ∑ e ∈ Finset.range (d + 1), (A (g + e) : ℝ), fun F _ _ C S deg gen good => ?_⟩
  obtain ⟨z, G, top, aux_sym_4779, zero, le, small⟩ := gen ▸ h F C S (gen ▸ two) good
  refine ⟨z, G, ⟨top, aux_sym_4779.ne_zero, zero, le⟩, aux_sym_4779, le_trans ?_ (aux_lem_1077 S (a := finrank ℚ F * A (g + finrank ℚ F))
    (B := finrank ℚ F * A (g + finrank ℚ F)) ?_ ?_)⟩
  · have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
    have : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    simp only [aux_sym_4157.ht, ← Finset.sum_div, aux_sym_3096.conductorSize_2] at small
    rw [div_le_iff₀ (by positivity)] at small
    refine small.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (div_le_self this one)) le_rfl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_)
    unfold bound
    ring
  all_goals
    gcongr
    exact Finset.single_le_sum (f := fun e => (A (g + e) : ℝ)) (fun _ _ => by positivity) (by simp; omega)

theorem aux_le_lem_6651 {x e a b y : ℝ} (he : 0 < e) (hb : 0 ≤ b) (hy : 1 ≤ y) (h : x / e ≤ a * y + b) :
    x ≤ e * (a + b) * y := by
  rw [div_le_iff₀ he] at h
  nlinarith [mul_nonneg he.le (mul_nonneg hb (sub_nonneg.2 hy))]

theorem of_number_field_mvpoly_lem_13 (p : auxDef_12600) {a b : ℕ → ℕ → ℝ} (pos : ∀ n e, 0 ≤ a n e ∧ 0 ≤ b n e) (h : ∀ (d δ : ℕ) (K : Type)
    [Field K] [NumberField K] (i : K →+* AuxNs5932.aux_sym_4014) (G : MvPolynomial (Fin 2) K) (H : ℝ), finrank ℚ K = d →
    G.totalDegree ≤ δ → AuxNs5932.auxDef_9401 (G.map i) → (∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K,
    MvPolynomial.eval P G = 0 → ∀ j, aux_sym_4157.ht (P j) ≤ a δ d * (1 + H + Real.log |(discr K : ℝ)|) + b δ d) :
    auxDef_9408 := fun d n => by
  refine ⟨∑ e ∈ Finset.range (d + 1), e * (a n e + b n e), fun E _ _ i G C z P deg two aux_sym_3472 aux_sym_4779 tr zero j => ?_⟩
  have one : (1 : ℝ) ≤ finrank ℚ E := by exact_mod_cast finrank_pos
  have D : 0 ≤ Real.log |(discr E : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero E))
  have H : 0 ≤ numberFieldMvpolyCoeffDef G := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have e : ![z 0, z 1] = z := by ext k; fin_cases k <;> rfl
  have top := aux_sym_3472.1
  rw [← e, Matrix.range_cons_cons_empty] at top
  have le : G.totalDegree ≤ n := by
    simpa only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ i.injective] using aux_sym_3472.2.2.2
  have := h _ n E i G (numberFieldMvpolyCoeffDef G) rfl le ((p _).2 ⟨aux_sym_4779, C, _, _, tr, top, e.symm ▸ aux_sym_3472.2.2.1, two⟩)
    (fun m => (div_le_self (zero_le_logHeight₁ _) one).trans (by
      by_cases hm : m ∈ G.support
      · exact Finset.single_le_sum (f := fun m => logHeight₁ (G.coeff m)) (fun _ _ => zero_le_logHeight₁ _) hm
      · simpa [MvPolynomial.notMem_support_iff.1 hm] using H)) P zero j
  refine (aux_le_lem_6651 (by positivity) (pos _ _).2 (by linarith) this).trans (mul_le_mul ?_ (by linarith)
    (by linarith) (Finset.sum_nonneg fun k _ => mul_nonneg k.cast_nonneg (add_nonneg (pos n k).1 (pos n k).2)))
  exact Finset.single_le_sum (f := fun k : ℕ => k * (a n k + b n k))
    (fun k _ => mul_nonneg k.cast_nonneg (add_nonneg (pos n k).1 (pos n k).2)) (by simp; omega)

theorem aux_lem_13591 (w : auxDef_14200) (aux_sym_2006 : auxDef_9334) (lines : auxDef_13746) (h_step_40292 : auxDef_8771)
    (aux_sym_6569 : AuxNs2203) (h : AuxNs1028) {A : ℕ → ℕ} (s : AuxNs68 A) (p : auxDef_12600) (g n : ℕ)
    (aux_sym_10445 : 2 < 2 * g + n) : auxDef_8303 g n := by
  have le (s : ℕ) : (1 + 1 / (s + 1) : ℝ) ≤ 1 + 1 :=
    add_le_add_right (div_le_one_of_le₀ (by simp) (by positivity)) _
  obtain rfl | pos := g.eq_zero_or_pos
  · obtain ⟨a, b⟩ := lines n (by omega)
    exact w 0 n (aux_exists_lem_579 fun s hs => ⟨_, a s _ _ ((h s).1 n (by omega))⟩) (b fun d =>
      ⟨_, fun F E _ _ _ _ _ P u f α S deg a b c => ((h (n + d)).1 n (by omega) F E P u f α S (by omega) a b c).trans
        (aux_lem_1077 S ((le _).trans_eq one_add_one_eq_two) le_rfl)⟩)
  refine w g n (aux_exists_lem_579 fun s hs => ⟨_, aux_sym_2006 g n s _ _ pos (((h s).2 g pos).2 n hs).1⟩) ?_
  obtain rfl | two : g = 1 ∨ 2 ≤ g := by omega
  · refine h_step_40292 n fun d => ⟨aux_sym_7962.nestedBound_2 23 (1 + n + d), fun F _ _ P j I S deg a b c e f => ?_⟩
    obtain ⟨E, _, _, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
      (((h (1 + n + d)).2 1 pos).2 n (by omega)).1 F P j I S (by omega) a b c e f
    exact ⟨E, _, _, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅,
      h₆.trans (mul_le_mul_of_nonneg_left (aux_lem_1077 S (le _) le_rfl) (Nat.cast_nonneg _))⟩
  · exact aux_sym_6569 g n two (s.irreducible two) (of_number_field_mvpoly_lem_13 p (fun _ _ => ⟨by positivity, by positivity⟩)
      AuxNs1710.aux_sym_3472)

def auxDef_1869 : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → finrankDef_22 0 n s (1 / (s + 1)) (aux_sym_7962.nestedBound_2 24 s + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → finrankDef_22 g n s (1 / (s + 1)) (aux_sym_7962.nestedBound_2 23 s + 4 * s)

theorem aux_lem_22908 (aux_sym_2006 : auxDef_9334) (lines : auxDef_13746) (h : AuxNs1028) : auxDef_1869 := fun s n =>
  ⟨fun two le => (lines n two).1 s _ _ ((h s).1 n le), fun g pos le => aux_sym_2006 g n s _ _ pos (((h s).2 g pos).2 n le).1⟩

end aux_sym_5167.AuxNs2369
