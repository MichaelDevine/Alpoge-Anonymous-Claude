import Proofs.NumberField.NumberFieldNormFinsetExists
import Proofs.NumberField.NumberFieldNormLogLe
import Proofs.NumberField.NumberFieldFinrankLogLe6
import Proofs.General.AuxLemmas60
import Proofs.General.AlgHom7
import Proofs.Scheme.SchemeSheafSubmodule2
import Proofs.NumberField.NumberFieldNormLog
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly124

noncomputable section
namespace aux_sym_5167.AuxNs1827
open NumberField Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416

def numberFieldNormLogDef_4 {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ} (𝒜 : V.AuxStruct20 q s) (D : V.AuxNs84)
    (f : Fin (q + 1) → V.K) (l : V.AuxNs5602) (M N : ℕ+) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F) (i : Fin (q + 1)),
    P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.aux_decl_382 → (∀ j, w.norm (P.aux_sym_42 (𝒜.t i j)) ≤ w.bound M) →
      |l F P w + Real.log (w.norm (P.aux_sym_42 (f i)))| ≤ Real.log (w.bound N)

def auxDef_10491 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (q s : ℕ) (𝒜 : V.AuxStruct20 q s) (D : V.AuxNs84)
    (f : Fin (q + 1) → V.K) (l : V.AuxNs5602) (M : ℕ+), D.numberFieldNormLogDef_8 l → (∀ i, D.auxDef_9563 (𝒜.U i) (f i)) →
      ∃ N, ∀ N', numberFieldNormLogDef_4 𝒜 D f l M (N * N')

def numberFieldFinrankNormDef_7 (G : ℕ → ℕ) (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (q s : ℕ) (𝒜 : V.AuxStruct20 q s) (K D A : V.AuxNs84)
    (φ : V.K) (κ h a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.AuxNs32 g →
    K.auxDef_13528 (φ • AuxNs4790.aux_sym_245 𝒜.τ) → aux_sym_9536 g 𝒜.τ φ → (∀ i, 𝒜.aux_decl_540 g K i (κ i)) →
    D.algHomDef_115 → (∀ i, 𝒜.aux_decl_540 g D i (h i)) →
    A.auxDef_3255 m σ → m ≤ g → (∀ l, aux_sym_9536 g 𝒜.τ (σ l)) → (∀ i, 𝒜.aux_decl_540 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    P.pt ∉ K.aux_decl_382 → P.pt ∉ D.aux_decl_382 → P.pt ∉ A.aux_decl_382 →
    aux_sym_6190 (G g) (P.aux_sym_42 ∘ 𝒜.τ) ∨ aux_sym_6190 (e g j (finrank ℚ F)) (P.aux_sym_42 ∘ 𝒜.τ) ∨
    ∀ (h_step_55577 aux_sym_7133 aux_sym_966 : V.AuxNs5602) (S : Finset (aux_sym_9762 k)) (N R : ℕ+), numberFieldNormLogDef_4 𝒜 K κ h_step_55577 (aux_decl_18 (G g)) N →
      numberFieldNormLogDef_4 𝒜 D h aux_sym_7133 (aux_decl_18 (G g)) N → numberFieldNormLogDef_4 𝒜 A a aux_sym_966 (aux_decl_18 (G g)) N →
      (∀ v ∈ S, v.norm ((R : ℕ) : k) ≠ 1) →
      h_step_55577.aux_decl_136 P + aux_sym_7133.aux_decl_136 P ≤ aux_sym_7133.finrankSumDef P S + 1 / (j + 1) * aux_sym_966.aux_decl_136 P +
        err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F +
          finrank ℚ k * (8 * Real.log (N : ℕ) + 2 * Real.log (R : ℕ))

theorem aux_lem_15632 : auxDef_10491 := fun k _ _ V q s 𝒜 D f l M hl hf => by
  obtain ⟨N, hN⟩ := AuxNs973.aux_sym_8067 aux_lem_18416 (aux_lem_10340 aux_lem_18416
    (aux_lem_24193 aux_lem_18416) aux_lem_31337) 𝒜 D l f hl hf M
  refine ⟨N, fun N' F _ _ _ P w i hU hD hb => (hN F P w i hU hD hb).trans ?_⟩
  have B := (aux_lem_18416 F).2.1 w
  have pos : 0 < w.bound N := one_pos.trans_le (B N N').1
  refine Real.log_le_log pos ?_
  rw [(B N N').2.1]
  exact le_mul_of_one_le_right pos.le (B N' N).1

theorem aux_sym_7691 {α : Type} {b n aux_sym_4889 aux_sym_9992 aux_sym_5055 h_step_55577 aux_sym_7133 aux_sym_966 : α → ℝ} {B C E ε : ℝ} (q : α → Prop)
    (aux_sym_3679 : ∀ l f : α → ℝ, f.support.Finite → (∀ w, |l w - f w| ≤ b w) → |∑ᶠ w, l w - ∑ᶠ w, f w| ≤ B)
    (hn : ∀ w, 0 ≤ n w) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (aux_sym_2102 : ∀ T : Finset α, (∀ w ∈ T, ¬ q w) → ∑ w ∈ T, n w ≤ C)
    (hK : aux_sym_4889.support.Finite ∧ ∀ w, |h_step_55577 w - aux_sym_4889 w| ≤ b w) (hD : aux_sym_9992.support.Finite ∧ ∀ w, |aux_sym_7133 w - aux_sym_9992 w| ≤ b w)
    (hA : aux_sym_5055.support.Finite ∧ ∀ w, |aux_sym_966 w - aux_sym_5055 w| ≤ b w)
    (H : ∀ T : Finset α, ∑ᶠ w, aux_sym_4889 w + ∑ᶠ w, aux_sym_9992 w ≤
      (∑ᶠ (w : α) (_ : w ∉ T), min (aux_sym_9992 w) (n w)) + ∑ w ∈ T, n w + ε * ∑ᶠ w, aux_sym_5055 w + E) :
    ∑ᶠ w, h_step_55577 w + ∑ᶠ w, aux_sym_7133 w ≤ (∑ᶠ (w : α) (_ : q w), min (aux_sym_7133 w) (n w)) + ε * ∑ᶠ w, aux_sym_966 w + E + (4 * B + C) := by
  classical
  have main := H (hD.1.toFinset.filter fun w => ¬ q w)
  have aux_sym_1626 : (∑ᶠ (w : α) (_ : w ∉ hD.1.toFinset.filter fun w => ¬ q w), min (aux_sym_9992 w) (n w)) =
      ∑ᶠ (w : α) (_ : q w), min (aux_sym_9992 w) (n w) := finsum_congr fun w => by
    by_cases zero : aux_sym_9992 w = 0
    · simp [zero, min_eq_left (hn w)]
    · simp [zero]
  have count := aux_sym_3679 (fun w => ∑ᶠ _ : q w, min (aux_sym_7133 w) (n w)) (fun w => ∑ᶠ _ : q w, min (aux_sym_9992 w) (n w))
    (hD.1.subset fun w hw zero => hw (by simp [zero, min_eq_left (hn w)])) fun w => by
      by_cases hq : q w
      · simp only [hq, finsum_true]
        exact (abs_min_sub_min_le_max _ _ _ _).trans (by simpa using hD.2 w)
      · simpa [hq] using (abs_nonneg _).trans (hD.2 w)
  have K := abs_le.1 (aux_sym_3679 _ _ hK.1 hK.2)
  have D := abs_le.1 (aux_sym_3679 _ _ hD.1 hD.2)
  have A := abs_le.1 (aux_sym_3679 _ _ hA.1 hA.2)
  have T := aux_sym_2102 (hD.1.toFinset.filter fun w => ¬ q w) fun w hw => (Finset.mem_filter.1 hw).2
  have A' : ε * (∑ᶠ w, aux_sym_5055 w - ∑ᶠ w, aux_sym_966 w) ≤ B :=
    (mul_le_mul_of_nonneg_left (by linarith [A.1]) h₀).trans (mul_le_of_le_one_left (by linarith [A.1, A.2]) h₁)
  rw [aux_sym_1626] at main
  linarith [K.2, D.2, (abs_le.1 count).1]

theorem log_of_number_field_lem {F ι : Type} [Field F] [NumberField F] [Finite ι] (x : ι → F) (c : aux_sym_9762 F → ι) :
    (fun w : aux_sym_9762 F => -Real.log (w.norm (x (c w)))).support.Finite := by
  have one (y : F) : {w : aux_sym_9762 F | Real.log (w.norm y) ≠ 0}.Finite := by
    by_cases zero : y = 0
    · refine Set.finite_empty.subset fun w hw => hw ?_
      rw [((aux_lem_18416 F).1 w y y).2.2.2.1.2 zero, Real.log_zero]
    · exact ((aux_lem_18416 F).2.2.1 y zero).1.subset fun w hw e => hw (by rw [e, Real.log_one])
  exact (Set.finite_iUnion fun i => one (x i)).subset fun w hw => Set.mem_iUnion.2 ⟨c w, neg_ne_zero.1 hw⟩

theorem aux_ne_lem_63 {x : ℝ} (pos : 0 < x) (h : x < 1 ∨ x⁻¹ < 1) : max x x⁻¹ ≠ 1 := by
  rcases h with h | h
  · exact (lt_max_of_lt_right ((one_lt_inv₀ pos).2 h)).ne'
  · exact (lt_max_of_lt_left ((inv_lt_one₀ pos).1 h)).ne'

theorem ne_of_number_field_norm_lem {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {w : aux_sym_9762 F}
    {v : aux_sym_9762 k} (above : w.auxDef_100 v) {R : ℕ+} (h : v.norm ((R : ℕ) : k) ≠ 1) : w.bound R ≠ 1 := by
  obtain ⟨-, inv, nonneg, zero, -⟩ := (aux_lem_18416 F).1 w ((R : ℕ) : F) 0
  refine aux_ne_lem_63 (nonneg.lt_of_ne' fun e => Nat.cast_ne_zero.2 R.ne_zero (zero.1 e)) ?_
  refine (lt_or_gt_of_ne h).imp (fun lt => ?_) fun lt => ?_
  · simpa only [map_natCast] using (above _).2 lt
  · have small : v.norm ((R : ℕ) : k)⁻¹ < 1 := by
      rw [((aux_lem_18416 k).1 v _ 0).2.1]
      exact inv_lt_one_of_one_lt₀ lt
    simpa only [map_inv₀, map_natCast, inv] using (above _).2 small

theorem aux_lem_1061 {G : ℕ → ℕ} {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (aux_sym_9131 : numberFieldNormDef G)
    (bound : numberFieldFinrankNormDef_8 e err) : numberFieldFinrankNormDef_7 G e err := by
  intro g j k _ _ V q s 𝒜 K D A φ κ h a m σ size h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ F _ _ _ P all h_step_26034 h_step_42839 h_step_18242
  refine (aux_sym_9131 g k V q s 𝒜 size F P all).imp_right fun small => ?_
  refine (bound g j k V q s 𝒜 K D A φ κ h a m σ size h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ F P all).imp_right ?_
  intro H h_step_55577 aux_sym_7133 aux_sym_966 S N R aux_sym_2718 aux_sym_4757 aux_sym_7235 unit
  choose c hc using AuxNs973.aux_sym_4372 𝒜 P ⟨0, all 0⟩
  have close {E : V.AuxNs84} {f : Fin (q + 1) → V.K} {l : V.AuxNs5602} (hl : numberFieldNormLogDef_4 𝒜 E f l (aux_decl_18 (G g)) N)
      (off : P.pt ∉ E.aux_decl_382) : (fun w : aux_sym_9762 F => -Real.log (w.norm (P.aux_sym_42 (f (c w))))).support.Finite ∧
        ∀ w, |l F P w - -Real.log (w.norm (P.aux_sym_42 (f (c w))))| ≤ Real.log (w.bound N) :=
    ⟨log_of_number_field_lem (fun i => P.aux_sym_42 (f i)) c, fun w => by
      rw [sub_neg_eq_add]
      exact hl F P w (c w) (all _) off (small w _ (hc w))⟩
  have main := aux_sym_7691 (b := fun w : aux_sym_9762 F => Real.log (w.bound N)) (n := fun w => w.aux_sym_4393)
    (C := 2 * finrank ℚ F * Real.log (R : ℕ)) (ε := 1 / (j + 1)) (fun w => ∀ v ∈ S, ¬ w.auxDef_100 v)
    (fun l f hf hl => (AuxNs973.finrank_log_le_of_number_field_lem_29 aux_lem_18416 N l f hf hl).2)
    (fun w => ((aux_lem_18416 F).2.1 w N N).2.2.1) (by positivity)
    (div_le_one_of_le₀ (by simp) (by positivity))
    (fun T hT => (Finset.sum_le_sum fun w hw => by
      obtain ⟨v, aux_sym_6589, above⟩ : ∃ v ∈ S, w.auxDef_100 v :=
        by_contra fun no => hT w hw fun v aux_sym_6589 above => no ⟨v, aux_sym_6589, above⟩
      exact ((aux_lem_18416 F).2.1 w R R).2.2.2 (ne_of_number_field_norm_lem above (unit v aux_sym_6589))).trans
        (AuxNs973.finrank_log_le_of_number_field_lem_14 aux_lem_18416 R T))
    (close aux_sym_2718 h_step_26034) (close aux_sym_4757 h_step_42839) (close aux_sym_7235 h_step_18242) fun T => H c T hc
  have pos : (0 : ℝ) < finrank k F := Nat.cast_pos.2 finrank_pos
  have aux_sym_8097 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    rw [← Nat.cast_mul, finrank_mul_finrank]
  unfold AuxNs4790.AuxNs5602.aux_decl_136 AuxNs4790.AuxNs5602.finrankSumDef
  rw [← add_div, div_le_iff₀ pos]
  refine main.trans_eq ?_
  generalize err g j (finrank ℚ F) _ = E
  rw [aux_sym_8097]
  field_simp
  ring

end aux_sym_5167.AuxNs1827
