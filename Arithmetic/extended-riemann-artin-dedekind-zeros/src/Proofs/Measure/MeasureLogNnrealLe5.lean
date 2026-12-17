module
public import Proofs.Measure.MeasureLogNnreal5
public import Proofs.Measure.MeasureZmodDistDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

variable {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ}
  {θ : ℝ≥0} {Hn J h_step_37746 h_step_30203 lo U h_step_53366 h_step_30160 h_step_47098 h_step_4971 aux_sym_2821 aux_sym_10459 aux_sym_7733 h_step_22307 h_step_44938 h_step_23554 h_step_31169 h_step_53329 h_step_37338 h_step_38385 h_step_29187 h_step_14345 h_step_16434 h_step_32499 : ℝ}

theorem le_of_list_lem_16 (L : List ℕ) (e : ℕ → ℕ) (s : ℕ) : e s ≤ L.foldl aux_decl_454 e s := by
  induction L generalizing e with
  | nil => exact le_rfl
  | cons S L ih =>
    refine le_trans ?_ (ih (aux_decl_454 e S))
    simp only [aux_decl_454, Function.update_apply]
    split_ifs with hs
    · subst hs; omega
    · exact le_rfl

omit [DecidableEq Λ] in
theorem aux_le_lem_216 (hη : 0 ≤ η) (s : ℕ) : 0 ≤ auxDef_11608 η m f s := by
  unfold auxDef_11608 aux_sym_2427.wt
  refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
  nlinarith

omit [DecidableEq Λ] in
theorem aux_le_lem_1831 (hη : 0 ≤ η) {s s' : ℕ} (hs : s ≤ s') : auxDef_11608 η m f s ≤ auxDef_11608 η m f s' := by
  unfold auxDef_11608 aux_sym_2427.wt
  refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith)))
  unfold aux_sym_2427.aux_decl_583
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (h2 (by omega)).elim
  · simp
  · exact le_rfl

theorem exists_of_nnreal_lem_5 {e₀ e e' : ℕ → ℕ} {A₀ A A' : ℝ≥0} {D₀ R₀ h_step_41578 ε₀ D R o ε D' R' o' ε' Uc U U' : ℝ}
    {g g' : ℝ → ℝ} (st : nnrealDef_42 w sc h η m f e₀ A₀ D₀ R₀ h_step_41578 ε₀)
    (H : ∃ st' : nnrealDef_42 w sc h η m f e A D R o ε, ∀ δ : ℝ,
      aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 A₀ (auxDef_4878 m f))) st.y lo Uc δ →
        aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 A (auxDef_4878 m f))) st'.y lo U (g δ))
    (he : e = e') (hA : A = A') (hD : D ≤ D') (hR : R = R') (ho : o = o') (hε : ε = ε') (hU : U' ≤ U)
    (hg : ∀ δ, g δ = g' δ) :
    ∃ st' : nnrealDef_42 w sc h η m f e' A' D' R' o' ε', ∀ δ : ℝ,
      aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 A₀ (auxDef_4878 m f))) st.y lo Uc δ →
        aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 A' (auxDef_4878 m f))) st'.y lo U' (g' δ) := by
  subst he hA hR ho hε
  obtain ⟨st', hst'⟩ := H
  refine ⟨{ st' with rat := aux_lem_32701 st'.rat le_rfl hD le_rfl }, fun δ hδ => ?_⟩
  rw [← hg δ]
  intro Q _ hQ aux_sym_5417 J
  exact hst' δ hδ Q hQ (fun α => ⟨(aux_sym_5417 α).1, (aux_sym_5417 α).2.trans hU⟩) J

theorem log_finset_mem_of_nnreal_lem (h_step_54397 : logNnrealDef_7 w sc h η m f θ Hn J h_step_37746 h_step_30203 lo U h_step_53366 h_step_30160 h_step_47098 h_step_4971 aux_sym_2821 aux_sym_10459 aux_sym_7733 h_step_22307 h_step_44938 h_step_23554 h_step_16434)
    (h_step_2957 : logNnrealDef_3 w sc h η m f h_step_37746 h_step_30203 lo U h_step_53366 h_step_30160 h_step_47098 h_step_31169 h_step_53329 h_step_37338 h_step_38385 h_step_29187 h_step_14345 h_step_32499)
    (hh : 0 ≤ h) (hη : 0 < η) {G : ℕ} (hG : 2 * Hn * J ≤ (2 : ℝ) ^ G) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {L : List ℕ} (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m)
    (hV : listDef_33 G e L)
    (h_step_4520 : ∀ α ≤ m, h_step_37746 + 1 ≤ e α ∧ ((L.foldl aux_decl_454 e α : ℕ) : ℝ) + 2 ≤ h_step_30203) {A : ℝ≥0}
    (hA : 1 / 2 + 2 * L.sum * (θ : ℝ) ≤ A) (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * ((L.foldl aux_decl_454 e s : ℕ) - e s : ℝ) +
        auxDef_11608 η m f m) + L.sum * aux_sym_2821 + L.length * h_step_31169 ≤ h_step_53366)
    (hR : R + L.sum * aux_sym_10459 + L.length * h_step_53329 ≤ h_step_30160) (h_step_6475 : 0 ≤ o) (ho : o + L.sum * aux_sym_7733 + L.length * h_step_37338 ≤ h_step_47098)
    (hε0 : 0 ≤ ε) (hε : ε + L.sum * h_step_22307 + L.length * h_step_38385 ≤ h_step_4971) (h_step_13652 : 0 ≤ aux_sym_2821) (h_step_15418 : 0 ≤ h_step_31169)
    (h_step_7753 : 0 ≤ aux_sym_7733) (h_step_45004 : 0 ≤ h_step_37338) (h_step_43112 : 0 ≤ h_step_22307) (h_step_20955 : 0 ≤ h_step_38385) (hKr : 0 ≤ aux_sym_10459) (h_step_7290 : 0 ≤ h_step_53329)
    (hUc : Uc ≤ U) (hU : h_step_30203 * Real.log 2 + h_step_16434 + h_step_32499 + (L.sum * h_step_44938 + L.length * h_step_29187) ≤ Uc) (hKu : 0 ≤ h_step_44938)
    (h_step_24749 : 0 ≤ h_step_29187) (h_step_38072 : 0 ≤ h_step_16434) (h_step_7881 : 0 ≤ h_step_32499) (st : nnrealDef_42 w sc h η m f e A D R o ε) :
    ∃ st' : nnrealDef_42 w sc h η m f (L.foldl aux_decl_454 e) (A - 2 * L.sum * θ)
        (D + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * ((L.foldl aux_decl_454 e s : ℕ) - e s : ℝ) +
          L.sum * aux_sym_2821 + L.length * h_step_31169)
        (R + L.sum * aux_sym_10459 + L.length * h_step_53329) (o + L.sum * aux_sym_7733 + L.length * h_step_37338) (ε + L.sum * h_step_22307 + L.length * h_step_38385),
      ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 A (auxDef_4878 m f))) st.y lo Uc δ →
        aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 (A - 2 * L.sum * θ) (auxDef_4878 m f))) st'.y lo
          (Uc - (L.sum * h_step_44938 + L.length * h_step_29187)) (δ + L.sum * h_step_23554 + L.length * h_step_14345) := by
  have aux_sym_5417 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hW : ∀ s, 0 ≤ h * auxDef_11608 η m f s := fun s => mul_nonneg hh (aux_le_lem_216 hη.le s)
  induction L generalizing e A D R o ε Uc with
  | nil =>
    refine exists_of_nnreal_lem_5 (g := fun δ => δ) st ⟨st, fun δ hδ => hδ⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro δ; simp
  | cons S L ih =>
    have hS := hL S List.mem_cons_self
    have h_step_44441 : ∀ S' ∈ L, 1 ≤ S' ∧ S' ≤ m := fun S' hS' => hL S' (List.mem_cons_of_mem S hS')
    obtain ⟨hg, hV'⟩ := hV
    have hsum : (((S :: L).sum : ℕ) : ℝ) = S + L.sum := by simp
    have hlen : (((S :: L).length : ℕ) : ℝ) = L.length + 1 := by simp
    have hc : ∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * ((aux_decl_454 e S s : ℕ) - e s : ℝ) = auxDef_11608 η m f S := by
      rw [Finset.sum_eq_single S]
      · simp [aux_decl_454]
      · intro b _ hb
        simp [aux_decl_454, Function.update_of_ne hb]
      · intro hmem
        exact absurd (Finset.mem_range.2 (by omega)) hmem
    have hsplit : ∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * (((S :: L).foldl aux_decl_454 e s : ℕ) - e s : ℝ) =
        auxDef_11608 η m f S + ∑ s ∈ Finset.range (m + 1),
          auxDef_11608 η m f s * ((L.foldl aux_decl_454 (aux_decl_454 e S) s : ℕ) - aux_decl_454 e S s : ℝ) := by
      rw [List.foldl_cons, ← hc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hT : 0 ≤ ∑ s ∈ Finset.range (m + 1),
        auxDef_11608 η m f s * ((L.foldl aux_decl_454 (aux_decl_454 e S) s : ℕ) - aux_decl_454 e S s : ℝ) := by
      refine Finset.sum_nonneg fun s _ => mul_nonneg (aux_le_lem_216 hη.le s) (sub_nonneg.2 ?_)
      exact_mod_cast le_of_list_lem_16 L (aux_decl_454 e S) s
    have aux_sym_10464 := mul_nonneg (mul_nonneg hh aux_sym_5417) hT
    have hmono : h * auxDef_11608 η m f S * Real.log 2 ≤ h * auxDef_11608 η m f m * Real.log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (aux_le_lem_1831 hη.le hS.2) hh) aux_sym_5417
    have h_step_6216 := mul_nonneg (mul_nonneg hh aux_sym_5417) (add_nonneg hT (aux_le_lem_216 (m := m) (f := f) hη.le m))
    rw [hsplit] at hD
    rw [hsum, hlen] at hD hR ho hε hU
    rw [hsum] at hA
    have h_step_3799 : (0 : ℝ) ≤ L.sum := by positivity
    have h_step_2181 : (0 : ℝ) ≤ L.length := by positivity
    have hS0 : (0 : ℝ) ≤ S := by positivity
    have hθ : (0 : ℝ) ≤ θ := θ.2
    have h1 := mul_nonneg h_step_3799 h_step_13652
    have h2 := mul_nonneg h_step_2181 h_step_15418
    have h3 := mul_nonneg h_step_3799 hKr
    have h4 := mul_nonneg h_step_2181 h_step_7290
    have h5 := mul_nonneg h_step_3799 h_step_7753
    have aux_sym_10106 := mul_nonneg h_step_2181 h_step_45004
    have h7 := mul_nonneg h_step_3799 h_step_43112
    have h_step_21241 := mul_nonneg h_step_2181 h_step_20955
    have h_step_256 := mul_nonneg hS0 h_step_13652
    have h_step_42554 := mul_nonneg hS0 h_step_7753
    have h_step_16774 := mul_nonneg h_step_3799 hKu
    have h_step_36220 := mul_nonneg h_step_2181 h_step_24749
    have h13 := mul_nonneg (mul_nonneg h_step_3799 hθ) zero_le_two
    have h_step_24143 := mul_nonneg hS0 hKr
    have h_step_8262 := mul_nonneg hS0 h_step_43112
    have h_step_17156 := mul_nonneg hS0 hKu
    have h_step_18403 := hW S
    have h_step_17989 := mul_nonneg h_step_18403 aux_sym_5417
    have h_step_109 := mul_nonneg (mul_nonneg A.coe_nonneg h_step_18403) aux_sym_5417
    have h_step_590 : (A : ℝ) * (h * auxDef_11608 η m f S * Real.log 2) ≤ 1 * (h * auxDef_11608 η m f S * Real.log 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA1) h_step_17989
    have aux_sym_3898 : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1) := by
      intro s hs
      calc Hn * J * (2 : ℝ) ^ (e s + 1) = 2 * Hn * J * 2 ^ e s := by rw [pow_succ]; ring
        _ ≤ 2 ^ G * 2 ^ e s := mul_le_mul_of_nonneg_right hG (by positivity)
        _ = 2 ^ (G + e s) := by rw [pow_add]
        _ ≤ 2 ^ e (s + 1) := pow_le_pow_right₀ (by norm_num) (by have := hg s hs; omega)
    have h_step_41161 : ∀ α ≤ m, h_step_37746 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_step_30203 := by
      intro α hα
      refine ⟨(h_step_4520 α hα).1, le_trans ?_ (h_step_4520 α hα).2⟩
      have : e α ≤ (S :: L).foldl aux_decl_454 e α := le_of_list_lem_16 _ e α
      have : (e α : ℝ) ≤ ((S :: L).foldl aux_decl_454 e α : ℕ) := by exact_mod_cast this
      linarith
    have hAC : 1 / 2 + 2 * S * (θ : ℝ) ≤ A := by linarith
    obtain ⟨aux_sym_1292, h_step_28653⟩ := log_exists_of_nnreal_lem h_step_54397 h_step_2957 hh hη.le he0 hS.1 hS.2 aux_sym_3898 h_step_41161 hAC hA1 hD0 (by linarith)
      (by linarith) h_step_6475 (by linarith) hε0 (by linarith) h_step_7753 h_step_43112 h_step_13652 h_step_15418 hKr h_step_7290 h_step_45004 hUc (by linarith) hKu h_step_24749 h_step_38072 h_step_7881 st
    have hle : (2 * S * θ : ℝ≥0) ≤ A := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    have h_step_50050 : (((A - 2 * S * θ : ℝ≥0)) : ℝ) = A - 2 * S * θ := by
      rw [NNReal.coe_sub hle]; push_cast; ring
    obtain ⟨aux_sym_8772, h_step_12117⟩ := ih (e := aux_decl_454 e S) (A := A - 2 * S * θ) (Uc := Uc - S * h_step_44938 - h_step_29187) (he0 := le_trans he0 (by exact_mod_cast le_of_list_lem_16 [S] e 0)) (hL := h_step_44441) (hV := hV')
      (h_step_4520 := fun α hα => ⟨le_trans (h_step_41161 α hα).1 (by exact_mod_cast le_of_list_lem_16 [S] e α),
        (h_step_4520 α hα).2⟩)
      (hA := by rw [h_step_50050]; linarith) (hA1 := tsub_le_self.trans hA1) (hD0 := by linarith)
      (hD := by linarith) (hR := by linarith) (h_step_6475 := by linarith) (ho := by linarith)
      (hε0 := by linarith) (hε := by linarith) (hUc := by linarith) (hU := by linarith) (st := aux_sym_1292)
    refine exists_of_nnreal_lem_5 (g := fun δ => δ + S * h_step_23554 + h_step_14345 + L.sum * h_step_23554 + L.length * h_step_14345) st
      ⟨aux_sym_8772, fun δ hδ => h_step_12117 (δ + S * h_step_23554 + h_step_14345) (h_step_28653 δ hδ)⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [tsub_tsub]
      congr 1
      push_cast [List.sum_cons]
      ring
    · rw [hsplit, hsum, hlen]; linarith
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; linarith
    · intro δ; rw [hsum, hlen]; ring



end aux_sym_10207.AuxNs5455
