import Proofs.General.AuxLemmas597
import Proofs.General.AuxLemmas511

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

variable {A : AuxStruct6} {n : ℕ}

private theorem aux_le_lem_8073 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.aux_sym_9825.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have aux_sym_5406 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul aux_sym_5406 (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem aux_sym_3746 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : 0 ≤ L.h := by
  have := aux_le_lem_8073 hL
  unfold aux_sym_1884.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem aux_eq_lem_13891 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : L.aux_sym_7170 = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.aux_sym_9825.1; omega : 0 < L.U)
  unfold aux_sym_1884.aux_sym_7170 aux_sym_1884.h
  field_simp

private theorem aux_le_lem_10118 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : 0 ≤ L.aux_sym_7170 := by
  rw [aux_eq_lem_13891 hL]
  exact mul_nonneg (by positivity) (aux_sym_3746 hL)

private theorem aux_le_lem_4394 (L : aux_sym_1884 A n) : 0 ≤ L.ε := by
  unfold aux_sym_1884.ε
  positivity

private theorem aux_le_lem_9047 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.aux_sym_5341.2.2.1

private theorem aux_le_lem_5080 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : 2 * L.J ≤ L.μ₁ := by
  have aux_sym_5952 := aux_le_lem_8073 hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.aux_sym_9825.1
  have aux_sym_5406 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) aux_sym_5406
  linarith [hL.aux_sym_5341.2.2.1]

private theorem of_nnreal_lem_241 (S : AuxNs218 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → auxDef_263} {w : σ → 𝒜 → A.AuxStruct4} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.AuxNs5071 Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.AuxNs5071 Z w a y e' p' m' := by
  unfold AuxNs218.AuxNs5071 AuxNs218.AuxNs6603 AuxNs218.AuxNs4076 at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.aux_sym_10455)),
    fun P hP h_step_55255 => ⟨(hq P hP h_step_55255).1, fun E hE => ((hq P hP h_step_55255).2 E ?_).trans he⟩⟩
  unfold zmodDef_125 at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem of_card_lem_104 (hb : AuxNs6484) {L : aux_sym_1884 A n} (hL : L.AuxNs220) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → auxDef_263} {z : 𝒜 → ℝ} (aux_sym_5944 : AuxNs6477 Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.AuxStruct302 Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.aux_sym_9825.1
  have aux_sym_5406 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have aux_sym_6804 : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.aux_sym_8911 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.aux_sym_10912.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x aux_sym_5944).1 L.S hz P hP
  unfold zmodDef_125 at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem aux_eq_lem_12745 {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    aux_sym_3343 (aux_sym_3699 (n := n) o) (aux_sym_3699 o') = aux_sym_3699 (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : aux_sym_1884 A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.AuxStruct4} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem aux_lem_17622 (hlb : AuxNs5493) (hL : L.AuxNs220) (hw : ∀ P, AuxNs6901 P w) :
    L.aux_sym_6479 z w 0 0 0 := by
  classical
  have h0 : aux_sym_3699 (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [aux_sym_3699]
  unfold aux_sym_1884.aux_sym_6479
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem aux_lem_3442 (hlb : AuxNs5493) (hL : L.AuxNs220) (h : L.aux_sym_6479 z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.aux_sym_6479 z w o D' c' := by
  classical
  unfold aux_sym_1884.aux_sym_6479 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.fld_2906
  have h2 := mul_le_mul_of_nonneg_right hc' (aux_le_lem_10118 hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (aux_sym_3746 hL)
  linarith

private theorem aux_lem_18317 (hlb : AuxNs5493) (hL : L.AuxNs220) (h : L.aux_sym_6479 z w o D c) :
    L.aux_sym_6479 z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold aux_sym_1884.aux_sym_6479 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.aux_sym_9825.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have aux_sym_5406 : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right aux_sym_5406 hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have h_step_17515 : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.aux_sym_7170 := by
    unfold aux_sym_1884.aux_sym_7170
    rw [le_div_iff₀ h_step_17515]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [aux_sym_3746 hL]

private theorem aux_lem_12307 (hlb : AuxNs5493) (hL : L.AuxNs220) (h : L.aux_sym_6479 z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.aux_sym_6479 z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold aux_sym_1884.aux_sym_6479 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [aux_sym_3699, ho q.1 hq]

private theorem matrix_of_det_card_lem [DecidableEq σ] (aux_sym_1068 : auxDef_9707) (hb : AuxNs6484) (aux_sym_5150 : matrixDetDef_23)
    (hL : L.AuxNs220) (h : L.aux_sym_6479 z w o D c) (g : Matrix σ σ A.AuxStruct4) (ho : ∀ α, o α ≤ n)
    (aux_sym_6395 : g.det ≠ 0) (aux_sym_5417 : aux_sym_4393 g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β) (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.aux_sym_6479 z (g * Matrix.of w) o D (c + 1) := by
  unfold aux_sym_1884.aux_sym_6479 aux_sym_1884.Lift AuxNs218.AuxNs5071 AuxNs218.AuxNs4076 at *
  intro Z aux_sym_5944
  obtain ⟨y, ⟨aux_sym_10730, h_step_42991, aux_sym_8322⟩, hr⟩ := h Z aux_sym_5944
  have aux_sym_9871 := of_card_lem_104 hb hL aux_sym_5944 hz hN
  refine ⟨y, ⟨aux_sym_10730, h_step_42991, ?_⟩, ?_⟩
  · push_cast
    linarith [aux_le_lem_10118 hL, aux_sym_3746 hL]
  · have hunit := (aux_sym_1068 L.S).unit g.det L.J aux_sym_6395 aux_sym_5417
    refine (aux_sym_1068 L.S).mono ((aux_sym_1068 L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [aux_le_lem_5080 hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, h_step_35869⟩ := aux_sym_9871 P hP
      refine ⟨(aux_sym_5150 L.S P w E₀ o g hP hfr h_step_35869.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(aux_sym_5150 L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [aux_le_lem_4394 L]

private theorem of_card_sum_lem_5 (hb : AuxNs6484) (hf : AuxNs182) (h_step_22105 : sumDef_146) (hL : L.AuxNs220)
    (h : L.aux_sym_6479 z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.AuxStruct4) (hf' : Function.Injective f) (hw : ∀ α v, aux_sym_198 w α v = aux_sym_198 w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.aux_sym_6479 (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨aux_sym_488, -, -, -, -, -, -, aux_sym_1449, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, aux_sym_1163⟩ := aux_sym_5167.E.aux_lem_24737
  unfold aux_sym_1884.aux_sym_6479 aux_sym_1884.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := aux_sym_1449 ∅ z
  have hV0 : AuxNs6477 V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, eq_zero_of_measure_lem_2])⟩
  have h_step_4081 : AuxNs6477 (V ∘ f) (z ∘ f) 0 := aux_sym_488 V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := aux_sym_1163 (V ∘ f) Z' (z ∘ f) 0 0 h_step_4081 hZ'
  obtain ⟨y, ⟨aux_sym_10730, -, aux_sym_8322⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.aux_sym_7170 + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [aux_le_lem_10118 hL, aux_sym_3746 hL]
  have hrep : L.S.AuxNs5071 V w ((1 : ℝ≥0) • aux_sym_3699 o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact of_nnreal_lem_241 _ hr le_rfl (by linarith [hL.aux_sym_10912.1]) le_rfl
  have hoff : aux_sym_10349 (auxDef_1178 g (aux_sym_387 (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold aux_sym_10349 at hg ⊢
    exact hg.trans (by linarith [hL.aux_sym_10912.1])
  have h_step_9494 : aux_sym_7624 (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (aux_sym_3699 o q : ℝ) ≤ L.U := (h_step_22105 L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (aux_sym_3699 o) y g 1 _ _ _ one_pos aux_sym_10730 hD
    hrep (of_card_lem_104 hb hL hV0 hz hN) (fun α => hV0.1 α) hoff h_step_9494 hcard hsum
  refine ⟨y', hy', of_nnreal_lem_241 _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [aux_le_lem_4394 L]
  · push_cast
    linarith [aux_le_lem_9047 hL]

private theorem aux_lem_5942 (hlb : AuxNs5493) (hls : AuxNs5013) (hL : L.AuxNs220) (h : L.aux_sym_6479 z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.AuxStruct4} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.aux_sym_6479 z' w' o' D' c')
    (h_step_6258 : L.AuxNs149 (Sum.elim z z') (aux_sym_3699 (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.aux_sym_7170) (c + c')) :
    L.aux_sym_6479 (Sum.elim z z') (aux_sym_3491 w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨aux_sym_488, -⟩ := aux_sym_5167.E.aux_lem_24737
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.aux_sym_9825.1; omega : 2 ≤ L.U)
  have h0 := aux_sym_3746 hL
  have aux_sym_8482 : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.aux_sym_7170 / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [aux_eq_lem_13891 hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') h_step_6258.aux_sym_4293
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) h_step_6258.aux_sym_4293
  unfold aux_sym_1884.aux_sym_6479 at *
  intro Z aux_sym_5944
  have h_step_40506 : AuxNs6477 (Z ∘ Sum.inl) z 0 := aux_sym_488 Z (Sum.elim z z') 0 aux_sym_5944 Function.Embedding.inl
  have h_step_28710 : AuxNs6477 (Z ∘ Sum.inr) z' 0 := aux_sym_488 Z (Sum.elim z z') 0 aux_sym_5944 Function.Embedding.inr
  obtain ⟨y₁, ⟨h_step_15927, -, h_step_31889⟩, -⟩ := h _ h_step_40506
  obtain ⟨y₂, ⟨h_step_20717, -, h_step_39583⟩, -⟩ := h' _ h_step_28710
  have n₁ := A.aux_sym_3481 h_step_15927
  have n₂ := A.aux_sym_3481 h_step_20717
  have hl₁ : L.Lift z w (aux_sym_3699 o) (L.S.κ * D + c * L.aux_sym_7170 + L.aux_sym_7170 / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [aux_le_lem_10118 hL]) le_rfl
  have hl₂ : L.Lift z' w' (aux_sym_3699 o') (L.S.κ * D' + c' * L.aux_sym_7170 + L.aux_sym_7170 / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [aux_le_lem_10118 hL]) le_rfl
  have e : L.S.κ * D + c * L.aux_sym_7170 + L.aux_sym_7170 / 2 + (L.S.κ * D' + c' * L.aux_sym_7170 + L.aux_sym_7170 / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.aux_sym_7170 := by
    push_cast
    ring
  have h_step_28227 := h_step_6258
  rw [← e, ← aux_eq_lem_12745 o o'] at h_step_28227
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [aux_sym_8482 c hc])
    (by linarith [aux_sym_8482 c' hc']) h_step_28227 hl₁ hl₂
  rw [e, aux_eq_lem_12745 o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z aux_sym_5944
  push_cast
  linarith [aux_le_lem_10118 hL]

theorem aux_lem_21559 : auxDef_7938 := by
  intro aux_sym_1068 _ hb hf hlb hls h_step_22105 aux_sym_5150 A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨aux_lem_17622 hlb hL, fun h => ⟨fun _ _ hD hc => aux_lem_3442 hlb hL h hD hc,
    aux_lem_18317 hlb hL h,
    fun g ho aux_sym_6395 aux_sym_5417 hg hz hN => matrix_of_det_card_lem aux_sym_1068 hb aux_sym_5150 hL h g ho aux_sym_6395 aux_sym_5417 hg hz hN,
    fun f hf' ho => aux_lem_12307 hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => of_card_sum_lem_5 hb hf h_step_22105 hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ h_step_6258 h' => aux_lem_5942 hlb hls hL h h' h_step_6258⟩⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
