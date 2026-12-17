import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff

namespace AuxNs4304.AuxNs98.AuxNs5962

open AuxNs2092.K aux_sym_1701 Matrix AuxNs3983

variable {g k q : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (aux_sym_9092 (Fin g))} {Γ : Subgroup (RingAut ℂ)}
  {F₁ F₂ G₁ G₂ F₁' F₂' aux_sym_3778 h_step_14219 : V (Fin g) → ℂ}

def aux_sym_1413 (F₁ F₂ G₁ G₂ : V (Fin g) → ℂ) (x y : V (Fin g)) : ℂ :=
  F₁ (x + y) * F₂ (x + y) * (G₁ (x - y) * G₂ (x - y))

structure aux_decl_732 (X : AuxNs3983 g k Γ) (σ : Γ) (q : ℕ) (F F' : V (Fin g) → ℂ) : Prop where
  form : AuxNs3529 X.Ω X.lattice q F
  aux_sym_7140 : AuxNs3529 X.Ω X.lattice q F'
  conj : AuxNs2310 σ.1 (X.action σ) F F'

theorem aux_eq_lem_5352 (c : ℝ) (y : V (Fin g)) :
    (fun x => aux_sym_1413 F₁ F₂ G₁ G₂ x y) = aux_sym_79 c y F₁ * aux_sym_79 c y F₂ * (aux_sym_79 c (-y) G₁ * aux_sym_79 c (-y) G₂) := by
  funext x
  have e : ex ((c : ℂ) * ((sym y x : ℝ) : ℂ)) * ex ((c : ℂ) * ((sym (-y) x : ℝ) : ℂ)) = 1 := by
    rw [← aux_sym_6445.aux_lem_32162, aux_sym_6445.aux_eq_lem_16444]
    push_cast
    ring_nf
    exact aux_sym_6445.aux_eq_lem_5043
  simp only [aux_sym_1413, aux_sym_79, Pi.mul_apply, sub_eq_add_neg]
  linear_combination (-(F₁ (x + y) * F₂ (x + y) * (G₁ (x + -y) * G₂ (x + -y))) *
    (1 + ex ((c : ℂ) * ((sym y x : ℝ) : ℂ)) * ex ((c : ℂ) * ((sym (-y) x : ℝ) : ℂ)))) * e

theorem aux_sym_8660 {c c' : ℝ} {F G : V (Fin g) → ℂ} (h : aux_sym_8435 Ω c F) (h' : aux_sym_8435 Ω c' G) : aux_sym_8435 Ω (c + c') (F * G) := by
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨f', hf', e'⟩ := h'
  refine ⟨f * f', hf.mul hf', fun x => ?_⟩
  simp only [Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, aux_sym_6445.aux_lem_32162]
  ring

theorem aux_lem_33099 (h_step_54887 : aux_sym_4990 Ω) (h₁ : AuxNs3529 Ω L q F₁) (h₂ : AuxNs3529 Ω L q F₂)
    (h₃ : AuxNs3529 Ω L q G₁) (h₄ : AuxNs3529 Ω L q G₂) (y : V (Fin g)) :
    AuxNs3529 Ω L (4 * q) fun x => aux_sym_1413 F₁ F₂ G₁ G₂ x y := by
  have aux_sym_5811 : aux_sym_8435 Ω ((4 * q : ℕ) : ℝ) fun x => aux_sym_1413 F₁ F₂ G₁ G₂ x y := by
    rw [aux_eq_lem_5352 (q : ℝ) y, show ((4 * q : ℕ) : ℝ) = (q : ℝ) + q + (q + q) by push_cast; ring]
    exact aux_sym_8660 (aux_sym_8660 (h₁.1.aux_sym_79 h_step_54887 y) (h₂.1.aux_sym_79 h_step_54887 y)) (aux_sym_8660 (h₃.1.aux_sym_79 h_step_54887 (-y)) (h₄.1.aux_sym_79 h_step_54887 (-y)))
  refine ⟨aux_sym_5811, fun l hl => funext fun x => ?_⟩
  have e₁ := congrFun (h₁.2 l hl) (x + y)
  have e₂ := congrFun (h₂.2 l hl) (x + y)
  have e₃ := congrFun (h₃.2 l hl) (x - y)
  have e₄ := congrFun (h₄.2 l hl) (x - y)
  simp only [aux_sym_79] at e₁ e₂ e₃ e₄ ⊢
  have s : sym (aux_sym_152 l) (x + y) + sym (aux_sym_152 l) (x - y) = 2 * sym (aux_sym_152 l) x := by
    simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, dotProduct_add, dotProduct_sub]
    ring
  have key : ex ((((4 * q : ℕ) : ℝ) : ℂ) * ((sym (aux_sym_152 l) x : ℝ) : ℂ)) =
      ex (((q : ℝ) : ℂ) * ((sym (aux_sym_152 l) (x + y) : ℝ) : ℂ)) * ex (((q : ℝ) : ℂ) * ((sym (aux_sym_152 l) (x + y) : ℝ) : ℂ)) *
        (ex (((q : ℝ) : ℂ) * ((sym (aux_sym_152 l) (x - y) : ℝ) : ℂ)) * ex (((q : ℝ) : ℂ) * ((sym (aux_sym_152 l) (x - y) : ℝ) : ℂ))) := by
    rw [← aux_sym_6445.aux_lem_32162, ← aux_sym_6445.aux_lem_32162, ← aux_sym_6445.aux_lem_32162]
    congr 1
    have s' := congrArg (fun t : ℝ => (t : ℂ)) s
    push_cast at s' ⊢
    linear_combination (-2 * (q : ℂ)) * s'
  simp only [aux_sym_1413]
  rw [← e₁, ← e₂, ← e₃, ← e₄, key, show x + aux_sym_152 l + y = x + y + aux_sym_152 l by abel,
    show x + aux_sym_152 l - y = x - y + aux_sym_152 l by abel]
  ring

theorem aux_lem_12924 (h_step_54887 : aux_sym_4990 Ω) (h₁ : AuxNs3529 Ω L q F₁) (h₂ : AuxNs3529 Ω L q F₂)
    (h₃ : AuxNs3529 Ω L q G₁) (h₄ : AuxNs3529 Ω L q G₂) (x : V (Fin g)) :
    AuxNs3529 Ω L (4 * q) fun y => aux_sym_1413 F₁ F₂ G₁ G₂ x y := by
  have e : (fun y => aux_sym_1413 F₁ F₂ G₁ G₂ x y) = fun y => aux_sym_1413 F₁ F₂ (fun z => G₁ (-z)) (fun z => G₂ (-z)) y x := by
    funext y
    simp only [aux_sym_1413, add_comm x y, neg_sub]
  rw [e]
  exact aux_lem_33099 h_step_54887 h₁ h₂ h₃.aux_lem_407 h₄.aux_lem_407 x

theorem aux_lem_1458 {u : AddMonoid.End (aux_sym_9092 (Fin g) ⧸ L)} {n : ℕ} {t t' : aux_sym_9092 (Fin g)} (h : AuxNs3684 u n t t') :
    AuxNs3684 u n (-t) (-t') := by
  rw [AuxNs3684, smul_neg, smul_neg, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_neg, map_neg, h]

theorem aux_lem_3978 {X : AuxNs3983 g k Γ} {σ : Γ} (p₁ : aux_decl_732 X σ q F₁ F₁') (p₂ : aux_decl_732 X σ q F₂ F₂')
    (p₃ : aux_decl_732 X σ q G₁ aux_sym_3778) (p₄ : aux_decl_732 X σ q G₂ h_step_14219) {n : ℕ} {t t' : aux_sym_9092 (Fin g)} (n₀ : n ≠ 0)
    (ht : n • t ∈ X.lattice) (m : AuxNs3684 (X.action σ) (2 * n) t t') :
    AuxNs2310 σ.1 (X.action σ) (fun x => aux_sym_1413 F₁ F₂ G₁ G₂ x (aux_sym_152 t)) fun x => aux_sym_1413 F₁' F₂' aux_sym_3778 h_step_14219 x (aux_sym_152 t') := by
  have hn : n • (-t) ∈ X.lattice := by rw [smul_neg]; exact neg_mem ht
  have aux_sym_6281 := aux_lem_1458 m
  have r : aux_sym_152 (-t) = -aux_sym_152 t := map_neg linearMapDef_43 t
  have r' : aux_sym_152 (-t') = -aux_sym_152 t' := map_neg linearMapDef_43 t'
  rw [aux_eq_lem_5352 (q : ℝ) (aux_sym_152 t), aux_eq_lem_5352 (q : ℝ) (aux_sym_152 t'), ← r, ← r']
  exact aux_lem_18120 (aux_lem_18120 (aux_lem_28954 p₁.aux_sym_7140 p₁.conj n₀ ht m)
      (aux_lem_28954 p₂.aux_sym_7140 p₂.conj n₀ ht m))
    (aux_lem_18120 (aux_lem_28954 p₃.aux_sym_7140 p₃.conj n₀ hn aux_sym_6281) (aux_lem_28954 p₄.aux_sym_7140 p₄.conj n₀ hn aux_sym_6281))

theorem complex_ne_zero_lem_15 {X : AuxNs3983 g k Γ} {σ : Γ} {a a' : V (Fin g)} (h : X.auxDef_8468 σ a a') {r : ℕ} (r₀ : r ≠ 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F₁ F₂ G₁ G₂ F₁' F₂' aux_sym_3778 h_step_14219 (n : ℕ) (t t' : aux_sym_9092 (Fin g)),
      aux_decl_732 X σ (r ^ 2) F₁ F₁' → aux_decl_732 X σ (r ^ 2) F₂ F₂' → aux_decl_732 X σ (r ^ 2) G₁ aux_sym_3778 → aux_decl_732 X σ (r ^ 2) G₂ h_step_14219 →
        n ≠ 0 → n • t ∈ X.lattice → AuxNs3684 (X.action σ) (2 * n) t t' →
          σ.1 (aux_sym_1413 F₁ F₂ G₁ G₂ a (aux_sym_152 t)) = κ * aux_sym_1413 F₁' F₂' aux_sym_3778 h_step_14219 a' (aux_sym_152 t') := by
  have d : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  obtain ⟨κ, aux_sym_6518, hκ⟩ := h (2 * r) (mul_ne_zero two_ne_zero r₀) (even_two_mul r)
  refine ⟨κ, aux_sym_6518, fun F₁ F₂ G₁ G₂ F₁' F₂' aux_sym_3778 h_step_14219 n t t' p₁ p₂ p₃ p₄ n₀ ht m => ?_⟩
  rw [d] at hκ
  exact hκ _ _ (aux_lem_33099 X.aux_sym_5808 p₁.form p₂.form p₃.form p₄.form _)
    (aux_lem_33099 X.aux_sym_5808 p₁.aux_sym_7140 p₂.aux_sym_7140 p₃.aux_sym_7140 p₄.aux_sym_7140 _) (aux_lem_3978 p₁ p₂ p₃ p₄ n₀ ht m)

theorem complex_ne_zero_lem_90 {X : AuxNs3983 g k Γ} {σ : Γ} {a a' b b' : V (Fin g)} (ha : X.auxDef_8468 σ a a')
    (hb : X.auxDef_8468 σ b b') {r : ℕ} (r₀ : r ≠ 0) : ∃ K : ℂ, K ≠ 0 ∧ ∀ F₁ F₂ G₁ G₂ F₁' F₂' aux_sym_3778 h_step_14219,
      aux_decl_732 X σ (r ^ 2) F₁ F₁' → aux_decl_732 X σ (r ^ 2) F₂ F₂' → aux_decl_732 X σ (r ^ 2) G₁ aux_sym_3778 → aux_decl_732 X σ (r ^ 2) G₂ h_step_14219 →
        σ.1 (aux_sym_1413 F₁ F₂ G₁ G₂ a b) = K * aux_sym_1413 F₁' F₂' aux_sym_3778 h_step_14219 a' b' := by
  have d : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  have r₁ : 2 * r ≠ 0 := mul_ne_zero two_ne_zero r₀
  obtain ⟨κ, aux_sym_6518, hκ⟩ := complex_ne_zero_lem_15 ha r₀
  obtain ⟨μ, μ₀, hμ⟩ := hb (2 * r) r₁ (even_two_mul r)
  refine ⟨μ * κ, mul_ne_zero μ₀ aux_sym_6518, fun F₁ F₂ G₁ G₂ F₁' F₂' aux_sym_3778 h_step_14219 p₁ p₂ p₃ p₄ => ?_⟩
  rw [d] at hμ
  have hΨ := aux_lem_12924 X.aux_sym_5808 p₁.form p₂.form p₃.form p₄.form a
  have hP := aux_lem_12924 X.aux_sym_5808 p₁.aux_sym_7140 p₂.aux_sym_7140 p₃.aux_sym_7140 p₄.aux_sym_7140 a'
  obtain ⟨h_step_17131, h_step_44832, c⟩ := aux_lem_28993 σ r₁ (even_two_mul r) (d ▸ hΨ)
  rw [d] at h_step_44832
  have z := aux_eq_zero_lem_960 X.aux_sym_5808 (h_step_44832.1.add (hP.1.smul (-κ))) fun t' => by
    obtain ⟨n, n₀, hn⟩ := X.aux_ne_zero_lem_470 t'
    obtain ⟨t, m, aux_sym_9054⟩ := aux_mem_lem_1015 (X := X) σ (n := 2 * n) (by positivity) t'
    have ht := aux_sym_9054 n hn
    have e₁ := aux_eq_lem_2603 h_step_44832 c n₀ ht m
    have e₂ := hκ F₁ F₂ G₁ G₂ F₁' F₂' aux_sym_3778 h_step_14219 n t t' p₁ p₂ p₃ p₄ n₀ ht m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← e₁, e₂]
    ring
  have eq : h_step_17131 b' = κ * aux_sym_1413 F₁' F₂' aux_sym_3778 h_step_14219 a' b' := by
    have := congrFun z b'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linear_combination this
  rw [hμ _ _ hΨ h_step_44832 c, eq, mul_assoc]

end AuxNs4304.AuxNs98.AuxNs5962
