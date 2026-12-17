module

public import Proofs.Measure.MeasureZmodPrime151

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (aux_sym_10186 aux_sym_2975 aux_sym_9113 aux_sym_10511)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5947
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5947 (aux_eq_lem_908)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5947
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_4191 aux_decl_282 eventually_le_lem_51 eventually_le_lem_14 eventually_le_lem_22 aux_lem_28924)
export _root_.aux_sym_4249.aux_sym_1256 (eventually_le_lem_19 aux_lem_1510 zmod_eventually_le_lem_11 aux_le_lem_4354 aux_sym_4713)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
export _root_.aux_sym_4249.aux_sym_1256.Sc (t)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5947
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs5947
open aux_sym_10020 AuxNs1721

structure AuxNs6858 (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  aux_sym_4175 : 2 ≤ q'
  aux_sym_1480 : ∀ X : aux_sym_1797 → ZMod q, AuxNs2909 X → ∃ E : aux_sym_1797 → ZMod m, AuxNs2909 E ∧
    aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 X) ω) ≤ 2 * s.J⁻¹ ^ 5
  aux_sym_531 : ∀ Y : aux_sym_1797 → ZMod q', AuxNs2909 Y → ∃ E : aux_sym_1797 → ZMod m, AuxNs2909 E ∧
    aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem of_zmod_lem_214 {q : ℕ} (X : aux_sym_1797 → ZMod q) : auxDef_10189 (aux_sym_1850 X) X :=
  fun _ _ e => congrArg (fun x : ZMod q => (x.val : ℤ)) e

theorem of_zmod_lem_5 {s : Sc} {m : ℕ} [NeZero m] {E : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} (h : aux_sym_7357 s E V)
    {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hV : auxDef_10189 V Z) {g : auxDef_4947} (hg : aux_decl_574 g Z = Z) :
    aux_sym_7357 s (aux_decl_574 g E) V :=
  aux_eq_lem_16666 hg hV ▸ h.aux_decl_574 (aux_sym_5944.aux_decl_1006 hV) g

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev aux_sym_3073 (v : ℕ) : aux_sym_1797 → ZMod q := aux_decl_574 (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem aux_lem_23913 {Δ : Type} {Z : aux_sym_1797 → Δ} (hX : auxDef_10189 B.X Z) (hY : auxDef_10189 B.Y Z) (v : ℕ) :
    auxDef_10189 (aux_sym_3073 B v) Z := by
  rw [aux_sym_3073, B.aux_sym_3776 v]
  exact fun ω ω' e => congrArg₂ (fun x (y : ZMod q') => x + ((v * y.val : ℤ) : ZMod q))
    (hX ω ω' e) (hY ω ω' e)

omit [NeZero q] [NeZero q'] in
theorem aux_lem_15124 (v : ℕ) : auxDef_10189 (aux_sym_352 B.X B.Y) (aux_sym_352 B.Y (aux_sym_3073 B v)) := by
  intro ω ω' e
  have e₁ : aux_sym_271 q' B.aux_sym_4378 ω = aux_sym_271 q' B.aux_sym_4378 ω' := congrArg Prod.fst e
  have e₂ : aux_sym_3073 B v ω = aux_sym_3073 B v ω' := congrArg Prod.snd e
  rw [aux_sym_3073, B.aux_sym_3776 v] at e₂
  simp only [aux_sym_76, aux_sym_1850, e₁] at e₂
  exact Prod.ext (add_right_cancel e₂) e₁

omit [NeZero q] [NeZero q'] in
theorem aux_lem_5130 {X : Type} [MulAction auxDef_4947 X] {z : X} (hz : aux_sym_34 (aux_sym_352 B.X B.Y) z) (v : ℕ) :
    aux_sym_34 (aux_sym_352 B.X B.Y) (B.g v • z) := by
  refine (hz.smul (B.g v)).mono fun ω ω' e => Prod.ext
    (aux_lem_23913 B (aux_sym_1069.aux_sym_10186 _ _) (aux_sym_1069.aux_sym_2975 _ _) v ω ω' e) ?_
  have hY := congrFun (B.aux_sym_2423 v)
  exact (hY ω).trans ((congrArg Prod.snd e).trans (hY ω').symm)

omit [NeZero q] [NeZero q'] in
theorem eq_of_zmod_lem_72 {g : auxDef_4947} {X₀ : aux_sym_1797 → ZMod q} (hX : aux_decl_574 g B.X = fun ω => B.X ω + X₀ ω)
    (hY : aux_decl_574 g B.Y = B.Y) (v : ℕ) : aux_decl_574 g (aux_sym_3073 B v) = fun ω => aux_sym_3073 B v ω + X₀ ω := by
  funext ω
  have e := congrFun (B.aux_sym_3776 v)
  have hY' : aux_sym_271 q' B.aux_sym_4378 (g.1.symm ω) = aux_sym_271 q' B.aux_sym_4378 ω := congrFun hY ω
  have hX' : aux_sym_271 q B.aux_sym_7812 (g.1.symm ω) = aux_sym_271 q B.aux_sym_7812 ω + X₀ ω := congrFun hX ω
  change aux_decl_574 (B.g v) (aux_sym_271 q B.aux_sym_7812) (g.1.symm ω) = aux_decl_574 (B.g v) (aux_sym_271 q B.aux_sym_7812) ω + X₀ ω
  rw [e, e]
  simp only [aux_sym_76, aux_sym_1850, hY', hX']
  ring

variable (h : AuxNs6858 s m q q')
include h
theorem AuxNs6858.aux_lem_10075 (v : ℕ) : AuxNs2909 (aux_sym_352 (aux_sym_3073 B v) B.Y) := by
  have e : aux_sym_352 (aux_sym_3073 B v) B.Y = aux_decl_574 (B.g v) (aux_sym_352 B.X B.Y) :=
    funext fun ω => Prod.ext rfl (congrFun (B.aux_sym_2423 v) ω).symm
  exact e ▸ (B.aux_sym_4795 h.two h.aux_sym_4175).aux_decl_574 (B.g v)

theorem AuxNs6858.aux_le_lem_1687 : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap

theorem AuxNs6858.aux_le_lem_4354 {v : ℕ} (aux_sym_6589 : v ≤ 6) :
    aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_3073 B v) ω ≠ aux_sym_1850 B.X ω + v * aux_sym_1850 B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨hX, -, hi⟩ := aux_sym_3104.1 (B.aux_sym_4795 h.two h.aux_sym_4175)
  have hb : ∀ ω, |((v * aux_sym_1850 B.Y ω : ℤ) : ℝ)| ≤ 6 * q' := fun ω => by
    push_cast; rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast aux_sym_6589) (le_of_zmod_lem_42 _ _) (abs_nonneg _) (by norm_num)
  rw [aux_sym_3073, B.aux_sym_3776 v]
  exact (aux_sym_1256.aux_le_lem_4354 hX (aux_lem_22720 hi fun _ _ e => by simp only [aux_sym_1850, e]) hb).trans h.wrap

theorem AuxNs6858.le_of_zmod_lem_77 {E₁ E₂ : aux_sym_1797 → ZMod m} {a b : ℝ} (h₁ : aux_sym_297 (fun ω => E₁ ω ≠ aux_sym_4713 m (aux_sym_1850 B.X) ω) ≤ a)
    (h₂ : aux_sym_297 (fun ω => E₂ ω ≠ aux_sym_4713 m (aux_sym_1850 B.Y) ω) ≤ b) {v : ℕ} (aux_sym_6589 : v ≤ 6) :
    aux_sym_297 (fun ω => aux_decl_292 E₁ E₂ v ω ≠ aux_sym_4713 m (aux_sym_1850 (aux_sym_3073 B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 := by
  refine aux_le_lem_2945 (aux_le_lem_3054 h₁ h₂) (h.aux_le_lem_4354 B aux_sym_6589) fun ω n₁ n₂ => ?_
  push Not at n₁ n₂ ⊢
  simp only [aux_decl_292, n₁.1, n₁.2, aux_sym_4713, n₂]; push_cast; ring

theorem AuxNs6858.aux_lem_4899 {E E₂ : aux_sym_1797 → ZMod m} {a b : ℝ}
    (h₁ : aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 (aux_sym_3073 B 6)) ω) ≤ a)
    (h₂ : aux_sym_297 (fun ω => E₂ ω ≠ aux_sym_4713 m (aux_sym_1850 B.Y) ω) ≤ b) :
    aux_sym_297 (fun ω => aux_decl_292 E E₂ (-6) ω ≠ aux_sym_4713 m (aux_sym_1850 B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 := by
  refine aux_le_lem_2945 (aux_le_lem_3054 h₁ h₂) (h.aux_le_lem_4354 B le_rfl) fun ω n₁ n₂ => ?_
  push Not at n₁ n₂ ⊢
  simp only [aux_decl_292, n₁.1, n₁.2, aux_sym_4713, n₂]; push_cast; ring

theorem AuxNs6858.of_zmod_lem_56 {E : aux_sym_1797 → ZMod m} {v : ℕ} (hE : aux_sym_7357 s E (aux_sym_1850 (aux_sym_3073 B v))) :
    aux_sym_7357 s (aux_decl_574 (B.g v)⁻¹ E) (aux_sym_1850 B.X) := by
  have := hE.aux_decl_574 ((aux_sym_1069.aux_sym_9113 (h.aux_lem_10075 B v)).1.comp fun x => (x.val : ℤ)) (B.g v)⁻¹
  rwa [show aux_decl_574 (B.g v)⁻¹ (aux_sym_1850 (aux_sym_3073 B v)) = aux_sym_1850 (aux_decl_574 (B.g v)⁻¹ (aux_sym_3073 B v)) from rfl, aux_eq_lem_908] at this

theorem AuxNs6858.aux_lem_30928 : Loc (aux_sym_1850 B.Y) :=
  (aux_sym_1069.aux_sym_10511 (B.aux_sym_4795 h.two h.aux_sym_4175)).1.comp fun x => (x.val : ℤ)

theorem AuxNs6858.of_zmod_lem_197 {E : aux_sym_1797 → ZMod m} (hE : aux_sym_7357 s E (aux_sym_1850 B.Y)) (v : ℕ) :
    aux_sym_7357 s (aux_decl_574 (B.g v)⁻¹ E) (aux_sym_1850 B.Y) :=
  of_zmod_lem_5 hE (aux_sym_1069.aux_sym_10511 (B.aux_sym_4795 h.two h.aux_sym_4175)).1 (of_zmod_lem_214 _)
    ((congrArg (aux_decl_574 (B.g v)⁻¹) (B.aux_sym_2423 v).symm).trans (aux_eq_lem_908 _ _))

end Box

theorem aux_le_lem_6910 (v : Fin 3) : aux_sym_1186 v ≤ 6 := by
  fin_cases v <;> simp [aux_sym_1186]

theorem le_of_zmod_lem_28 {s : Sc} {m : ℕ} [NeZero m] {E E' : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} (h : aux_sym_7357 s E V)
    (h' : aux_sym_7357 s E' V) : aux_sym_297 (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 := by
  refine (aux_le_lem_2945 h.2 h'.2 fun ω n₁ n₂ (n : E ω ≠ E' ω) => ?_).trans_eq (by ring)
  exact n ((not_not.1 n₁).trans (not_not.1 n₂).symm)

theorem eventually_le_lem_65 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [eventually_le_lem_14 7] with s aux_sym_5952 p
  exact_mod_cast aux_sym_5952.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1)

private theorem aux_le_lem_8869 {l S : ℝ} (hl : 5 ≤ l) (hS0 : 0 ≤ S) (h : l ^ 2 * S ≤ l⁻¹ ^ 2) :
    4 * S ≤ (20 * l)⁻¹ := by
  have h4 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ l ^ 2)
  rw [← mul_assoc, ← pow_add, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow] at h4
  rw [← one_div, le_div_iff₀ (by positivity)]
  have h_step_17229 := mul_nonneg hS0 (by linarith : 0 ≤ l)
  have h_step_27671 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 3) h_step_17229
  norm_num at h_step_27671 h4
  nlinarith

theorem eventually_lem_11 (n C₀ : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J,
    AuxNs149 ((p.1 : ℕ) ^ n) s.lam s.aux_sym_36 (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [eventually_le_lem_22 2, eventually_le_lem_14 2, eventually_le_lem_19 5, aux_lem_1510 (n * (C₀ + 1) + 1), aux_lem_28924 1 2,
    eventually_le_lem_51 1 1] with s hF aux_sym_5952 hl ht hlt h_step_3082 p
  have hi : 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact aux_sym_5952
  have aux_sym_8999 : 0 ≤ s.J⁻¹ := by positivity
  have hτ : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by nlinarith [pow_nonneg aux_sym_8999 3]
  have aux_sym_9449 : (0 : ℝ) ≤ n * (C₀ + 1) := by positivity
  have h1 : 1 ≤ Real.log s.J := by unfold Sc.t at ht; linarith
  have hN : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    have := Real.log_le_log (by exact_mod_cast p.1.2.pos)
      (p.2.2.trans (by rw [pow_succ']; gcongr) : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1))
    rw [Real.log_pow] at this
    rw [ZMod.card, Nat.cast_pow, Real.log_pow, sq]; unfold Sc.t at *
    push_cast at this ⊢
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨by linarith, sq_nonneg _,
    pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1),
    ⟨by nlinarith [pow_le_of_le_one aux_sym_8999 (by linarith) (show 3 ≠ 0 by norm_num)], aux_le_lem_8869 hl
    (Real.sqrt_nonneg _) (hF _ _ (by positivity) hτ (hN.trans (by linarith)))⟩,
    Real.sqrt_le_iff.2 ⟨by linarith, hN⟩⟩

theorem eventually_le_lem_17 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (k k' : ℕ),
    1 ≤ k → k < k' → AuxNs6858 s ((p.1 : ℕ) ^ n) (s.aux_decl_53 n C₀ k') (s.aux_decl_53 n C₀ k) := by
  filter_upwards [zmod_eventually_le_lem_11 n (by omega : 1 ≤ C₀), eventually_le_lem_14 8] with s hs aux_sym_5952 p k k' hk hk'
  have h_step_35628 : 0 < s.J := by linarith
  have hb : ∀ j, j ≠ 0 → s.aux_sym_363 n C₀ ≤ s.aux_decl_53 n C₀ j := fun j hj =>
    (Nat.le_self_pow hj _).trans (Nat.le_add_right _ 2)
  have hB : s.J ^ 20 ≤ (s.aux_sym_363 n C₀ : ℝ) :=
    (pow_le_pow_right₀ (by linarith) (by nlinarith)).trans (Nat.le_ceil _)
  have hB1 : (1 : ℝ) ≤ s.aux_sym_363 n C₀ := (one_le_pow₀ (by linarith)).trans hB
  have hq : (s.aux_sym_363 n C₀ : ℝ) * (s.aux_sym_363 n C₀ : ℝ) ^ k ≤ (s.aux_sym_363 n C₀ : ℝ) ^ k' := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hB1 hk'
  have hc : 18 ≤ s.J⁻¹ ^ 5 * s.aux_sym_363 n C₀ := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) aux_sym_5952 15, pow_pos h_step_35628 5]
  refine ⟨s.aux_le_lem_3922 _ _ _, s.aux_le_lem_3922 _ _ _, fun X hX => (hs _ X (hb k' (by omega)) hX).2 p,
    fun Y hY => (hs _ Y (hb k (by omega)) hY).2 p, ?_, ?_⟩
  · simp only [Sc.aux_decl_53]; push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ s.J⁻¹ ^ 5),
      mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (s.aux_sym_363 n C₀ : ℝ) ^ k),
      one_le_pow₀ (n := k) hB1, (by positivity : 0 ≤ s.J⁻¹ ^ 5)]
  · have h_step_21241 : 8 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h_step_35628]; exact aux_sym_5952
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 h_step_35628.le) 4]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5947
