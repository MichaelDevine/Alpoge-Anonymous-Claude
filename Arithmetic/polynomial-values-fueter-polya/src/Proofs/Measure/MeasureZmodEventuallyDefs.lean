module

public import Proofs.Measure.MeasureZmodPrime3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5947
open aux_sym_10020 AuxNs1721

structure AuxNs6858 (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  aux_sym_4175 : 2 ≤ q'
  aux_sym_1480 : ∀ X : aux_sym_1797 → ZMod q, AuxNs2909 X → ∃ E : aux_sym_1797 → ZMod m, AuxNs2909 E ∧ aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 X) ω) ≤ 2 * s.J⁻¹ ^ 5
  aux_sym_531 : ∀ Y : aux_sym_1797 → ZMod q', AuxNs2909 Y → ∃ E : aux_sym_1797 → ZMod m, AuxNs2909 E ∧ aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem of_zmod_lem_214 {q : ℕ} (X : aux_sym_1797 → ZMod q) : auxDef_10189 (aux_sym_1850 X) X := by aux_lem_18450

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev aux_sym_3073 (v : ℕ) : aux_sym_1797 → ZMod q := aux_decl_574 (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem aux_lem_23913 {Δ : Type} {Z : aux_sym_1797 → Δ} (hX : auxDef_10189 B.X Z) (hY : auxDef_10189 B.Y Z) (v : ℕ) : auxDef_10189 (aux_sym_3073 B v) Z :=
  fun ω ω' e => by simp only [aux_sym_3073, B.aux_sym_3776, aux_sym_76, aux_sym_1850, hX ω ω' e, hY ω ω' e]
omit [NeZero q] [NeZero q'] in
theorem aux_lem_15124 (v : ℕ) : auxDef_10189 (aux_sym_352 B.X B.Y) (aux_sym_352 B.Y (aux_sym_3073 B v)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  simp only [aux_sym_3073, B.aux_sym_3776, aux_sym_76, aux_sym_1850, e₁, add_left_inj] at e₂
  exact Prod.ext e₂ e₁
omit [NeZero q] [NeZero q'] in
theorem aux_lem_5130 {X : Type} [MulAction auxDef_4947 X] {z : X} (hz : aux_sym_34 (aux_sym_352 B.X B.Y) z) (v : ℕ) :
    aux_sym_34 (aux_sym_352 B.X B.Y) (B.g v • z) := (hz.smul (B.g v)).mono
  (aux_lem_27302 (aux_lem_23913 B (aux_sym_10186 _ _) (aux_sym_2975 _ _) v) 
    (aux_lem_5839 (fun ω ω' e => (congrFun (B.aux_sym_2423 v) ω).trans (e.trans (congrFun (B.aux_sym_2423 v) ω').symm)) (aux_sym_2975 _ _)))
omit [NeZero q] [NeZero q'] in
theorem eq_of_zmod_lem_72 {g : auxDef_4947} {X₀ : aux_sym_1797 → ZMod q} (hX : aux_decl_574 g B.X = fun ω => B.X ω + X₀ ω) (hY : aux_decl_574 g B.Y = B.Y)
    (v : ℕ) : aux_decl_574 g (aux_sym_3073 B v) = fun ω => aux_sym_3073 B v ω + X₀ ω := funext fun ω => by
  have e₁ : B.X (g.1.symm ω) = B.X ω + X₀ ω := congrFun hX ω
  have e₂ : B.Y (g.1.symm ω) = B.Y ω := congrFun hY ω
  rw [aux_sym_3073, B.aux_sym_3776]
  simp only [aux_decl_574, Function.comp_apply, aux_sym_76, aux_sym_1850, e₁, e₂]
  ring

variable (h : AuxNs6858 s m q q')
include h
theorem AuxNs6858.aux_lem_10075 (v : ℕ) : AuxNs2909 (aux_sym_352 (aux_sym_3073 B v) B.Y) := by
  have := (B.aux_sym_4795 h.two h.aux_sym_4175).aux_decl_574 (B.g v)
  rwa [show aux_decl_574 (B.g v) (aux_sym_352 B.X B.Y) = aux_sym_352 (aux_sym_3073 B v) (aux_decl_574 (B.g v) B.Y) from rfl, B.aux_sym_2423] at this
theorem AuxNs6858.aux_le_lem_1687 : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap
theorem AuxNs6858.aux_le_lem_4354 {v : ℕ} (aux_sym_6589 : v ≤ 6) :
    aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_3073 B v) ω ≠ aux_sym_1850 B.X ω + v * aux_sym_1850 B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨h_step_15480, -, i⟩ := aux_sym_3104.1 (B.aux_sym_4795 h.two h.aux_sym_4175)
  rw [aux_sym_3073, B.aux_sym_3776]
  refine (aux_sym_4249.aux_sym_1256.aux_le_lem_4354 h_step_15480 (aux_lem_22720 i (by aux_lem_18450)) (m := 6 * q') fun ω => ?_).trans h.wrap
  rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast aux_sym_6589) (le_of_zmod_lem_42 _ ω) (abs_nonneg _) (by norm_num)
theorem AuxNs6858.le_of_zmod_lem_77 {E₁ E₂ : aux_sym_1797 → ZMod m} {a b : ℝ} (h₁ : aux_sym_297 (fun ω => E₁ ω ≠ aux_sym_4713 m (aux_sym_1850 B.X) ω) ≤ a)
    (h₂ : aux_sym_297 (fun ω => E₂ ω ≠ aux_sym_4713 m (aux_sym_1850 B.Y) ω) ≤ b) {v : ℕ} (aux_sym_6589 : v ≤ 6) :
    aux_sym_297 (fun ω => aux_decl_292 E₁ E₂ v ω ≠ aux_sym_4713 m (aux_sym_1850 (aux_sym_3073 B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  aux_le_lem_2945 (aux_le_lem_3054 h₁ h₂) (h.aux_le_lem_4354 B aux_sym_6589) fun ω e e' => by
    simp only [not_or, not_not, aux_sym_4713] at e e' ⊢
    simp [aux_decl_292, e.1, e.2, e']
theorem AuxNs6858.aux_lem_4899 {E E₂ : aux_sym_1797 → ZMod m} {a b : ℝ} (h₁ : aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 (aux_sym_3073 B 6)) ω) ≤ a)
    (h₂ : aux_sym_297 (fun ω => E₂ ω ≠ aux_sym_4713 m (aux_sym_1850 B.Y) ω) ≤ b) :
    aux_sym_297 (fun ω => aux_decl_292 E E₂ (-6) ω ≠ aux_sym_4713 m (aux_sym_1850 B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  aux_le_lem_2945 (aux_le_lem_3054 h₁ h₂) (h.aux_le_lem_4354 B le_rfl) fun ω e e' => by
    simp only [not_or, not_not, aux_sym_4713] at e e' ⊢
    simp [aux_decl_292, e.1, e.2, e']
theorem AuxNs6858.of_zmod_lem_56 {E : aux_sym_1797 → ZMod m} {v : ℕ} (hE : aux_sym_7357 s E (aux_sym_1850 (aux_sym_3073 B v))) : aux_sym_7357 s (aux_decl_574 (B.g v)⁻¹ E) (aux_sym_1850 B.X) := by
  have := hE.aux_decl_574 ((aux_sym_3104.1 (h.aux_lem_10075 B v)).1.1.aux_decl_1006 (of_zmod_lem_214 _)) (B.g v)⁻¹
  rwa [show aux_decl_574 (B.g v)⁻¹ (aux_sym_1850 (aux_sym_3073 B v)) = aux_sym_1850 (aux_decl_574 (B.g v)⁻¹ (aux_sym_3073 B v)) from rfl, aux_eq_lem_908] at this
theorem AuxNs6858.aux_lem_30928 : Loc (aux_sym_1850 B.Y) := (B.aux_sym_4795 h.two h.aux_sym_4175).1.aux_decl_1006 (by aux_lem_18450)
theorem AuxNs6858.of_zmod_lem_197 {E : aux_sym_1797 → ZMod m} (hE : aux_sym_7357 s E (aux_sym_1850 B.Y)) (v : ℕ) : aux_sym_7357 s (aux_decl_574 (B.g v)⁻¹ E) (aux_sym_1850 B.Y) := by
  have := hE.aux_decl_574 (h.aux_lem_30928 B) (B.g v)⁻¹
  rwa [show aux_decl_574 (B.g v)⁻¹ (aux_sym_1850 B.Y) = aux_sym_1850 (aux_decl_574 (B.g v)⁻¹ B.Y) from rfl,
    show aux_decl_574 (B.g v)⁻¹ B.Y = B.Y from (congrArg _ (B.aux_sym_2423 v).symm).trans (aux_eq_lem_908 _ _)] at this
end Box

theorem aux_le_lem_6910 (v : Fin 3) : aux_sym_1186 v ≤ 6 := by revert v; decide
theorem le_of_zmod_lem_28 {s : Sc} {m : ℕ} [NeZero m] {E E' : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} (h : aux_sym_7357 s E V) (h' : aux_sym_7357 s E' V) :
    aux_sym_297 (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 :=
  two_mul (s.J⁻¹ ^ 4) ▸ aux_le_lem_2945 h.2 h'.2 fun _ e e' => not_not.2 ((not_not.1 e).trans (not_not.1 e').symm)
theorem of_zmod_lem_5 {s : Sc} {m : ℕ} [NeZero m] {E : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} (h : aux_sym_7357 s E V) {Δ : Type}
    {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hV : auxDef_10189 V Z) {g : auxDef_4947} (hg : aux_decl_574 g Z = Z) : aux_sym_7357 s (aux_decl_574 g E) V :=
  aux_eq_lem_16666 hg hV ▸ h.aux_decl_574 (aux_sym_5944.aux_decl_1006 hV) g

theorem eventually_le_lem_65 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [eventually_le_lem_14 7] with s aux_sym_5952 p
  exact_mod_cast (aux_sym_5952.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem eventually_lem_11 (n C₀ : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J,
    AuxNs149 ((p.1 : ℕ) ^ n) s.lam s.aux_sym_36 (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [eventually_lem_13, eventually_le_lem_22 1, aux_lem_1510 (n * (C₀ + 1)), aux_lem_28924 1 2, eventually_le_lem_19 80, eventually_le_lem_14 2] with
    s ⟨ht, aux_sym_3877, h_step_17263⟩ aux_sym_2300 hn hl h80 aux_sym_5952 p
  have h_step_35628 : 0 < s.J := by linarith
  have h_step_17229 : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have aux_sym_5854 : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  have aux_sym_6188 : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * s.t) := by gcongr
      _ ≤ s.t ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨h_step_17229.le, by unfold Sc.aux_sym_36; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, aux_sym_6188⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith [show Real.log s.J = s.t from rfl]))
      (inv_le_one_of_one_le₀ (by linarith [show Real.log s.J = s.t from rfl]))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := aux_sym_2300 _ _ (by positivity) share (aux_sym_6188.trans (by linarith))
    rw [Sc.aux_sym_1530, pow_one, pow_one, ← le_div_iff₀' h_step_17229] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem eventually_le_lem_17 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    AuxNs6858 s ((p.1 : ℕ) ^ n) (s.aux_decl_53 n C₀ k') (s.aux_decl_53 n C₀ k) := by
  filter_upwards [zmod_eventually_le_lem_11 n (C₀ := C₀) (by omega), eventually_le_lem_39 n (C₀ := C₀) (by omega), eventually_le_lem_14 18] with
    s aux_sym_1480 ⟨_, _, base⟩ aux_sym_5952 p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.aux_sym_363 n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.aux_sym_363 n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have aux_sym_7684 : ∀ i, 1 ≤ i → s.aux_sym_363 n C₀ ≤ s.aux_decl_53 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.aux_le_lem_3922 _ _ _, s.aux_le_lem_3922 _ _ _, fun X hX => (aux_sym_1480 _ X (aux_sym_7684 k' (by omega)) hX).2 p,
    fun Y hY => (aux_sym_1480 _ Y (aux_sym_7684 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.aux_decl_53 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.aux_decl_53, Sc.aux_decl_53]
    push_cast
    have pow : (1 : ℝ) ≤ s.aux_sym_363 n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.aux_sym_363 n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.aux_sym_363 n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.aux_sym_363 n C₀ : ℝ) ^ k * s.aux_sym_363 n C₀ := by gcongr
      _ ≤ (s.aux_sym_363 n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)

end aux_sym_4249.aux_sym_1256.AuxNs5947
