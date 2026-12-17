import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial NumberField Height Module Real aux_sym_5167.V.aux_sym_7037 AuxNs2938 aux_sym_279

private theorem aux_le_lem_9999 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + b + 2 ≤ G b ∧ b * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

private theorem aux_le_lem_4105 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b.factorial ≤ G b :=
  (Nat.factorial_le_pow b).trans ((Nat.pow_le_pow_left (by omega) b).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)))

private theorem aux_le_lem_82 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (s : ℕ) : G^[k] s ≤ G' s :=
  (hL.1.1.monotone_iterate_of_le_map (by have := aux_le_lem_9999 hL.1 s; omega) hk).trans (hL.2 s)

private theorem aux_sym_10705 {g g' : ℕ} {ι K : Type} [CommRing K] {y : ι → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem aux_lem_6294 {n : ℕ} {X : aux_sym_6047 n} {E : Type} [Field E] {z : aux_sym_3292 X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.AuxNs4317 z e') : X.AuxNs4317 z e :=
  fun f hf => hz f (aux_sym_10705 h hf)

private theorem aux_sym_6756 {n r : ℕ} {X : aux_sym_6047 n} {s s' : ℕ} {e : Fin r → X.K} (h : s ≤ s') (he : X.AuxStruct302 s e) :
    X.AuxStruct302 s' e :=
  ⟨he.1.trans h, fun i => aux_sym_10705 h (he.2 i)⟩

private theorem aux_lem_1487 {n : ℕ} {X : aux_sym_6047 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : aux_sym_3292 X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : X.Over z F s' := by
  obtain ⟨hn, hτ, r, w, hw, hgen, hadj⟩ := hz
  exact ⟨hn.trans h, hτ, r, w, aux_sym_6756 h hw, hgen, hadj⟩

private theorem aux_lem_14804 {n : ℕ} {X : aux_sym_6047 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : aux_sym_3292 X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : AuxNs4866 s' X.τ := by
  obtain ⟨hn, -, r, w, ⟨hr, hw⟩, hgen, -⟩ := hz
  exact ⟨X.basis.1, hn.trans h, r, hr.trans h, w, fun l => aux_sym_10705 h (hw l), hgen⟩

private theorem aux_lem_27015 {n : ℕ} {X : aux_sym_6047 n} {E : Type} [Field E] [NumberField E]
    {P : ∀ {r : ℕ}, (Fin r → X.K) → ℕ → X.K → Prop} {val : X.K → E} {w : aux_sym_9762 E} {s s' m : ℕ} {b : X.K}
    (h : s ≤ s') (hb : X.aux_sym_6738 P val w s m b) : X.aux_sym_6738 P val w s' m b := by
  obtain ⟨aux_sym_989, hbs, r, t, ht, h_step_50472, hP⟩ := hb
  exact ⟨aux_sym_989, aux_sym_10705 h hbs, r, t, aux_sym_6756 h ht, h_step_50472, hP⟩

private theorem of_number_field_place_lem_24 {n : ℕ} {X : aux_sym_6047 n} {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
    {z : aux_sym_3292 X.K E} {v : FinitePlace E} {s s' m : ℕ} {b : X.K} (h : s ≤ s') (hb : X.auxDef_6210 z F v s m b) :
    X.auxDef_6210 z F v s' m b := by
  obtain ⟨Y, ι, r, w, b', hι, hw, hgen, h_step_44515, hb', hat⟩ := hb
  exact ⟨Y, ι, r, w, b', hι, aux_sym_6756 h hw, hgen, h_step_44515, hb', aux_lem_27015 h hat⟩

private theorem of_number_field_place_lem_12 (hM : intermediateFieldRingHomComapDef_2) {n : ℕ} {X : aux_sym_6047 n} {F E : Type} [Field F] [Field E]
    [NumberField E] [Algebra F E] {z : aux_sym_3292 X.K E} {v : FinitePlace E} {s m : ℕ} {b : X.K}
    (hb : X.auxDef_6210 z F v s m b) : aux_sym_9536 s X.τ b := by
  obtain ⟨Y, ι, -, -, b', hι, -, -, -, rfl, hat⟩ := hb
  exact (((hM n X).1 Y ι hι).2.2.1 s b').2 hat.2.1

private theorem aux_lem_13589 {n : ℕ} (X : aux_sym_6047 n) (l : Fin n) : aux_sym_9536 2 X.τ (X.τ l) := by
  have hX : ∀ i, aux_sym_388 1 (MvPolynomial.X i : MvPolynomial (Option (Fin n)) ℤ) :=
    (aux_lem_31905 (Option (Fin n)) (Option (Fin n)) 1 1 0 0).2.2.1
  have hneg := (aux_lem_31905 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (hX _)
  have hsum := (aux_lem_31905 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none)
    (-MvPolynomial.X (some l))).2.2.2.2.2.1 (hX none) hneg
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), ?_, by rw [sub_eq_add_neg]; exact hsum, by simp⟩
  exact sub_ne_zero.mpr ((MvPolynomial.X_injective (R := ℤ)).ne (by simp))

private theorem norm_eq_of_number_field_lem {E : Type} [Field E] [NumberField E] (w : aux_sym_9762 E) : w.norm 1 = 1 := by
  cases w <;> simp [aux_sym_9762.norm]

private theorem aux_sym_5700 (hP : AuxNs1230) {n : ℕ} {X : aux_sym_6047 n} {E : Type} [Field E] [NumberField E]
    (z : aux_sym_3292 X.K E) : 0 ≤ X.aux_decl_136 z := by
  have hx1 : (Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  unfold aux_sym_6047.aux_decl_136
  rw [(hP E).2.2.2.2 (Fin (n + 1)) _ hx1]
  refine finsum_nonneg fun w => Real.log_nonneg ?_
  have h0 : w.norm ((Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) 0) = 1 := by simp [norm_eq_of_number_field_lem]
  exact h0 ▸ le_ciSup (f := fun i => w.norm ((Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) i))
    (Set.finite_range _).bddAbove 0

private theorem aux_lem_21287 {n : ℕ} {X : aux_sym_6047 n} {E : Type} [Field E] [NumberField E] {z : aux_sym_3292 X.K E} {w : aux_sym_9762 E}
    {m : ℕ} {b : X.K} {c : ℝ} (hc0 : 0 ≤ c) (hb : log (w.norm (z.val b)) ≤ c)
    (hτ : ∀ l, log (w.norm (z.val (X.τ l))) ≤ c) : 0 ≤ X.aux_sym_889 z w m b ∧ X.aux_sym_889 z w m b ≤ (1 + 2 * m * n) * c := by
  have hpos : ∀ x : ℝ, log x ≤ c → log⁺ x ≤ c := fun x hx => by
    rw [Real.posLog_def]
    exact max_le hc0 hx
  have h2 : ∑ l, log⁺ (w.norm (z.val (X.τ l))) ≤ n * c := by
    calc _ ≤ ∑ _l : Fin n, c := Finset.sum_le_sum fun l _ => hpos _ (hτ l)
      _ = n * c := by simp
  have h3 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (X.τ l))) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  have h1 := hpos _ hb
  have hm : (0 : ℝ) ≤ 2 * m := by positivity
  unfold aux_sym_6047.aux_sym_889
  constructor
  · have := mul_nonneg hm h3
    linarith [Real.posLog_nonneg (x := w.norm (z.val b))]
  · have := mul_le_mul_of_nonneg_left h2 hm
    linarith

private theorem aux_lem_32100 {α : Type} {f : α → ℝ} (r : ℝ) (h : f.support.Finite) :
    (fun a => r * f a).support.Finite :=
  h.subset fun a ha h0 => ha (by simp only [h0, mul_zero])

private theorem sum_eq_lem_802 {α β : Type} {c : β → ℝ} (hc : c.support.Finite) :
    ∑ᶠ w : α ⊕ β, Sum.elim (fun _ => (0 : ℝ)) c w = ∑ᶠ v, c v := by
  rw [finsum_eq_sum c hc, finsum_eq_sum_of_support_subset _ (s := hc.toFinset.map Function.Embedding.inr) ?_]
  · rw [Finset.sum_map]
    rfl
  · rintro (a | v) h
    · simp at h
    · simpa using h

theorem aux_lem_28539 : auxDef_14144 := by
  intro hP hM hB G G' hL h_step_55255 h_step_44322 h_step_15831 aux_sym_10652 s
  have hG := hL.1
  set s₁ := s + 2 with hs₁
  set s₂ := 2 * (1 + 2 * (s * s)) * G s₁ with hs₂
  set s₃ := G s₂ with hs₃
  have hb := aux_le_lem_9999 hG
  set a₁ := G s with ha₁
  set a₂ := G a₁ with ha₂
  set a₃ := G a₂ with ha₃
  set a₄ := G a₃ with h_step_19746
  set a₅ := G a₄ with h_step_2460
  set a₆ := G a₅ with h_step_40617
  set a₇ := G a₆ with h_step_25328
  set a₈ := G a₇ with h_step_38242
  have h₀ := hb s
  have h₁ := hb a₁
  have h₂ := hb a₂
  have h₃ := hb a₃
  have h₆ := hb a₆
  have h₇ := hb a₇
  have h₈ := hb a₈
  have hA : s₁ + 2 ≤ G s₁ := by have := hb s₁; omega
  have e2 : G s₁ ≤ a₂ := hG.1 (by omega)
  have hk : 2 * (1 + 2 * (s * s)) ≤ a₃ := by omega
  have aux_sym_3490 : s₂ ≤ a₄ := (Nat.mul_le_mul hk (e2.trans (by omega))).trans h₃.2
  have aux_sym_10256 : s₃ ≤ a₅ := hG.1 aux_sym_3490
  have aux_sym_6523 : G s₃ ≤ a₆ := hG.1 aux_sym_10256
  have h_step_35847 : (G s₂).factorial ≤ a₆ := (aux_le_lem_4105 hG s₃).trans aux_sym_6523
  have hBC : s₂ + 2 ≤ s₃ := by have := hb s₂; omega
  have hAB : G s₁ ≤ s₂ := Nat.le_mul_of_pos_left _ (by positivity)
  have hsa : s ≤ a₆ := by
    have := hb a₄; have := hb a₅; omega
  have aux_sym_2344 : s * G s₃ ≤ G a₆ := (Nat.mul_le_mul hsa aux_sym_6523).trans h₆.2
  have h_step_43733 : s * s ≤ G a₆ := (Nat.mul_le_mul hsa hsa).trans h₆.2
  have h_step_23250 : s * s * ((G s₂).factorial + s) ≤ G a₇ := (Nat.mul_le_mul h_step_43733 (by omega)).trans h₇.2
  have aux_sym_5791 : s * G s₃ + s * s * ((G s₂).factorial + s) + s ≤ G a₈ := by omega
  have hC : s * G s₃ + s * s * ((G s₂).factorial + s) + s ≤ G' s := aux_sym_5791.trans (aux_le_lem_82 hL (k := 9) (by norm_num) s)
  have h_step_19131 : G s₁ ≤ G' s := e2.trans (aux_le_lem_82 hL (k := 2) (by norm_num) s)
  have h_step_55845 : G s₂ ≤ G' s := aux_sym_10256.trans (aux_le_lem_82 hL (k := 5) (by norm_num) s)
  have h_step_48499 : G s₃ ≤ G' s := aux_sym_6523.trans (aux_le_lem_82 hL (k := 6) (by norm_num) s)
  refine ⟨(G s₂).factorial, Nat.factorial_dvd_factorial (by omega), ?_⟩
  intro n m X F E _ _ _ _ _ _ z S b hO hm0 hms hd hz h_step_24276 h_step_11911 hinf hfin
  set N := (G s₂).factorial with hN
  have hn : n ≤ s := hO.1
  have hz₁ : X.AuxNs4317 z (G s₁) := aux_lem_6294 h_step_19131 hz
  have hz₂ : X.AuxNs4317 z (G s₂) := aux_lem_6294 h_step_55845 hz
  have h_step_28786 : X.AuxNs4317 z (G s₃) := aux_lem_6294 h_step_48499 hz
  have h_step_13417 : AuxNs4866 s₂ X.τ := aux_lem_14804 (by omega) hO
  have h_step_18286 : AuxNs4866 s₃ X.τ := aux_lem_14804 (by omega) hO
  obtain ⟨c, h_step_54472, hc, h_step_48676⟩ := hB F E S N h_step_24276 (Nat.factorial_pos _)
  obtain ⟨aux_sym_6792, h_step_5816, h_step_37333, h_step_48520⟩ := h_step_55255 s₁ n X E z (by omega) hz₁
  have hbs : ∀ w, aux_sym_9536 s X.τ (b w) := by
    rintro (v | v)
    · exact (hinf v).2.1
    · by_cases h : v ∈ aux_sym_325 E S ∨ v (N : E) ≠ 1
      · exact ((hfin v).1 h).2.1
      · push Not at h
        exact of_number_field_place_lem_12 hM ((hfin v).2 h.1 h.2)
  let P : aux_sym_9762 E → ℝ := fun w => X.aux_sym_889 z w m (b w)
  let cc : aux_sym_9762 E → ℝ := Sum.elim (fun _ => 0) c
  let ℓ : aux_sym_9762 E → ℝ := fun w => (log (w.norm (z.val (b w))) - P w / (s₂ + 1)) / m - cc w
  have h_step_5868 : ∀ w, 0 ≤ P w ∧ P w ≤ (1 + 2 * m * n) * aux_sym_6792 w := fun w =>
    aux_lem_21287 (h_step_48520 w).1 ((h_step_48520 w).2 _ (aux_sym_10705 (by omega) (hbs w)))
      (fun l => (h_step_48520 w).2 _ (aux_sym_10705 (by omega) (aux_lem_13589 X l)))
  have h_step_8699 : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have aux_sym_5417 : ∀ w, X.aux_sym_6738 X.AuxNs4408 z.val w s m (b w) → cc w = w.aux_sym_4393 →
      ∃ u, X.AuxNs564 s₃ u ∧ ℓ w ≤ X.normLogDef z w u + log (w.bound (aux_decl_18 s₃)) := by
    intro w hw h_step_19795
    obtain ⟨u, hu, hle⟩ := (h_step_44322 s₂ n m X (b w) E z w h_step_13417 (by omega) hz₂).1 (aux_lem_27015 (by omega) hw)
    refine ⟨u, hu, ?_⟩
    have aux_sym_989 : 0 ≤ log (w.bound (aux_decl_18 s₃)) := Real.log_nonneg ((hP E).2.1 w _ 1).1
    have hmb : log (w.bound (aux_decl_18 s₃)) ≤ m * log (w.bound (aux_decl_18 s₃)) := le_mul_of_one_le_left aux_sym_989 hm1
    have hP0 : 0 ≤ P w / (s₂ + 1) := div_nonneg (h_step_5868 w).1 (by positivity)
    show (log (w.norm (z.val (b w))) - P w / (s₂ + 1)) / m - cc w ≤ _
    rw [h_step_19795, sub_le_iff_le_add, div_le_iff₀ h_step_8699]
    linarith
  have hfr : ∀ w, ∃ u, X.AuxNs564 s₃ u ∧ ℓ w ≤ X.normLogDef z w u + log (w.bound (aux_decl_18 s₃)) := by
    rintro (v | v)
    · exact aux_sym_5417 _ (hinf v) rfl
    · by_cases h : v ∈ aux_sym_325 E S ∨ v (N : E) ≠ 1
      · exact aux_sym_5417 _ ((hfin v).1 h) ((hc v).1 h)
      · push Not at h
        obtain ⟨u, c', hu, hc', hle⟩ := h_step_15831 s₂ n m X (b (.inr v)) F E z v (aux_lem_1487 (by omega) hO) (by omega) hz₂
          h.2 (of_number_field_place_lem_24 (by omega) ((hfin v).2 h.1 h.2))
        refine ⟨u, hu, ?_⟩
        have hcc : c' ≤ c v := by
          rcases hc' with ⟨rfl, aux_sym_4750⟩ | h_step_47666
          · exact (hc v).2.1 aux_sym_4750
          · exact (hc v).2.2 c' h_step_47666
        have aux_sym_989 : 0 ≤ log (aux_sym_9762.bound (.inr v : aux_sym_9762 E) (aux_decl_18 s₃)) := Real.log_nonneg ((hP E).2.1 _ _ 1).1
        have aux_sym_2239 := mul_le_mul_of_nonneg_left hcc h_step_8699.le
        show (log (v (z.val (b (.inr v)))) - X.aux_sym_889 z (.inr v) m (b (.inr v)) / (s₂ + 1)) / m - c v ≤ _
        rw [sub_le_iff_le_add, div_le_iff₀ h_step_8699]
        have := mul_nonneg h_step_8699.le aux_sym_989
        linarith
  have h_step_35419 : cc.support.Finite := (h_step_54472.image Sum.inr).subset (by
    rintro (a | v) h
    · simp [cc] at h
    · exact ⟨v, h, rfl⟩)
  have h_step_28750 : P.support.Finite := h_step_5816.subset fun w hw h0 =>
    hw (le_antisymm (by simpa [h0] using (h_step_5868 w).2) (h_step_5868 w).1)
  have h_step_11725 : (fun w : aux_sym_9762 E => log (w.norm (z.val (b w)))).support.Finite :=
    h_step_11911.subset fun w hw h1 => hw (by simp only [h1, Real.log_one])
  have h_step_9624 : ℓ.support.Finite := by
    refine ((h_step_11725.union h_step_28750).union h_step_35419).subset fun w hw => ?_
    by_contra hw'
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hw'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw'
    exact hw (by simp [ℓ, h1, h2, h3])
  have h_step_7688 := aux_sym_10652 s₃ n X E z h_step_18286 (by omega) h_step_28786 ℓ h_step_9624 hfr
  have h_step_31253 : (fun w : aux_sym_9762 E => log (w.norm (z.val (b w)))) =
      fun w => (m : ℝ) * ℓ w + ((m : ℝ) * cc w + ((s₂ : ℝ) + 1)⁻¹ * P w) := by
    funext w
    simp only [ℓ]
    field_simp
    ring
  have hcc : ∑ᶠ w, cc w = ∑ᶠ v, c v := sum_eq_lem_802 h_step_54472
  have hsum : ∑ᶠ w : aux_sym_9762 E, log (w.norm (z.val (b w))) =
      m * ∑ᶠ w, ℓ w + (m * ∑ᶠ v, c v + ((s₂ : ℝ) + 1)⁻¹ * ∑ᶠ w, P w) := by
    rw [h_step_31253, finsum_add_distrib (aux_lem_32100 _ h_step_9624)
        (((aux_lem_32100 _ h_step_35419).union (aux_lem_32100 _ h_step_28750)).subset
          (Function.support_add _ _)),
      finsum_add_distrib (aux_lem_32100 _ h_step_35419) (aux_lem_32100 _ h_step_28750),
      ← mul_finsum, ← mul_finsum, ← mul_finsum, hcc]
  have hh := aux_sym_5700 hP z
  have h_step_4334 : ∑ᶠ w, P w ≤ (1 + 2 * m * n) * (G s₁ * (finrank ℚ E + X.aux_decl_136 z)) :=
    calc ∑ᶠ w, P w ≤ ∑ᶠ w, (1 + 2 * m * n : ℝ) * aux_sym_6792 w :=
          finsum_le_finsum h_step_28750 (aux_lem_32100 _ h_step_5816) fun w => (h_step_5868 w).2
      _ = (1 + 2 * m * n) * ∑ᶠ w, aux_sym_6792 w := (mul_finsum _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_37333 (by positivity)
  have hdr : (finrank ℚ E : ℝ) ≤ s := by exact_mod_cast hd
  have h_step_37784 : (m : ℝ) ≤ s := by exact_mod_cast hms
  have hEF : (finrank F E : ℝ) ≤ finrank ℚ E := by
    have : finrank F E ≤ finrank ℚ E := by
      rw [← Module.finrank_mul_finrank ℚ F E]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact_mod_cast this
  have f1 : (m : ℝ) * (X.aux_decl_136 z / (s₃ + 1)) ≤ X.aux_decl_136 z / 2 := by
    have h2 : 2 * G s₁ ≤ s₂ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 2 (by positivity))
    have h3 : (2 * s + 2 : ℝ) ≤ s₃ := by exact_mod_cast (by omega : 2 * s + 2 ≤ s₃)
    have h4 : (m : ℝ) / (s₃ + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (m : ℝ) * (X.aux_decl_136 z / (s₃ + 1)) = X.aux_decl_136 z * (m / (s₃ + 1)) := by ring
      _ ≤ X.aux_decl_136 z * (1 / 2) := mul_le_mul_of_nonneg_left h4 hh
      _ = X.aux_decl_136 z / 2 := by ring
  have f2 : ((s₂ : ℝ) + 1)⁻¹ * ((1 + 2 * m * n) * (G s₁ * (finrank ℚ E + X.aux_decl_136 z))) ≤
      (finrank ℚ E + X.aux_decl_136 z) / 2 := by
    have hk : (1 + 2 * m * n) * G s₁ * 2 ≤ s₂ := by
      have : m * n ≤ s * s := Nat.mul_le_mul hms hn
      calc (1 + 2 * m * n) * G s₁ * 2 = 2 * (1 + 2 * (m * n)) * G s₁ := by ring
        _ ≤ 2 * (1 + 2 * (s * s)) * G s₁ := Nat.mul_le_mul_right _ (by omega)
    have hk' : ((1 + 2 * m * n : ℝ)) * G s₁ * 2 ≤ s₂ + 1 := by
      have : (((1 + 2 * m * n) * G s₁ * 2 : ℕ) : ℝ) ≤ s₂ := by exact_mod_cast hk
      push_cast at this
      linarith
    have h_step_53698 : (0 : ℝ) ≤ finrank ℚ E + X.aux_decl_136 z := by positivity
    rw [inv_mul_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hk' h_step_53698
    linarith
  have aux_sym_2616 : (m : ℝ) * G s₃ ≤ s * G s₃ := mul_le_mul_of_nonneg_right h_step_37784 (Nat.cast_nonneg _)
  have aux_sym_9157 : (m : ℝ) * (finrank ℚ E * (log N + log (finrank F E))) ≤ s * s * (N + s) := by
    have h_step_8977 : log (N : ℝ) ≤ N := Real.log_le_self (Nat.cast_nonneg _)
    have h_step_14147 : log (finrank F E : ℝ) ≤ finrank F E := Real.log_le_self (Nat.cast_nonneg _)
    have hY : log (N : ℝ) + log (finrank F E) ≤ N + s := by linarith
    have h_step_23904 : (m : ℝ) * finrank ℚ E ≤ s * s := mul_le_mul h_step_37784 hdr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc (m : ℝ) * (finrank ℚ E * (log N + log (finrank F E))) = (m * finrank ℚ E) * (log N + log (finrank F E)) := by
          ring
      _ ≤ (m * finrank ℚ E) * (N + s) := mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ (s * s) * (N + s) := mul_le_mul_of_nonneg_right h_step_23904 (by positivity)
  have h_step_2826 : (s : ℝ) * G s₃ + s * s * (N + s) + s ≤ G' s := by exact_mod_cast hC
  have g1 := mul_le_mul_of_nonneg_left h_step_7688 h_step_8699.le
  have g2 : (m : ℝ) * ∑ᶠ v, c v ≤ m * (finrank F E * (primeSum_2 S + log |(discr F : ℝ)|) +
      finrank ℚ E * (log N + log (finrank F E)) - log |(discr E : ℝ)|) :=
    mul_le_mul_of_nonneg_left (by linarith) h_step_8699.le
  have aux_sym_8244 := mul_le_mul_of_nonneg_left h_step_4334 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ s₂ + 1))
  rw [hsum]
  linarith

end aux_sym_5167.aux_sym_7962.Cone
