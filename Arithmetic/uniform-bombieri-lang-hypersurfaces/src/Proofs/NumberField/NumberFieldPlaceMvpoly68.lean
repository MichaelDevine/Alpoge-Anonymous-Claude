import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial NumberField Height Module Real aux_sym_5167.V.aux_sym_7037 AuxNs2938 aux_sym_279

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, he⟩

private lemma aux_sym_6756 {n r : ℕ} {X : aux_sym_6047 n} {e : Fin r → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.AuxStruct302 s e) :
    X.AuxStruct302 s' e :=
  ⟨he.1.trans h, fun i => aux_sym_10705 h (he.2 i)⟩

private lemma aux_sym_5411 {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} {g g' : ℕ} (h : g ≤ g')
    (hz : AuxNs4866 g z) : AuxNs4866 g' z := by
  obtain ⟨hi, hn, k, hk, w, hw, hg⟩ := hz
  exact ⟨hi, hn.trans h, k, hk.trans h, w, fun l => aux_sym_10705 h (hw l), hg⟩

private lemma aux_sym_7553 {Q : System} {s s' : ℕ} (h : s ≤ s') (hQ : Q.AuxNs32 s) : Q.AuxNs32 s' :=
  ⟨hQ.1.trans h, fun i => ⟨aux_sym_6714 h (hQ.2 i).1,
    fun S => ⟨aux_sym_6714 h ((hQ.2 i).2 S).1, aux_sym_6714 h ((hQ.2 i).2 S).2⟩⟩⟩

private lemma aux_lem_20275 {Q : System} {n : ℕ} {X : aux_sym_6047 n} {x : Fin Q.N → X.K} {s s' : ℕ} (h : s ≤ s')
    (hx : Q.AuxNs1374 X s x) : Q.AuxNs1374 X s' x := by
  obtain ⟨hQ, aux_sym_2720, ⟨h1, h2, h3, h4, h5⟩, hz⟩ := hx
  refine ⟨aux_sym_7553 h hQ, aux_sym_5411 h aux_sym_2720, ⟨h1, h2, h3.trans (by exact_mod_cast h), h4, h5⟩, fun w hw => ?_⟩
  obtain ⟨hf, hd⟩ := hz w hw
  exact ⟨aux_sym_6756 h hf, fun p hp => (hd p hp).imp fun a ha => ⟨aux_sym_10705 h ha.1, ha.2⟩⟩

private lemma aux_lem_23962 {Q : System} {n : ℕ} {X : aux_sym_6047 n} {x : Fin Q.N → X.K} {s s' m j L : ℕ} {f : X.K}
    (h : s' ≤ s) (hf : Q.AuxNs6166 X x s m j L f) : Q.AuxNs6166 X x s' m j L f := by
  intro p a ha hp aux_sym_10975
  obtain ⟨h1, h2⟩ := hf p a ha hp (aux_sym_10705 h aux_sym_10975)
  exact ⟨fun r t ht hb => h1 r t (aux_sym_6756 h ht) hb, h2⟩

private lemma aux_lem_21640 {n : ℕ} {X : aux_sym_6047 n} {E : Type} [Field E] {z : aux_sym_3292 X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.AuxNs4317 z e) : X.AuxNs4317 z e' :=
  fun f hf => hz f (aux_sym_10705 h hf)

private lemma aux_lem_1487 {n : ℕ} {X : aux_sym_6047 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : aux_sym_3292 X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : X.Over z F s' := by
  obtain ⟨hn, aux_sym_6589, r, w, hw, hg, ha⟩ := hz
  exact ⟨hn.trans h, aux_sym_6589, r, w, aux_sym_6756 h hw, hg, ha⟩

private lemma aux_le_lem_6133 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

private lemma aux_sym_10940 {G G' : ℕ → ℕ} (hG : Lift G G') {s s₁ k : ℕ} (hs₁ : s₁ ≤ G s) (hk : k ≤ G (s₁ + 1)) :
    G (s₁ + k + G (s₁ + 1)) ≤ G (G (s₁ + k + G (s₁ + 1))) ∧ G (G (s₁ + k + G (s₁ + 1))) ≤ G' s := by
  have hmono := hG.1.1
  have hle := aux_le_lem_6133 hG.1
  refine ⟨by have := hle (G (s₁ + k + G (s₁ + 1))); omega, ?_⟩
  have h1 : s₁ + 1 ≤ G (G s) := by have := hle (G s); omega
  have h2 : G (s₁ + 1) ≤ G (G (G s)) := hmono h1
  have h3 : G s ≤ G (G (G s)) := by have := hle (G s); have := hle (G (G s)); omega
  have h4 : s₁ + k + G (s₁ + 1) ≤ G (G (G (G s))) := by have := hle (G (G (G s))); omega
  have h5 : G (G (s₁ + k + G (s₁ + 1))) ≤ G (G (G (G (G (G s))))) := hmono (hmono h4)
  have aux_sym_10106 : G^[6] s ≤ G^[99] s := by
    have aux_sym_8526 : id ≤ G := fun b => by have := hle b; simp only [id]; omega
    have := Function.id_le_iterate_of_id_le aux_sym_8526 93 (G^[6] s)
    rw [id, ← Function.iterate_add_apply] at this
    exact this
  exact h5.trans (aux_sym_10106.trans (hG.2 s))


private lemma aux_sym_3292.aux_sym_6400 {K F : Type} [Field K] [Field F] {z : aux_sym_3292 K F} {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [aux_sym_3292.val, h]

private lemma aux_sym_3292.aux_lem_585 {K F : Type} [Field K] [Field F] {z : aux_sym_3292 K F} {y y' : K} (h : y ∈ z.A)
    (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [aux_sym_3292.aux_sym_6400 (z.A.mul_mem h h'), aux_sym_3292.aux_sym_6400 h, aux_sym_3292.aux_sym_6400 h', ← map_mul]
  rfl

private lemma aux_sym_3292.aux_lem_531 {K F : Type} [Field K] [Field F] {z : aux_sym_3292 K F} {y : K} (h : y ∈ z.A) (k : ℕ) :
    z.val (y ^ k) = z.val y ^ k := by
  rw [aux_sym_3292.aux_sym_6400 (z.A.pow_mem h k), aux_sym_3292.aux_sym_6400 h, ← map_pow]
  rfl

private lemma aux_sym_3292.aux_lem_319 {K F : Type} [Field K] [Field F] (z : aux_sym_3292 K F) : z.val 1 = 1 := by
  rw [aux_sym_3292.aux_sym_6400 z.A.one_mem, ← map_one z.φ]
  rfl

private lemma aux_sym_3292.aux_sym_290 {K F : Type} [Field K] [Field F] (z : aux_sym_3292 K F) : z.val 0 = 0 := by
  rw [aux_sym_3292.aux_sym_6400 z.A.zero_mem, ← map_zero z.φ]
  rfl

private lemma System.aux_lem_26 {Q : System} {K F : Type} [Field K] [Field F] {z : aux_sym_3292 K F} {x : Fin Q.N → K}
    {p : Fin Q.N} (h : x p ∈ z.A) : Q.pow x p ∈ z.A := by
  unfold System.pow
  split_ifs
  · exact z.A.pow_mem h _
  · exact z.A.zero_mem

private lemma System.aux_lem_531 {Q : System} {K F : Type} [Field K] [Field F] {z : aux_sym_3292 K F} {x : Fin Q.N → K}
    {p : Fin Q.N} (h : x p ∈ z.A) : z.val (Q.pow x p) = Q.pow (z.val ∘ x) p := by
  unfold System.pow
  split_ifs
  · exact aux_sym_3292.aux_lem_531 h _
  · exact aux_sym_3292.aux_sym_290 z

private lemma aux_sym_9762.norm_eq_lem_5 (hPL : AuxNs1230) {E : Type} [Field E] [NumberField E] (w : aux_sym_9762 E) (y : E) (k : ℕ) :
    w.norm (y ^ k) = w.norm y ^ k := by
  induction k with
  | zero =>
    have h₁ : w.norm 1 = w.norm 1 * w.norm 1 := by simpa using ((hPL E).1 w 1 1).1
    have h₂ : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hPL E).1 w 1 1).2.2.2.1).1 h)
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h₂ (by rw [mul_one, ← h₁])
  | succ k ih => rw [pow_succ, ((hPL E).1 w _ _).1, ih, pow_succ]

private lemma eq_of_place_lem_79 (hPL : AuxNs1230) {E : Type} [Field E] [NumberField E] (v : FinitePlace E)
    {W N : ℕ} (hW : 0 < W) (h_step_31419 : W ∣ N) (hN : v (N : E) = 1) : v (W : E) = 1 := by
  obtain ⟨c, rfl⟩ := h_step_31419
  have aux_sym_6647 : ∀ y : E, v y = 0 ↔ y = 0 := fun y => ((hPL E).1 (Sum.inr v) y 0).2.2.2.1
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      rw [mul_zero, Nat.cast_zero, (aux_sym_6647 0).2 rfl] at hN
      exact absurd hN zero_ne_one
    · exact h
  have h_step_53332 := (hPL E).2.1 (Sum.inr v) ⟨W, hW⟩ ⟨c, hc⟩
  have hc1 := ((hPL E).2.1 (Sum.inr v) ⟨c, hc⟩ ⟨c, hc⟩).1
  have hb : aux_sym_9762.bound (Sum.inr v : aux_sym_9762 E) (⟨W, hW⟩ * ⟨c, hc⟩) = 1 := by
    have he : (((⟨W, hW⟩ * ⟨c, hc⟩ : ℕ+) : ℕ) : E) = ((W * c : ℕ) : E) := rfl
    simp only [aux_sym_9762.bound, aux_sym_9762.norm]
    rw [he, hN, inv_one, max_self]
  rw [h_step_53332.2.1] at hb
  have aux_sym_6200 : aux_sym_9762.bound (Sum.inr v : aux_sym_9762 E) ⟨W, hW⟩ = 1 := by nlinarith [h_step_53332.1]
  simp only [aux_sym_9762.bound, aux_sym_9762.norm, PNat.mk_coe] at aux_sym_6200
  have hpos : 0 < v (W : E) := lt_of_le_of_ne (((hPL E).1 (Sum.inr v) (W : E) 0).2.2.1)
    (fun h => (Nat.cast_ne_zero.2 hW.ne') ((aux_sym_6647 _).1 h.symm))
  have h₁ : v (W : E) ≤ 1 := (le_max_left _ _).trans aux_sym_6200.le
  have h₂ : (v (W : E))⁻¹ ≤ 1 := (le_max_right _ _).trans aux_sym_6200.le
  exact le_antisymm h₁ ((inv_le_one₀ hpos).1 h₂)

private lemma log_sum_le_lem_75 (hPL : AuxNs1230) {E : Type} [Field E] [NumberField E] {k : ℕ} (P A : aux_sym_9762 E → E) (φ : E)
    (h : Fin (k + 1) → E) (T : Set (aux_sym_9762 E)) (L j : ℕ) (c : ℝ) (hT : T.Finite) (hP : ∀ w, P w ≠ 0)
    (hA : ∀ w, A w ≠ 0) (hφ : φ ≠ 0) (hh : h 0 = 1) (hle : ∀ (w : aux_sym_9762 E) i, w.norm (h i) ≤ w.norm (P w))
    (hout : ∀ w ∉ T, w.norm (P w) = 1 ∧ w.norm (A w) = 1) (hL : 1 ≤ L)
    (hV : ∑ᶠ w : aux_sym_9762 E, log (w.norm (P w ^ L * A w ^ j * φ)) ≤ c + logHeight h) :
    j * (∑ v : InfinitePlace E, v.mult * log (v (A (.inl v))) + ∑ᶠ v : FinitePlace E, log (v (A (.inr v)))) ≤ c := by
  have h_step_19917 := hPL E
  have hmul : ∀ (w : aux_sym_9762 E) (x y : E), w.norm (x * y) = w.norm x * w.norm y := fun w x y => (h_step_19917.1 w x y).1
  have hpos : ∀ (w : aux_sym_9762 E) (x : E), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (h_step_19917.1 w x x).2.2.1 (fun h' => hx ((h_step_19917.1 w x x).2.2.2.1.1 h'.symm))
  have aux_sym_3753 : ∀ w : aux_sym_9762 E, w.norm 1 = 1 := by
    intro w
    have h₁ := (h_step_19917.1 w 1 1).1
    rw [one_mul] at h₁
    exact (mul_left_cancel₀ (hpos w 1 one_ne_zero).ne' (by rw [mul_one]; exact h₁)).symm
  have hsplit : ∀ w : aux_sym_9762 E, log (w.norm (P w ^ L * A w ^ j * φ)) =
      L * log (w.norm (P w)) + j * log (w.norm (A w)) + log (w.norm φ) := by
    intro w
    have h₁ := hpos w _ (hP w)
    have h₂ := hpos w _ (hA w)
    have h₃ := hpos w _ hφ
    rw [hmul, hmul, aux_sym_9762.norm_eq_lem_5 hPL, aux_sym_9762.norm_eq_lem_5 hPL, Real.log_mul (by positivity) h₃.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h_step_3337 : (Function.support fun w : aux_sym_9762 E => log (w.norm (P w))) ⊆ T := by
    intro w hw
    by_contra h_step_41654
    exact hw (by simp [(hout w h_step_41654).1])
  have h_step_22780 : (Function.support fun w : aux_sym_9762 E => log (w.norm (A w))) ⊆ T := by
    intro w hw
    by_contra h_step_41654
    exact hw (by simp [(hout w h_step_41654).2])
  have he : (Function.support fun w : aux_sym_9762 E => log (w.norm φ)).Finite := by
    refine ((h_step_19917.2.2.1 φ hφ).1).subset fun w hw => ?_
    intro h₁
    exact hw (by simp [h₁])
  have hg : (Function.support fun w : aux_sym_9762 E => log (w.norm (P w))).Finite := hT.subset h_step_3337
  have ha : (Function.support fun w : aux_sym_9762 E => log (w.norm (A w))).Finite := hT.subset h_step_22780
  have h0 : h ≠ 0 := fun h₀ => by
    have := congrFun h₀ 0
    rw [hh] at this
    exact one_ne_zero this
  have hH : logHeight h = ∑ᶠ w : aux_sym_9762 E, log (⨆ i, w.norm (h i)) := h_step_19917.2.2.2.2 (Fin (k + 1)) h h0
  have hbdd : ∀ w : aux_sym_9762 E, BddAbove (Set.range fun i => w.norm (h i)) := fun w => (Set.finite_range _).bddAbove
  have h_step_9378 : ∀ w : aux_sym_9762 E, 1 ≤ ⨆ i, w.norm (h i) := fun w => by
    have := le_ciSup (hbdd w) 0
    rwa [hh, aux_sym_3753] at this
  have h_step_44158 : ∀ w : aux_sym_9762 E, log (⨆ i, w.norm (h i)) ≤ log (w.norm (P w)) := fun w =>
    Real.log_le_log (by linarith [h_step_9378 w]) (ciSup_le fun i => hle w i)
  have h_step_8519 : ∀ w : aux_sym_9762 E, 0 ≤ log (⨆ i, w.norm (h i)) := fun w => Real.log_nonneg (h_step_9378 w)
  have hg0 : ∀ w : aux_sym_9762 E, 0 ≤ log (w.norm (P w)) := fun w => (h_step_8519 w).trans (h_step_44158 w)
  have hHs : (Function.support fun w : aux_sym_9762 E => log (⨆ i, w.norm (h i))).Finite := by
    refine hg.subset fun w hw => ?_
    intro h₁
    exact hw (le_antisymm ((h_step_44158 w).trans_eq h₁) (h_step_8519 w))
  have h_step_28567 : ∑ᶠ w : aux_sym_9762 E, log (⨆ i, w.norm (h i)) ≤ ∑ᶠ w : aux_sym_9762 E, log (w.norm (P w)) :=
    finsum_le_finsum hHs hg h_step_44158
  have h_step_49625 : 0 ≤ ∑ᶠ w : aux_sym_9762 E, log (w.norm (P w)) := finsum_nonneg hg0
  have he0 : ∑ᶠ w : aux_sym_9762 E, log (w.norm φ) = 0 := (h_step_19917.2.2.1 φ hφ).2
  have aux_sym_4595 : ∀ (r : ℝ) (u : aux_sym_9762 E → ℝ), u.support.Finite → (Function.support fun w => r * u w).Finite :=
    fun r u hu => hu.subset (Function.support_mul_subset_right (fun _ => r) u)
  simp_rw [hsplit] at hV
  rw [finsum_add_distrib (((aux_sym_4595 _ _ hg).union (aux_sym_4595 _ _ ha)).subset (Function.support_add _ _)) he,
    finsum_add_distrib (aux_sym_4595 _ _ hg) (aux_sym_4595 _ _ ha),
    ← mul_finsum, ← mul_finsum, he0, hH] at hV
  have h_step_48459 : ∑ᶠ w : aux_sym_9762 E, log (w.norm (P w)) ≤ L * ∑ᶠ w : aux_sym_9762 E, log (w.norm (P w)) := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hsum : ∑ᶠ w : aux_sym_9762 E, log (w.norm (A w)) =
      ∑ v : InfinitePlace E, v.mult * log (v (A (.inl v))) + ∑ᶠ v : FinitePlace E, log (v (A (.inr v))) := by
    rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
      finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (ha.subset Set.inter_subset_right)
        (ha.subset Set.inter_subset_right), finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective,
      finsum_eq_sum_of_fintype]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    show log (v (A (.inl v)) ^ v.mult) = _
    rw [Real.log_pow]
  rw [← hsum]
  linarith

private lemma aux_le_lem_8286 {s t m j : ℕ} {d K C C' σ : ℝ} (aux_sym_1270 : s + 1 ≤ t) (h_step_13601 : t * m ≤ (t + 1) * j) (hj : 0 < j)
    (hd : 1 ≤ d) (hK : 0 ≤ K) (hC : C ≤ C') (hC' : 0 ≤ C') (h : j * σ ≤ m * (d * K) + C) :
    σ ≤ d * ((1 + 1 / (s + 1)) * K + C') := by
  have aux_sym_1276 : (s + 1) * m ≤ (s + 2) * j := by
    by_contra hc
    push Not at hc
    have h1 : (s + 1) * (t * m) ≤ (s + 1) * ((t + 1) * j) := Nat.mul_le_mul_left _ h_step_13601
    nlinarith
  have hs : (0 : ℝ) < s + 1 := by positivity
  have h_step_39101 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm : (m : ℝ) ≤ j * (1 + 1 / (s + 1)) := by
    have : ((s : ℝ) + 1) * m ≤ (s + 2) * j := by exact_mod_cast aux_sym_1276
    have e : (j : ℝ) * (1 + 1 / (s + 1)) = j * (s + 2) / (s + 1) := by field_simp; ring
    rw [e, le_div_iff₀ hs]
    linarith
  have h_step_2288 : 0 ≤ d * K := mul_nonneg (by linarith) hK
  have h2 : (j : ℝ) * σ ≤ j * ((1 + 1 / (s + 1)) * (d * K) + C') := by
    have := mul_le_mul_of_nonneg_right hm h_step_2288
    nlinarith
  have h3 : σ ≤ (1 + 1 / (s + 1)) * (d * K) + C' := le_of_mul_le_mul_left h2 (by linarith)
  nlinarith

theorem aux_lem_7698 : auxDef_7390 := by
  classical
  intro hPL h_step_32314 G G' h_step_51950 h_step_37157 h_step_19832 h_step_22745 h_step_6888 h_step_46249 h_step_52900 s n Q X F E _ _ _ _ _ _ z x S hQ hQF hR h_step_54029 aux_sym_8921
    h_step_17875 hS h_step_39156 h_step_52168
  have hR₀ := hR
  obtain ⟨hQs, aux_sym_2720, ⟨aux_sym_2202, -, -, ⟨p₀, h_step_2360, h_step_16757⟩, hτ⟩, hfm⟩ := hR
  obtain ⟨s₁, hss₁, h_step_53971, h_step_15425⟩ := h_step_46249 s
  obtain ⟨m, j, L, f, hm, hj, hL, h_step_28193, h_step_52321, aux_sym_706, h_step_24339, h_step_6366⟩ :=
    h_step_6888 (s₁ + 1) n Q X x hQ hQF (aux_lem_20275 (by omega) hR₀)
  have h_step_49516 : Q.AuxNs6166 X x s₁ m j L f := aux_lem_23962 (by omega) h_step_6366
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = s₁ + (j + L) + G (s₁ + 1) := ⟨_, rfl⟩
  obtain ⟨h_step_21901, h_step_326⟩ := aux_sym_10940 h_step_51950 h_step_53971 (k := j + L) (by omega)
  rw [← hs₂] at h_step_21901 h_step_326
  have h_step_55845 : s₂ ≤ G s₂ := by have := aux_le_lem_6133 h_step_51950.1 s₂; omega
  have h_step_46132 : X.AuxNs4317 z (G s₂) := aux_lem_21640 (h_step_21901.trans h_step_326) h_step_17875
  have h_step_18361 : X.AuxNs4317 z (G (G s₂)) := aux_lem_21640 h_step_326 h_step_17875
  have h_step_54928 : s ≤ s₂ := by omega
  have hn : n ≤ s := aux_sym_2720.2.1
  have hW : Q.W ≤ s := by have := hQs.1; omega
  have h_step_30850 : 0 < Q.W := hQ.weights.1
  have hbase : (Q.base, x) ∈ Q.aux_sym_4531 x := (hQ.point X.K x aux_sym_2202).1
  have hxs : ∀ p, aux_sym_9536 s X.τ (x p) := fun p => (hfm _ hbase).1.2 p
  have hfs₂ : aux_sym_9536 s₂ X.τ f := aux_sym_10705 (by omega) h_step_24339
  have h_step_11608 : ∀ y, aux_sym_9536 s₂ X.τ y → y ∈ z.A := fun y hy => h_step_46132 y (aux_sym_10705 h_step_55845 hy)
  have hxA : ∀ p, x p ∈ z.A := fun p => h_step_11608 _ (aux_sym_10705 h_step_54928 (hxs p))
  have h_step_7558 : ∀ y, y ≠ 0 → aux_sym_9536 s₂ X.τ y → z.val y ≠ 0 :=
    fun y hy aux_sym_3988 => ((h_step_22745 s₂ n X E z (by omega) h_step_46132).2.1 y hy aux_sym_3988).1
  have h_step_10907 : Q.pow x p₀ = 1 := by simp [System.pow, h_step_2360, h_step_16757]
  have h_step_26070 : ∀ p, Q.pow x p ≠ 0 → z.val (Q.pow x p) ≠ 0 := by
    intro p hp
    rw [System.aux_lem_531 (hxA p)]
    unfold System.pow at hp ⊢
    split_ifs at hp ⊢
    · rcases eq_or_ne (x p) 0 with h0 | h0
      · rw [h0] at hp
        rw [Function.comp_apply, h0, aux_sym_3292.aux_sym_290]
        have hk : Q.W / (Q.wt p).toNat = 0 := by
          by_contra hk
          exact hp (zero_pow hk)
        rw [hk, pow_zero]
        exact one_ne_zero
      · exact pow_ne_zero _ (h_step_7558 _ h0 (aux_sym_10705 h_step_54928 (hxs p)))
    · exact absurd rfl hp
  have h_step_28807 : ∀ w : aux_sym_9762 E, w.norm 0 = 0 := fun w => ((hPL E).1 w 0 0).2.2.2.1.2 rfl
  have h_step_46044 : ∀ w : aux_sym_9762 E, ∃ p, Q.pow x p ≠ 0 ∧
      ∀ p', w.norm (z.val (Q.pow x p')) ≤ w.norm (z.val (Q.pow x p)) := by
    intro w
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun p => Q.pow x p ≠ 0)
      (fun p => w.norm (z.val (Q.pow x p))) ⟨p₀, by simp [h_step_10907]⟩
    refine ⟨p, (Finset.mem_filter.1 hp).2, fun p' => ?_⟩
    by_cases hp' : Q.pow x p' = 0
    · rw [hp', aux_sym_3292.aux_sym_290, h_step_28807]
      exact ((hPL E).1 w _ 0).2.2.1
    · exact hmax p' (by simp [hp'])
  choose p hp0 h_step_15199 using h_step_46044
  obtain ⟨N, h_step_9493, h_step_8413⟩ := h_step_52900 (G s₂)
  have h_step_31419 : Q.W ∣ N := (Nat.dvd_factorial h_step_30850 (hW.trans (h_step_54928.trans h_step_55845))).trans h_step_9493
  have h_step_21036 := fun q (hq : Q.pow x q ≠ 0) => h_step_15425 s₂ n m j L Q X F E z x f q hQ hR₀ h_step_49516 (by omega) aux_sym_706 hfs₂
    h_step_46132 h_step_39156 hq
  have hinf : ∀ v : InfinitePlace E, ∃ a, aux_sym_9536 s X.τ a ∧ Q.AuxNs4698 (z.val ∘ x) v.1 (z.val a) ∧
      X.aux_sym_6738 X.AuxNs4408 z.val (.inl v) (G s₂) m (Q.pow x (p (.inl v)) ^ L * a ^ j * f) :=
    fun v => (h_step_21036 (p (.inl v)) (hp0 _)).1 v
  have hfin : ∀ v : FinitePlace E, ∃ a, aux_sym_9536 s X.τ a ∧ Q.AuxNs4698 (z.val ∘ x) v.1 (z.val a) ∧
      ((v ∈ aux_sym_325 E S ∨ v (N : E) ≠ 1) →
        X.aux_sym_6738 X.AuxNs4408 z.val (.inr v) (G s₂) m (Q.pow x (p (.inr v)) ^ L * a ^ j * f)) ∧
      (v ∉ aux_sym_325 E S → v (N : E) = 1 → X.auxDef_6210 z F v (G s₂) m (Q.pow x (p (.inr v)) ^ L * a ^ j * f)) := by
    intro v
    obtain ⟨aux_sym_5417, hreg⟩ := (h_step_21036 (p (.inr v)) (hp0 _)).2 v
    by_cases aux_sym_6589 : v ∉ aux_sym_325 E S ∧ v (N : E) = 1
    · obtain ⟨a, ha, hab, aux_sym_9696⟩ := hreg (h_step_52168 v aux_sym_6589.1 (eq_of_place_lem_79 hPL v h_step_30850 h_step_31419 aux_sym_6589.2))
      exact ⟨a, ha, hab, fun h => h.elim (fun h' => absurd h' aux_sym_6589.1) (fun h' => absurd aux_sym_6589.2 h'),
        fun _ _ => aux_sym_9696⟩
    · obtain ⟨a, ha, hab, aux_sym_8854⟩ := aux_sym_5417
      exact ⟨a, ha, hab, fun _ => aux_sym_8854, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ aux_sym_6589⟩
  choose aux_sym_5436 h_step_33324 h_step_39462 h_step_27757 using hinf
  choose aux_sym_10778 h_step_19200 h_step_29498 h_step_30892 h_step_16627 using hfin
  let a : aux_sym_9762 E → X.K := Sum.elim aux_sym_5436 aux_sym_10778
  have haS : ∀ w, aux_sym_9536 s X.τ (a w) := fun w => by cases w <;> simp [a, h_step_33324, h_step_19200]
  have ha0 : ∀ w, z.val (a w) ≠ 0 := fun w => by
    cases w with
    | inl v => exact (h_step_39462 v).1
    | inr v => exact (h_step_29498 v).1
  have h_step_43564 : ∀ w, a w ∈ z.A := fun w => h_step_11608 _ (aux_sym_10705 h_step_54928 (haS w))
  let C : Set X.K := {y | y ≠ 0 ∧ aux_sym_9536 s₂ X.τ y}
  let B : AuxNs1828 := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hC : C.Finite := ((h_step_19832 B s₂ (by simp [B]; omega)).1).subset fun y hy => hy.2
  let T : Set (aux_sym_9762 E) := ⋃ y ∈ C, {w : aux_sym_9762 E | w.norm (z.val y) ≠ 1}
  have hT : T.Finite := hC.biUnion fun y hy => ((hPL E).2.2.1 (z.val y) (h_step_7558 y hy.1 hy.2)).1
  have hunit : ∀ w ∉ T, ∀ y, y ≠ 0 → aux_sym_9536 s₂ X.τ y → w.norm (z.val y) = 1 := by
    intro w hw y hy aux_sym_3988
    by_contra h
    exact hw (Set.mem_biUnion (x := y) ⟨hy, aux_sym_3988⟩ h)
  have hout : ∀ w ∉ T, w.norm (z.val (Q.pow x (p w))) = 1 ∧ w.norm (z.val (a w)) = 1 := by
    intro w hw
    refine ⟨?_, hunit w hw _ (fun h => ha0 w (by rw [h, aux_sym_3292.aux_sym_290])) (aux_sym_10705 h_step_54928 (haS w))⟩
    have hq := hp0 w
    rw [System.aux_lem_531 (hxA _)]
    unfold System.pow at hq ⊢
    split_ifs at hq ⊢
    · rw [aux_sym_9762.norm_eq_lem_5 hPL]
      rcases eq_or_ne (x (p w)) 0 with h0 | h0
      · rw [h0] at hq
        rw [Function.comp_apply, h0, aux_sym_3292.aux_sym_290]
        have hk : Q.W / (Q.wt (p w)).toNat = 0 := by
          by_contra hk
          exact hq (zero_pow hk)
        rw [hk, pow_zero]
      · rw [Function.comp_apply, hunit w hw _ h0 (aux_sym_10705 h_step_54928 (hxs _)), one_pow]
    · exact absurd rfl hq
  have hfA : f ∈ z.A := h_step_11608 f hfs₂
  let b : aux_sym_9762 E → X.K := fun w => Q.pow x (p w) ^ L * a w ^ j * f
  have hb : ∀ w, z.val (b w) = z.val (Q.pow x (p w)) ^ L * z.val (a w) ^ j * z.val f := by
    intro w
    have h₁ := z.A.pow_mem (System.aux_lem_26 (hxA (p w))) L
    have h₂ := z.A.pow_mem (h_step_43564 w) j
    rw [aux_sym_3292.aux_lem_585 (z.A.mul_mem h₁ h₂) hfA, aux_sym_3292.aux_lem_585 h₁ h₂, aux_sym_3292.aux_lem_531 (System.aux_lem_26 (hxA (p w))),
      aux_sym_3292.aux_lem_531 (h_step_43564 w)]
  have h_step_11911 : {w : aux_sym_9762 E | w.norm (z.val (b w)) ≠ 1}.Finite := by
    refine hT.subset fun w hw => ?_
    by_contra h_step_41654
    apply hw
    rw [hb w, ((hPL E).1 w _ _).1, ((hPL E).1 w _ _).1, aux_sym_9762.norm_eq_lem_5 hPL, aux_sym_9762.norm_eq_lem_5 hPL,
      (hout w h_step_41654).1, (hout w h_step_41654).2, hunit w h_step_41654 f aux_sym_706 hfs₂]
    simp
  have hV := h_step_8413 n m X F E z S b (aux_lem_1487 (by omega) h_step_54029) hm (by omega) (by omega) h_step_18361 hS h_step_11911
    (fun v => h_step_27757 v) (fun v => ⟨h_step_30892 v, h_step_16627 v⟩)
  simp_rw [hb] at hV
  unfold aux_sym_6047.aux_decl_136 at hV
  have h_step_20283 := log_sum_le_lem_75 hPL (fun w => z.val (Q.pow x (p w))) (fun w => z.val (a w)) (z.val f)
    (Fin.cons 1 (z.val ∘ X.τ)) T L j
    (m * (finrank F E * (primeSum_2 S + log |(discr F : ℝ)|)) + G (G s₂)) hT (fun w => h_step_26070 _ (hp0 w)) ha0
    (h_step_7558 f aux_sym_706 hfs₂) rfl (fun w i => by
      refine Fin.cases ?_ (fun l => ?_) i
      · rw [Fin.cons_zero, ← aux_sym_3292.aux_lem_319 z, ← h_step_10907]
        exact h_step_15199 w p₀
      · obtain ⟨q, hq⟩ := hτ l
        rw [Fin.cons_succ, Function.comp_apply, ← hq]
        exact h_step_15199 w q) hout hL (by linarith)
  refine ⟨fun v => z.val (aux_sym_5436 v), fun v => z.val (aux_sym_10778 v), h_step_39462, h_step_29498, ?_, ?_⟩
  · refine (hT.preimage Sum.inr_injective.injOn).subset fun v aux_sym_6589 => ?_
    by_contra h
    exact aux_sym_6589 (hout (.inr v) h).2
  · have hd : (1 : ℝ) ≤ finrank F E := by exact_mod_cast Module.finrank_pos
    have hK : 0 ≤ primeSum_2 S + log |(discr  F : ℝ)| := by
      refine add_nonneg (h_step_32314.1 F S S).1 (Real.log_nonneg ?_)
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    exact aux_le_lem_8286 (t := s₁ + 1) (by omega) h_step_52321 hj hd hK (by exact_mod_cast h_step_326) (Nat.cast_nonneg _) h_step_20283

end aux_sym_5167.aux_sym_7962.Cone
