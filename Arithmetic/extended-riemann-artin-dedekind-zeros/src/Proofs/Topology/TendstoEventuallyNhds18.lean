module

public import Proofs.Convex.ConvexMeasureDerivEq2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs4797
variable {P : Type} (G : AuxNs4435 P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def aux_sym_10165 (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem aux_mem_lem_192 (r : ℝ) : aux_sym_10165 r ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem aux_eq_lem_8816 {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : aux_sym_10165 r = r :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hr)

theorem aux_le_lem_7680 (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.aux_sym_3431 (p.1 n) (q.1 n) (aux_sym_10165 r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hc := aux_mem_lem_192 r
  refine ⟨b + b', fun n => ?_⟩
  have h := aux_le_lem_2196 G.toAuxStruct18 hc (G.d_interpolate_eq (p.1 n) (q.1 n) _ hc).1
    (G.d_interpolate_eq _ _ _ hc).2 z
  rw [G.aux_sym_336 (p.1 n), G.aux_sym_336 (q.1 n), G.aux_sym_336] at h
  have h0 := hb 0
  have h_step_51736 := hb' 0
  simp only [Nat.cast_zero, zero_mul] at h0 h_step_51736
  nlinarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n, hc.1, hc.2,
    mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 (hb n)), mul_nonneg hc.1 (sub_nonneg.2 (hb' n))]

noncomputable def auxDef_7468 (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.aux_sym_3431 (p.1 n) (q.1 n) (aux_sym_10165 r), aux_le_lem_7680 G z p q r⟩

theorem aux_le_lem_5965 (p : P) (t : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.aux_sym_3431 z p (aux_sym_10165 (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [aux_eq_lem_1807 G _ _ (aux_mem_lem_192 _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.aux_sym_1976 _ _)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc (n : ℝ) * aux_sym_10165 (t / n) ≤ n * |t / n| := mul_le_mul_of_nonneg_left (by
        rw [aux_sym_10165, Set.coe_projIcc]
        exact max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))) n.cast_nonneg
    _ = |t| := by rw [abs_div, Nat.abs_cast]; field_simp

noncomputable def aux_sym_7026 (p : P) (t : ℝ) : Germ G z :=
  ⟨fun n => G.aux_sym_3431 z p (aux_sym_10165 (t / n)), aux_le_lem_5965 G z p t⟩

def aux_sym_8607 (n : ℕ) : AuxStruct18 (Germ G z) :=
  (G.aux_sym_254 fun p : Germ G z => p.1 n).aux_sym_226 n (Nat.cast_nonneg n)

theorem aux_eq_lem_8026 (n : ℕ) (p q : Germ G z) : (aux_sym_8607 G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  simp [aux_sym_8607]

theorem eventually_ne_zero_lem_13 {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop ⌈t⌉₊),
    Nat.hyperfilter_le_atTop (eventually_ne_atTop 0)] with n hn h0
  exact ⟨Nat.cast_ne_zero.2 h0, div_nonneg ht n.cast_nonneg,
    div_le_one_of_le₀ (Nat.ceil_le.1 hn) n.cast_nonneg⟩

def AuxNs5943 {Q : Type} (G₁ : AuxStruct18 Q) (aux_sym_7026 : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t →
    Tendsto (fun n : ℕ => n * G.d (G.aux_sym_3431 z p (s / n)) (G.aux_sym_3431 z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (aux_sym_7026 p s) (aux_sym_7026 p' t)))

theorem AuxNs4921 : ∃ (Q : Type) (G₁ : AuxNs4435 Q) (aux_sym_7026 : P → ℝ → Q), (∀ O, G.AuxNs462 O → G₁.AuxNs462 O) ∧
    (∀ x : AuxNs835 P, G₁.val { x with y := fun v => aux_sym_7026 (x.y v) 1 } ≤ G.val x) ∧
      AuxNs5943 G z G₁.toAuxStruct18 aux_sym_7026 := by
  obtain ⟨F, hF, aux_sym_3024⟩ := AuxStruct18.tendsto_nhds_exists_lem_6 (hyperfilter ℕ) (aux_sym_8607 G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', .of_forall fun n => ?_⟩
    have h := G.aux_le_lem_7654 (p.1 n) z (q.1 n)
    rw [G.aux_sym_336 (p.1 n) z] at h
    rw [aux_eq_lem_8026]
    linarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n]
  have hd := AuxStruct18.tendsto_nhds_of_filter_lem_4 hF
  refine ⟨Germ G z, ⟨F, auxDef_7468 G z, fun p q r hr => ⟨tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul r).congr fun n => ?_), tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩⟩, aux_sym_7026 G z,
    fun O hO => aux_sym_3024 O (.of_forall fun n => AuxStruct18.AuxNs462.aux_sym_226 (hO.aux_sym_254 _) _ _), fun x => ?_,
    fun p p' s t hs ht => (hd _ _).congr' ?_⟩
  · simp only [aux_eq_lem_8026, auxDef_7468, aux_eq_lem_8816 hr, (G.d_interpolate_eq _ _ r hr).1]; ring
  · simp only [aux_eq_lem_8026, auxDef_7468, aux_eq_lem_8816 hr, (G.d_interpolate_eq _ _ r hr).2]; ring
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [eventually_ne_zero_lem_13 zero_le_one] with n ⟨hn, h1⟩
    have := G.aux_decl_448 x.T (fun _ => z) x.y (fun v => G.aux_sym_3431 z (x.y v) (1 / n)) h1
      fun v => G.d_interpolate_eq _ _ _ h1
    rw [G.aux_sym_10984 x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at this
    show (n : ℝ) * G.val (aux_sym_2072 x.T fun v => G.aux_sym_3431 z (x.y v) (aux_sym_10165 (1 / n))) ≤ _
    rw [aux_eq_lem_8816 h1]
    refine (mul_le_mul_of_nonneg_left this n.cast_nonneg).trans_eq ?_
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul]
  · filter_upwards [eventually_ne_zero_lem_13 hs, eventually_ne_zero_lem_13 ht] with n hs' ht'
    rw [aux_eq_lem_8026]
    show (n : ℝ) * G.d (G.aux_sym_3431 z p (aux_sym_10165 (s / n))) (G.aux_sym_3431 z p' (aux_sym_10165 (t / n))) = _
    rw [aux_eq_lem_8816 hs'.2, aux_eq_lem_8816 ht'.2]

namespace AuxNs5943
variable {G z} {Q : Type} {G₁ : AuxStruct18 Q} {aux_sym_7026 : P → ℝ → Q} (h : AuxNs5943 G z G₁ aux_sym_7026)
include h

theorem aux_eq_lem_548 (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (aux_sym_7026 p s) (aux_sym_7026 p t) = |s - t| * G.d z p :=
  tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ne_zero_lem_13 hs, eventually_ne_zero_lem_13 ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    rw [aux_eq_lem_8821 G _ _ hs' ht', ← sub_div, abs_div, Nat.abs_cast]
    field_simp))

theorem aux_eq_lem_3201 (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (aux_sym_7026 p 0) (aux_sym_7026 p' t) = t * G.d z p' :=
  tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ne_zero_lem_13 ht] with n ⟨hn, ht'⟩
    rw [zero_div, aux_eq_lem_9946 _ (aux_lem_4934 G z p), aux_eq_lem_1807 G _ _ ht']
    field_simp))

theorem aux_le_lem_2871 (p p' : P) : G₁.d (aux_sym_7026 p 1) (aux_sym_7026 p' 1) ≤ G.d p p' :=
  le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) (by
    filter_upwards [eventually_ne_zero_lem_13 zero_le_one] with n ⟨hn, h1⟩
    exact (mul_le_mul_of_nonneg_left (aux_le_lem_2804 G z p p' h1) n.cast_nonneg).trans_eq
      (by field_simp))

theorem aux_eq_lem_4094 {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : G₁.d (aux_sym_7026 a s) (aux_sym_7026 b t) = s * G.d z a + t * G.d z b :=
  tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ne_zero_lem_13 hs, eventually_ne_zero_lem_13 ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    have h1 := G.aux_le_lem_7654 (G.aux_sym_3431 z a (s / n)) z (G.aux_sym_3431 z b (t / n))
    have h2 := G.aux_le_lem_7654 a (G.aux_sym_3431 z a (s / n)) b
    have h3 := G.aux_le_lem_7654 (G.aux_sym_3431 z a (s / n)) (G.aux_sym_3431 z b (t / n)) b
    rw [G.aux_sym_336 _ z, aux_eq_lem_1807 G _ _ hs', aux_eq_lem_1807 G _ _ ht'] at h1
    rw [hab, G.aux_sym_336 a, aux_eq_lem_10724 G _ _ hs'] at h2
    rw [aux_eq_lem_10724 G _ _ ht'] at h3
    rw [le_antisymm h1 (by linarith)]
    field_simp))

theorem le_of_tendsto_nhds_lem_12 (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.aux_sym_3431 z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (aux_sym_7026 q s) (aux_sym_7026 p t) ^ 2 ≤
      (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hr := ((((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := s)).mul hi))
    |>.mul_const ((t * G.d z p) ^ 2)).add
      ((((he.pow 2).mul hi).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const
    ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hr ?_).trans_eq (by ring)
  filter_upwards [eventually_ne_zero_lem_13 hs, eventually_ne_zero_lem_13 ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have cn := aux_le_lem_3701 G z q hs' (G.aux_sym_3431 z p (t / n))
  rw [aux_eq_lem_1807 G _ _ ht'] at cn
  calc _ = (n : ℝ) ^ 2 * G.d (G.aux_sym_3431 z q (s / n)) (G.aux_sym_3431 z p (t / n)) ^ 2 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left cn (sq_nonneg _)
    _ = _ := by field_simp; ring

end AuxNs5943

end AuxNs4797

end aux_sym_4249
