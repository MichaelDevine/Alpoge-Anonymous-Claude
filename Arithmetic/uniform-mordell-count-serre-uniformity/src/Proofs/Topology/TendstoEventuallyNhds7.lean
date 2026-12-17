module

public import Proofs.Convex.ConvexMeasureDerivEq

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs4797
variable {P : Type} (G : AuxNs4435 P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def aux_sym_10165 (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem aux_mem_lem_192 (r : ℝ) : aux_sym_10165 r ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem aux_eq_lem_8816 {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : aux_sym_10165 r = r := by
  rw [aux_sym_10165, Set.projIcc_of_mem _ hr]

theorem aux_le_lem_6678 (r : ℝ) : aux_sym_10165 r ≤ |r| := by
  rw [aux_sym_10165, Set.coe_projIcc]
  exact max_le (abs_nonneg r) ((min_le_right ..).trans (le_abs_self r))

theorem aux_le_lem_7680 (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.aux_sym_3431 (p.1 n) (q.1 n) (aux_sym_10165 r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hr := aux_mem_lem_192 r
  refine ⟨(1 - aux_sym_10165 r) * b + aux_sym_10165 r * b', fun n => ?_⟩
  have h := aux_le_lem_2196 _ hr (aux_eq_lem_1807 G (p.1 n) (q.1 n) hr) (aux_eq_lem_10724 G _ _ hr) z
  rw [G.aux_sym_336 _ z, G.aux_sym_336 _ z, G.aux_sym_336 _ z] at h
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_left (hb n) (sub_nonneg.2 hr.2)
  have h3 := mul_le_mul_of_nonneg_left (hb' n) hr.1
  linarith

noncomputable def auxDef_7468 (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.aux_sym_3431 (p.1 n) (q.1 n) (aux_sym_10165 r), aux_le_lem_7680 G z p q r⟩

theorem aux_le_lem_5965 (p : P) (t : ℝ) : ∃ b, ∀ n : ℕ, n * G.d z (G.aux_sym_3431 z p (aux_sym_10165 (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [aux_eq_lem_1807 G z p (aux_mem_lem_192 _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.aux_sym_1976 ..)
  refine (mul_le_mul_of_nonneg_left (aux_le_lem_6678 _) (Nat.cast_nonneg n)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [abs_div, Nat.abs_cast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]

noncomputable def aux_sym_7026 (p : P) (t : ℝ) : Germ G z := ⟨fun n => G.aux_sym_3431 z p (aux_sym_10165 (t / n)), aux_le_lem_5965 G z p t⟩

def aux_sym_8607 (n : ℕ) : AuxStruct18 (Germ G z) := (G.aux_sym_254 fun p : Germ G z => p.1 n).aux_sym_226 n (Nat.cast_nonneg n)

theorem aux_eq_lem_8026 (n : ℕ) (p q : Germ G z) : (aux_sym_8607 G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  rw [aux_sym_8607, AuxStruct18.aux_eq_lem_10586, AuxStruct18.aux_eq_lem_2930]

theorem eventually_ne_zero_lem_13 {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  refine Nat.hyperfilter_le_atTop ?_
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ).eventually_gt_atTop t] with n hn
  have h0 : (0 : ℝ) < n := ht.trans_lt hn
  exact ⟨h0.ne', div_nonneg ht h0.le, (div_le_one h0).2 hn.le⟩

def AuxNs5943 {Q : Type} (G₁ : AuxStruct18 Q) (aux_sym_7026 : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t → Tendsto (fun n : ℕ => n * G.d (G.aux_sym_3431 z p (s / n)) (G.aux_sym_3431 z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (aux_sym_7026 p s) (aux_sym_7026 p' t)))

theorem AuxNs4921 : ∃ (Q : Type) (G₁ : AuxNs4435 Q) (aux_sym_7026 : P → ℝ → Q), (∀ O, G.AuxNs462 O → G₁.AuxNs462 O) ∧
    (∀ x : AuxNs835 P, G₁.val { x with y := fun v => aux_sym_7026 (x.y v) 1 } ≤ G.val x) ∧ AuxNs5943 G z G₁.toAuxStruct18 aux_sym_7026 := by
  obtain ⟨F, hF, aux_sym_3024⟩ := AuxStruct18.tendsto_nhds_exists_lem_6 (hyperfilter ℕ) (aux_sym_8607 G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', Eventually.of_forall fun n => ?_⟩
    have t := mul_le_mul_of_nonneg_left (G.aux_le_lem_7654 (p.1 n) z (q.1 n)) (Nat.cast_nonneg (α := ℝ) n)
    rw [G.aux_sym_336 (p.1 n) z] at t
    rw [aux_eq_lem_8026]
    linarith [hb n, hb' n]
  have hd := AuxStruct18.tendsto_nhds_of_filter_lem_4 hF
  have h_step_39632 : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, F.d p (auxDef_7468 G z p q r) = r * F.d p q ∧
      F.d (auxDef_7468 G z p q r) q = (1 - r) * F.d p q := fun p q r hr => by
    refine ⟨tendsto_nhds_unique (hd _ _) (((hd p q).const_mul r).congr fun n => ?_),
      tendsto_nhds_unique (hd _ _) (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩
    · simp only [aux_eq_lem_8026, auxDef_7468, aux_eq_lem_8816 hr, aux_eq_lem_1807 G _ _ hr]; ring
    · simp only [aux_eq_lem_8026, auxDef_7468, aux_eq_lem_8816 hr, aux_eq_lem_10724 G _ _ hr]; ring
  refine ⟨Germ G z, ⟨F, auxDef_7468 G z, h_step_39632⟩, aux_sym_7026 G z, fun O hO => ?_, fun x => ?_, fun p p' s t hs ht => ?_⟩
  · exact aux_sym_3024 O (Eventually.of_forall fun n => AuxStruct18.AuxNs462.aux_sym_226 (AuxStruct18.AuxNs462.aux_sym_254 hO _) _ _)
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [eventually_ne_zero_lem_13 zero_le_one] with n ⟨hn, hr⟩
    have h := G.aux_decl_448 x.T (fun _ => z) x.y (fun v => G.aux_sym_3431 z (x.y v) (1 / n)) hr fun v => G.d_interpolate_eq _ _ _ hr
    rw [G.aux_sym_10984 x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at h
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul] at h'
    refine le_of_eq_of_le ?_ h'
    show n * G.val (aux_sym_2072 x.T fun v => G.aux_sym_3431 z (x.y v) (aux_sym_10165 (1 / n))) = _
    rw [aux_eq_lem_8816 hr]
  · refine (hd (aux_sym_7026 G z p s) (aux_sym_7026 G z p' t)).congr' ?_
    filter_upwards [eventually_ne_zero_lem_13 hs, eventually_ne_zero_lem_13 ht] with n hs' ht'
    simp only [aux_eq_lem_8026, aux_sym_7026, aux_eq_lem_8816 hs'.2, aux_eq_lem_8816 ht'.2]

namespace AuxNs5943
variable {G z} {Q : Type} {G₁ : AuxStruct18 Q} {aux_sym_7026 : P → ℝ → Q} (h : AuxNs5943 G z G₁ aux_sym_7026)
include h

theorem aux_eq_lem_548 (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : G₁.d (aux_sym_7026 p s) (aux_sym_7026 p t) = |s - t| * G.d z p := by
  refine tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ne_zero_lem_13 hs, eventually_ne_zero_lem_13 ht] with n hs' ht'
  rw [aux_eq_lem_8821 G z p hs'.2 ht'.2, ← sub_div, abs_div, Nat.abs_cast]
  field_simp [hs'.1]

theorem aux_eq_lem_3201 (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (aux_sym_7026 p 0) (aux_sym_7026 p' t) = t * G.d z p' := by
  refine tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ne_zero_lem_13 ht] with n ht'
  rw [zero_div, aux_eq_lem_9946 _ (aux_lem_4934 G z p), aux_eq_lem_1807 G z p' ht'.2]
  field_simp [ht'.1]

theorem aux_le_lem_2871 (p p' : P) : G₁.d (aux_sym_7026 p 1) (aux_sym_7026 p' 1) ≤ G.d p p' := by
  refine le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) ?_
  filter_upwards [eventually_ne_zero_lem_13 zero_le_one] with n ⟨hn, hr⟩
  refine (mul_le_mul_of_nonneg_left (aux_le_lem_2804 G z p p' hr) (Nat.cast_nonneg n)).trans_eq ?_
  field_simp

theorem aux_eq_lem_4094 {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (aux_sym_7026 a s) (aux_sym_7026 b t) = s * G.d z a + t * G.d z b := by
  refine tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ne_zero_lem_13 hs, eventually_ne_zero_lem_13 ht] with n hs' ht'
  have t1 := G.aux_le_lem_7654 (G.aux_sym_3431 z a (s / n)) z (G.aux_sym_3431 z b (t / n))
  have t2 := G.aux_le_lem_7654 a (G.aux_sym_3431 z a (s / n)) b
  have aux_sym_9222 := G.aux_le_lem_7654 (G.aux_sym_3431 z a (s / n)) (G.aux_sym_3431 z b (t / n)) b
  rw [G.aux_sym_336 _ z, aux_eq_lem_1807 G z a hs'.2, aux_eq_lem_1807 G z b ht'.2] at t1
  rw [G.aux_sym_336 a (G.aux_sym_3431 ..), aux_eq_lem_10724 G z a hs'.2] at t2
  rw [aux_eq_lem_10724 G z b ht'.2] at aux_sym_9222
  have he : G.d (G.aux_sym_3431 z a (s / n)) (G.aux_sym_3431 z b (t / n)) = s / n * G.d z a + t / n * G.d z b := by linarith
  rw [he]
  field_simp [hs'.1]

theorem le_of_tendsto_nhds_lem_12 (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.aux_sym_3431 z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (aux_sym_7026 q s) (aux_sym_7026 p t) ^ 2 ≤ (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hlim := ((((hinv.const_mul s).const_sub 1).mul_const ((t * G.d z p) ^ 2)).add
    ((((he.pow 2).mul hinv).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hlim ?_).trans_eq (by ring)
  filter_upwards [eventually_ne_zero_lem_13 hs, eventually_ne_zero_lem_13 ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have aux_sym_7077 := mul_le_mul_of_nonneg_left (aux_le_lem_3701 G z q hs' (G.aux_sym_3431 z p (t / n))) (sq_nonneg (n : ℝ))
  rw [aux_eq_lem_1807 G z p ht'] at aux_sym_7077
  rw [mul_pow]
  refine aux_sym_7077.trans_eq ?_
  field_simp
  ring

end AuxNs5943

end AuxNs4797

end aux_sym_4249
