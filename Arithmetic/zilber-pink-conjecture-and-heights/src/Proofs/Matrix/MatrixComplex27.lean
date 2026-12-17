import Proofs.MvPolynomial.MvpolyMatrixDet247
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_7188.T
open Matrix aux_sym_6671.aux_sym_6966.Q aux_sym_6671.aux_sym_7188.K
open W (aux_sym_816 aux_sym_8415 auxDef_194 aux_sym_1830 AuxNs173 AuxNs21 AuxNs79 AuxNs2084 aux_sym_2678 aux_sym_2064 aux_sym_4529 Int AuxNs292 AuxNs3175 auxDef_1899 aux_decl_190)
open aux_sym_10278 (aux_sym_2857 AuxNs200)
open aux_sym_10278.J (aux_iff_lem_1079 aux_lem_6526 aux_sym_5190)
variable {D₀ : AuxStruct54} {y₀ : aux_sym_3583 D₀.n ℝ} (t₀ : Fin 2 → aux_sym_5046 D₀.n ℚ) (n w₀ : ℕ)

def aux_sym_7833 (D : AuxStruct54) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (t : Fin 2 → aux_sym_5046 D.n ℚ) (M : ℕ) : Prop :=
  auxDef_194 D ∧ D.n ≤ n ∧ aux_sym_8415 D₀ D ι X X ∧ aux_sym_2678 D ι t₀ t ∧ 0 < M ∧ 3 ∣ M ∧ M ≤ X ∧ n ≤ X
def auxDef_2564 (P : (ℕ → ℕ) → ∀ D : AuxStruct54, (Fin 2 → aux_sym_5046 D.n ℚ) → ℕ → Prop) : Prop :=
  ∃ C, ∀ s, AuxNs4330 C s → ∀ D ι t M, aux_sym_7833 t₀ n D ι (s 0) t M → P s D t M
def AuxNs6434 : Prop := ∃ c : ℕ, ∀ D ι X t M, aux_sym_7833 t₀ n D ι X t M → ∀ w B, w₀ ∣ w → ∃ (r : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), AuxNs2654 D M w z ∧
  aux_sym_1601 D t M B ((X + M + w + 2) ^ c) fun y => z y ≠ 0 → AuxNs173 ((X + M + w + B + 2) ^ c : ℕ) (z y)
def aux_sym_999 : Prop := auxDef_2564 t₀ n fun s D t M => ∀ P, aux_sym_1601 D t M (s 2) (s 0) P → ∃ S, AuxNs2084 D M (s 0) S ∧ ∀ y ∈ S, D.sd y = 0 ∧ P y
def aux_sym_5237 : Prop := auxDef_2564 t₀ n fun s D _ M => ∃ w, w₀ ∣ w ∧ w ≤ s 1 ∧ ∀ r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), AuxNs2654 D M w z → AuxNs79 D M w z (s 1)
def aux_sym_604 : Prop := auxDef_2564 t₀ n fun s D t M => ∀ w P, w₀ ∣ w → w ≤ s 1 → (∀ y ∈ D.X, ∃ f, D.AuxStruct153 M w f ∧ f y ≠ 0) →
  aux_sym_1601 D t M (s 5) (s 1) P → ∃ (r : ℕ) (u : aux_sym_3583 D.n ℝ → Fin r → ℂ) (S : _), AuxNs2654 D M w u ∧ AuxNs2084 D M (s 3) S ∧
    ∀ y ∈ S, P y ∧ AuxNs173 (s 6) (u y)
def aux_sym_1501 : Prop := auxDef_2564 t₀ n fun s D t M => ∀ (k k' m m' : ℕ) (a : aux_sym_3583 D.n ℝ → Fin m → ℂ) (b : aux_sym_3583 D.n ℝ → Fin m' → ℂ) M' Δ, 0 < k →
  w₀ ∣ k' → k + k' + m + m' ≤ s 0 → (∀ i, D.AuxStruct153 M k (a · i)) → AuxNs79 D M' k' b Δ → M' ∣ M →
  (∀ f, D.AuxStruct153 M (k * k') f → Int D.X Set.univ k' f a) → aux_sym_1601 D t M (s 5) (s 1) (fun y => AuxNs173 (s 6) (a y) ∧ AuxNs173 (s 6) (b y)) →
    ∃ d ρ : ℂ, d ≠ 0 ∧ aux_sym_1830 (s 7) d ∧ AuxNs21 D.X (s 7) d k' k (fun y => ρ • a y) b
def aux_sym_3872 : Prop := auxDef_2564 t₀ n fun s D t M => ∀ w r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), w₀ ∣ w → AuxNs79 D M w z (s 0) →
  aux_sym_1601 D t M (s 5) (s 1) (fun y => AuxNs173 (s 6) (z y)) → ∃ β lam, aux_sym_2064 D M w z β lam (s 3) (s 7)
def AuxStruct77 (S : aux_sym_10109) (C : ℕ) (D : AuxStruct54) (t : Fin 2 → aux_sym_5046 D.n ℚ) (M Y w : ℕ) {r : ℕ} (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) : Prop :=
  w₀ ∣ w ∧ aux_sym_4529 D M w ((S.C D).θ M) z ∧ ∀ s, AuxNs4330 C s → Y ≤ s 0 → AuxNs79 D M w z (s 1) ∧
    (∃ β lam, aux_sym_2064 D M w z β lam (s 4) (s 17)) ∧ ∀ i, aux_sym_1601 D t M (s i) (s 2) fun y => AuxNs173 (s (i + 10)) (z y)
def AuxNs4987 (S : aux_sym_10109) (C : ℕ) : Prop := ∀ D ι Y t M, aux_sym_7833 t₀ n D ι Y t M → ∃ (w r : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), AuxStruct77 w₀ S C D t M Y w z
variable {t₀ n w₀}

theorem aux_sym_7833.mono {D ι X X' t M} (h : aux_sym_7833 t₀ n D ι X t M) (l : X ≤ X') : aux_sym_7833 t₀ n D ι X' t M :=
  let ⟨a, b, c, d, e, f, g, i⟩ := h; ⟨a, b, aux_lem_22153 c l l, d, e, f, g.trans l, i.trans l⟩
theorem aux_lt_lem_1030 (h : aux_sym_6529.linIndepComplexDef_14) (c : aux_sym_2857 D₀ y₀ t₀) (n : ℕ) : ∃ w₀, 0 < w₀ ∧ AuxNs6434 t₀ n w₀ := by
  obtain ⟨c, w₀, p, h⟩ := h D₀ y₀ t₀ c n
  refine ⟨w₀, p, c, fun D ι X t M ⟨a1, a2, a3, aux_sym_6438, m0, aux_sym_9946, _⟩ w B d => ?_⟩
  obtain ⟨r, z, k, v, li, sp, l, nz, q⟩ := h D ι X t a1 a2 a3 aux_sym_6438 M w B m0 aux_sym_9946 d
  exact ⟨r, z, ⟨li, sp⟩, k, l, v, aux_iff_lem_1079.1 nz.1, nz.2, fun y ⟨f, a, b, c⟩ u u' =>
    of_complex_lem_275 (q f y a b c u u') (le_of_eq (by norm_cast))⟩
theorem aux_lem_13751 (aux_sym_1028 : complexDef_243) (h : aux_sym_10278.auxDef_2806) (c : AuxNs200 D₀ y₀ t₀) : aux_sym_999 t₀ n := by
  obtain ⟨c, _, -, h⟩ := h D₀ y₀ t₀ c n
  refine ⟨c + n ^ 2, fun s q D ι t M ⟨a1, a2, a3, aux_sym_6438, m0, _, l, _⟩ P ⟨k, aux_sym_3262, v, f, nz, p⟩ => ⟨{y | aux_sym_7508 D t (s 2) y ∧ v y ≠ 0},
    ⟨fun y o => o.1.choose_spec.2.2.1.1, fun j aux_sym_6083 g fg z => aux_sym_10829 aux_sym_1028 fg.1.1 f.1.1 nz (h D ι _ t a1 a2 a3 aux_sym_6438 _ _ _ (s 2) _
      (aux_sym_5190 L.aux_lem_8125 m0) ?_ (aux_lem_6526 (aux_lem_6664 fg f)) fun l' y a b c => ?_)⟩, fun y o => ⟨o.1.choose_spec.2.2.2.1, p y o.1 o.2⟩⟩⟩
  · have := Nat.pow_le_pow_left a2 2
    have := q.p 0 1 (a := M) (c := D.n ^ 2) (by omega)
    have := q.aux_sym_73 0 1
    exact q.p 1 2 (by omega)
  · by_cases e : v y = 0
    exacts [mul_eq_zero_of_right _ e, mul_eq_zero_of_left (z y ⟨⟨l', a, b, c⟩, e⟩) _]
theorem aux_sym_10961 (h : aux_sym_10278.auxDef_4593) (c : AuxNs200 D₀ y₀ t₀) (p : 0 < w₀) (zp : AuxNs6434 t₀ n w₀) : aux_sym_5237 t₀ n w₀ := by
  obtain ⟨c, _, -, h⟩ := h w₀ p D₀ y₀ t₀ c n
  refine ⟨c, fun s q D ι t M a => ?_⟩
  obtain ⟨a1, a2, a3, aux_sym_6438, m0, aux_sym_9946, l, -⟩ := id a
  obtain ⟨w, d, e⟩ := h D ι _ t a1 a2 a3 aux_sym_6438 M m0 aux_sym_9946
  have e' : ∀ r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), AuxNs2654 D M w z → AuxNs79 D M w z (s 1) := fun r z b =>
    aux_lem_16158 (e r z b.1 b.2) (q.p 0 1 (by omega))
  obtain ⟨r, z, b, -⟩ := zp.choose_spec D ι _ t M a w 0 d
  exact ⟨w, d, le_self_add.trans (e' r z b).pos.2.2.2.2, e'⟩
theorem aux_lem_13571 (aux_sym_1028 : complexDef_243) (zp : AuxNs6434 t₀ n w₀) (aux_sym_3644 : aux_sym_999 t₀ n) : aux_sym_604 t₀ n w₀ := by
  obtain ⟨c, zp⟩ := zp
  obtain ⟨C, aux_sym_3644⟩ := aux_sym_3644
  refine ⟨c + C, fun s q D ι t M a w P d l nz p => ?_⟩
  have aux_sym_2908 := a.2.2.2.2.2.2.1
  have := q.aux_sym_73 0 1
  have := q.aux_sym_73 1 2
  have := q.aux_sym_73 2 3
  have := q.aux_sym_73 3 5
  obtain ⟨r, u, b, z⟩ := zp D ι _ t M a w (s 5) d
  have := q.p 1 2 (a := s 0 + M + w + 2) (c := c) (by omega)
  obtain ⟨S, h1, h2⟩ := aux_sym_3644 _ (q.aux_sym_76 3).aux_sym_9054 D ι t M (a.mono (show s 0 ≤ s 3 by omega)) _ ((p.aux_decl_400 aux_sym_1028 z).aux_lem_508 dvd_rfl le_rfl
    (show _ ≤ s 3 by omega) fun _ _ => id)
  refine ⟨r, u, S, b, h1, fun y m => ⟨(h2 y m).2.1, of_complex_lem_275 ((h2 y m).2.2 fun o => ?_) (Nat.cast_le.2 (q.p 5 6 (by omega)))⟩⟩
  obtain ⟨f, f1, f2⟩ := nz y (h1.1 m)
  obtain ⟨x, e⟩ := b.2.2 f f1
  exact f2 ((e y (h1.1 m)).trans (by rw [o, dotProduct_zero]))
theorem ne_zero_of_complex_lem_28 {D : AuxStruct54} {r M M' w Δ : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} (e : AuxNs79 D M' w z Δ) (d : M' ∣ M) (k : ℕ) :
    ∀ y ∈ D.X, ∃ f, D.AuxStruct153 M (k * w) f ∧ f y ≠ 0 := fun _ m => (Function.ne_iff.1 (aux_lem_28492 e m)).elim fun i n =>
  ⟨_, aux_sym_7250 (aux_lem_14267 (e.aux_sym_4243 i) d) k, pow_ne_zero k n⟩
theorem aux_sym_9309 (aux_sym_1028 : complexDef_243) (h : AuxNs3175) (zp : AuxNs6434 t₀ n w₀) (em : aux_sym_5237 t₀ n w₀) (aux_sym_10153 : aux_sym_604 t₀ n w₀) : aux_sym_1501 t₀ n w₀ := by
  obtain ⟨c, h⟩ := h n
  obtain ⟨C, em⟩ := em
  obtain ⟨C', aux_sym_10153⟩ := aux_sym_10153
  refine ⟨c + C + C', fun s q D ι t M a k k' m m' A b M' Δ aux_sym_5270 d l fa aux_sym_8738 aux_sym_1133 ia p => ?_⟩
  have aux_sym_2908 := a.2.2.2.2.2.2.1
  have := q.aux_sym_73 0 1
  have := q.aux_sym_73 1 6
  obtain ⟨w, aux_sym_1254, -, e⟩ := em s q.aux_sym_9054 D ι t M a
  obtain ⟨r, z, aux_sym_490, -⟩ := zp.choose_spec D ι _ t M a w 0 aux_sym_1254
  obtain ⟨r', u, S, bu, aux_sym_3644, hp⟩ := aux_sym_10153 s q.aux_sym_9054 D ι t M a (k * k') _ (d.mul_left k) (q.m 0 1 (by omega) (by omega)) (ne_zero_of_complex_lem_28 aux_sym_8738 aux_sym_1133 k) p
  obtain ⟨d, ρ, d0, hz, aux_sym_8248⟩ := h D r M w z (s 1) a.2.1 (by omega) (e r z aux_sym_490) k k' m m' r' A b u S (s 6) (Nat.cast_nonneg _) aux_sym_5270
    aux_sym_8738.pos.2.2.2.1 (by omega) (aux_lem_25805 aux_sym_3644 (q.p 1 3 (by omega))) fa (fun i => aux_lem_14267 (aux_sym_8738.aux_sym_4243 i) aux_sym_1133) bu.1 bu.iff
    (fun i => ⟨ia _ (bu.2.1 i), aux_sym_8738.int M k _ a.2.2.2.2.1 (by rw [mul_comm]; exact bu.2.1 i)⟩) (aux_exists_lem_460 aux_sym_1028 aux_sym_8738)
    (fun _ => aux_lem_28492 aux_sym_8738) fun y m => ⟨(hp y m).1.1, (hp y m).1.2, (hp y m).2⟩
  have : ((s 1 : ℝ) + s 6 + 2) ^ c ≤ s 7 := by exact_mod_cast q.p 6 7 (a := s 1 + s 6 + 2) (by omega)
  exact ⟨d, ρ, d0, W.aux_sym_3091.mono hz this, aux_lem_26406 aux_sym_8248 this⟩
theorem aux_lem_16925 (aux_sym_1028 : complexDef_243) (h : auxDef_1899) (aux_sym_10153 : aux_sym_604 t₀ n w₀) : aux_sym_3872 t₀ n w₀ := by
  obtain ⟨c, h⟩ := h n
  obtain ⟨C, aux_sym_10153⟩ := aux_sym_10153
  refine ⟨c + C, fun s q D ι t M a w r z d e p => ?_⟩
  obtain ⟨β, b⟩ := (aux_sym_1028 D).1
  have aux_sym_9054 : aux_decl_190 D ≤ s 0 := le_trans (by simpa using b.1.fintype_card_le_finrank) (a.2.1.trans a.2.2.2.2.2.2.2)
  have lw := le_self_add.trans e.pos.2.2.2.2
  have := q.aux_sym_73 0 6
  obtain ⟨r', u, S, bu, aux_sym_3644, hp⟩ := aux_sym_10153 s q.aux_sym_9054 D ι t M a (w * (w * (aux_decl_190 D + 1) + 1)) _ (d.mul_right _)
    (calc _ ≤ s 0 * (s 0 * (s 0 + 1) + 1) := by gcongr
      _ ≤ (s 0 + 1) ^ 3 := Nat.le.intro (k := 2 * s 0 ^ 2 + 2 * s 0 + 1) (by ring)
      _ ≤ _ := q.p 0 1 (by omega)) (by rw [mul_comm]; exact ne_zero_of_complex_lem_28 e dvd_rfl _) p
  obtain ⟨lam, h⟩ := h D r M w z (s 0) a.2.1 a.2.2.2.2.2.2.1 e r' u β (s 3) S (s 6) (Nat.cast_nonneg _) b (q.p 0 3 (by omega)) aux_sym_3644
    bu.1 bu.iff hp
  exact ⟨β, lam, aux_lem_3357 h le_rfl (by exact_mod_cast q.p 6 7 (a := s 0 + s 6 + 2) (by omega))⟩
theorem aux_sym_10533 {S : aux_sym_10109} (aux_sym_1028 : complexDef_243) (aux_sym_9445 : aux_sym_10278.complexDef_314 S) (aux_sym_8675 : aux_sym_10278.aux_sym_6058 D₀) (zp : AuxNs6434 t₀ n w₀) (aux_sym_3644 : aux_sym_999 t₀ n) (em : aux_sym_5237 t₀ n w₀)
    (aux_sym_4713 : aux_sym_1501 t₀ n w₀) (lm : aux_sym_3872 t₀ n w₀) : ∃ C, AuxNs4987 t₀ n w₀ S C := by
  obtain ⟨c, zp⟩ := zp
  obtain ⟨C₁, aux_sym_3644⟩ := aux_sym_3644
  obtain ⟨C₂, em⟩ := em
  obtain ⟨C₃, aux_sym_4713⟩ := aux_sym_4713
  obtain ⟨C₄, lm⟩ := lm
  refine ⟨c + C₁ + C₂ + C₃ + C₄, fun D ι Y t M a => ?_⟩
  obtain ⟨r, q, rfl, ge⟩ : ∃ r, AuxNs4330 (c + C₁ + C₂ + C₃ + C₄) r ∧ r 0 = Y ∧
      ∀ s, AuxNs4330 (c + C₁ + C₂ + C₃ + C₄) s → Y ≤ s 0 → ∀ k, r k ≤ s k := ⟨aux_decl_248 _ Y, aux_lem_4881, rfl, fun _ => AuxNs4330.aux_decl_218⟩
  have aux_sym_2908 := a.2.2.2.2.2.2.1
  obtain ⟨w, d, lw, e⟩ := em r q.aux_sym_9054 D ι t M a
  obtain ⟨m, z, b, p⟩ := zp D ι _ t M a w (r 7) d
  have aux_sym_3994 := e m z b
  have aux_sym_6643 := aux_sym_3994.pos.2.2.2.1
  have := aux_sym_3994.pos.2.2.2.2
  have := q.aux_sym_73 0 1
  have := q.aux_sym_73 1 2
  have := q.aux_sym_73 2 3
  have := q.aux_sym_73 2 4
  have := q.aux_sym_73 4 7
  have aux_sym_5555 := q.p 1 2 (a := r 0 + M + w + 2) (c := c) (by omega)
  replace p : aux_sym_1601 D t M (r 7) (r 2) fun y => AuxNs173 (r 8) (z y) := p.aux_lem_508 dvd_rfl le_rfl aux_sym_5555 fun y m h =>
    of_complex_lem_275 (h (aux_lem_28492 aux_sym_3994 m)) (Nat.cast_le.2 (q.p 7 8 (by omega)))
  have a2 := a.mono (show r 0 ≤ r 2 by omega)
  have key : ∀ s, AuxNs4330 (c + C₁ + C₂ + C₃ + C₄) s → r 0 ≤ s 0 → aux_sym_1601 D t M (s 0) (r 2) fun y => AuxNs173 (s 10) (z y) := fun s q' l => by
    have g := ge s q' l
    have := g 1
    have := q'.aux_sym_73 0 1
    have := q'.aux_sym_73 1 7
    have := q'.aux_sym_73 7 8
    have := q'.aux_sym_73 9 10
    have := q'.m 8 9 (a := w) (b := s 8) (by omega) (by omega)
    obtain ⟨m', z', b', p'⟩ := zp D ι _ t M a w (s 7) d
    have h_step_11545 := e m' z' b'
    have := h_step_11545.pos.2.2.2.2
    replace p' : aux_sym_1601 D t M (s 7) (r 2) fun y => AuxNs173 (s 8) (z' y) := p'.aux_lem_508 dvd_rfl le_rfl aux_sym_5555 fun y m h =>
      of_complex_lem_275 (h (aux_lem_28492 h_step_11545 m)) (Nat.cast_le.2 (q'.p 7 8 (by omega)))
    obtain ⟨δ, ρ, δ0, -, aux_sym_8248⟩ := aux_sym_4713 _ (q.aux_sym_4646 q' g 2 2).aux_sym_9054 D ι t M a2 w w m m' z z' M _ aux_sym_6643 d (show _ ≤ r 2 by omega) aux_sym_3994.aux_sym_4243 h_step_11545 dvd_rfl
      (fun f => aux_sym_3994.int M w f a.2.2.2.2.1) ((p.aux_decl_400 aux_sym_1028 (p'.aux_lem_508 dvd_rfl (g 7) le_rfl fun _ _ => id)).aux_lem_508 dvd_rfl le_rfl
        (show _ ≤ r 3 by omega) fun y _ h => ⟨of_complex_lem_275 h.1 (Nat.cast_le.2 (g 8)), h.2⟩)
    exact p'.aux_lem_508 dvd_rfl (by omega) le_rfl fun y m h => of_complex_lem_275 (of_complex_lem_603 (aux_lem_25240 (B := s 9) aux_sym_8248 δ0 aux_sym_6643 (by positivity) m h))
      (by exact_mod_cast (show s 9 + w * s 8 ≤ s 10 by omega))
  obtain ⟨A, h1, h2⟩ := aux_sym_3644 _ (q.aux_sym_76 2).aux_sym_9054 D ι t M a2 _ (p.aux_lem_508 dvd_rfl (show r 4 ≤ _ by omega) le_rfl fun _ _ => id)
  refine ⟨w, m, z, d, aux_sym_9445 D M w m z _ A _ (aux_sym_10278.J.aux_sym_7269 aux_sym_8675 a.2.2.1) aux_sym_3994 b.2 (aux_lem_25805 h1 (show _ ≤ r 2 by omega)) h2, fun s q' l => ?_⟩
  have k : ∀ i, aux_sym_1601 D t M (s i) (s 2) fun y => AuxNs173 (s (i + 10)) (z y) := fun i => (key _ (q'.aux_sym_76 i) (l.trans (by
    rcases i with _ | i
    exacts [le_rfl, le_trans (by omega) (q'.aux_sym_73 0 (i + 1))]))).aux_lem_508 dvd_rfl le_rfl (ge s q' l 2) fun _ _ => id
  have e1 := aux_lem_16158 aux_sym_3994 (ge s q' l 1)
  have := q'.aux_sym_73 0 1
  exact ⟨e1, lm _ (q'.aux_sym_4646 q' (fun _ => le_rfl) 1 10).aux_sym_9054 D ι t M (a.mono (show r 0 ≤ s 1 by omega)) w m z d e1 (k 6), k⟩

end aux_sym_6671.aux_sym_7188.T
