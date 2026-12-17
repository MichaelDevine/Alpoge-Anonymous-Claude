import Proofs.Matrix.MatrixDetFinrank23
import Proofs.Matrix.MatrixDetComplexLe17

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.T
open Matrix aux_sym_6671.aux_sym_6966.Q aux_sym_6671.aux_sym_7188.K
open W (aux_sym_816 aux_sym_1372 aux_sym_8415 auxDef_194 AuxNs188 aux_sym_1830 AuxNs173 AuxNs21 AuxNs79 AuxNs2084 aux_sym_5458 aux_sym_2678 matrixDef_334 auxDef_2239 aux_sym_2064)
open aux_sym_10278 (aux_sym_10258 Span AuxNs2478)
open aux_sym_6529.aux_sym_7990 (aux_lem_9774 aux_lem_296 aux_lem_29261)
open W.MvpolyPolyNs67 (aux_lem_9000)
section
variable (D₀ : AuxStruct54) (y₀ : aux_sym_3583 D₀.n ℝ) (t₀ : Fin 2 → aux_sym_5046 D₀.n ℚ) (n w₀ : ℕ)
def auxDef_13909 := aux_sym_4729.AuxNs4961.aux_sym_3268 fun h : aux_sym_6529.linIndepComplexDef_14 ∧ aux_sym_10278.aux_sym_2857 D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n
def auxDef_6684 (c : ℕ) := aux_sym_4729.AuxNs4961.aux_sym_3268 (fun h : aux_sym_10278.auxDef_4593 ∧ 0 < w₀ ∧ aux_sym_10278.AuxNs200 D₀ y₀ t₀ => h.1 w₀ h.2.1 D₀ y₀ t₀ h.2.2 n) c ()
def auxDef_13590 (c : ℕ) := aux_sym_4729.AuxNs4961.aux_sym_3268 (fun h : aux_sym_10278.auxDef_2806 ∧ aux_sym_10278.AuxNs200 D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n) c ()
def auxDef_464 (c : ℕ) := aux_sym_4729.AuxNs4961.aux_sym_3268 (fun h : aux_sym_6529.auxDef_11504 ∧ aux_sym_10278.AuxNs200 D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n) c ()
def auxDef_13078 := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : W.auxDef_1899 => h n
def auxDef_963 := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : auxDef_11963 => h n
def auxDef_4944 := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : W.detComplexLogDef => h n
def auxDef_1812 := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : aux_sym_10278.auxDef_14276 => h n
def auxDef_6265 := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : aux_sym_6529.auxDef_8147 => h n
variable {D₀}
def auxDef_9427 := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : AuxNs6434 t₀ n w₀ => h
def auxDef_12622 := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : aux_sym_999 t₀ n => h
def auxDef_6365 := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : aux_sym_5237 t₀ n w₀ => h
def auxDef_3442 := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : aux_sym_604 t₀ n w₀ => h
def auxDef_5418 := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : aux_sym_1501 t₀ n w₀ => h
def auxDef_6985 := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : aux_sym_3872 t₀ n w₀ => h
end
theorem aux_le_lem_7199 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {C a : ℕ} (p : C + 6 ≤ aux_sym_6930) (q : a ≤ aux_sym_6930) (k : ℕ) : ∃ c ≤ aux_sym_4729.A (2 * k + 3) aux_sym_6930, ∀ (X : ℕ) (L : ℝ), 0 ≤ L → (aux_decl_248 C (X + a + ⌈L⌉₊) k : ℝ) ≤ (X + L + 2) ^ c := by
  induction k with
  | zero => exact ⟨0 + (a + 1) * 1, show _ ≤ aux_sym_4729.A 3 aux_sym_6930 from by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun X L l => le_trans (by
      rw [aux_decl_248]; push_cast; linarith [Nat.ceil_lt_add_one l]) (aux_sym_6826 (t := X + L + 2) (le_add_of_nonneg_left (by positivity)) a 0 1)⟩
  | succ k ih =>
    obtain ⟨c, u₀, h⟩ := ih
    refine ⟨(7 + c) * (C + 6), aux_sym_4729.AuxNs4961.aux_sym_255 (j := 2 * k + 3 + 1) aux_sym_8675 (aux_sym_4729.AuxNs4961.ad aux_sym_8675 (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)) u₀) (aux_sym_4729.AuxNs4961.aux_sym_151 p), fun X L l => ?_⟩
    have t : (2 : ℝ) ≤ X + L + 2 := le_add_of_nonneg_left (by positivity)
    have u := one_le_pow₀ (n := c) (one_le_two.trans t)
    have v := mul_le_mul_of_nonneg_right (aux_sym_1023 t 7) (zero_le_one.trans u)
    rw [aux_decl_248, pow_mul, pow_add _ 7]
    push_cast at v ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith [h X L l]) _
end aux_sym_6671.aux_sym_7188.T
namespace aux_sym_6671.aux_sym_7188.T
open Matrix aux_sym_6671.aux_sym_6966.Q aux_sym_6671.aux_sym_7188.K
open W (aux_sym_816 aux_sym_8415 auxDef_194 aux_sym_1830 AuxNs173 AuxNs21 AuxNs79 AuxNs2084 aux_sym_2678 aux_sym_2064 aux_sym_4529 Int AuxNs292 AuxNs3175 auxDef_1899 aux_decl_190)
open aux_sym_10278 (aux_sym_2857 AuxNs200)
open aux_sym_10278.J (aux_iff_lem_1079 aux_lem_6526 aux_sym_5190)
variable {D₀ : AuxStruct54} {y₀ : aux_sym_3583 D₀.n ℝ} {t₀ : Fin 2 → aux_sym_5046 D₀.n ℚ} {n w₀ : ℕ}
theorem aux_le_lem_1585 {aux_sym_6930 : ℕ} (h : ∃ c ≤ aux_sym_6930, auxDef_13909 D₀ y₀ t₀ n c w₀) : ∃ c ≤ aux_sym_6930, auxDef_9427 t₀ n w₀ c := by
  obtain ⟨c, p, -, h⟩ := h
  refine ⟨c, p, fun D ι X t M ⟨a1, a2, a3, aux_sym_6438, m0, aux_sym_9946, _⟩ w B d => ?_⟩
  obtain ⟨r, z, k, v, li, sp, l, nz, q⟩ := h D ι X t a1 a2 a3 aux_sym_6438 M w B m0 aux_sym_9946 d
  exact ⟨r, z, ⟨li, sp⟩, k, l, v, aux_iff_lem_1079.1 nz.1, nz.2, fun y ⟨f, a, b, c⟩ u u' =>
    of_complex_lem_275 (q f y a b c u u') (le_of_eq (by norm_cast))⟩
theorem aux_le_lem_6969 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_1028 : complexDef_243) (_ : n ≤ aux_sym_6930) (h : ∃ c ≤ aux_sym_6930, auxDef_13590 D₀ y₀ t₀ n c) : ∃ c ≤ aux_sym_4729.A 5 aux_sym_6930, auxDef_12622 t₀ n c := by
  obtain ⟨c, _, -, h⟩ := h
  refine ⟨c + n ^ 2, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun s q D ι t M ⟨a1, a2, a3, aux_sym_6438, m0, _, l, _⟩ P ⟨k, aux_sym_3262, v, f, nz, p⟩ => ⟨{y | aux_sym_7508 D t (s 2) y ∧ v y ≠ 0},
    ⟨fun y o => o.1.choose_spec.2.2.1.1, fun j aux_sym_6083 g fg z => aux_sym_10829 aux_sym_1028 fg.1.1 f.1.1 nz (h D ι _ t a1 a2 a3 aux_sym_6438 _ _ _ (s 2) _
      (aux_sym_5190 L.aux_lem_8125 m0) ?_ (aux_lem_6526 (aux_lem_6664 fg f)) fun l' y a b c => ?_)⟩, fun y o => ⟨o.1.choose_spec.2.2.2.1, p y o.1 o.2⟩⟩⟩
  · have := Nat.pow_le_pow_left a2 2
    have := q.p 0 1 (a := M) (c := D.n ^ 2) (by omega)
    have := q.aux_sym_73 0 1
    exact q.p 1 2 (by omega)
  · by_cases e : v y = 0
    exacts [mul_eq_zero_of_right _ e, mul_eq_zero_of_left (z y ⟨⟨l', a, b, c⟩, e⟩) _]
theorem aux_le_lem_1400 {aux_sym_6930 : ℕ} (h : ∃ c ≤ aux_sym_6930, auxDef_6684 D₀ y₀ t₀ n w₀ c) (zp : AuxNs6434 t₀ n w₀) : ∃ c ≤ aux_sym_6930, auxDef_6365 t₀ n w₀ c := by
  obtain ⟨c, p, -, h⟩ := h
  refine ⟨c, p, fun s q D ι t M a => ?_⟩
  obtain ⟨a1, a2, a3, aux_sym_6438, m0, aux_sym_9946, l, -⟩ := id a
  obtain ⟨w, d, e⟩ := h D ι _ t a1 a2 a3 aux_sym_6438 M m0 aux_sym_9946
  have e' : ∀ r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), AuxNs2654 D M w z → AuxNs79 D M w z (s 1) := fun r z b =>
    aux_lem_16158 (e r z b.1 b.2) (q.p 0 1 (by omega))
  obtain ⟨r, z, b, -⟩ := zp.choose_spec D ι _ t M a w 0 d
  exact ⟨w, d, le_self_add.trans (e' r z b).pos.2.2.2.2, e'⟩
theorem aux_le_lem_265 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_1028 : complexDef_243) (zp : ∃ c ≤ aux_sym_6930, auxDef_9427 t₀ n w₀ c) (aux_sym_3644 : ∃ c ≤ aux_sym_6930, auxDef_12622 t₀ n c) : ∃ c ≤ aux_sym_4729.A 5 aux_sym_6930, auxDef_3442 t₀ n w₀ c := by
  obtain ⟨c, _, zp⟩ := zp
  obtain ⟨C, _, aux_sym_3644⟩ := aux_sym_3644
  refine ⟨c + C, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun s q D ι t M a w P d l nz p => ?_⟩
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
theorem aux_le_lem_5634 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_1028 : complexDef_243) (h : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs301.auxDef_2249 n c) (zp : AuxNs6434 t₀ n w₀) (em : ∃ c ≤ aux_sym_6930, auxDef_6365 t₀ n w₀ c)
    (aux_sym_10153 : ∃ c ≤ aux_sym_6930, auxDef_3442 t₀ n w₀ c) : ∃ c ≤ aux_sym_4729.A 5 aux_sym_6930, auxDef_5418 t₀ n w₀ c := by
  obtain ⟨c, _, h⟩ := h
  obtain ⟨C, _, em⟩ := em
  obtain ⟨C', _, aux_sym_10153⟩ := aux_sym_10153
  refine ⟨c + C + C', by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun s q D ι t M a k k' m m' A b M' Δ aux_sym_5270 d l fa aux_sym_8738 aux_sym_1133 ia p => ?_⟩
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
theorem aux_le_lem_6624 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_1028 : complexDef_243) (h : ∃ c ≤ aux_sym_6930, auxDef_13078 n c) (aux_sym_10153 : ∃ c ≤ aux_sym_6930, auxDef_3442 t₀ n w₀ c) : ∃ c ≤ aux_sym_4729.A 5 aux_sym_6930, auxDef_6985 t₀ n w₀ c := by
  obtain ⟨c, _, h⟩ := h
  obtain ⟨C, _, aux_sym_10153⟩ := aux_sym_10153
  refine ⟨c + C, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun s q D ι t M a w r z d e p => ?_⟩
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
theorem aux_le_lem_3675 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {S : aux_sym_10109} (aux_sym_1028 : complexDef_243) (aux_sym_9445 : aux_sym_10278.complexDef_314 S) (b₀ : aux_sym_10278.aux_sym_6058 D₀) (zp : ∃ c ≤ aux_sym_6930, auxDef_9427 t₀ n w₀ c) {C₁ : ℕ} (_ : C₁ ≤ aux_sym_6930)
    (aux_sym_3644 : auxDef_12622 t₀ n C₁) (em : ∃ c ≤ aux_sym_6930, auxDef_6365 t₀ n w₀ c) (aux_sym_4713 : ∃ c ≤ aux_sym_6930, auxDef_5418 t₀ n w₀ c) (lm : ∃ c ≤ aux_sym_6930, auxDef_6985 t₀ n w₀ c) :
    ∃ C ≤ aux_sym_4729.A 5 aux_sym_6930, C₁ ≤ C ∧ AuxNs4987 t₀ n w₀ S C := by
  obtain ⟨c, _, zp⟩ := zp
  obtain ⟨C₂, _, em⟩ := em
  obtain ⟨C₃, _, aux_sym_4713⟩ := aux_sym_4713
  obtain ⟨C₄, _, lm⟩ := lm
  refine ⟨c + C₁ + C₂ + C₃ + C₄, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, by omega, fun D ι Y t M a => ?_⟩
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
  refine ⟨w, m, z, d, aux_sym_9445 D M w m z _ A _ (aux_sym_10278.J.aux_sym_7269 b₀ a.2.2.1) aux_sym_3994 b.2 (aux_lem_25805 h1 (show _ ≤ r 2 by omega)) h2, fun s q' l => ?_⟩
  have k : ∀ i, aux_sym_1601 D t M (s i) (s 2) fun y => AuxNs173 (s (i + 10)) (z y) := fun i => (key _ (q'.aux_sym_76 i) (l.trans (by
    rcases i with _ | i
    exacts [le_rfl, le_trans (by omega) (q'.aux_sym_73 0 (i + 1))]))).aux_lem_508 dvd_rfl le_rfl (ge s q' l 2) fun _ _ => id
  have e1 := aux_lem_16158 aux_sym_3994 (ge s q' l 1)
  have := q'.aux_sym_73 0 1
  exact ⟨e1, lm _ (q'.aux_sym_4646 q' (fun _ => le_rfl) 1 10).aux_sym_9054 D ι t M (a.mono (show r 0 ≤ s 1 by omega)) w m z d e1 (k 6), k⟩
end aux_sym_6671.aux_sym_7188.T
namespace aux_sym_6671.aux_sym_7188.T
open Matrix aux_sym_6671.aux_sym_6966.Q aux_sym_6671.aux_sym_7188.K
open W (aux_sym_816 aux_sym_8415 auxDef_194 aux_sym_1830 AuxNs173 AuxNs21 AuxNs79 aux_sym_2678 auxDef_4220 detComplexLogDef AuxStruct121)
open aux_sym_10278 (AuxNs200)
open aux_sym_10278.J (aux_iff_lem_1079)
variable {D₀ : AuxStruct54} {y₀ : aux_sym_3583 D₀.n ℝ} {t₀ : Fin 2 → aux_sym_5046 D₀.n ℚ} {n w₀ C₀ : ℕ} {S : aux_sym_10109}
theorem aux_lem_27229 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_1028 : complexDef_243) (aux_sym_5026 : auxDef_4220 S) (hk : ∃ c ≤ aux_sym_6930, auxDef_4944 n c) (aux_sym_7835 : ∃ c ≤ aux_sym_6930, auxDef_464 D₀ y₀ t₀ n c)
    (aux_sym_1254 : ∃ c ≤ aux_sym_6930, auxDef_6265 n c) (cut : AuxNs200 D₀ y₀ t₀) (aux_sym_4713 : ∃ c ≤ aux_sym_6930, auxDef_5418 t₀ n w₀ c) (_ : C₀ ≤ aux_sym_6930) (aux_sym_1573 : AuxNs4987 t₀ n w₀ S C₀) : ∃ C ≤ aux_sym_4729.A 5 aux_sym_6930, C₀ ≤ C ∧ ∀ s, AuxNs4330 C s → ∀ D ι t M w r (z : _ → Fin r → ℂ) D' ι' t' M' w' r' (z' : _ → Fin r' → ℂ)
      (E : AuxStruct54) p q, aux_sym_7833 t₀ n D ι (s 0) t M → AuxStruct77 w₀ S C₀ D t M (s 0) w z → aux_sym_7833 t₀ n D' ι' (s 0) t' M' →
      AuxStruct77 w₀ S C₀ D' t' M' (s 0) w' z' → 0 < D.n / D'.n → auxDef_194 E → E.n = D.n → aux_sym_8415 D' E p 1 (s 1) →
      (∀ aux_sym_8294 y, aux_sym_2678 E p t' aux_sym_8294 → aux_sym_7508 D' t' (s 11) y → aux_sym_7508 E aux_sym_8294 (s 12) (aux_sym_816 p y)) → 0 < q → q ≤ s 1 → ∃ m, 0 < m ∧ m ≤ s 2 ∧
        ∀ (N : ℕ) s', AuxNs4330 C s' → 0 < N → s 24 ≤ s' 0 → Real.log N ≤ s' 0 → ∃ d, d ≠ 0 ∧ aux_sym_1830 (s' 5) d ∧ ∀ η, E.AuxNs199 D η →
          (∀ i k, (η i k).den ∣ q * N) → ∃ j, D'.aux_sym_8435 j ∧
            AuxNs21 D'.X (s' 5) d (m * w') (m * (D.n / D'.n * w)) (fun y => j y • z (aux_sym_816 (η * p) y)) z' := by
  obtain ⟨c₁, x₁, hk⟩ := hk
  obtain ⟨c₂, x₂, -, aux_sym_7835⟩ := aux_sym_7835
  obtain ⟨c₃, x₃, aux_sym_1254⟩ := aux_sym_1254
  obtain ⟨C₁, x₄, aux_sym_4713⟩ := aux_sym_4713
  refine ⟨C₀ + C₁ + c₁ + c₂ + c₃, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, by omega, ?_⟩
  clear x₁ x₂ x₃ x₄
  intro s Q D ι t M w r z D' ι' t' M' w' r' z' E p q a g a' g' e0 aux_sym_4639 en bp up q0 lq
  obtain ⟨-, aux_sym_9054, h_step_15062, -, -, -, aux_sym_2908, ln⟩ := a
  obtain ⟨h_step_34312, h_step_32349, h_step_426, ex', h_step_27406, -, h_step_49172, -⟩ := a'
  have := Q.aux_sym_73 0 1
  have := Q.aux_sym_73 1 2
  have := Q.aux_sym_73 2 3
  have := Q.aux_sym_73 3 4
  have := Q.aux_sym_73 4 5
  have := Q.aux_sym_73 5 6
  have := Q.aux_sym_73 6 7
  have := Q.aux_sym_73 7 12
  have := Q.aux_sym_73 12 18
  have := Q.aux_sym_73 18 21
  have := Q.aux_sym_73 21 23
  have := Q.aux_sym_73 23 24
  have : 3 ≤ s 1 := le_trans (by norm_num) (Q.p 0 1 (a := 2) (c := 2) (by omega))
  have le := Nat.div_le_self D.n D'.n
  obtain ⟨aux_sym_8294, h_step_15380⟩ := aux_sym_6529.aux_sym_7990.aux_lem_10058 D' E p 1 (s 1) t' h_step_34312 aux_sym_4639 bp fun i => (ex' i).2
  have aux_sym_8030 : aux_sym_7833 t₀ n E (p * ι') (s 1) aux_sym_8294 3 := ⟨aux_sym_4639, en.trans_le aux_sym_9054, aux_lem_22153 (of_matrix_lem_130 h_step_34312 h_step_426 bp) (by omega) le_rfl, fun i => ⟨by
    rw [← Matrix.mul_assoc, (h_step_15380 i).1, Matrix.mul_assoc, (ex' i).1, Matrix.mul_assoc], (h_step_15380 i).2⟩, three_pos, dvd_rfl, this, by omega⟩
  obtain ⟨h_step_15634, aux_sym_3392, h_step_6189, -, h_step_37380, aux_sym_3303⟩ := aux_sym_1573 E _ _ _ _ aux_sym_8030
  obtain ⟨aux_sym_801, ⟨h_step_26136, lE, LE⟩, pE⟩ := aux_sym_3303 _ (Q.aux_sym_76 1).aux_sym_9054 le_rfl
  obtain ⟨aux_sym_1682, ⟨β, lam, aux_sym_6270⟩, -⟩ := g.2.2 _ (Q.aux_sym_76 1).aux_sym_9054 (show s 0 ≤ s 1 by omega)
  obtain ⟨h_step_31967, -, h_step_33876⟩ := g'.2.2 s Q.aux_sym_9054 le_rfl
  obtain ⟨k, aux_sym_3262, v, aux_sym_6865, aux_sym_8261, aux_sym_6589⟩ : aux_sym_1601 E aux_sym_8294 3 (s 13) (s 3) fun y => AuxNs173 (s 23) (h_step_6189 y) := pE 12
  change AuxNs79 E 3 h_step_15634 h_step_6189 (s 2) at aux_sym_801
  change AuxNs79 D M w z (s 2) at aux_sym_1682
  obtain ⟨A, iA, aux_sym_4⟩ := aux_sym_7835 E _ _ aux_sym_8294 aux_sym_4639 aux_sym_8030.2.1 aux_sym_8030.2.2.1 aux_sym_8030.2.2.2.1 (E.aux_sym_5807 3) 1 k v ⟨le_rfl, by simp, by simp⟩ ⟨aux_iff_lem_1079.2 aux_sym_6865, aux_sym_8261⟩
  replace iA : aux_sym_10278.AuxNs2478 E (s 4) A := ⟨iA.1, iA.2.1, aux_sym_6529.aux_sym_7990.aux_lem_9774 iA.2.2 (Q.p 3 4 (by omega))⟩
  have aux_sym_549 := bp.2.2.2.2.1
  have aux_sym_825 := h_step_15062.2.2.2.2.1
  have bp' : aux_sym_8415 D' E (A * p) (s 4) (s 4) := aux_lem_22153 (of_matrix_lem_130 aux_sym_4639 bp (of_det_lem_12 iA.1 iA.2.2 aux_sym_549)) (by omega) (by omega)
  obtain ⟨q', j₁, aux_sym_1323, aux_sym_10714, hj, aux_sym_3336, aux_sym_4243, it⟩ := aux_sym_1254 E D' (A * p) (s 4) aux_sym_8030.2.1 aux_sym_4639 h_step_34312 bp'
    (h_step_426.2.2.2.2.1.trans (Int.ofNat_le.2 (by omega)))
  replace aux_sym_10714 := aux_sym_10714.trans (Q.p 4 5 (by omega))
  have aux_sym_2758 : E.n / D'.n = D.n / D'.n := congrArg (· / D'.n) en
  simp only [aux_sym_2758] at aux_sym_4243 it
  generalize D.n / D'.n = e at e0 le aux_sym_4243 it ⊢
  obtain ⟨-, -, -, h_step_1215, h_step_39152⟩ := aux_sym_801.pos
  obtain ⟨-, -, -, aux_sym_6643, h_step_53499⟩ := aux_sym_1682.pos
  obtain ⟨-, -, -, h_step_31896, h_step_45753⟩ := h_step_31967.pos
  have m1 := Q.m 5 6 (a := M') (b := 3 * q') (by omega) (by omega)
  have aux_sym_1112 := Q.m 2 3 (a := e) (b := h_step_15634) (by omega) (by omega)
  have aux_sym_1090 : 0 < M' * (3 * q') := by positivity
  have y' := h_step_426.2.2.2.1 _ cut.aux_sym_10990.2.2.2
  have sz : aux_sym_1601 D' t' (3 * q') (s 11) (s 4) fun y => AuxNs173 (s 23) (j₁ y ^ h_step_15634 • h_step_6189 (aux_sym_816 (A * p) y)) := ⟨e * k,
    Q.m 3 4 (by omega) (by omega), _, aux_sym_4243 3 k v aux_sym_6865, ⟨_, y', mul_ne_zero (pow_ne_zero _ (aux_sym_3336 _ y')) (by
      rwa [aux_eq_lem_8987, ← aux_eq_lem_8987 p])⟩, fun y o nz => of_complex_lem_22 (aux_sym_6589 _ (by
        rw [aux_eq_lem_8987]
        exact (up aux_sym_8294 y h_step_15380 o).aux_sym_192 iA aux_sym_549 (Q.m 12 13 (by omega) (by omega)) (
          calc _ ≤ s 12 * (s 12 * s 12) ^ 2 * s 12 := by gcongr <;> omega
            _ = s 12 ^ 6 := by ring
            _ ≤ _ := Q.p 12 13 (by omega))) (right_ne_zero_of_mul nz)) (pow_ne_zero _ (aux_sym_3336 y o.choose_spec.2.2.1.1))⟩
  obtain ⟨d₁, ρ, h_step_39544, aux_sym_7014, aux_sym_1183⟩ := aux_sym_4713 _ (Q.aux_sym_4646 Q (fun _ => le_rfl) 6 17).aux_sym_9054 D' ι' t' (M' * (3 * q')) ⟨h_step_34312, h_step_32349,
    aux_lem_22153 h_step_426 (show _ ≤ s 6 by omega) (show _ ≤ s 6 by omega), ex', aux_sym_1090, (dvd_mul_right 3 q').mul_left _, m1,
      show _ ≤ s 6 by omega⟩ (e * h_step_15634) w' aux_sym_3392 r' (fun y => j₁ y ^ h_step_15634 • h_step_6189 (aux_sym_816 (A * p) y)) z' M' _ (mul_pos e0 h_step_1215) g'.1
    (show _ ≤ s 6 by omega) (fun i => aux_lem_14267 (aux_sym_4243 3 h_step_15634 _ (aux_sym_801.aux_sym_4243 i)) (dvd_mul_left _ _)) h_step_31967 (dvd_mul_right _ _)
    (fun f => it 3 h_step_15634 aux_sym_3392 h_step_6189 _ _ w' f aux_sym_801 aux_sym_1090) (((sz.aux_lem_508 (dvd_mul_left _ M') le_rfl le_rfl fun _ _ => id).aux_decl_400 aux_sym_1028
      ((h_step_33876 11).aux_lem_508 (dvd_mul_right _ _) le_rfl le_rfl fun _ _ => id)).aux_lem_508 dvd_rfl le_rfl (show _ ≤ s 7 by omega)
        fun y _ h => ⟨h.1, of_complex_lem_275 h.2 (Nat.cast_le.2 (show s 21 ≤ s 23 by omega))⟩)
  change aux_sym_1830 (s 24) d₁ at aux_sym_7014
  simp only [smul_smul] at aux_sym_1183
  obtain ⟨aux_sym_4055, h_step_51157, h_step_41874, dA⟩ := aux_sym_6529.aux_sym_7990.of_det_lem_2 iA.1 aux_sym_549 iA.2.2
  replace h_step_41874 := h_step_41874.trans (Q.m 4 5 (by omega) (by omega))
  obtain ⟨ρ', h_step_54755⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w) h_step_1215
  obtain ⟨c', -⟩ := aux_sym_1771 D'
  obtain ⟨aux_sym_9789, -⟩ := aux_sym_1771 E
  refine ⟨h_step_15634, h_step_1215, by omega, fun N s' Q' aux_sym_3759 l1 aux_sym_1247 => ?_⟩
  have aux_sym_10678 : 0 < q * N * aux_sym_4055 := by positivity
  obtain ⟨ν, h_step_5294, h_step_29147, co⟩ := aux_sym_5026 D E r aux_sym_3392 M 3 w h_step_15634 z h_step_6189 _ _ aux_sym_10678 aux_sym_1682 aux_sym_801 g.2.1 h_step_37380
  obtain ⟨d₂, h_step_3826, aux_sym_619, T1⟩ := hk D E r aux_sym_3392 M 3 w h_step_15634 z h_step_6189 (s 2) β h_step_26136 lam lE (s 18) _ ν aux_sym_9054 (by omega) (by omega)
    (aux_sym_825.trans (Int.ofNat_le.2 (by omega))) (aux_sym_549.trans (Int.ofNat_le.2 (by omega))) (Nat.cast_nonneg _) aux_sym_10678 h_step_5294 aux_sym_1682 aux_sym_801
    (aux_lem_3357 aux_sym_6270 (Q.p 2 5 (by omega)) le_rfl) (aux_lem_3357 LE (Q.p 2 5 (by omega)) le_rfl)
  have := Q'.aux_sym_73 0 1
  have := Q'.aux_sym_73 1 2
  have := Q'.aux_sym_73 2 3
  have := Q'.aux_sym_73 4 5
  have lb : ((s 2 : ℝ) + s 18 + Real.log ((q * N * aux_sym_4055 : ℕ) * ν) + 2) ^ c₁ ≤ s' 3 := by
    have aux_sym_5336 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le aux_sym_825)
    have aux_sym_5555 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le aux_sym_549)
    generalize (aux_sym_9261 D.L ℤ).det.natAbs = a at h_step_29147 aux_sym_5336
    generalize (aux_sym_9261 E.L ℤ).det.natAbs = b at h_step_29147 aux_sym_5555
    have aux_sym_8407 := Q.m 1 2 (a := a) (b := b) (by omega) (by omega)
    have aux_sym_6691 := Q.m 2 3 (a := a * b) (b := M * 3) (by omega) (by omega)
    have aux_sym_5404 := Q.p 0 1 (a := D.n) (c := 2) (by omega)
    have aux_sym_6360 := aux_sym_1586 (b := a * b * (M * 3)) (e := D.n ^ 2) aux_sym_3759 q0 h_step_51157 h_step_5294 (h_step_29147.trans_eq (by simp only [mul_assoc])) aux_sym_1247
    generalize a * b * (M * 3) = c at aux_sym_6691 aux_sym_6360
    generalize D.n ^ 2 = f at aux_sym_5404 aux_sym_6360
    have aux_sym_9087 := Q'.m 1 2 (a := 2 * (q + s' 0 + aux_sym_4055) + c) (b := f) (by omega) (by omega)
    generalize (2 * (q + s' 0 + aux_sym_4055) + c) * f = u at aux_sym_9087 aux_sym_6360
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 aux_sym_10678) (Nat.one_le_cast.2 h_step_5294))
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl aux_sym_6360) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 2 3 (a := s 2 + s 18 + (q + s' 0 + aux_sym_4055 + u) + 2) (by omega))
  have aux_sym_2187 : (s 24 : ℝ) ≤ s' 3 := Nat.cast_le.2 (by omega)
  replace aux_sym_7014 := W.aux_sym_3091.mono aux_sym_7014 aux_sym_2187
  replace aux_sym_619 := W.aux_sym_3091.mono aux_sym_619 lb
  have h_step_35810 : ((w' + e * h_step_15634 : ℕ) : ℝ) * s' 3 + (h_step_15634 + w : ℕ) * s' 3 ≤ s' 5 := by
    have aux_sym_8407 := Q'.m 3 4 (a := w' + e * h_step_15634) (b := s' 3) (by omega) (by omega)
    have aux_sym_6691 := Q'.m 3 4 (a := h_step_15634 + w) (b := s' 3) (by omega) (by omega)
    exact_mod_cast (add_le_add aux_sym_8407 aux_sym_6691).trans (by omega)
  refine ⟨_, mul_ne_zero (pow_ne_zero _ h_step_3826) (pow_ne_zero _ h_step_39544), W.aux_sym_3091.mono (W.aux_sym_3091.mul (W.aux_sym_3091.pow aux_sym_619 _) (W.aux_sym_3091.pow aux_sym_7014 _)) h_step_35810,
    fun η h_step_8695 h_step_53960 => ?_⟩
  have i' := aux_lem_27267 h_step_8695 (aux_sym_6529.aux_sym_7990.aux_lem_29732 iA.1)
  have d' := aux_lem_10948 (mul_pos q0 aux_sym_3759) h_step_51157 h_step_53960 dA
  obtain ⟨j, hj', T1⟩ := T1 _ i' d' (co _ i' d').1 (co _ i' d').2
  have aux_sym_6445 := of_complex_lem_393 (σ := fun y => ρ' * j₁ y ^ w) (τ := fun y => ρ * j₁ y ^ h_step_15634) (show AuxNs21 D'.X _ d₂ h_step_15634 w
    (fun y => j (aux_sym_816 (A * p) y) • z (aux_sym_816 (η * A⁻¹) (aux_sym_816 (A * p) y))) fun y => h_step_6189 (aux_sym_816 (A * p) y) from
      ⟨fun i => of_complex_lem_287 (T1.1 i) bp'.2.2.2.1, fun i => of_complex_lem_287 (T1.2 i) bp'.2.2.2.1⟩) fun y => by
    rw [mul_pow, mul_pow, h_step_54755, ← pow_mul, ← pow_mul, mul_comm w]
  have e1 : ∀ y, aux_sym_816 (η * A⁻¹) (aux_sym_816 (A * p) y) = aux_sym_816 (η * p) y := fun y => by
    rw [← aux_eq_lem_8987, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (Z.AuxNs34.det_lem_54 iA.1)]
  simp only [smul_smul, e1] at aux_sym_6445
  rw [show h_step_15634 * (e * w) = w * (e * h_step_15634) by ring]
  exact ⟨_, (aux_decl_241 D').mul_mem ((aux_decl_241 D').smul_mem ((aux_decl_241 D').pow_mem hj w) ρ') (of_matrix_complex_lem_10 L.aux_lem_25823 L.aux_lem_31058 c' aux_sym_9789
    (L.aux_eq_lem_6556 ⟨bp'.2.2.1, bp'.2.2.2.1⟩) bp'.2.2.2.1 hj'),
    aux_lem_26406 (aux_lem_2711 (aux_lem_26406 aux_sym_6445 lb) (aux_lem_26406 aux_sym_1183 aux_sym_2187) aux_sym_619 aux_sym_7014 h_step_1215 aux_sym_6643 h_step_31896 (mul_pos e0 h_step_1215)) h_step_35810⟩
theorem aux_lem_4255 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_1028 : complexDef_243) (aux_sym_9445 : aux_sym_10278.complexDef_314 S) (aux_sym_5026 : auxDef_4220 S) (cut : AuxNs200 D₀ y₀ t₀) (ln : n ≤ aux_sym_6930) (d₀ : D₀.n ≤ n)
    (zp : ∃ c ≤ aux_sym_6930, auxDef_13909 D₀ y₀ t₀ n c w₀) (em : ∃ c ≤ aux_sym_6930, auxDef_6684 D₀ y₀ t₀ n w₀ c) (aux_sym_3644 : ∃ c ≤ aux_sym_6930, auxDef_13590 D₀ y₀ t₀ n c)
    (aux_sym_7835 : ∃ c ≤ aux_sym_6930, auxDef_464 D₀ y₀ t₀ n c) (la : ∃ c ≤ aux_sym_6930, auxDef_13078 n c) (ch : ∃ c ≤ aux_sym_6930, auxDef_963 n c) (hk : ∃ c ≤ aux_sym_6930, auxDef_4944 n c)
    (re : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs301.auxDef_2249 n c) (fa : ∃ c ≤ aux_sym_6930, auxDef_1812 n c) (aux_sym_1254 : ∃ c ≤ aux_sym_6930, auxDef_6265 n c) : aux_sym_4729.AuxNs301.aux_sym_10315 S D₀ n (aux_sym_4729.A 99 aux_sym_6930) := by
  classical
  replace zp := aux_le_lem_1585 zp
  have aux_sym_2814 : AuxNs6434 t₀ n w₀ := zp.imp fun _ h => h.2
  replace aux_sym_3644 := aux_le_lem_6969 aux_sym_8675 aux_sym_1028 ln aux_sym_3644
  replace em := aux_le_lem_1400 em aux_sym_2814
  have aux_sym_10153 := aux_sym_4729.AuxNs4961.aux_decl_311 (i := 10) (aux_le_lem_265 (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) aux_sym_1028 (aux_sym_4729.AuxNs4961.aux_sym_7933 zp) aux_sym_3644)
  have aux_sym_4713 := aux_sym_4729.AuxNs4961.aux_decl_311 (i := 15) (aux_le_lem_5634 (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) aux_sym_1028 (aux_sym_4729.AuxNs4961.aux_sym_7933 re) aux_sym_2814 (aux_sym_4729.AuxNs4961.aux_sym_7933 em) aux_sym_10153)
  obtain ⟨aux_sym_8737, xs, aux_sym_3644⟩ := aux_sym_3644
  obtain ⟨C₀, x₀, aux_sym_2767, aux_sym_1573⟩ := aux_sym_4729.AuxNs4961.aux_decl_311 (i := 20) (aux_le_lem_3675 (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) aux_sym_1028 aux_sym_9445 cut.aux_sym_10990.2.1 (aux_sym_4729.AuxNs4961.aux_sym_7933 zp) (aux_sym_4729.AuxNs4961.up xs) aux_sym_3644 (aux_sym_4729.AuxNs4961.aux_sym_7933 em) aux_sym_4713
    (aux_sym_4729.AuxNs4961.aux_decl_311 (aux_le_lem_6624 (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) aux_sym_1028 (aux_sym_4729.AuxNs4961.aux_sym_7933 la) aux_sym_10153)))
  obtain ⟨C₁, x₁, h_step_18443, aux_sym_4428⟩ := aux_sym_4729.AuxNs4961.aux_decl_311 (i := 25) (aux_lem_27229 (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) aux_sym_1771 aux_sym_1028 aux_sym_5026 (aux_sym_4729.AuxNs4961.aux_sym_7933 hk) (aux_sym_4729.AuxNs4961.aux_sym_7933 aux_sym_7835) (aux_sym_4729.AuxNs4961.aux_sym_7933 aux_sym_1254) cut (aux_sym_4729.AuxNs4961.aux_sym_4565 aux_sym_4713) x₀ aux_sym_1573)
  obtain ⟨c₁, x₂, ch⟩ := ch
  obtain ⟨c₂, x₃, fa⟩ := fa
  choose r z hz using aux_sym_357 cut aux_sym_1573
  obtain ⟨c, aux_sym_10735, hc⟩ := aux_sym_4729.AuxNs4961.aux_decl_311 (i := 99) (aux_le_lem_7199 (C := C₁ + c₁ + c₂ + n) (aux_sym_4729.AuxNs4961.aux_sym_7269 (j := 30) aux_sym_8675) (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675) (aux_sym_4729.AuxNs4961.aux_sym_151 ln) 31)
  refine ⟨c, aux_sym_10735, r, z, fun D ι X M h_step_31792 aux_sym_9054 h_step_15062 M0 aux_sym_7414 aux_sym_2908 => ?_, fun Q₀ => ?_⟩
  swap
  · obtain ⟨ι₀, t, w, a, g⟩ := hz D₀ 3 1 _ cut.aux_sym_10990.1 d₀ aux_lem_20818 three_pos dvd_rfl le_add_self
    have q := aux_lem_4881 (C := C₁ + c₁ + c₂ + n) (Y := aux_sym_4729.AuxNs301.aux_sym_5284 D₀ + 3 + n + Q₀)
    have l := hc (aux_sym_4729.AuxNs301.aux_sym_5284 D₀ + 3) Q₀ Q₀.cast_nonneg
    rw [Nat.ceil_natCast] at l
    replace l : aux_decl_248 (C₁ + c₁ + c₂ + n) (aux_sym_4729.AuxNs301.aux_sym_5284 D₀ + 3 + n + Q₀) 31 ≤ (aux_sym_4729.AuxNs301.aux_sym_5284 D₀ + Q₀ + 5) ^ c := Nat.cast_le.1 (l.trans_eq (by push_cast; ring))
    have s0 : aux_decl_248 (C₁ + c₁ + c₂ + n) (aux_sym_4729.AuxNs301.aux_sym_5284 D₀ + 3 + n + Q₀) 0 = aux_sym_4729.AuxNs301.aux_sym_5284 D₀ + 3 + n + Q₀ := rfl
    generalize aux_decl_248 (C₁ + c₁ + c₂ + n) (aux_sym_4729.AuxNs301.aux_sym_5284 D₀ + 3 + n + Q₀) = s at q l s0
    have := q.aux_sym_73 0 2
    have := q.aux_sym_73 4 14
    have := q.aux_sym_73 14 31
    obtain ⟨k, aux_sym_3262, v, f, nz, p⟩ := (g.2.2 s q.aux_sym_9054 (le_self_add.trans s0.ge)).2.2 4
    obtain ⟨Ξ, h1, h2⟩ := aux_sym_3644 _ (q.aux_sym_76 2).aux_sym_9054 D₀ ι₀ t 3 (a.mono ((le_self_add.trans s0.ge).trans (show s 0 ≤ s 2 by omega)))
      (fun y => W.aux_sym_5458 D₀ (s 4) y ∧ AuxNs173 (s 14) (z D₀ 3 y)) ⟨k, aux_sym_3262, v, f, nz, fun y o n => ⟨o.choose_spec.2.2, p y o n⟩⟩
    exact ⟨Ξ, aux_lem_25805 h1 (show Q₀ ≤ s 2 by omega), fun y m => ⟨aux_sym_6529.aux_sym_7990.aux_lem_29261 (h2 y m).2.1 (by omega),
      of_complex_lem_275 (h2 y m).2.2 (Nat.cast_le.2 (by omega))⟩⟩
  clear xs x₀ x₁ x₂ x₃ aux_sym_10735 ln
  obtain ⟨s, Q, s0, aux_sym_7269⟩ : ∃ s, AuxNs4330 (C₁ + c₁ + c₂ + n) s ∧ X + n = s 0 ∧ ∀ L : ℝ, 0 ≤ L → ∃ s', AuxNs4330 (C₁ + c₁ + c₂ + n) s' ∧
      s 24 ≤ s' 0 ∧ L ≤ s' 0 ∧ (s' 7 : ℝ) ≤ (X + L + 2) ^ c := ⟨aux_decl_248 _ (X + n), aux_lem_4881, rfl, fun L l =>
    ⟨_, (aux_lem_4881 (Y := X + n + ⌈L⌉₊)).aux_sym_76 24, aux_lem_4881.aux_decl_218 le_self_add 24, (Nat.le_ceil L).trans (Nat.cast_le.2
      (le_trans (show _ ≤ 6 * (X + n + ⌈L⌉₊) + 2 by omega) (aux_lem_4881.aux_sym_73 0 24))), hc X L l⟩⟩
  have := Q.aux_sym_73 0 1
  have := Q.aux_sym_73 1 2
  have := Q.aux_sym_73 2 3
  have := Q.aux_sym_73 3 4
  have := Q.aux_sym_73 4 11
  have := Q.aux_sym_73 11 17
  have := Q.aux_sym_73 17 24
  have nat : s 24 ≤ (X + 2) ^ c := by
    obtain ⟨s', Q', l1, -, aux_sym_2187⟩ := aux_sym_7269 0 le_rfl
    have := Q'.aux_sym_73 0 7
    rw [add_zero] at aux_sym_2187
    exact le_trans (show _ ≤ s' 7 by omega) (by exact_mod_cast aux_sym_2187)
  obtain ⟨ι₀, t, w, a, g⟩ := hz D M ι X h_step_31792 aux_sym_9054 h_step_15062 M0 aux_sym_7414 aux_sym_2908
  rw [s0] at a g
  obtain ⟨aux_sym_1682, ⟨β, lam, aux_sym_6270⟩, -⟩ := g.2.2 s Q.aux_sym_9054 le_rfl
  refine ⟨⟨w, aux_lem_16158 aux_sym_1682 (by omega), g.2.1, fun Ξ q => ?_⟩, fun D' ι' M' h_step_34312 h_step_426 h_step_27406 h_step_12404 h_step_49172 => ?_⟩
  · obtain ⟨σ, 𝔇, h1, ⟨h, h2⟩, -⟩ := ch D _ M w _ (s 1) aux_sym_9054 (by omega) aux_sym_1682 β lam (s 17) (Nat.cast_nonneg _)
      (aux_lem_3357 aux_sym_6270 (Q.p 1 4 (by omega)) le_rfl) Ξ q
    have aux_sym_7933 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    obtain ⟨s', Q', l1, aux_sym_1247, aux_sym_2187⟩ := aux_sym_7269 _ aux_sym_7933
    exact ⟨σ, 𝔇, β, h, of_complex_lem_932 h1 (((pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl aux_sym_1247) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 0 7 (a := s 1 + s 17 + s' 0 + 2) (by omega))).trans aux_sym_2187), h2⟩
  by_cases aux_sym_4684 : D'.n ≤ D.n
  swap
  · exact ⟨1, 1, one_pos, one_pos, by omega, fun N _ => ⟨1, one_ne_zero, W.aux_sym_3091.mono W.aux_sym_3091.aux_sym_62 (by
      have := Real.log_natCast_nonneg N; positivity), fun α b _ => (aux_sym_4684 (b.2.1.symm.trans_le α.rank_le_height)).elim⟩⟩
  obtain ⟨ι₁, t', w', a', g'⟩ := hz D' M' ι' X h_step_34312 (aux_sym_4684.trans aux_sym_9054) h_step_426 h_step_27406 h_step_12404 h_step_49172
  rw [s0] at a' g'
  obtain ⟨-, -, -, aux_sym_3055, lw⟩ := aux_sym_1682.pos
  obtain ⟨-, -, -, h_step_32168, lw'⟩ := (g'.2.2 s Q.aux_sym_9054 le_rfl).1.pos
  obtain ⟨𝓓, q, _, cd, q0, lq, -, -, f1, f2⟩ := fa D D' X aux_sym_9054 h_step_31792 h_step_34312 h_step_426.2.2.2.2.1
  have e0 : 0 < D.n / D'.n := Nat.div_pos aux_sym_4684 (Nat.pos_of_ne_zero fun z => h_step_34312.1 (funext fun i => (Fin.cast z i).elim0))
  have le := Nat.div_le_self D.n D'.n
  have aux_sym_6849 := Q.p 11 12 (a := X + s 11 + 2) (c := c₂) (by omega)
  choose! m m0 lm hm using fun p (hp : p ∈ 𝓓) => aux_sym_4428 s Q.aux_sym_9054 D ι₀ t M w _ _ D' ι₁ t' M' w' _ _ p.1 p.2 q a g a' g' e0 (f2 p hp).1
    (f2 p hp).2.1 (aux_lem_22153 (f2 p hp).2.2.1 le_rfl (Q.p 0 1 (by omega))) (fun aux_sym_8294 y x ⟨l', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ =>
      aux_sym_7508.mono ((f2 p hp).2.2.2.1 t' aux_sym_8294 _ l' y x aux_sym_8407 aux_sym_6691 aux_sym_5404) aux_sym_6849) q0 (lq.trans (Q.p 0 1 (by omega)))
  generalize D.n / D'.n = e at e0 le hm
  have p0 := Finset.prod_pos m0
  have lp := (Finset.prod_le_pow_card 𝓓 m _ lm).trans (Q.p 2 3 (by omega))
  have aux_sym_3308 := fun p => Finset.dvd_prod_of_mem m (s := 𝓓) (a := p)
  generalize ∏ p ∈ 𝓓, m p = μ at p0 lp aux_sym_3308
  have aux_sym_8407 := Q.m 1 2 (a := e) (b := w) (by omega) (by omega)
  have aux_sym_6691 := add_le_add (Q.m 3 4 (a := μ) (b := w') (by omega) (by omega)) (Q.m 3 4 (a := μ) (b := e * w) (by omega) (by omega))
  refine ⟨_, _, mul_pos p0 h_step_32168, mul_pos p0 (mul_pos e0 aux_sym_3055), aux_sym_6691.trans (by omega), fun N aux_sym_3759 => ?_⟩
  obtain ⟨s', Q', l1, aux_sym_1247, aux_sym_2187⟩ := aux_sym_7269 _ (Real.log_natCast_nonneg N)
  choose! d d0 aux_sym_9322 hd using fun p hp => hm p hp N s' Q'.aux_sym_9054 aux_sym_3759 l1 aux_sym_1247
  have := Q'.aux_sym_73 0 5
  have := Q'.aux_sym_73 5 6
  have hT : ∀ T ⊆ 𝓓, aux_sym_1830 (s' 6 - s' 5) (∏ p ∈ T, d p) := fun T i => W.aux_sym_3091.mono (W.aux_sym_3091.aux_decl_100 T d _ fun p m => aux_sym_9322 p (i m)) (by
    have := Finset.card_le_card i
    rw [Finset.sum_const, nsmul_eq_mul, le_sub_iff_add_le, ← add_one_mul]
    exact_mod_cast Q'.m 5 6 (a := T.card + 1) (by omega) (by omega))
  have zp := W.aux_sym_3091.mono (hT _ subset_rfl) (sub_le_self _ (Nat.cast_nonneg _))
  have aux_sym_3490 : (μ : ℝ) * s' 6 ≤ _ := le_trans (by exact_mod_cast Q'.m 6 7 (a := μ) (by omega) (by omega)) aux_sym_2187
  refine ⟨_, pow_ne_zero μ (Finset.prod_ne_zero_iff.2 d0), W.aux_sym_3091.mono (W.aux_sym_3091.pow zp μ) aux_sym_3490, fun α b dα => ?_⟩
  obtain ⟨p, hp, η, h_step_8695, rfl, h_step_53960⟩ := f1 α N b dα
  obtain ⟨k, rfl⟩ := aux_sym_3308 p hp
  refine (hd p hp η h_step_8695 h_step_53960).imp fun j T => ⟨T.1, ?_⟩
  have T1 := aux_lem_7428 T.2 (hT _ (𝓓.erase_subset p)) (add_sub_cancel _ _).le
  rw [Finset.prod_erase_mul _ _ hp] at T1
  have aux_sym_3262 := Nat.le_mul_of_pos_left k (m0 p hp)
  have aux_sym_1183 := aux_lem_7428 (aux_lem_16339 T1 (Nat.pos_of_mul_pos_left p0)) (W.aux_sym_3091.pow zp (m p * k - k))
    (le_of_eq_of_le (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le aux_sym_3262]) aux_sym_3490)
  rwa [← pow_add, Nat.sub_add_cancel aux_sym_3262, mul_right_comm (m p) w', mul_right_comm (m p) (e * w)] at aux_sym_1183
end aux_sym_6671.aux_sym_7188.T
