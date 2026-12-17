import Proofs.Norm.NormMod5
import Proofs.General.AuxEqLemmas41
import Proofs.Valuation.ValuationIdealRingHomEq

noncomputable section
namespace aux_sym_5167.AuxNs1900
open aux_sym_5167.AuxNs3564

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t]
local notation "T" => aux_decl_268 K t

structure AuxStruct153 (C : aux_sym_190 K t) (al p q k l r s j : aux_sym_3833 K t) : Prop where
  aux_sym_741 : aux_sym_10149 al
  cp : aux_sym_10149 p
  aux_sym_8218 : aux_sym_10149 q
  aux_sym_3549 : aux_sym_10149 k
  cl : aux_sym_10149 l
  aux_sym_4629 : aux_sym_10149 j
  h2 : al ^ 4 = 2
  one : ∀ (R : aux_sym_22 K t) v, R.ρ v p = 1 ∧ R.ρ v q = 1 ∧ R.ρ v k = 1 ∧ R.ρ v l = 1 ∧ R.ρ v j = 1 ∧ R.ρ v C.x = R.T v ∧
    R.ρ v C.z = 1 ∧ R.ρ v al = 0
  aux_sym_8744 : aux_sym_4202 2 r
  aux_sym_7356 : aux_sym_4202 2 s
  ha : C.x ^ 2 + k * T ^ 2 - al * p * C.z = al ^ 2 * r
  hc : C.z ^ 2 + l - al * q * (C.x * T) = al ^ 2 * s
  n1 : ∃ y y', aux_sym_4202 3 y ∧ aux_sym_4202 3 y' ∧ aux_sym_6 (j * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ aux_sym_6 (al ^ 13)
  aux_sym_6544 : ∃ y y', aux_sym_4202 3 y ∧ aux_sym_4202 3 y' ∧ aux_sym_6 (j * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ aux_sym_6 (al ^ 13)
  hw : ∀ (L : List (ℕ × aux_sym_3833 K t)) (π S y₀ y₁ : aux_sym_3833 K t), (L.Forall fun q => aux_sym_4202 q.1 q.2) → aux_sym_10149 π → aux_sym_6 (2 : aux_sym_3833 K t) ≤ aux_sym_6 π →
    aux_sym_4202 3 y₀ → aux_sym_4202 3 y₁ → T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5 = π * S + (T ^ 7 * y₀ + y₁) → ∃ R : aux_sym_22 K t, R.AuxNs346 L ∧
      ∃ y y', R.aux_sym_8606 3 y ∧ R.aux_sym_8606 3 y' ∧ ∀ v, R.ρ v (j * S) = R.T v ^ 7 * y v + y' v
  aux_sym_638 : ∃ S, aux_sym_6 (S ^ 2 - T) < 1
  aux_sym_9003 : ∀ π g d d', aux_sym_10149 π → π ≠ 0 → r = π * g → aux_sym_10149 d → aux_sym_10149 d' → aux_sym_6 (g - (d * T ^ 2 + d' * C.z)) < 1 → aux_sym_6 g < 1
  aux_sym_6212 : ∀ π g d d', aux_sym_10149 π → π ≠ 0 → s = π * g → aux_sym_10149 d → aux_sym_10149 d' → aux_sym_6 (g - (d * 1 + d' * (C.x * T))) < 1 → aux_sym_6 g < 1

namespace AuxStruct153
variable {C : aux_sym_190 K t} {al p q k l r s j : aux_sym_3833 K t} (N : AuxStruct153 C al p q k l r s j)
include N
theorem aux_decl_275 : al ≠ 0 := by rintro rfl; exact C.aux_sym_2390 (by simpa using N.h2.symm)
theorem aux_decl_362 : aux_sym_6 al < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  exact (R.ker _).2 fun v => (N.one R v).2.2.2.2.2.2.2
theorem aux_sym_6267 {y m f g : aux_sym_3833 K t} (aux_sym_1371 : aux_sym_10149 y) (hy : aux_sym_6 (al ^ 7) < aux_sym_6 y) (hM : p ^ 2 * q ^ 2 - k * l = y * m)
    (hr : al ^ 2 * r = y * f) (hs : al ^ 2 * s = y * g) :
    (∃ u u', aux_sym_4202 3 u ∧ aux_sym_4202 3 u' ∧ ∀ (R : aux_sym_22 K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s ^ 3 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u') ∧
    ∃ u u', aux_sym_4202 3 u ∧ aux_sym_4202 3 u' ∧ ∀ (R : aux_sym_22 K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.ρ v r ^ 3 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.aux_sym_741; have := N.cp; have := N.aux_sym_8218; have := N.aux_sym_3549; have := N.cl; have := N.aux_sym_4629; have := C.aux_sym_5889; have := C.aux_sym_9587
  have lt : aux_sym_6 (al ^ 13) < aux_sym_6 (al ^ 6 * y) :=
    (congrArg aux_sym_6 (by ring)).trans_lt ((N.aux_sym_741.pow 6).up (pow_ne_zero 6 N.aux_decl_275) hy)
  have key : ∀ {X S V y₀ y₁ : aux_sym_3833 K t}, X = al ^ 6 * y * S + al ^ 13 * V + (T ^ 7 * y₀ + y₁) → aux_sym_4202 3 y₀ → aux_sym_4202 3 y₁ →
      (∃ z z', aux_sym_4202 3 z ∧ aux_sym_4202 3 z' ∧ aux_sym_6 (j * X - (T ^ 7 * z + z')) ≤ aux_sym_6 (al ^ 13)) →
      ∃ u u', aux_sym_4202 3 u ∧ aux_sym_4202 3 u' ∧ ∀ (R : aux_sym_22 K t) v, R.ρ v (j * S) = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
    rintro X S V y₀ y₁ rfl aux_sym_6713 g1 ⟨z, z', aux_sym_9587, aux_sym_2925, h⟩
    exact C.aux_sym_10449 (π := al ^ 6 * y) (y := z - j * y₀) (y' := z' - j * y₁) (by cn) (by gg) (by gg)
      (((congrArg aux_sym_6 (by ring)).trans_le (aux_le_lem_8268 h (aux_le_lem_6500 _ (j * V)))).trans_lt lt)
  obtain ⟨W, V, e⟩ := aux_eq_lem_12713 N.h2 N.ha N.hc hM hr hs
  obtain ⟨W', V', e'⟩ := aux_eq_lem_1639 N.h2 N.ha N.hc hM hr hs
  obtain ⟨u, u', aux_sym_9835, h_step_5191, h⟩ := key e (by gg) (by gg) (by simpa only [mul_assoc] using N.n1)
  obtain ⟨w, w', aux_sym_10449, h_step_25793, h'⟩ := key e' (by gg) (by gg) (by simpa only [mul_assoc] using N.aux_sym_6544)
  refine ⟨⟨u, u', aux_sym_9835, h_step_5191, fun R v => ?_⟩, w, w', aux_sym_10449, h_step_25793, fun R v => ?_⟩
  · obtain ⟨aux_sym_8407, aux_sym_6691, -, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029⟩ := N.one R v
    have := h R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [aux_sym_8407, aux_sym_6691, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029] at this
    c2 (R.G v).two, this
  · obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, -, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029⟩ := N.one R v
    have := h' R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029] at this
    c2 (R.G v).two, this
theorem aux_sym_1808 (L : List (ℕ × aux_sym_3833 K t)) {y m f : aux_sym_3833 K t} (hL : L.Forall fun q => aux_sym_4202 q.1 q.2) (aux_sym_1371 : aux_sym_10149 y)
    (hM : k * q ^ 2 - l * p ^ 2 = y * m) (hr : al ^ 2 = y * f) : ∃ R : aux_sym_22 K t, R.AuxNs346 L ∧
      ∃ z z', R.aux_sym_8606 3 z ∧ R.aux_sym_8606 3 z' ∧ ∀ v, R.T v * (R.ρ v m * R.T v ^ 4 + R.ρ v f * (R.T v ^ 4 * R.ρ v s +
        R.T v ^ 2 * R.ρ v r + R.T v ^ 4 * R.ρ v r ^ 2 + R.ρ v s ^ 2)) = R.T v ^ 7 * z v + z' v := by
  have := N.aux_sym_741; have := N.cp; have := N.aux_sym_8218; have := N.aux_sym_3549; have := N.cl; have := C.aux_sym_5889; have := C.aux_sym_9587
  obtain ⟨W, e⟩ := aux_eq_lem_6800 N.h2 N.ha N.hc hM hr
  obtain ⟨R, hR, z, z', aux_sym_9587, aux_sym_2925, h⟩ := N.hw L _ _ _ _ hL (by cn)
    ((congrArg aux_sym_6 (by linear_combination al ^ 2 * hr - N.h2)).trans_le (aux_le_lem_6500 (al ^ 2 * y) f)) (by gg) (by gg) e
  refine ⟨R, hR, z, z', aux_sym_9587, aux_sym_2925, fun v => ?_⟩
  obtain ⟨aux_sym_8407, aux_sym_6691, -, -, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029⟩ := N.one R v
  have := h v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  rw [aux_sym_8407, aux_sym_6691, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029] at this
  c2 (R.G v).two, this
theorem aux_sym_1207 {R : aux_sym_22 K t} (o : R.aux_sym_8606 1 fun _ => 1) (aux_sym_2141 : R.aux_sym_8606 1 R.T) {π f g a b d : aux_sym_3833 K t} {i : ∀ v, R.κ v}
    (aux_sym_3453 : aux_sym_10149 π) (h0 : π ≠ 0) (hr : r = π * f) (hs : s = π * g) (aux_sym_741 : aux_sym_10149 a) (aux_sym_3044 : aux_sym_10149 b) (cd : aux_sym_10149 d)
    (hi : ∀ v, i v ∈ (R.G v).C) (hf : R.aux_sym_8606 2 fun v => R.ρ v f) (hg : R.aux_sym_8606 2 fun v => R.ρ v g)
    (e1 : ∀ v, R.ρ v f = i v * R.T v ^ 2 + R.ρ v b) (e2 : ∀ v, R.ρ v g = R.ρ v a * R.T v ^ 2 + (i v + R.ρ v d)) :
    aux_sym_6 f < 1 ∧ aux_sym_6 g < 1 := by
  have h_step_10825 : R.aux_sym_8606 1 fun v => R.T v := aux_sym_2141
  obtain ⟨c, cc, hc⟩ := aux_sym_22.aux_eq_lem_4399 (j := 2) (k := 2) o aux_sym_2141 hi 0 0
    (aux_sym_22.aux_sym_8606.congr (y := fun v => R.ρ v g + R.ρ v a * R.T v ^ 2 + R.ρ v d) (by aux_sym_1573 o) fun v => by c2 (R.G v).two, e2 v)
    (aux_sym_22.aux_sym_8606.congr (y := fun v => R.ρ v f + R.ρ v b) (by aux_sym_1573 o) fun v => by c2 (R.G v).two, e1 v)
  refine ⟨N.aux_sym_9003 π f c b aux_sym_3453 h0 hr cc aux_sym_3044 ((R.ker _).2 fun v => ?_),
    N.aux_sym_6212 π g (c + d) a aux_sym_3453 h0 hs (cc.add cd) aux_sym_741 ((R.ker _).2 fun v => ?_)⟩
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.2.1, ← hc v]; linear_combination e1 v
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.1, ← hc v]; linear_combination e2 v
theorem aux_lt_lem_408 : aux_sym_6 (al ^ 7) < aux_sym_6 (al ^ 2) := (congrArg aux_sym_6 (by ring)).trans_lt
  ((N.aux_sym_741.pow 2).aux_sym_117 (pow_ne_zero 2 N.aux_decl_275) ((aux_le_lem_6500 al (al ^ 4)).trans_lt N.aux_decl_362))
theorem aux_sym_255 : ∃ m, aux_sym_10149 m ∧ p ^ 2 * q ^ 2 - k * l = al ^ 2 * m := by
  have := N.cp; have := N.aux_sym_8218; have := N.aux_sym_3549; have := N.cl
  have aux_sym_3979 : aux_sym_10149 (p ^ 2 * q ^ 2 - k * l) := by cn
  obtain ⟨m, hm, cm, -⟩ := (N.aux_sym_741.pow 2).aux_sym_148 (g := p ^ 2 * q ^ 2 - k * l) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := aux_sym_3979.aux_sym_148 h.le
    have h_step_29176 := aux_sym_3979.aux_sym_9148 ((congrArg aux_sym_6 hθ.symm).trans_lt h)
    obtain ⟨⟨u, u', aux_sym_9835, h_step_5191, e⟩, -⟩ := N.aux_sym_6267 (f := θ * r) (g := θ * s) aux_sym_3979 (N.aux_lt_lem_408.trans h) (mul_one _).symm
      (by linear_combination r * hθ) (by linear_combination s * hθ)
    obtain ⟨R, -, -, hu, hu'⟩ := C.red [(3, u), (3, u')] ⟨aux_sym_9835, h_step_5191⟩
    have := e R R.root
    rw [map_mul, map_mul, R.z h_step_29176, map_one] at this
    exact AuxStruct114.aux_lem_22612 (R.aux_sym_2812 R.root) (hu.1 _) (hu'.1 _) (by linear_combination this))
  exact ⟨m, cm aux_sym_3979, hm⟩
theorem aux_sym_8482 [IsAlgClosed K] : aux_sym_6 r < 1 ∧ aux_sym_6 s < 1 := by
  have := N.cp; have := N.aux_sym_8218; have := N.aux_sym_3549; have := N.cl
  have aux_sym_10316 : aux_sym_10149 (k * q ^ 2 - l * p ^ 2) := by cn
  obtain ⟨m, cm, hm⟩ := N.aux_sym_255
  obtain ⟨d, hd, cd, -⟩ := (N.aux_sym_741.pow 2).aux_sym_148 (g := k * q ^ 2 - l * p ^ 2) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := aux_sym_10316.aux_sym_148 h.le
    obtain ⟨R, -, z, z', hz, hz', e⟩ := N.aux_sym_1808 [] trivial aux_sym_10316 (mul_one _).symm hθ
    have := e R.root
    rw [R.z (aux_sym_10316.aux_sym_9148 ((congrArg aux_sym_6 hθ.symm).trans_lt h)), map_one] at this
    exact AuxStruct114.aux_lem_22612 (R.aux_sym_2812 R.root) (hz.1 _) (hz'.1 _) (by linear_combination this))
  replace cd := cd aux_sym_10316
  obtain ⟨n, h_step_23346, hn⟩ := (cm.aux_sym_60 cd).aux_sym_196 four_pos
  obtain rfl : m = n ^ 4 + d := by linear_combination -hn
  obtain ⟨⟨u, u', aux_sym_9835, h_step_5191, e1⟩, w, w', aux_sym_10449, h_step_25793, e2⟩ := N.aux_sym_6267 (N.aux_sym_741.pow 2) N.aux_lt_lem_408 hm rfl rfl
  obtain ⟨R, ⟨o, aux_sym_2141, hr, hs, hu, hu', hw, hw'⟩, z, z', hz, hz', aux_sym_7858⟩ := N.aux_sym_1808
    [(2, r), (2, s), (3, u), (3, u'), (3, w), (3, w')] ⟨N.aux_sym_8744, N.aux_sym_7356, aux_sym_9835, h_step_5191, aux_sym_10449, h_step_25793⟩ (N.aux_sym_741.pow 2) hd (mul_one _).symm
  obtain ⟨S, hS⟩ := N.aux_sym_638
  replace hr : R.aux_sym_8606 2 fun v => R.ρ v r := hr
  replace hs : R.aux_sym_8606 2 fun v => R.ρ v s := hs
  replace hu' : R.aux_sym_8606 3 fun v => R.ρ v u' := hu'
  replace hw : R.aux_sym_8606 3 fun v => R.ρ v w := hw
  have h_step_10825 : R.aux_sym_8606 1 fun v => R.T v := aux_sym_2141
  choose i hi a ha b hb f1 f2 aux_sym_2616 aux_sym_9157 aux_sym_3991 aux_sym_2362 using fun v => AuxStruct114.aux_eq_lem_11595 (S := R.ρ v S) (f := R.ρ v r) (g := R.ρ v s)
    (u := R.ρ v u) (u' := R.ρ v u') (v := R.ρ v w) (v' := R.ρ v w') (R.aux_sym_2812 v)
    (by have := R.z hS v; rwa [map_sub, map_pow, sub_eq_zero] at this) (hr.1 v) (hs.1 v) (aux_sym_22.aux_sym_135 h_step_23346 v) (aux_sym_22.aux_sym_135 cd v)
    (hu.1 v) (hu'.1 v) (hw.1 v) (hw'.1 v) (hz.1 v) (hz'.1 v)
    (by have := e1 R v; rwa [map_add, map_pow] at this) (by have := e2 R v; rwa [map_add, map_pow] at this)
    (by have := aux_sym_7858 v; rwa [map_one, one_mul] at this)
  obtain ⟨a', aux_sym_741, aux_sym_10896⟩ := aux_sym_22.aux_eq_lem_4399 (j := 6) (k := 9) o aux_sym_2141 ha 1 2 (aux_sym_22.aux_sym_8606.congr (by aux_sym_1573 o) aux_sym_2616)
    (aux_sym_22.aux_sym_8606.congr (by aux_sym_1573 o) aux_sym_9157)
  obtain ⟨b', aux_sym_3044, aux_sym_8738⟩ := aux_sym_22.aux_eq_lem_4399 (j := 9) (k := 6) o aux_sym_2141 hb 2 1 (aux_sym_22.aux_sym_8606.congr (by aux_sym_1573 o) aux_sym_3991)
    (aux_sym_22.aux_sym_8606.congr (by aux_sym_1573 o) aux_sym_2362)
  exact N.aux_sym_1207 o aux_sym_2141 (d := d + a' ^ 2 + b' ^ 2) aux_sym_10149.aux_sym_62 one_ne_zero (one_mul _).symm (one_mul _).symm aux_sym_741 aux_sym_3044 (by cn) hi hr hs
    (fun v => by rw [← aux_sym_8738 v]; exact f1 v) fun v => by
      rw [map_add, map_add, map_pow, map_pow, ← aux_sym_10896 v, ← aux_sym_8738 v]; linear_combination f2 v
theorem aux_sym_378 [IsAlgClosed K] : aux_sym_6 r ≤ aux_sym_6 (al ^ 5) ∧ aux_sym_6 s ≤ aux_sym_6 (al ^ 5) := by
  obtain ⟨m, cm, hm⟩ := N.aux_sym_255
  obtain ⟨r1, s1⟩ := N.aux_sym_8482
  obtain ⟨aux_sym_2778, -, e1⟩ := aux_lem_11678 r s
  obtain ⟨y, aux_sym_1371, e⟩ := aux_lem_11678 aux_sym_2778 m
  rw [e1] at e
  have aux_sym_8407 := ((le_max_left _ _).trans (le_max_left _ _)).trans e.ge
  have aux_sym_6691 := ((le_max_right _ _).trans (le_max_left _ _)).trans e.ge
  suffices h : aux_sym_6 y ≤ aux_sym_6 (al ^ 5) from ⟨aux_sym_8407.trans h, aux_sym_6691.trans h⟩
  refine le_of_not_gt fun h => ?_
  have aux_sym_3129 := aux_ne_zero_lem_888 ((aux_sym_3290 _).trans_lt h)
  obtain ⟨f, hf, -, aux_sym_4045⟩ := aux_sym_1371.aux_sym_148 aux_sym_8407
  obtain ⟨g, hg, -, h_step_17185⟩ := aux_sym_1371.aux_sym_148 aux_sym_6691
  obtain ⟨n, hn, h_step_23346, -⟩ := aux_sym_1371.aux_sym_148 ((le_max_right _ _).trans e.ge)
  replace h_step_23346 := h_step_23346 cm
  obtain ⟨⟨u, u', aux_sym_9835, h_step_5191, e2⟩, -⟩ := N.aux_sym_6267 (m := n) (f := f) (g := g) ((N.aux_sym_741.pow 2).mul aux_sym_1371)
    ((congrArg aux_sym_6 (by ring)).trans_lt ((N.aux_sym_741.pow 2).up (pow_ne_zero 2 N.aux_decl_275) h)) (by rw [hm, hn, mul_assoc])
    (by linear_combination al ^ 2 * hf) (by linear_combination al ^ 2 * hg)
  obtain ⟨R, o, aux_sym_2141, hr, hs, hu, hu'⟩ := C.red [(2, f), (2, g), (3, u), (3, u')] ⟨aux_sym_4045 _ N.aux_sym_8744, h_step_17185 _ N.aux_sym_7356, aux_sym_9835, h_step_5191⟩
  replace hr : R.aux_sym_8606 2 fun v => R.ρ v f := hr
  replace hs : R.aux_sym_8606 2 fun v => R.ρ v g := hs
  replace hu : R.aux_sym_8606 3 fun v => R.ρ v u := hu
  replace hu' : R.aux_sym_8606 3 fun v => R.ρ v u' := hu'
  have h_step_10825 : R.aux_sym_8606 1 fun v => R.T v := aux_sym_2141
  have aux_sym_7858 : ∀ v, R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) =
      R.T v ^ 7 * R.ρ v u + R.ρ v u' := fun v => by
    have := e2 R v
    rw [R.z r1, R.z s1] at this
    linear_combination this
  choose i hi a ha b hb f1 f2 aux_sym_2616 aux_sym_9157 using fun v => AuxStruct114.aux_eq_lem_6186 (f := R.ρ v f) (g := R.ρ v g) (u := R.ρ v u)
    (u' := R.ρ v u') (R.aux_sym_2812 v) (hr.1 v) (hs.1 v) (aux_sym_22.aux_sym_135 h_step_23346 v) (hu.1 v) (hu'.1 v) (aux_sym_7858 v)
  obtain ⟨a', aux_sym_741, aux_sym_10896⟩ := aux_sym_22.aux_eq_lem_4399 (j := 3) (k := 7) o aux_sym_2141 ha 0 0 (hu.congr fun v => by linear_combination -aux_sym_2616 v)
    (aux_sym_22.aux_sym_8606.congr (y := fun v => R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) + R.ρ v u')
      (by aux_sym_1573 o) fun v => by c2 (R.G v).two, aux_sym_7858 v + R.T v ^ 7 * aux_sym_2616 v)
  obtain ⟨b', aux_sym_3044, aux_sym_8738⟩ := aux_sym_22.aux_eq_lem_4399 (j := 4) (k := 3) o aux_sym_2141 hb 0 0
    (aux_sym_22.aux_sym_8606.congr (y := fun v => R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g + R.ρ v a' * R.T v ^ 4)
      (by aux_sym_1573 o) fun v => by c2 (R.G v).two, f1 v + R.T v ^ 2 * f2 v + R.T v ^ 4 * aux_sym_10896 v)
    (hu'.congr fun v => by linear_combination -aux_sym_9157 v)
  obtain ⟨c1, aux_sym_10146⟩ := N.aux_sym_1207 o aux_sym_2141 aux_sym_1371 aux_sym_3129 hf hg aux_sym_741 aux_sym_3044 h_step_23346 hi hr hs (fun v => by rw [← aux_sym_8738 v]; exact f1 v)
    fun v => by rw [← aux_sym_10896 v]; exact f2 v
  have aux_sym_10046 := aux_sym_7858 R.root
  rw [R.z c1, R.z aux_sym_10146] at aux_sym_10046
  have z0 : (R.G R.root).H (R.T R.root) 3 0 := (AuxStruct114.H.aux_sym_135 (zero_mem _)).mono (by decide)
  have aux_sym_4544 := R.fld_625 _ h_step_23346 _ (AuxStruct114.aux_sym_1952 (R.aux_sym_2812 R.root) (aux_sym_22.aux_sym_135 h_step_23346 _) (hu.1 _) (hu'.1 _) z0 z0 (by linear_combination aux_sym_10046)).1
  exact (max_lt (max_lt ((congrArg aux_sym_6 hf).trans_lt (aux_sym_1371.aux_sym_117 aux_sym_3129 c1)) ((congrArg aux_sym_6 hg).trans_lt (aux_sym_1371.aux_sym_117 aux_sym_3129 aux_sym_10146)))
    ((congrArg aux_sym_6 hn).trans_lt (aux_sym_1371.aux_sym_117 aux_sym_3129 aux_sym_4544))).ne e.symm
end AuxStruct153

end aux_sym_5167.AuxNs1900
