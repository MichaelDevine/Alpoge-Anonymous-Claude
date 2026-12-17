import Proofs.Norm.NormNeZero

noncomputable section
namespace aux_sym_5167.AuxNs1900
open aux_sym_5167.AuxNs3564

theorem aux_eq_lem_14479 {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p m e y k l h w b c G i j x n Q N a d : B}
    (hQ : Q = s * (1 + t) + p * r * t + h * t) (hs : s ^ 2 + t + p ^ 2 * s - (e * Q + k * t ^ 2 + l * 1) = y * G)
    (hr : r ^ 2 = Q + n) (h4 : e ^ 2 + m = y ^ 2 * i) (h5 : k ^ 2 + l ^ 2 + h ^ 4 + m * (k + l) = y ^ 2 * j)
    (hx : m * p ^ 2 + e ^ 3 = y ^ 2 * x) (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r)
    (h0 : h = w + c) (hN : N = (t + m * (a + p ^ 2 * d)) * (1 + m * a)) (g1 : y ^ 2 * p = 0) (aux_sym_8244 : y ^ 2 * k = 0)
    (aux_sym_10718 : y ^ 2 * l = 0) (aux_sym_1654 : y ^ 2 * h = 0) (aux_sym_4651 : y ^ 2 * y = 0) (aux_sym_421 : m * y = 0) (aux_sym_9160 : m ^ 2 = 0) (aux_sym_712 : m * n = 0)
    (aux_sym_8560 : n ^ 2 = 0) (aux_sym_2047 : (p ^ 2) ^ 2 * m = 0) :
    Q ^ 4 * N = y ^ 2 * (i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * G ^ 2 * t) +
      t ^ 7 * (1 + p ^ 4 * (s ^ 2 + p ^ 2 * r ^ 2 + h ^ 2) + k ^ 2 * t * N + e ^ 2 * (h ^ 2 + s ^ 2) + m * p ^ 2 * Q +
        m * k + m * a + m + m * p ^ 2 * b) +
      (t ^ 3 + p ^ 4 * t * s ^ 2 + l ^ 2 * N + e ^ 2 * (h ^ 2 * t ^ 3 + t * s ^ 2) + m * l * t ^ 3 +
        t ^ 2 * m * (a + p ^ 2 * d) + m * (1 + p ^ 2 * w) * t ^ 3) := by
  have aux_sym_1492 : Q ^ 2 = s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2 := by
    c2 two, (Q + s * (1 + t) + p * r * t + h * t) * hQ
  have aux_sym_9620 : Q ^ 4 = s ^ 4 * (1 + t) ^ 4 + p ^ 4 * Q ^ 2 * t ^ 4 + h ^ 4 * t ^ 4 := by
    c2 two, (Q ^ 2 + s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2) * aux_sym_1492 +
      p ^ 4 * t ^ 4 * ((r ^ 2 + Q + n) * hr + aux_sym_8560)
  have aux_sym_9858 : s ^ 4 = t ^ 2 + p ^ 4 * s ^ 2 + e ^ 2 * Q ^ 2 + k ^ 2 * t ^ 4 + l ^ 2 + y ^ 2 * G ^ 2 := by
    c2 two, (s ^ 2 + t + p ^ 2 * s + e * Q + k * t ^ 2 + l + y * G) * hs
  have hA : e ^ 2 * s ^ 2 = e ^ 2 * t + m * p ^ 2 * s + m * p ^ 2 * Q + y ^ 2 * x * s * (1 + t) + m * (k * t ^ 2 + l) := by
    c2 two, e ^ 2 * hs + (p ^ 2 * s + k * t ^ 2 + l + y * G) * h4 + i * (p * s * g1 + t ^ 2 * aux_sym_8244 + aux_sym_10718 + G * aux_sym_4651) +
      G * aux_sym_421 + Q * hx + y ^ 2 * x * hQ + x * t * (r * g1 + aux_sym_1654)
  have hB : e ^ 2 * Q ^ 2 = e ^ 2 * s ^ 2 * (1 + t) ^ 2 + m * p ^ 2 * Q * t ^ 2 + e ^ 2 * h ^ 2 * t ^ 2 := by
    c2 two, e ^ 2 * aux_sym_1492 + p ^ 2 * r ^ 2 * t ^ 2 * h4 + i * p * r ^ 2 * t ^ 2 * g1 + m * p ^ 2 * t ^ 2 * hr +
      p ^ 2 * t ^ 2 * aux_sym_712
  have hC : m * Q ^ 4 = m * (t ^ 2 * (1 + t) ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) := by
    c2 two, m * aux_sym_9620 + m * (1 + t) ^ 4 * aux_sym_9858 + (Q ^ 2 * t ^ 4 + s ^ 2 * (1 + t) ^ 4) * aux_sym_2047 + m * Q ^ 2 * (1 + t) ^ 4 * h4 +
      m * t ^ 4 * h5 + (Q ^ 2 * (1 + t) ^ 4 + (k + l) * t ^ 4) * aux_sym_9160 +
      y * (i * Q ^ 2 * (1 + t) ^ 4 + j * t ^ 4 + G ^ 2 * (1 + t) ^ 4) * aux_sym_421
  have aux_sym_10678 : N = t + m * (a * (1 + t) + p ^ 2 * d) := by c2 two, hN + a * (a + p ^ 2 * d) * aux_sym_9160
  c2 two, (Q ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) * aux_sym_10678 + (a * (1 + t) + p ^ 2 * d) * hC + t * aux_sym_9620 + t * (1 + t) ^ 4 * aux_sym_9858 +
    p ^ 4 * t ^ 5 * aux_sym_1492 + t * (1 + t) ^ 4 * hB + t ^ 3 * (1 + t) ^ 2 * hA + t ^ 5 * h5 + t ^ 4 * (1 + t) ^ 2 * h4 +
    m * (t ^ 3 + t ^ 6) * ha + m * p ^ 2 * t ^ 6 * (hd + h0) + m * p ^ 2 * t ^ 5 * hQ

namespace AuxStruct114
variable {κ : Type} [Field κ] {G : AuxStruct114 κ} {t s : κ} (ht : t ∉ G.C) (aux_sym_4847 : s ^ 2 = t)
include ht aux_sym_4847
theorem aux_sym_9445 {c x : κ} {k : ℕ} (hc : c ∈ G.C) (hx : G.H t k x) (e : c = s * x) : c = 0 ∧ x = 0 := by
  obtain ⟨h1, h2⟩ := zero' ht (pow_mem hc 2) (hx.pow 2) (by rw [e, mul_pow, aux_sym_4847])
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2⟩
theorem aux_eq_zero_lem_1425 {a b c : κ} (ha : a ∈ G.C) (hb : b ∈ G.C) (hc : c ∈ G.C)
    (e : a * (t * (1 + t) ^ 2) + b * t ^ 4 + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨h1, h2⟩ := zero' (k := 3) (x := a * (1 + t) ^ 2 + b * t ^ 3) ht hc (by hh) (by c2 G.two, e)
  obtain ⟨h3, h4⟩ := zero' (k := 2) (x := a * t + b * t ^ 2) ht ha (by hh) (by c2 G.two, h2)
  rw [h3, zero_mul, zero_add] at h4
  exact ⟨h3, (mul_eq_zero.1 h4).resolve_right (pow_ne_zero 2 (aux_lem_4187 ht)), h1⟩
theorem aux_decl_112 {i j x g y y' u u' : κ} (hi : i ∈ G.C) (hj : j ∈ G.C) (hx : x ∈ G.C) (hs : G.H t 1 s) (hg : G.H t 2 g)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (e1 : i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * g ^ 2 * t = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') :
    ∃ c ∈ G.C, x = 0 ∧ g ^ 2 = i * (t * (1 + t) ^ 2) + c * t ^ 4 + (c + j) ∧ u = (i + c * t) ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, aux_sym_7858⟩ := aux_sym_1247 ht hg hu hu' e2
  rw [aux_sym_7858] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * (1 + t) ^ 2 + j * t + a + t * b + t ^ 4 * a + t ^ 3 * y := ⟨_, rfl⟩
  have aux_sym_9587 : G.H t 6 z := by rw [hz]; hh
  have h1 := (aux_lem_114 (G := G) (t := t) (k := 7) (j := 0) (x := x * s * (1 + t) ^ 3 + t * z) (y := y' + t * b) (aux_sym_1867 3)
    (by hh) (by hh)
    (by c2 two, e1 + t ^ 4 * hz)).toC
  have h2 := (aux_sym_9445 (k := 7) (x := x * (1 + t) ^ 3 + s * z) ht aux_sym_4847 h1 (by hh) (by linear_combination -z * aux_sym_4847)).2
  obtain ⟨rfl, -⟩ := aux_sym_9445 (k := 6) (x := z + x * s * (1 + t + t ^ 2)) ht aux_sym_4847 hx (by hh)
    (by c2 two, h2 + x * (1 + t + t ^ 2) * aux_sym_4847)
  obtain ⟨c, hc, aux_sym_755, aux_sym_6595⟩ := aux_sym_378 ht ha hb hi hj hi (aux_sym_2187 (y := y + t * a) (y' := y' + t * b) ht (by hh) (by hh) (by hh)
    (by c2 two, e1))
  exact ⟨c, hc, rfl, by rw [aux_sym_7858, aux_sym_755, aux_sym_6595]; c2 two, two, by rw [aux_sym_755]⟩
omit ht aux_sym_4847 in
theorem aux_eq_lem_2099 (d : G.D) (h : G.v d (1 + t) < 1) : G.v d (t ^ 2) = 1 := by
  rw [map_pow, show t = 1 + (1 + t) by c2 G.two, G.two, Valuation.map_one_add_of_lt _ h, one_pow]
end AuxStruct114

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t]
local notation "T" => aux_decl_268 K t
theorem ring_hom_eq_zero_lem_2 (c : aux_sym_3833 K t) : ∃ (B : Type) (_ : CommRing B) (φ : aux_sym_3833 K t →+* B), φ c = 0 ∧ ∀ g, φ g = 0 → aux_sym_6 g ≤ aux_sym_6 c :=
  ⟨aux_sym_3833 K t ⧸ Ideal.span {c}, inferInstance, Ideal.Quotient.mk _,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self c), fun g h => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
      exact aux_le_lem_6500 _ _⟩
theorem aux_lt_lem_31 {f g : aux_sym_3833 K t} (h : aux_sym_6 (f ^ 2) < aux_sym_6 (g ^ 2)) : aux_sym_6 f < aux_sym_6 g := by
  rw [aux_lem_21375, aux_lem_21375] at h; exact lt_of_pow_lt_pow_left₀ 2 (aux_sym_3290 _) h
theorem aux_le_lem_3800 {f g : aux_sym_3833 K t} {n : ℕ} (hn : n ≠ 0) (h : aux_sym_6 (f ^ n) ≤ aux_sym_6 (g ^ n)) : aux_sym_6 f ≤ aux_sym_6 g := by
  rw [aux_lem_21375, aux_lem_21375] at h; exact le_of_pow_le_pow_left₀ hn (aux_sym_3290 _) h
theorem aux_lt_lem_277 {f g c : aux_sym_3833 K t} (a : aux_sym_6 f < aux_sym_6 c) (b : aux_sym_6 g ≤ aux_sym_6 c) : aux_sym_6 (f * g) < aux_sym_6 (c ^ 2) := by
  rw [aux_lem_21375, pow_two]
  exact (aux_lem_30898 f g).trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos a b (aux_sym_3290 _) ((aux_sym_3290 _).trans_lt a))
theorem aux_sym_10149.up {c f g : aux_sym_3833 K t} (h : aux_sym_10149 c) (h0 : c ≠ 0) (a : aux_sym_6 f < aux_sym_6 g) : aux_sym_6 (c * f) < aux_sym_6 (c * g) := by
  rw [h.aux_lem_30898, h.aux_lem_30898]; exact mul_lt_mul_of_pos_left a (aux_sym_10510 h0)
theorem aux_sym_190.aux_eq_lem_72 [IsAlgClosed K] (C : aux_sym_190 K t) {φ : aux_sym_3833 K t} (h : aux_sym_10149 φ) : ∃ b, aux_sym_10149 b ∧ b ^ 2 = 1 + φ * b := by
  obtain ⟨y, aux_sym_1371, hy, h1⟩ : ∃ y, aux_sym_10149 y ∧ y ^ 2 = φ ^ 2 + 4 ∧ aux_sym_6 (φ + y) ≤ aux_sym_6 (2 : aux_sym_3833 K t) := by
    obtain ⟨y, aux_sym_1371, hy⟩ := (show aux_sym_10149 (φ ^ 2 + 4) by cn).aux_sym_196 two_pos
    by_contra b
    have aux_sym_8407 : aux_sym_6 (2 : aux_sym_3833 K t) < aux_sym_6 (φ + y) := lt_of_not_ge fun z => b ⟨y, aux_sym_1371, hy, z⟩
    have aux_sym_6691 : aux_sym_6 (2 : aux_sym_3833 K t) < aux_sym_6 (φ + -y) := lt_of_not_ge fun z => b ⟨-y, aux_sym_1371.aux_sym_191, by rw [neg_sq, hy], z⟩
    have := mul_lt_mul'' aux_sym_8407 aux_sym_6691 (aux_sym_3290 _) (aux_sym_3290 _)
    rw [← (aux_sym_10149.aux_sym_121 2).aux_lem_30898, ← (h.add aux_sym_1371).aux_lem_30898, ← aux_eq_lem_9090,
      show (φ + y) * (φ + -y) = -(2 * 2) by linear_combination -hy] at this
    exact this.false
  obtain ⟨b, hb, aux_sym_3044, -⟩ := (aux_sym_10149.aux_sym_121 2).aux_sym_148 h1
  exact ⟨b, aux_sym_3044 (h.add aux_sym_1371), mul_left_cancel₀ (pow_ne_zero 2 C.aux_sym_2390) (by
    linear_combination hy - (y - φ + 2 * b) * hb)⟩

end aux_sym_5167.AuxNs1900
