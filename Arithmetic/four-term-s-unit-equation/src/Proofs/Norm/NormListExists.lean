import Proofs.Scheme.SchemeValuationDerivationEq

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

section
variable {B : Type} [CommRing B]
theorem aux_exists_lem_316 (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, ((t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4) *
    ((1 + m * a) ^ 4 - 1) + ((t + m * (a + d)) ^ 4 - t ^ 4) * t ^ 4 - ((1 + m * a) ^ 4 - 1) =
    m ^ 4 * (a * (1 + t) + d * (t + m * a)) ^ 4 + 2 * m ^ 2 * r :=
  ⟨-11*a^2 + m*(-26*a^3 + m*(-35*a^4 + m*(a*(a*(a*(a*(-26*a + 6*d) + 12*d^2) + 8*d^3) + 2*d^4) +
    m*(a^2*(a*(a*(a*(-11*a + 12*d) + 15*d^2) + 12*d^3) + 3*d^4) + m*(a^5*m*(a*(2*a*d + 3*d^2) + 2*d^3) +
    a^3*t*(a^2*(a*(2*a + 6*d) + 6*d^2) - 2*d^4) + a^3*(a*(a*(a*(-2*a + 8*d) + 12*d^2) + 6*d^3) +
    2*d^4)) + t*(a^3*(a*(a*(8*a + 24*d) + 18*d^2) + 2*d^3) + a^2*t*(a*(a^2*(3*a + 6*d) - 6*d^3) - 3*d^4))) +
    t*(a^2*(a*(a*(12*a + 30*d) + 30*d^2) + 12*d^3) + t*(a^2*(a^2*(12*a + 18*d) - 6*d^3) + a*t*(a*(a*(2*a^2 - 6*d^2) - 6*d^3) - 2*d^4)))) +
    t*(a*(a*(a*(6*a + 22*d) + 24*d^2) + 8*d^3) + t*(a^2*(a*(15*a + 30*d) + 15*d^2) + a*t*(a*(a*(6*a +
    2*d) - 6*d^2) - 2*d^3)))) + t^2*(a*(a*(12*a + 24*d) + 12*d^2) + t*(a^2*(12*a + 12*d) + t^2*(a*(a*(2*a +
    6*d) + 6*d^2) + 2*d^3)))) + t^3*(a*(8*a + 8*d) + t^3*(a*(3*a + 6*d) + 3*d^2)) +
    m ^ 3 * u * (a*t^7 - a + d*t^7), by linear_combination 2 * m * (a*t^7 - a + d*t^7) * h⟩
theorem aux_exists_lem_12 (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, (t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4 =
    m ^ 4 * d ^ 4 + 2 * m ^ 2 * r :=
  ⟨-3*a^2 + m*(-2*a^3 + a*m*(a*(2*a*d + 3*d^2) + 2*d^3) + t*(a*(a*(2*a + 6*d) + 6*d^2) + 2*d^3)) +
    t^2*(a*(3*a + 6*d) + 3*d^2) +
    m ^ 3 * u * (a*t^3 - a + d*t^3), by linear_combination 2 * m * (a*t^3 - a + d*t^3) * h⟩
theorem aux_eq_lem_4439 (m u a : B) (h : 2 = m ^ 4 * u) : ∃ r, (1 + m * a) ^ 8 - 1 = m ^ 8 * (a ^ 8 + u * a ^ 4 + u ^ 2 * m ^ 2 * r) :=
  ⟨7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a, by
    linear_combination (4 * m * a + m ^ 4 * a ^ 4 + (2 + m ^ 4 * u) * m ^ 2 *
      (7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a)) * h⟩
theorem aux_eq_lem_13596 (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * y * r := ⟨4*x^7 + 14*x^6*y + 28*x^5*y^2 + 35*x^4*y^3 + 28*x^3*y^4 + 14*x^2*y^5 + 4*x*y^6, by ring⟩
theorem aux_eq_lem_11352 (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * x ^ 4 * y ^ 4 + 4 * r := ⟨2*x^7*y + 7*x^6*y^2 + 14*x^5*y^3 + 17*x^4*y^4 + 14*x^3*y^5 + 7*x^2*y^6 + 2*x*y^7, by ring⟩
end

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t]
local notation "A" => aux_sym_3833 K t
local notation "T" => aux_decl_268 K t

structure AuxStruct196 (C : aux_sym_190 K t) (μ φ a δ : A) : Prop where
  aux_sym_1713 : aux_sym_10149 μ
  aux_sym_2139 : aux_sym_10149 φ
  ga : aux_sym_4202 1 a
  aux_sym_6028 : aux_sym_4202 1 δ
  hz : C.z = 1 + μ * a
  hx : C.x = T + μ * (a + φ * δ)
  two : 2 = μ ^ 4 * φ ^ 8

variable {C : aux_sym_190 K t} {μ φ a δ : aux_sym_3833 K t}
theorem aux_sym_190.aux_lem_16822 (C : aux_sym_190 K t) {u d : A} (h : 2 = μ ^ 4 * u) (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * (a + d)) :
    ∃ r, d ^ 8 = u * (u * μ ^ 2 * r - (a * (1 + T) + d * (T + μ * a)) ^ 4) := by
  obtain ⟨r, hr⟩ := aux_exists_lem_316 μ u a d T h
  obtain ⟨r', hr'⟩ := aux_exists_lem_12 μ u a d T h
  rw [← hz, ← hx] at hr hr'
  have m0 : μ ≠ 0 := by rintro rfl; exact C.aux_sym_2390 (by simpa using h)
  refine ⟨-r - μ ^ 4 * d ^ 4 * r' - μ ^ 2 * r' ^ 2, mul_left_cancel₀ (pow_ne_zero 8 m0) ?_⟩
  generalize a * (1 + T) + d * (T + μ * a) = q at hr ⊢
  linear_combination C.eq - 2 * hr - (C.x ^ 4 + 1 - T ^ 4 - C.z ^ 4 + μ ^ 4 * d ^ 4 + 2 * μ ^ 2 * r') * hr' -
    (μ ^ 4 * q ^ 4 + (2 + μ ^ 4 * u) * μ ^ 2 * (r + μ ^ 4 * d ^ 4 * r' + μ ^ 2 * r' ^ 2)) * h
theorem aux_sym_190.aux_sym_225 [IsAlgClosed K] (C : aux_sym_190 K t) (aux_sym_1713 : aux_sym_10149 μ) (h : aux_sym_6 (2 : A) ≤ aux_sym_6 (μ ^ 4)) (hz : aux_sym_6 (C.z - 1) ≤ aux_sym_6 μ)
    (hx : aux_sym_6 (C.x - T) ≤ aux_sym_6 μ) : ∃ φ a δ, AuxStruct196 C μ φ a δ := by
  have aux_sym_5889 := C.aux_sym_5889
  have aux_sym_9587 := C.aux_sym_9587
  obtain ⟨u, hu, aux_sym_1945, -⟩ := (aux_sym_1713.pow 4).aux_sym_148 h
  obtain ⟨φ, aux_sym_2139, rfl⟩ := (aux_sym_1945 (aux_sym_10149.aux_sym_121 2)).aux_sym_196 (n := 8) (by norm_num)
  obtain ⟨a, ha, -, ga⟩ := aux_sym_1713.aux_sym_148 hz
  obtain ⟨d, hd, -, aux_sym_1573⟩ := aux_sym_1713.aux_sym_148 (aux_le_lem_8268 hx hz)
  have e1 : C.z = 1 + μ * a := by linear_combination ha
  have e2 : C.x = T + μ * (a + d) := by linear_combination ha + hd
  obtain ⟨r, hr⟩ := C.aux_lem_16822 hu e1 e2
  obtain ⟨δ, rfl, -, aux_sym_6028⟩ := aux_sym_2139.aux_sym_148 (g := d) (le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (aux_sym_3290 _) (by
    rw [← aux_lem_21375, ← aux_lem_21375, hr]; exact aux_le_lem_6500 _ _))
  exact ⟨φ, a, δ, aux_sym_1713, aux_sym_2139, ga 1 (by gg), aux_sym_6028 1 (aux_sym_1573 1 (by gg)), e1, e2, hu⟩
namespace AuxStruct196
variable (N : AuxStruct196 C μ φ a δ)
include N
theorem aux_sym_3731 : μ ≠ 0 := by rintro rfl; exact C.aux_sym_2390 (by simpa using N.two)
theorem aux_sym_5027 : φ ≠ 0 := by rintro rfl; exact C.aux_sym_2390 (by simpa using N.two)
theorem aux_sym_1413 : ∃ r, (δ ^ 2 - (a * (1 + T) + φ * δ * (T + μ * a))) ^ 4 = φ ^ 8 * μ ^ 2 * r := by
  obtain ⟨r, hr⟩ := C.aux_lem_16822 N.two N.hz N.hx
  generalize a * (1 + T) + φ * δ * (T + μ * a) = q at hr ⊢
  rw [mul_pow] at hr
  have := mul_left_cancel₀ (pow_ne_zero 8 N.aux_sym_5027) hr
  exact ⟨r + μ ^ 2 * (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3), by
    linear_combination this + (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3) * N.two⟩
theorem up (n : ℕ) {f g : A} (h : aux_sym_6 f < aux_sym_6 g) : aux_sym_6 (μ ^ n * f) < aux_sym_6 (μ ^ n * g) := by
  rw [(N.aux_sym_1713.pow n).aux_lem_30898, (N.aux_sym_1713.pow n).aux_lem_30898]
  exact mul_lt_mul_of_pos_left h (aux_sym_10510 (pow_ne_zero n N.aux_sym_3731))
theorem aux_decl_129 (L : List (ℕ × A)) {π s y₀ y₁ : A} (hL : L.Forall fun q => aux_sym_4202 q.1 q.2) (aux_sym_3453 : aux_sym_10149 π)
    (h1 : aux_sym_6 (φ ^ 8 * μ ^ 2) < aux_sym_6 π) (g₀ : aux_sym_4202 3 y₀) (g₁ : aux_sym_4202 3 y₁)
    (h : aux_sym_6 ((a * (1 + T) + φ * δ * (T + μ * a)) ^ 4 * C.p - π * s - T ^ 7 * y₀ - y₁) < aux_sym_6 π) :
    ∃ R : aux_sym_22 K t, R.AuxNs346 L ∧ ∃ y y', R.aux_sym_8606 3 y ∧ R.aux_sym_8606 3 y' ∧ ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v := by
  have aux_sym_1713 := N.aux_sym_1713
  obtain ⟨r, hr⟩ := aux_exists_lem_316 μ _ a (φ * δ) T N.two
  rw [← N.hz, ← N.hx] at hr
  have e : 2 * μ ^ 2 = μ ^ 4 * (φ ^ 8 * μ ^ 2) := by linear_combination μ ^ 2 * N.two
  refine C.aux_sym_3054 L μ (μ ^ 4 * π) s (μ ^ 4 * y₀) (μ ^ 4 * y₁) hL (by cn) ((congrArg aux_sym_6 N.two).le.trans (aux_le_lem_6500 _ _))
    (by rw [N.hz, add_sub_cancel_left]; exact aux_le_lem_6500 _ _) (by rw [N.hx, add_sub_cancel_left]; exact aux_le_lem_6500 _ _)
    ((congrArg aux_sym_6 e).trans_lt (N.up 4 h1)) (by gg) (by gg) ?_
  exact (congrArg aux_sym_6 (by rw [aux_sym_6713, hr, e]; ring)).trans_lt (N.up 4 (aux_lt_lem_234 h ((aux_le_lem_6500 _ (r * C.p)).trans_lt h1)))
theorem aux_sym_2567 {π s y y' : A} (aux_sym_3453 : aux_sym_10149 π) (h1 : aux_sym_6 (φ ^ 16 * μ ^ 2) < aux_sym_6 π) (hy : aux_sym_4202 3 y) (hy' : aux_sym_4202 3 y')
    (h : aux_sym_6 ((a ^ 8 + φ ^ 8 * a ^ 4) * C.p - π * s - T ^ 7 * y - y') < aux_sym_6 π) :
    ∃ u u', aux_sym_4202 3 u ∧ aux_sym_4202 3 u' ∧ ∀ (R : aux_sym_22 K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have aux_sym_1713 := N.aux_sym_1713
  obtain ⟨r, hr⟩ := aux_eq_lem_4439 μ _ a N.two
  rw [← N.hz] at hr
  refine C.aux_sym_2567 (π := μ ^ 8 * π) (y := μ ^ 8 * y) (y' := μ ^ 8 * y') (by cn) (by gg) (by gg) ?_
  exact (congrArg aux_sym_6 (by rw [hr]; ring)).trans_lt (N.up 8 (aux_lt_lem_234 h ((aux_le_lem_6500 _ (r * C.p)).trans_lt h1)))
end AuxStruct196

end aux_sym_5167.AuxNs1900
