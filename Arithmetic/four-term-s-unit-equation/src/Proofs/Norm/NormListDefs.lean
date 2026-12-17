import Proofs.Valuation.ValuationIdealRingHomEq

noncomputable section
namespace aux_sym_5167.AuxNs1900
open aux_sym_5167.AuxNs3564

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t]
local notation "T" => aux_decl_268 K t

structure aux_sym_4509 (C : aux_sym_190 K t) (μ π a δ s w b c r n Q : aux_sym_3833 K t) : Prop extends AuxStruct196 C μ (π ^ 2) a δ where
  hμ : aux_sym_6 μ < 1
  hπ : aux_sym_6 π < 1
  aux_sym_3453 : aux_sym_10149 π
  aux_sym_4323 : aux_sym_10149 w
  aux_sym_3044 : aux_sym_10149 b
  cc : aux_sym_10149 c
  aux_sym_7356 : aux_sym_4202 1 s
  aux_sym_8744 : aux_sym_4202 1 r
  ha : a = 1 + T + π ^ 2 * (s + w)
  hs : aux_sym_6 (s ^ 2 - T) < 1
  hd : δ = b * T + c + π * r
  hb : b ^ 2 = 1 + π ^ 2 * b
  hc : c ^ 2 = 1 + π ^ 2 * w
  hQ : Q = s * (1 + T) + π * r * T + (w + c) * T
  hr : r ^ 2 = Q + n
  hn : aux_sym_6 (n ^ 2) ≤ max (aux_sym_6 (μ ^ 2)) (aux_sym_6 ((π ^ 2) ^ 2 * μ))

variable {C : aux_sym_190 K t} {μ π a δ s w b c r n Q : aux_sym_3833 K t}
theorem AuxStruct196.aux_decl_349 (N : AuxStruct196 C μ (π ^ 2) a δ) (hμ : aux_sym_6 μ < 1) (hπ : aux_sym_6 π < 1) (aux_sym_3453 : aux_sym_10149 π) (aux_sym_4323 : aux_sym_10149 w) (aux_sym_7356 : aux_sym_4202 1 s)
    (ha : a = 1 + T + π ^ 2 * (s + w)) (hs : aux_sym_6 (s ^ 2 - T) < 1) : ∃ b c r n Q, aux_sym_4509 C μ π a δ s w b c r n Q := by
  have aux_sym_6028 := N.aux_sym_6028
  obtain ⟨b, aux_sym_3044, hb⟩ := C.aux_eq_lem_72 N.aux_sym_2139
  obtain ⟨c, cc, hc⟩ := (show aux_sym_10149 (1 + π ^ 2 * w) by cn).aux_sym_196 two_pos
  obtain ⟨aux_sym_6612, h0⟩ := N.aux_sym_1413
  obtain ⟨m, hm, -⟩ := N.aux_sym_2139.aux_sym_148 (aux_le_lem_3800 four_ne_zero ((congrArg aux_sym_6 (h0.trans
    (show _ = (π ^ 2) ^ 4 * ((π ^ 2) ^ 4 * μ ^ 2 * aux_sym_6612) by ring))).trans_le (aux_le_lem_6500 _ _)))
  have h1 : (m ^ 2) ^ 2 = ((π ^ 2) ^ 2 * μ) ^ 2 * aux_sym_6612 :=
    mul_left_cancel₀ (pow_ne_zero 4 N.aux_sym_5027) (by rw [hm] at h0; linear_combination h0)
  obtain ⟨z, hz⟩ : ∃ z, (δ - b * T - c) ^ 2 = π ^ 2 * (s * (1 + T) + (δ - b * T - c) * T + (w + c) * T + (μ * z + m)) :=
    ⟨δ * a + μ ^ 3 * (π ^ 2) ^ 7 * (c ^ 2 + b ^ 2 * T ^ 2 + T + b * c * T - δ * (b * T + c)), by
      linear_combination hm + (1 + T) * ha - hc - T ^ 2 * hb +
        (c ^ 2 + b ^ 2 * T ^ 2 + T + b * c * T - δ * (b * T + c)) * N.two⟩
  obtain ⟨r, hr, -, aux_sym_8744⟩ := aux_sym_3453.aux_sym_148 (aux_le_lem_3800 two_ne_zero ((congrArg aux_sym_6 hz).trans_le (aux_le_lem_6500 _ _)))
  refine ⟨b, c, r, μ * z + m, _, N, hμ, hπ, aux_sym_3453, aux_sym_4323, aux_sym_3044, cc, aux_sym_7356, aux_sym_8744 1 (by gg), ha, hs, by linear_combination hr, hb, hc,
    rfl, mul_left_cancel₀ N.aux_sym_5027 (by rw [hr] at hz; linear_combination hz), ?_⟩
  have h2 := aux_le_lem_3800 two_ne_zero ((congrArg aux_sym_6 h1).trans_le (aux_le_lem_6500 _ _))
  rcases le_total (aux_sym_6 m) (aux_sym_6 μ) with h | h
  · refine le_max_of_le_left ?_
    rw [aux_lem_21375, aux_lem_21375]; exact pow_le_pow_left₀ (aux_sym_3290 _) (aux_lem_11114 (aux_le_lem_6500 _ _) h) 2
  · refine le_max_of_le_right (le_trans ?_ h2)
    rw [aux_lem_21375, aux_lem_21375]; exact pow_le_pow_left₀ (aux_sym_3290 _) (aux_lem_11114 ((aux_le_lem_6500 _ _).trans h) le_rfl) 2

namespace aux_sym_4509
variable (N : aux_sym_4509 C μ π a δ s w b c r n Q)
include N
omit [IsAlgClosed K]
theorem aux_sym_883 : aux_sym_4202 2 Q := by
  have := N.aux_sym_7356; have := N.aux_sym_8744; have := N.aux_sym_3453; have := N.aux_sym_4323; have := N.cc
  rw [N.hQ]; gg
theorem aux_sym_5848 (L : List (ℕ × aux_sym_3833 K t)) {l S y₀ y₁ : aux_sym_3833 K t} (hL : L.Forall fun q => aux_sym_4202 q.1 q.2) (cl : aux_sym_10149 l)
    (h1 : aux_sym_6 (μ ^ 2) < aux_sym_6 l) (g₀ : aux_sym_4202 3 y₀) (g₁ : aux_sym_4202 3 y₁) (h : aux_sym_6 (Q ^ 4 * C.p - l * S - T ^ 7 * y₀ - y₁) < aux_sym_6 l) :
    ∃ R : aux_sym_22 K t, R.AuxNs346 L ∧ ∃ y y', R.aux_sym_8606 3 y ∧ R.aux_sym_8606 3 y' ∧ ∀ v, R.ρ v S = R.T v ^ 7 * y v + y' v := by
  have := N.aux_sym_3453; have := N.aux_sym_3044; have := N.cc; have := C.gp
  have u := fun {f g : aux_sym_3833 K t} => (N.aux_sym_2139.pow 4).up (f := f) (g := g) (pow_ne_zero 4 N.toAuxStruct196.aux_sym_5027)
  refine N.toAuxStruct196.aux_decl_129 L (π := (π ^ 2) ^ 4 * l) (y₀ := (π ^ 2) ^ 4 * y₀ + b ^ 8 * T * C.p)
    (y₁ := (π ^ 2) ^ 4 * y₁ + c ^ 8 * C.p) hL (by cn)
    ((congrArg aux_sym_6 (by ring)).trans_lt (u ((aux_le_lem_6008 ((π ^ 2) ^ 4) _).trans_lt h1))) (by gg) (by gg) ?_
  obtain ⟨B, _, ψ, hψ⟩ := aux_decl_65 (K := K) (t := t) ((aux_sym_3290 _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u h1)
  have aux_sym_8244 := congrArg ψ N.two
  rw [← hψ, show a * (1 + T) + π ^ 2 * δ * (T + μ * a) = c ^ 2 + b ^ 2 * T ^ 2 + 2 * T + π ^ 2 * (Q + μ * (δ * a)) by
    linear_combination (1 + T) * N.ha + π ^ 2 * T * N.hd - N.hc - T ^ 2 * N.hb - π ^ 2 * N.hQ]
  generalize δ * a = x
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 aux_sym_8244 ⊢
  have two : (2 : B) = 0 := by linear_combination aux_sym_8244 + ψ μ ^ 2 * ψ π ^ 8 * g2
  c2 two, g1 + ψ μ ^ 2 * ψ x ^ 4 * ψ C.p * g2
theorem aux_eq_lem_14162 {l S y y' : aux_sym_3833 K t} (cl : aux_sym_10149 l) (h1 : aux_sym_6 (μ ^ 2) < aux_sym_6 l) (h2 : aux_sym_6 ((π ^ 2) ^ 2 * μ) < aux_sym_6 l) (hy : aux_sym_4202 3 y)
    (hy' : aux_sym_4202 3 y') (h : aux_sym_6 ((s ^ 2 + T + π ^ 2 * s) ^ 4 * C.p - l ^ 2 * S - T ^ 7 * y - y') < aux_sym_6 (l ^ 2)) :
    ∃ u u', aux_sym_4202 3 u ∧ aux_sym_4202 3 u' ∧ ∀ (R : aux_sym_22 K t) v, R.ρ v S = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.aux_sym_3453; have := N.aux_sym_4323; have := C.gp
  have u := fun {f g : aux_sym_3833 K t} => (N.aux_sym_2139.pow 8).up (f := f) (g := g) (pow_ne_zero 8 N.toAuxStruct196.aux_sym_5027)
  refine N.toAuxStruct196.aux_sym_2567 (π := (π ^ 2) ^ 8 * l ^ 2) (y := (π ^ 2) ^ 8 * y + T * C.p)
    (y' := (π ^ 2) ^ 8 * y' + ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * (1 + π ^ 2 * w) ^ 4) * C.p) (by cn)
    ((congrArg aux_sym_6 (by ring)).trans_lt (u ((aux_le_lem_6008 ((π ^ 2) ^ 4) _).trans_lt (aux_lt_lem_277 h2 h2.le)))) (by gg) (by gg) ?_
  obtain ⟨B, _, ψ, hψ⟩ := aux_decl_65 (K := K) (t := t) ((aux_sym_3290 _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u (aux_lt_lem_277 h1 h1.le))
  have aux_sym_8244 := congrArg ψ N.two
  rw [← hψ, show a = T + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
  generalize 1 + π ^ 2 * w = x
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 aux_sym_8244 ⊢
  have two : (2 : B) = 0 := by linear_combination aux_sym_8244 + g2
  c2 two, g1
theorem aux_sym_10513 (R : aux_sym_22 K t) (v : R.V) : R.ρ v C.x = R.T v := by
  rw [N.hx, map_add, map_mul, R.z N.hμ, zero_mul, add_zero]
theorem aux_sym_8374 (R : aux_sym_22 K t) (v : R.V) : R.ρ v C.z = 1 := by
  rw [N.hz, map_add, map_mul, R.z N.hμ, zero_mul, add_zero, map_one]
theorem aux_sym_5381 (R : aux_sym_22 K t) (v : R.V) : R.ρ v C.p = R.T v := by
  have := R.z C.speed v
  rwa [map_sub, map_mul, N.aux_sym_10513, N.aux_sym_8374, mul_one, sub_eq_zero] at this
theorem aux_sym_4713 (R : aux_sym_22 K t) (v : R.V) : R.ρ v s ^ 2 = R.T v := by
  have := R.z N.hs v
  rwa [map_sub, map_pow, sub_eq_zero] at this
theorem small : aux_sym_6 (w + c) < 1 := by
  have z : aux_sym_4202 3 (0 : aux_sym_3833 K t) := (aux_sym_4202.aux_decl_458 aux_sym_10149.aux_sym_256).mono (by decide)
  obtain ⟨R, -, y, y', hy, hy', e⟩ := N.aux_sym_5848 [] (S := Q ^ 4 * C.p) trivial aux_sym_10149.aux_sym_62
    (by rw [aux_eq_lem_4886, pow_two]; exact (aux_le_lem_6500 _ _).trans_lt N.hμ) z z (by simp [aux_sym_7391, aux_eq_lem_4886])
  refine (R.ker _).2 fun v => ?_
  have e1 := e v
  have h0 := aux_sym_22.aux_sym_135 (R := R) (N.aux_sym_4323.add N.cc) v
  have h1 := hy.1 v
  have h2 := hy'.1 v
  rw [N.hQ] at e1
  generalize w + c = h at *
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at e1
  rw [R.z N.hπ, N.aux_sym_5381] at e1
  have := AuxStruct114.aux_sym_2187 (x := R.ρ v h ^ 4 * R.T v) (y := y v + 1) (y' := y' v + R.T v ^ 3) (R.aux_sym_2812 v) (by hh) (by hh) (by hh)
    (by c2 (R.G v).two, e1 + (R.ρ v s ^ 2 + R.T v) * (1 + R.T v) ^ 4 * R.T v * N.aux_sym_4713 R v)
  exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (AuxStruct114.aux_lem_4187 (R.aux_sym_2812 v)))
theorem aux_sym_6863 (R : aux_sym_22 K t) (v : R.V) : R.ρ v Q ^ 2 = R.T v * (1 + R.T v) ^ 2 := by
  rw [N.hQ, map_add, map_add, map_mul, map_mul, map_mul, map_mul, R.z N.hπ, R.z N.small, map_add, map_one]
  linear_combination (1 + R.T v) ^ 2 * N.aux_sym_4713 R v
theorem both {k k' j m : aux_sym_3833 K t} (aux_sym_3549 : aux_sym_10149 k) (h_step_25497 : aux_sym_10149 k') (aux_sym_4629 : aux_sym_10149 j)
    (h : aux_sym_6 ((C.z ^ 8 - 1) * C.p - j * (k * T ^ 8 + k') * (C.x * C.z)) ≤ aux_sym_6 m) :
    aux_sym_6 (T * C.x' - C.x * C.t' - -(j * k) * C.x * T) ≤ aux_sym_6 m ∧ aux_sym_6 (C.z' - j * k' * C.z) ≤ aux_sym_6 m := by
  have := C.aux_sym_5889; have := C.aux_sym_9587; have := C.aux_sym_2925; have := C.aux_sym_8704
  have h1 := (C.aux_sym_9138 (y := -(C.z * (T * C.x' - C.x * C.t' - -(j * k) * C.x * T))) (y' := C.x * (C.z' - j * k' * C.z))
    (by gg) (by gg)).trans ((congrArg aux_sym_6 (by rw [C.aux_sym_246]; ring)).trans_le h)
  rwa [aux_eq_lem_9090, C.aux_decl_445 fun R v => by rw [N.aux_sym_8374]; exact one_ne_zero,
    C.aux_decl_445 fun R v => by rw [N.aux_sym_10513]; exact AuxStruct114.aux_lem_4187 (R.aux_sym_2812 v), max_le_iff] at h1
end aux_sym_4509

end aux_sym_5167.AuxNs1900
