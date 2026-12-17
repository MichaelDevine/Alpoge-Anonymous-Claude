import Proofs.Norm.NormNeZero

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem aux_exists_lem_349 {B : Type} [CommRing B] (m e f v s t : B) (h : 2 = m ^ 4 * (e * f) ^ 8) : ∃ w,
    (v * (1 + t) + e * s) ^ 8 + (e * f) ^ 8 * (v * (1 + t) + e * s) ^ 4 =
      e ^ 8 * (s ^ 8 + f ^ 8 * v ^ 4 * (1 + m ^ 4 * v ^ 4) * t ^ 4) + v ^ 8 * t ^ 8 + (v ^ 8 + (e * f) ^ 8 * v ^ 4) +
        e ^ 8 * (e * f * w) := by
  obtain ⟨r1, h1⟩ := aux_eq_lem_13596 (v * (1 + t)) (e * s)
  obtain ⟨r2, h2⟩ := aux_eq_lem_11352 v (v * t)
  obtain ⟨aux_sym_1252, aux_sym_8663, h3⟩ : ∃ aux_sym_1252 aux_sym_8663, (v * (1 + t) + e * s) ^ 4 = v ^ 4 * t ^ 4 + v ^ 4 + e * aux_sym_1252 + 2 * aux_sym_8663 :=
    ⟨s * (2 * v * (1 + t) + e * s) * ((v * (1 + t) + e * s) ^ 2 + (v * (1 + t)) ^ 2),
      v ^ 4 * (2 * t + 3 * t ^ 2 + 2 * t ^ 3), by ring⟩
  exact ⟨m ^ 4 * f ^ 7 * s * r1 + m ^ 8 * f ^ 8 * (e * f) ^ 7 * r2 + m ^ 4 * f ^ 8 * (e * f) ^ 7 * aux_sym_8663 + f ^ 7 * aux_sym_1252, by
    linear_combination h1 + h2 + (e * f) ^ 8 * h3 +
      (e * s * r1 + v ^ 8 * t ^ 4 + (2 + m ^ 4 * (e * f) ^ 8) * r2 + (e * f) ^ 8 * aux_sym_8663) * h⟩

theorem AuxStruct114.aux_sym_62 {κ : Type} [Field κ] {G : AuxStruct114 κ} {t e f c n k₀ s d y y' u u' : κ} (ht : t ∉ G.C) (hf : f ∈ G.C)
    (hc : c ∈ G.C) (hn : n ∈ G.C) (hk₀ : k₀ ∈ G.C) (hs : G.H t 1 s) (hy : G.H t 3 y) (hy' : G.H t 3 y')
    (hu : G.H t 3 u) (hu' : G.H t 3 u') (aux_sym_2110 : e * f = 0) (aux_sym_7311 : d ^ 2 = (c ^ 2 * (1 + t) + e * s) * (1 + t))
    (e1 : (s * (1 + t) + f * d * (t + n * (1 + t))) ^ 4 * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * y + y')
    (e2 : (s ^ 8 + k₀ * t ^ 4) * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * u + u') :
    ∃ k ∈ G.C, ∃ k' ∈ G.C, (s + f * c * (t + n * (1 + t))) ^ 4 = k * t * (t + (n + n ^ 2) * (1 + t) ^ 2) + k' * (1 + t) ^ 4 ∧
      y = k * (1 + (n + n ^ 2) ^ 2 * t ^ 2) + k' * t * (t + (n + n ^ 2) * (1 + t) ^ 2) ∧
      k₀ = k ^ 2 ∧ k ^ 2 * (n + n ^ 2) ^ 3 = 0 := by
  have two := G.two
  have aux_sym_7858 : f * d = f * c * (1 + t) := G.aux_sym_58 (by linear_combination f ^ 2 * aux_sym_7311 + f * s * (1 + t) * aux_sym_2110)
  rw [show (t + n * (1 + t)) * (1 + n * (1 + t)) = t + (n + n ^ 2) * (1 + t) ^ 2 by ring] at e1 e2
  have hm : n + n ^ 2 ∈ G.C := add_mem hn (pow_mem hn 2)
  generalize n + n ^ 2 = m at *
  obtain ⟨k, hk, k', hk', aux_sym_755, aux_sym_6595⟩ := AuxStruct114.aux_decl_269 (x := (s + f * c * (t + n * (1 + t))) ^ 4) ht hm (by hh) hy hy'
    (by rw [← e1, aux_sym_7858]; ring)
  refine ⟨k, hk, k', hk', aux_sym_755, aux_sym_6595, ?_⟩
  obtain ⟨a, ha, b, hb, aux_sym_8197⟩ : ∃ a ∈ G.C, ∃ b ∈ G.C, s ^ 4 = k * t * (t + m * (1 + t) ^ 2) + a * t ^ 4 + b :=
    ⟨k' + (f * c * (1 + n)) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) (add_mem (one_mem _) hn)) 4),
      k' + (f * c * n) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) hn) 4), by c2 two, aux_sym_755⟩
  have hw : k ^ 2 * (m + m ^ 3) + k₀ * m ∈ G.C :=
    add_mem (mul_mem (pow_mem hk 2) (add_mem hm (pow_mem hm 3))) (mul_mem hk₀ hm)
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := AuxStruct114.aux_sym_294 ht hw (add_mem (pow_mem hk 2) hk₀) hw (AuxStruct114.aux_sym_2187
    (y := u + a ^ 2 * t * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 + m ^ 3 * t))
    (y' := u' + b ^ 2 * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 * t ^ 3 + m ^ 3 * t ^ 2)) ht (by hh) (by hh) (by hh)
    (by rw [show s ^ 8 = (s ^ 4) ^ 2 by ring, aux_sym_8197] at e2; c2 two, e2))
  exact ⟨by c2 two, aux_sym_6691, by c2 two, aux_sym_8407 + m * aux_sym_6691⟩
theorem AuxStruct114.aux_eq_lem_15000 {κ : Type} [Field κ] {G : AuxStruct114 κ} {t m : κ} (hm : m ∈ G.C) (d : G.D) (h : G.v d (1 + t) < 1) :
    G.v d (t * (t + m * (1 + t) ^ 2)) = 1 := by
  have h1 : G.v d t ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one (G.v d)).le
  rw [show t * (t + m * (1 + t) ^ 2) = 1 + (1 + t) * ((1 + t) * (1 + m * t)) by c2 G.two, G.two]
  refine Valuation.map_one_add_of_lt _ ?_
  rw [map_mul, map_mul]
  refine mul_lt_one_of_lt_of_le h (mul_le_one' h.le (Valuation.map_add_le _ (map_one _).le ?_))
  rw [map_mul]; exact mul_le_one' (G.const d m hm) h1

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t]
local notation "T" => aux_decl_268 K t
theorem AuxStruct196.aux_sym_62 {C : aux_sym_190 K t} {μ φ a δ n : aux_sym_3833 K t} (N : AuxStruct196 C μ φ a δ) (hφ : aux_sym_6 φ < 1) (ha : ¬ aux_sym_6 a < 1) (hn : aux_sym_10149 n)
    (hσ : aux_sym_6 (μ * a - n * (1 + T)) < 1) (h : n = 0 ∧ aux_sym_6 μ < 1 ∨ aux_sym_6 n = 1 ∧ aux_sym_6 (1 + n) = 1) : aux_sym_6 μ < 1 ∧ ∃ v c g s, aux_sym_10149 v ∧
      aux_sym_10149 c ∧ aux_sym_10149 g ∧ aux_sym_6 v = 1 ∧ a = (v - φ * (c + g)) * T + (v - φ * g) + φ * s ∧ aux_sym_6 (s ^ 2 - v * T) < 1 := by
  have ga := N.ga
  have gp := C.gp
  have aux_sym_1713 := N.aux_sym_1713
  obtain ⟨v, aux_sym_3836, -, ho⟩ := C.aux_ne_zero_lem_141 (f := 1 + T) (by gg) (fun R v => by
    rw [map_add, map_one]; exact AuxStruct114.aux_ne_zero_lem_863 (R.aux_sym_2812 v)) ga
  obtain ⟨e, f, s, ce, cf, aux_sym_7356, aux_sym_10896, rfl, hf⟩ : ∃ e f s, aux_sym_10149 e ∧ aux_sym_10149 f ∧ aux_sym_4202 1 s ∧ a - v * (1 + T) = e * s ∧ φ = e * f ∧
      (f = 1 ∨ aux_sym_6 f < 1 ∧ ¬ aux_sym_6 s < 1) := by
    rcases le_or_gt (aux_sym_6 (a - v * (1 + T))) (aux_sym_6 φ) with b | b
    · obtain ⟨s, aux_sym_4847, -, aux_sym_7356⟩ := N.aux_sym_2139.aux_sym_148 b
      exact ⟨φ, 1, s, N.aux_sym_2139, aux_sym_10149.aux_sym_62, aux_sym_7356 1 (by gg), aux_sym_4847, (mul_one _).symm, Or.inl rfl⟩
    · obtain ⟨e, ce, he⟩ := aux_sym_4817 (a - v * (1 + T))
      obtain ⟨s, aux_sym_4847, -, aux_sym_7356⟩ := ce.aux_sym_148 he.ge
      obtain ⟨f, aux_sym_2110, cf, -⟩ := ce.aux_sym_148 (b.le.trans he.ge)
      exact ⟨e, f, s, ce, cf N.aux_sym_2139, aux_sym_7356 1 (by gg), aux_sym_4847, aux_sym_2110, Or.inr ⟨ce.aux_sym_9148 (((congrArg aux_sym_6 aux_sym_2110.symm).trans_lt b).trans_eq he.symm),
        fun z => (ce.aux_sym_117 (aux_ne_zero_lem_888 (((aux_sym_3290 _).trans_lt b).trans_eq he.symm)) z).ne ((congrArg aux_sym_6 aux_sym_4847.symm).trans he.symm)⟩⟩
  have e0 : e ≠ 0 := left_ne_zero_of_mul N.aux_sym_5027
  have aux_sym_10448 : ∀ (k : ℕ) (x w : aux_sym_3833 K t), x = e ^ k * (e * f * w) → aux_sym_6 x < aux_sym_6 (e ^ k) := fun k x w hx =>
    (congrArg aux_sym_6 hx).trans_lt ((ce.pow k).aux_sym_117 (pow_ne_zero k e0) ((aux_le_lem_6500 _ _).trans_lt hφ))
  obtain ⟨c, cc, rfl⟩ := aux_sym_3836.aux_sym_196 two_pos
  obtain rfl : a = c ^ 2 * (1 + T) + e * s := by linear_combination aux_sym_10896
  obtain ⟨w, hw⟩ := aux_exists_lem_349 μ e f (c ^ 2) s T N.two
  obtain ⟨u, u', aux_sym_9835, h_step_5191, e2⟩ := N.aux_sym_2567 (s := (s ^ 8 + f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4) * T ^ 4) * C.p)
    (y := (c ^ 2) ^ 8 * T * C.p) (y' := ((c ^ 2) ^ 8 + (e * f) ^ 8 * (c ^ 2) ^ 4) * C.p) (ce.pow 8)
    (aux_sym_10448 8 _ (f ^ 8 * (e * f) ^ 7 * μ ^ 2) (by ring)) (by gg) (by gg) (aux_sym_10448 8 _ (w * C.p) (by rw [hw]; ring))
  obtain ⟨R, ⟨o, aux_sym_2141, hs, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.aux_decl_129 [(1, s), (3, u), (3, u')]
    (s := (s * (1 + T) + f * δ * (T + μ * (c ^ 2 * (1 + T) + e * s))) ^ 4 * C.p) (y₀ := c ^ 8 * T * C.p)
    (y₁ := c ^ 8 * C.p) ⟨aux_sym_7356, aux_sym_9835, h_step_5191⟩ (ce.pow 4) (aux_sym_10448 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 2) (by ring)) (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := aux_decl_65 (K := K) (t := t) (aux_sym_10510 (pow_ne_zero 4 e0))
      have two := (hψ 2).2 (aux_sym_10448 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 4) (by linear_combination N.two))
      rw [← hψ]
      generalize T + μ * (c ^ 2 * (1 + T) + e * s) = x
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at two ⊢
      c2 two, two)
  obtain ⟨r, hr⟩ := N.aux_sym_1413
  have aux_sym_5270 : aux_sym_10149 (f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4)) := by cn
  have aux_sym_2110 := fun v => (map_mul _ _ _).symm.trans (R.z hφ v)
  have aux_sym_4847 : ∀ v, R.ρ v μ * (R.ρ v c ^ 2 * (1 + R.T v) + R.ρ v e * R.ρ v s) = R.ρ v n * (1 + R.T v) := fun v => by
    have := R.z hσ v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    exact sub_eq_zero.1 this
  have aux_sym_2 : ∀ v, R.ρ v C.p = (R.T v + R.ρ v n * (1 + R.T v)) * (1 + R.ρ v n * (1 + R.T v)) := fun v => by
    have := R.z C.speed v
    rw [N.hx, N.hz] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [aux_sym_2110 v, zero_mul, add_zero, aux_sym_4847 v] at this
    exact sub_eq_zero.1 this
  choose k hk k' hk' aux_sym_755 aux_sym_6595 aux_sym_8197 h_step_33036 using fun v => AuxStruct114.aux_sym_62 (d := R.ρ v δ) (R.aux_sym_2812 v) (aux_sym_22.aux_sym_135 cf v) (aux_sym_22.aux_sym_135 cc v) (aux_sym_22.aux_sym_135 hn v)
    (aux_sym_22.aux_sym_135 aux_sym_5270 v) (hs.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (aux_sym_2110 v) (by
      have := congrArg (R.ρ v) hr
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
      rw [aux_sym_2110 v, zero_pow (by norm_num), zero_mul, zero_mul, zero_mul, zero_mul, add_zero] at this
      exact sub_eq_zero.1 (pow_eq_zero_iff four_ne_zero |>.1 this)) (by
      have := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
      rwa [aux_sym_4847 v, aux_sym_2 v] at this) (by
      have := e2 R v
      rw [map_mul, map_add, map_mul, map_pow, map_pow, aux_sym_2 v] at this
      exact this)
  have key : ∀ j, aux_sym_10149 j → (∀ v, k v = R.ρ v j) → ∃ g, aux_sym_10149 g ∧ ∀ v, k' v = R.ρ v g ^ 4 := fun j aux_sym_4629 hj => by
    have hs' : R.aux_sym_8606 1 fun v => R.ρ v s := hs
    have h_step_10825 : R.aux_sym_8606 1 fun v => R.T v := aux_sym_2141
    have o' : R.aux_sym_8606 0 fun _ => 1 := (aux_sym_22.aux_sym_8606.aux_decl_458 aux_sym_10149.aux_sym_62).congr fun v => (map_one _).symm
    have hy1 : R.aux_sym_8606 3 fun v => y v := hy
    obtain ⟨g, cg, hg⟩ := aux_sym_22.aux_eq_lem_1409 (j := 3) (k := 4)
      (y := fun v => R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) o aux_sym_2141 hk' 0 0 (by aux_sym_1573 o)
      (fun v d b => AuxStruct114.aux_eq_lem_15000 (add_mem (aux_sym_22.aux_sym_135 hn v) (pow_mem (aux_sym_22.aux_sym_135 hn v) 2)) d b)
      (aux_sym_22.aux_sym_8606.congr (y := fun v => y v + R.ρ v j * (1 + (R.ρ v n + R.ρ v n ^ 2) ^ 2 * R.T v ^ 2)) (by aux_sym_1573 o)
        fun v => by rw [← hj v]; c2 (R.G v).two, aux_sym_6595 v)
      (aux_sym_22.aux_sym_8606.congr (y := fun v => (R.ρ v s + R.ρ v f * R.ρ v c * (R.T v + R.ρ v n * (1 + R.T v))) ^ 4 +
        R.ρ v j * R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) (by aux_sym_1573 o)
        fun v => by rw [← hj v]; c2 (R.G v).two, aux_sym_755 v)
    obtain ⟨g', cg', rfl⟩ := cg.aux_sym_196 four_pos
    exact ⟨g', cg', fun v => by rw [hg v, map_pow]⟩
  rcases hf with rfl | ⟨hf, hs1⟩
  · simp only [mul_one, map_one, one_mul, one_pow] at *
    have aux_sym_6833 : aux_sym_6 (c ^ 2) = 1 := le_antisymm (aux_lem_8509 _) (le_of_not_gt fun b =>
      ha (aux_lt_lem_234 ((aux_le_lem_6500 _ _).trans_lt b) ((aux_le_lem_6500 _ _).trans_lt hφ)))
    rcases h with ⟨rfl, hμ⟩ | ⟨h1, h2⟩
    · have aux_sym_6527 : ∀ v, k v = R.ρ v (c ^ 4) := fun v => (R.G v).aux_sym_58 (by
        rw [← aux_sym_8197 v]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
        rw [R.z hμ v]; ring)
      obtain ⟨g, cg, hg⟩ := key _ (cc.pow 4) aux_sym_6527
      refine ⟨hμ, c ^ 2, c, g, s + c * T + g * (1 + T), aux_sym_3836, cc, cg, aux_sym_6833, by ring, (R.ker _).2 fun v => ?_⟩
      have := aux_sym_755 v
      rw [hg v, aux_sym_6527 v] at this
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
      exact sub_eq_zero.2 ((R.G v).aux_sym_58 (by c2 (R.G v).two, this))
    · exfalso
      have aux_sym_8407 := R.nz hn h1 R.root
      have aux_sym_6691 := R.nz (aux_sym_10149.aux_sym_62.add hn) h2 R.root
      have aux_sym_5404 := R.nz aux_sym_3836 aux_sym_6833 R.root
      have aux_sym_9087 := aux_sym_4847 R.root
      rw [aux_sym_2110, zero_mul, add_zero, ← mul_assoc] at aux_sym_9087
      have aux_sym_7089 := mul_right_cancel₀ (AuxStruct114.aux_ne_zero_lem_863 (R.aux_sym_2812 R.root)) aux_sym_9087
      have aux_sym_4226 := h_step_33036 R.root
      rw [← aux_sym_8197] at aux_sym_4226
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at aux_sym_6691 aux_sym_5404 aux_sym_4226
      refine mul_ne_zero (pow_ne_zero 4 aux_sym_5404) (mul_ne_zero (pow_ne_zero 7 aux_sym_6691) (pow_ne_zero 3 aux_sym_8407)) ?_
      rw [← mul_pow (R.ρ R.root μ), aux_sym_7089] at aux_sym_4226
      c2 (R.G R.root).two, aux_sym_4226
  · have aux_sym_6527 : ∀ v, k v = R.ρ v 0 := fun v => (R.G v).aux_sym_58 (by
      rw [← aux_sym_8197 v]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      rw [R.z hf v]; ring)
    obtain ⟨g, cg, hg⟩ := key _ aux_sym_10149.aux_sym_256 aux_sym_6527
    refine (hs1 (ho e s g ce e0 aux_sym_10896 cg ((R.ker _).2 fun v => ?_))).elim
    have := aux_sym_755 v
    rw [hg v, aux_sym_6527 v, R.z hf v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.2 ((R.G v).aux_sym_58 ((R.G v).aux_sym_58 (by linear_combination this)))

end aux_sym_5167.AuxNs1900
