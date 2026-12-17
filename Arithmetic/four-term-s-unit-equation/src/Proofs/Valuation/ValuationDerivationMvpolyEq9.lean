import Proofs.Valuation.ValuationAlgHom2

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899
open Classical

namespace AuxNs1973

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

lemma aux_sym_10709 (x : Γ) (hx : x ≠ 0) : x = mk (aux_sym_6360 x) (-aux_sym_9748 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, aux_sym_6360, aux_sym_9748]

lemma aux_lem_19054 (r r' : ℝ) (n n' : ℤ) : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

lemma aux_lem_581 (r r' : ℝ) (n n' : ℤ) : mk r n * mk r' n' = mk (r + r') (n + n') := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

lemma aux_eq_lem_18 : mk 0 0 = 1 := rfl

lemma aux_eq_lem_43 (x : Γ) (hx : x ≠ 0) (h1 : aux_sym_6360 x = 0) (h2 : aux_sym_9748 x = 0) : x = 1 := by
  rw [aux_sym_10709 x hx, h1, h2]; rfl

lemma aux_le_lem_5224 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (m : Γ) (ha : w (a ^ 2) ≤ m)
    (hb : w (b ^ 2) ≤ m) : w ((a + b) ^ 2) ≤ m := by
  rw [map_pow] at *
  rcases le_total (w a) (w b) with h | h
  · exact le_trans (pow_le_pow_left' (le_trans (w.map_add a b) (max_le h le_rfl)) 2) hb
  · exact le_trans (pow_le_pow_left' (le_trans (w.map_add a b) (max_le le_rfl h)) 2) ha

lemma aux_le_lem_10585 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h

structure aux_sym_1065 (F : Type) where
  A : F
  B : F
  C : F

section
variable {F : Type} [Field F] (t : F)

def val (x : aux_sym_1065 F) : F := x.A ^ 2 + t * x.B ^ 2 + 2 * x.C
def aux_decl_118 (x y : aux_sym_1065 F) : aux_sym_1065 F := ⟨x.A * y.A + t * x.B * y.B, x.A * y.B + y.A * x.B,
  -(2 * (t * x.A * y.A * x.B * y.B)) + x.C * (y.A ^ 2 + t * y.B ^ 2) + y.C * (x.A ^ 2 + t * x.B ^ 2)
    + 2 * (x.C * y.C)⟩
def aux_decl_728 (x y : aux_sym_1065 F) : aux_sym_1065 F := ⟨x.A + y.A, x.B + y.B, x.C + y.C - x.A * y.A - t * x.B * y.B⟩
def Le (w : Valuation F Γ) (x : aux_sym_1065 F) (m : Γ) : Prop :=
  w (x.A ^ 2) ≤ m ∧ w (t * x.B ^ 2) ≤ m ∧ w x.C ≤ m

lemma aux_lem_585 (x y : aux_sym_1065 F) : val t (aux_decl_118 t x y) = val t x * val t y := by
  unfold val aux_decl_118; ring
lemma aux_lem_530 (x y : aux_sym_1065 F) : val t (aux_decl_728 t x y) = val t x + val t y := by
  unfold val aux_decl_728; ring

variable {t}

lemma aux_eq_lem_482 (w : Valuation F Γ) (a b : F) : w ((a * b) ^ 2) = w (a ^ 2) * w (b ^ 2) := by
  rw [mul_pow, map_mul]

lemma le_of_valuation_lem_147 (w : Valuation F Γ) (a b : F) (m : Γ) (ha : w (t * a ^ 2) ≤ m)
    (hb : w (t * b ^ 2) ≤ m) : w (t * (a + b) ^ 2) ≤ m := by
  rw [map_mul, map_pow] at *
  rcases le_total (w a) (w b) with h | h
  · exact le_trans (mul_le_mul_right
      (pow_le_pow_left' (le_trans (w.map_add a b) (max_le h le_rfl)) 2) _) hb
  · exact le_trans (mul_le_mul_right
      (pow_le_pow_left' (le_trans (w.map_add a b) (max_le le_rfl h)) 2) _) ha

lemma aux_lem_563 (w : Valuation F Γ) (h2 : w 2 ≤ 1) (x y : aux_sym_1065 F) (m n : Γ) (hx : Le t w x m)
    (hy : Le t w y n) : Le t w (aux_decl_118 t x y) (m * n) := by
  obtain ⟨xa, aux_sym_7898, aux_sym_10735⟩ := hx
  obtain ⟨aux_sym_7712, yb, aux_sym_3429⟩ := hy
  have e1 : w ((x.A * y.A) ^ 2) ≤ m * n := by rw [aux_eq_lem_482]; exact mul_le_mul' xa aux_sym_7712
  have e2 : w ((t * x.B * y.B) ^ 2) ≤ m * n := by
    have : (t * x.B * y.B) ^ 2 = (t * x.B ^ 2) * (t * y.B ^ 2) := by ring
    rw [this, map_mul]; exact mul_le_mul' aux_sym_7898 yb
  have aux_sym_7858 : w (t * (x.A * y.B) ^ 2) ≤ m * n := by
    have : t * (x.A * y.B) ^ 2 = x.A ^ 2 * (t * y.B ^ 2) := by ring
    rw [this, map_mul]; exact mul_le_mul' xa yb
  have aux_sym_755 : w (t * (y.A * x.B) ^ 2) ≤ m * n := by
    have : t * (y.A * x.B) ^ 2 = (t * x.B ^ 2) * y.A ^ 2 := by ring
    rw [this, map_mul]; exact mul_le_mul' aux_sym_7898 aux_sym_7712
  have aux_sym_6595 : w (t * x.A * y.A * x.B * y.B) ≤ m * n := by
    have h : w (t * x.A * y.A * x.B * y.B) ^ 2 ≤ (m * n) ^ 2 := by
      have : (t * x.A * y.A * x.B * y.B) ^ 2 =
          x.A ^ 2 * (t * x.B ^ 2) * (y.A ^ 2 * (t * y.B ^ 2)) := by
        ring
      rw [← map_pow, this, Valuation.map_mul w (x.A ^ 2 * (t * x.B ^ 2)),
        Valuation.map_mul w (x.A ^ 2),
        Valuation.map_mul w (y.A ^ 2), mul_pow, sq m, sq n]
      exact mul_le_mul' (mul_le_mul' xa aux_sym_7898) (mul_le_mul' aux_sym_7712 yb)
    exact aux_le_lem_10585 h
  have two : ∀ e : F, w (2 * e) ≤ w e := fun e => by
    rw [map_mul]; exact mul_le_of_le_one_left' h2
  refine ⟨aux_le_lem_5224 w _ _ _ e1 e2, le_of_valuation_lem_147 w _ _ _ aux_sym_7858 aux_sym_755, ?_⟩
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [Valuation.map_neg]; exact le_trans (two _) aux_sym_6595
  · rw [map_mul]; exact mul_le_mul' aux_sym_10735 (w.map_add_le aux_sym_7712 yb)
  · rw [map_mul, mul_comm m n]; exact mul_le_mul' aux_sym_3429 (w.map_add_le xa aux_sym_7898)
  · exact le_trans (two _) (by rw [map_mul]; exact mul_le_mul' aux_sym_10735 aux_sym_3429)

lemma aux_lem_398 (w : Valuation F Γ) (_h2 : w 2 ≤ 1) (x y : aux_sym_1065 F) (m : Γ) (hx : Le t w x m)
    (hy : Le t w y m) : Le t w (aux_decl_728 t x y) m := by
  obtain ⟨xa, aux_sym_7898, aux_sym_10735⟩ := hx
  obtain ⟨aux_sym_7712, yb, aux_sym_3429⟩ := hy
  refine ⟨aux_le_lem_5224 w _ _ _ xa aux_sym_7712, le_of_valuation_lem_147 w _ _ _ aux_sym_7898 yb, ?_⟩
  have hA : w (x.A * y.A) ≤ m := by
    have h : w (x.A * y.A) ^ 2 ≤ m ^ 2 := by
      rw [← map_pow, mul_pow, Valuation.map_mul w (x.A ^ 2), sq m]; exact mul_le_mul' xa aux_sym_7712
    exact aux_le_lem_10585 h
  have hB : w (t * x.B * y.B) ≤ m := by
    have h : w (t * x.B * y.B) ^ 2 ≤ m ^ 2 := by
      have : (t * x.B * y.B) ^ 2 = (t * x.B ^ 2) * (t * y.B ^ 2) := by ring
      rw [← map_pow, this, Valuation.map_mul w (t * x.B ^ 2), sq m]; exact mul_le_mul' aux_sym_7898 yb
    exact aux_le_lem_10585 h
  show w (x.C + y.C - x.A * y.A - t * x.B * y.B) ≤ m
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine w.map_add_le (w.map_add_le (w.map_add_le aux_sym_10735 aux_sym_3429) ?_) ?_
  · rw [Valuation.map_neg]; exact hA
  · rw [Valuation.map_neg]; exact hB

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AuxStruct28 D z c)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

lemma norm_log_eq_lem_6 (a ρ s : K) (hs : s ≠ 0) : H.v a ρ (ι s) = mk (Real.log ‖s‖) 0 := by
  have h0 : H.v a ρ (ι s) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hs
  rw [aux_sym_10709 _ h0, H.norm, H.real, neg_zero]

lemma le_of_norm_lem_15 (a ρ s s' : K) (h : ‖s‖ ≤ ‖s'‖) : H.v a ρ (ι s) ≤ H.v a ρ (ι s') := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]; exact zero_le
  have hs' : s' ≠ 0 := by
    intro h'; rw [h', norm_zero] at h; exact hs (norm_le_zero_iff.mp h)
  rw [norm_log_eq_lem_6 H a ρ s hs, norm_log_eq_lem_6 H a ρ s' hs', aux_lem_19054]
  rcases (Real.log_le_log (norm_pos_iff.mpr hs) h).lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩

lemma lt_of_norm_lem_2 (a ρ s s' : K) (h : ‖s‖ < ‖s'‖) : H.v a ρ (ι s) < H.v a ρ (ι s') := by
  have hs' : s' ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.mpr (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    have aux_sym_8036 : H.v a ρ (ι s') ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K F)).mpr hs')
    exact zero_lt_iff.mpr aux_sym_8036
  rw [norm_log_eq_lem_6 H a ρ s hs, norm_log_eq_lem_6 H a ρ s' hs']
  apply lt_of_not_ge
  rw [aux_lem_19054]
  have := Real.log_lt_log (norm_pos_iff.mpr hs) h
  rintro (h1 | ⟨h1, -⟩) <;> linarith

lemma le_of_norm_lem_16 (a ρ s : K) (h : ‖s‖ ≤ 1) : H.v a ρ (ι s) ≤ 1 := by
  simpa using le_of_norm_lem_15 H a ρ s 1 (by simpa using h)

lemma lt_of_norm_lem (a ρ s : K) (h : ‖s‖ < 1) : H.v a ρ (ι s) < 1 := by
  simpa using lt_of_norm_lem_2 H a ρ s 1 (by simpa using h)

lemma eq_of_norm_lem_17 (a ρ s : K) (h : ‖s‖ = 1) : H.v a ρ (ι s) = 1 := by
  have hs : s ≠ 0 := by rintro rfl; simp at h
  rw [norm_log_eq_lem_6 H a ρ s hs, h, Real.log_one, aux_eq_lem_18]

lemma aux_eq_lem_11409 (a ρ : K) (hA : aux_sym_7570 c a ρ) : H.v a ρ ((z - ι a) / ι ρ) = 1 := by
  have := H.aux_sym_3533 a ρ hA Polynomial.X
  rwa [Polynomial.aeval_X, Polynomial.support_X (R := PadicAlgCl p), Finset.sup_singleton,
    Polynomial.coeff_X_one,
    map_one, map_one] at this

lemma aux_eq_lem_2263 (a ρ : K) (hA : aux_sym_7570 c a ρ) : H.v a ρ (z - ι a) = H.v a ρ (ι ρ) := by
  have hρ : (ι ρ) ≠ 0 := (map_ne_zero _).mpr hA.2.1
  rw [← mul_div_cancel₀ (z - ι a) hρ, map_mul, aux_eq_lem_11409 H a ρ hA, mul_one]

lemma aux_le_lem_5159 (a ρ r : K) (hA : aux_sym_7570 c a ρ) :
    H.v a ρ (ι (a - r)) ≤ H.v a ρ (z - ι r) ∧ H.v a ρ (ι ρ) ≤ H.v a ρ (z - ι r) := by
  have hρ : (ι ρ) ≠ 0 := (map_ne_zero _).mpr hA.2.1
  set P : Polynomial K := Polynomial.C ρ * Polynomial.X + Polynomial.C (a - r) with h_step_45036
  have hP : Polynomial.aeval ((z - ι a) / ι ρ) P = z - ι r := by
    simp only [h_step_45036, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_sub]
    rw [mul_div_cancel₀ _ hρ]; ring
  have hg := H.aux_sym_3533 a ρ hA P
  rw [hP] at hg
  have c0 : P.coeff 0 = a - r := by simp [h_step_45036]
  have c1 : P.coeff 1 = ρ := by simp [h_step_45036]
  constructor
  · by_cases h0 : a - r = 0
    · rw [h0, map_zero, map_zero]; exact zero_le
    have := Finset.le_sup (f := fun n => H.v a ρ (ι (P.coeff n)))
      ((Polynomial.mem_support_iff (p := P)).mpr (by rw [c0]; exact h0))
    rw [hg]; simp only [c0] at this; exact this
  · have := Finset.le_sup (f := fun n => H.v a ρ (ι (P.coeff n)))
      ((Polynomial.mem_support_iff (p := P)).mpr (by rw [c1]; exact hA.2.1))
    rw [hg]; simp only [c1] at this; exact this

lemma aux_eq_lem_9489 (b : K) (hb : AuxStruct101 c b) (s : K) (hs : s ≠ 0) : H.u b (ι s) = 1 :=
  aux_eq_lem_43 _ (by rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hs)
    ((H.place b hb).1.1 _) ((H.place b hb).1.2 s)

lemma aux_le_lem_4761 (b : K) (hb : AuxStruct101 c b) (s : K) : H.u b (ι s) ≤ 1 := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]; exact zero_le
  · exact (aux_eq_lem_9489 H b hb s hs).le

lemma aux_sym_8994 : aux_sym_9748 (0 : Γ) = 0 := by simp [aux_sym_9748]

lemma aux_eq_lem_9570 (b : K) (hb : AuxStruct101 c b) : H.u b (z - ι b) = mk 0 (-1) := by
  have h1 := (H.place b hb).2
  have h0 : H.u b (z - ι b) ≠ 0 := by
    intro h; rw [h, aux_sym_8994] at h1; exact absurd h1 (by norm_num)
  rw [aux_sym_10709 _ h0, (H.place b hb).1.1, h1]

lemma aux_lt_lem_396 (b : K) (hb : AuxStruct101 c b) : H.u b (z - ι b) < 1 := by
  rw [aux_eq_lem_9570 H b hb, ← aux_eq_lem_18]
  apply lt_of_not_ge
  rw [aux_lem_19054]
  rintro (h | ⟨-, h⟩) <;> norm_num at h

lemma aux_le_lem_7903 (b : K) (hb : AuxStruct101 c b) : H.u b z ≤ 1 := by
  have := (H.u b).map_add_le (aux_lt_lem_396 H b hb).le (aux_le_lem_4761 H b hb b)
  rwa [sub_add_cancel] at this

lemma aux_eq_lem_3407 (b : K) (hb : AuxStruct101 c b) (r : K) (hr : r ≠ b) : H.u b (z - ι r) = 1 := by
  have : z - ι r = (z - ι b) + ι (b - r) := by rw [map_sub]; ring
  rw [this, (H.u b).map_add_eq_of_lt_right, aux_eq_lem_9489 H b hb _ (sub_ne_zero.mpr hr.symm)]
  rw [aux_eq_lem_9489 H b hb _ (sub_ne_zero.mpr hr.symm)]
  exact aux_lt_lem_396 H b hb

lemma aux_le_lem_9162 (b : K) (hb : AuxStruct101 c b) (B : F) (h : H.u b ((z - ι b) * B ^ 2) ≤ 1) : H.u b B ≤ 1 := by
  by_cases hB : B = 0
  · rw [hB, map_zero]; exact zero_le
  have h0 : H.u b B ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hB
  rw [map_mul, map_pow, aux_eq_lem_9570 H b hb, aux_sym_10709 _ h0, (H.place b hb).1.1, sq, aux_lem_581, aux_lem_581,
    ← aux_eq_lem_18, aux_lem_19054] at h
  rw [aux_sym_10709 _ h0, (H.place b hb).1.1, ← aux_eq_lem_18, aux_lem_19054]
  rcases h with h | ⟨-, h⟩
  · norm_num at h
  · right; constructor
    · rfl
    · omega


lemma norm_le_lem_76 : ‖(2 : K)‖ ≤ 1 := by
  have := IsUltrametricDist.norm_natCast_le_one K 2
  simpa using this

lemma aux_le_lem_404 (a ρ : K) : H.v a ρ 2 ≤ 1 := by
  have := le_of_norm_lem_16 H a ρ 2 norm_le_lem_76
  rwa [map_ofNat] at this

lemma aux_le_lem_8273 (b : K) (hb : AuxStruct101 c b) : H.u b 2 ≤ 1 := by
  have := aux_le_lem_4761 H b hb 2
  rwa [map_ofNat] at this

def auxDef_9615 (h : F) : aux_sym_1065 F := ⟨h, 0, 0⟩

lemma aux_eq_lem_5946 (t h : F) : val t (auxDef_9615 h) = h ^ 2 := by simp [val, auxDef_9615]

lemma of_valuation_lem_16 (t : F) (w : Valuation F Γ) (h : F) : Le t w (auxDef_9615 h) (w (h ^ 2)) := by
  refine ⟨le_rfl, ?_, ?_⟩ <;> simp [auxDef_9615]

def aux_sym_8606 (a : K) (aux_sym_8494 : Set K) (y : F) : Prop := ∃ x : aux_sym_1065 F, val (z - ι a) x = y ∧
  (∀ ρ, aux_sym_7570 c a ρ → Le (z - ι a) (H.v a ρ) x (H.v a ρ y)) ∧
  (AuxStruct101 c a → Le (z - ι a) (H.u a) x (H.u a y)) ∧
  ∀ b, AuxStruct101 c b → b ∉ aux_sym_8494 → Le (z - ι a) (H.u b) x 1

lemma aux_lem_21967 (a : K) (aux_sym_8494 h_step_31601 : Set K) (hb : aux_sym_8494 ⊆ h_step_31601) (y : F) (h : aux_sym_8606 H a aux_sym_8494 y) :
    aux_sym_8606 H a h_step_31601 y := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  exact ⟨x, h1, h2, h3, fun b hb1 hb2 => h4 b hb1 (fun h' => hb2 (hb h'))⟩

lemma aux_lem_25030 (a : K) (aux_sym_8494 : Set K) (y y' : F) (h : aux_sym_8606 H a aux_sym_8494 y) (h' : aux_sym_8606 H a aux_sym_8494 y') :
    aux_sym_8606 H a aux_sym_8494 (y * y') := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  obtain ⟨x', h_step_48525, h2', h_step_54981, h_step_6129⟩ := h'
  refine ⟨aux_decl_118 (z - ι a) x x', by rw [aux_lem_585, h1, h_step_48525], fun ρ hρ => ?_, fun ha => ?_,
    fun b hb hb' => ?_⟩
  · rw [map_mul]; exact aux_lem_563 _ (aux_le_lem_404 H a ρ) _ _ _ _ (h2 ρ hρ) (h2' ρ hρ)
  · rw [map_mul]; exact aux_lem_563 _ (aux_le_lem_8273 H a ha) _ _ _ _ (h3 ha) (h_step_54981 ha)
  · rw [← one_mul (1 : Γ)]; exact aux_lem_563 _ (aux_le_lem_8273 H b hb) _ _ _ _ (h4 b hb hb') (h_step_6129 b hb hb')

lemma aux_sym_10095 (a : K) (aux_sym_8494 : Set K) (h : F) (hh : ∀ b, AuxStruct101 c b → b ∉ aux_sym_8494 → H.u b h ≤ 1) :
    aux_sym_8606 H a aux_sym_8494 (h ^ 2) := by
  refine ⟨auxDef_9615 h, aux_eq_lem_5946 _ _, fun ρ _ => of_valuation_lem_16 _ _ _, fun _ => of_valuation_lem_16 _ _ _,
    fun b hb hb' => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [auxDef_9615]; rw [map_pow]; exact pow_le_one' (hh b hb hb') 2
  · simp [auxDef_9615]
  · simp [auxDef_9615]

lemma aux_lem_28707 (a s : K) : aux_sym_8606 H a ∅ (ι s) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq s two_pos
  have : ι s = (ι r) ^ 2 := by rw [← map_pow, hr]
  rw [this]; exact aux_sym_10095 H a ∅ (ι r) (fun b hb _ => aux_le_lem_4761 H b hb r)

lemma aux_lem_24824 (a : K) (aux_sym_8494 : Set K) : aux_sym_8606 H a aux_sym_8494 1 := by
  have := aux_sym_10095 H a aux_sym_8494 1 (fun b _ _ => by rw [map_one])
  rwa [one_pow] at this

lemma aux_lem_2938 (a r : K) : aux_sym_8606 H a ∅ (z - ι r) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a - r) two_pos
  refine ⟨⟨ι s, 1, 0⟩, ?_, ?_, ?_, ?_⟩
  · simp only [val]; rw [← map_pow, hs, map_sub]; ring
  · intro ρ hρ
    obtain ⟨h1, h2⟩ := aux_le_lem_5159 H a ρ r hρ
    refine ⟨?_, ?_, ?_⟩
    · show H.v a ρ ((ι s) ^ 2) ≤ _
      rw [← map_pow, hs]; exact h1
    · show H.v a ρ ((z - ι a) * 1 ^ 2) ≤ _
      rw [one_pow, mul_one, aux_eq_lem_2263 H a ρ hρ]; exact h2
    · show H.v a ρ 0 ≤ _
      rw [map_zero]; exact zero_le
  · intro ha
    by_cases hra : r = a
    · subst hra
      refine ⟨?_, ?_, ?_⟩
      · show H.u r ((ι s) ^ 2) ≤ _
        rw [← map_pow, hs, sub_self, map_zero, map_zero]; exact zero_le
      · show H.u r ((z - ι r) * 1 ^ 2) ≤ _
        rw [one_pow, mul_one]
      · show H.u r 0 ≤ _
        rw [map_zero]; exact zero_le
    · rw [aux_eq_lem_3407 H a ha r hra]
      refine ⟨?_, ?_, ?_⟩
      · show H.u a ((ι s) ^ 2) ≤ _
        rw [← map_pow]; exact aux_le_lem_4761 H a ha _
      · show H.u a ((z - ι a) * 1 ^ 2) ≤ _
        rw [one_pow, mul_one]; exact (aux_lt_lem_396 H a ha).le
      · show H.u a 0 ≤ _
        rw [map_zero]; exact zero_le
  · intro b hb _
    refine ⟨?_, ?_, ?_⟩
    · show H.u b ((ι s) ^ 2) ≤ _
      rw [← map_pow]; exact aux_le_lem_4761 H b hb _
    · show H.u b ((z - ι a) * 1 ^ 2) ≤ _
      rw [one_pow, mul_one]; exact (H.u b).map_sub_le (aux_le_lem_7903 H b hb) (aux_le_lem_4761 H b hb a)
    · show H.u b 0 ≤ _
      rw [map_zero]; exact zero_le

lemma aux_lem_19176 (a r : K) (hz : z - ι r ≠ 0) : aux_sym_8606 H a {r} (z - ι r)⁻¹ := by
  have := aux_lem_25030 H a {r} _ _ (aux_lem_21967 H a ∅ {r} (Set.empty_subset _) _ (aux_lem_2938 H a r))
    (aux_sym_10095 H a {r} (z - ι r)⁻¹ (fun b hb h_step_42392 => by
      rw [map_inv₀, aux_eq_lem_3407 H b hb r (fun h => h_step_42392 (by rw [h]; rfl)), inv_one]))
  rwa [sq, ← mul_assoc, mul_inv_cancel₀ hz, one_mul] at this

lemma prod_lem_71 (a : K) (aux_sym_8494 : Set K) (m : Multiset F) (hm : ∀ y ∈ m, aux_sym_8606 H a aux_sym_8494 y) :
    aux_sym_8606 H a aux_sym_8494 m.prod :=
  Multiset.prod_induction _ m (fun y y' h h' => aux_lem_25030 H a aux_sym_8494 y y' h h') (aux_lem_24824 H a aux_sym_8494) hm

lemma aeval_lem_56 (P : Polynomial K) : Polynomial.aeval z P =
    ι P.leadingCoeff * (P.roots.map (fun r => z - ι r)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

lemma aux_lem_13569 (a : K) (P : Polynomial K) : aux_sym_8606 H a ∅ (Polynomial.aeval z P) := by
  rw [aeval_lem_56]
  refine aux_lem_25030 H a ∅ _ _ (aux_lem_28707 H a _) (prod_lem_71 H a ∅ _ fun y hy => ?_)
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hy
  exact aux_lem_2938 H a r

lemma poly_aeval_mem_lem_6 (a : K) (Q : Polynomial K) (hz : ∀ r, z - ι r ≠ 0) :
    aux_sym_8606 H a {r | r ∈ Q.roots} (Polynomial.aeval z Q)⁻¹ := by
  rw [aeval_lem_56, mul_inv, ← map_inv₀, ← Multiset.prod_map_inv]
  refine aux_lem_25030 H a _ _ _ (aux_lem_21967 H a ∅ _ (Set.empty_subset _) _ (aux_lem_28707 H a _))
    (prod_lem_71 H a _ _ fun y hy => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  exact aux_lem_21967 H a {r} _ (by simpa using hr) _ (aux_lem_19176 H a r (hz r))

section
variable {w : Valuation F Γ}

lemma aux_lt_lem_857 {a b a' b' : F} (ha : w a ≤ 1) (hb' : w b' ≤ 1) (h1 : w (a - a') < 1)
    (h2 : w (b - b') < 1) : w (a * b - a' * b') < 1 := by
  have : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
  rw [this]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_left ha _) (by rw [one_mul]; exact h2)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_left hb' _) (by rw [one_mul]; exact h1)

lemma aux_lem_15202 {a b : F} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) < 1) (n : ℕ) :
    w (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self, map_zero]; exact zero_lt_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact aux_lt_lem_857 (by rw [map_pow]; exact pow_le_one' ha n) hb ih h

lemma prod_lt_lem_7 (X Y : Fin 3 → F) (hX : ∀ i, w (X i) ≤ 1) (hY : ∀ i, w (Y i) ≤ 1)
    (h : ∀ i, w (X i - Y i) < 1) (e : Fin 3 → ℕ) :
    w (∏ i, X i ^ e i - ∏ i, Y i ^ e i) < 1 := by
  simp only [Fin.prod_univ_three]
  have p1 : ∀ i, w (X i ^ e i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hX i) _
  have p2 : ∀ i, w (Y i ^ e i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hY i) _
  have d : ∀ i, w (X i ^ e i - Y i ^ e i) < 1 := fun i => aux_lem_15202 (hX i) (hY i) (h i) _
  refine aux_lt_lem_857 (by rw [map_mul]; exact mul_le_one' (p1 0) (p1 1)) (p2 2) ?_ (d 2)
  exact aux_lt_lem_857 (p1 0) (p2 1) (d 0) (d 1)

lemma aux_lem_26996 {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (X : Fin 3 → F) (y : Fin 3 → K) (hX : ∀ i, w (X i) ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : ∀ i, w (X i - ι (y i)) < 1) (hw : ∀ s : K, ‖s‖ ≤ 1 → w (ι s) ≤ 1) :
    w (∑ j ∈ s, ι (cf j) * ∏ i, X i ^ e j i - ι (∑ j ∈ s, cf j * ∏ i, y i ^ e j i)) < 1 := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply w.map_sum_lt' zero_lt_one
  intro j _
  rw [map_mul, map_prod, ← mul_sub, map_mul]
  simp only [map_pow]
  refine lt_of_le_of_lt (mul_le_mul_left (hw _ (hc j)) _) ?_
  rw [one_mul]
  exact prod_lt_lem_7 X (fun i => ι (y i)) hX (fun i => hw _ (hy i)) h (e j)

lemma aux_lem_6541 {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (X : Fin 3 → F) (hX : ∀ i, w (X i) ≤ 1) (hw : ∀ s : K, ‖s‖ ≤ 1 → w (ι s) ≤ 1) :
    w (∑ j ∈ s, ι (cf j) * ∏ i, X i ^ e j i) ≤ 1 := by
  apply w.map_sum_le
  intro j _
  rw [map_mul, map_prod]
  exact mul_le_one' (hw _ (hc j)) (Finset.prod_le_one fun i _ => by
    rw [map_pow]; exact pow_le_one' (hX i) _)
end

lemma sum_of_finset_lem_11 {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (y : Fin 3 → K) (hy : ∀ i, ‖y i‖ < 1) (hs : ∀ j ∈ s, ‖cf j‖ < 1 ∨ e j ≠ 0) :
    ‖∑ j ∈ s, cf j * ∏ i, y i ^ e j i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | aux_sym_8036
  · simp
  obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty aux_sym_8036
    (fun j => cf j * ∏ i, y i ^ e j i)
  refine lt_of_le_of_lt hle ?_
  rw [norm_mul, norm_prod]
  simp only [norm_pow]
  have h_step_22516 : ∀ t : Finset (Fin 3), ∏ i ∈ t, ‖y i‖ ^ e j i ≤ 1 := fun t =>
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (norm_nonneg _) _)
      (fun i _ => pow_le_one₀ (norm_nonneg _) (hy i).le)
  have hnn : ∀ t : Finset (Fin 3), 0 ≤ ∏ i ∈ t, ‖y i‖ ^ e j i := fun t =>
    Finset.prod_nonneg (fun i _ => pow_nonneg (norm_nonneg _) _)
  rcases hs j hj with h | h
  · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (h_step_22516 _)
  · obtain ⟨i0, aux_sym_8999⟩ := Function.ne_iff.mp h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    refine mul_lt_one_of_nonneg_of_lt_one_right (hc j)
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hnn _)) ?_
    exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_lt_one₀ (norm_nonneg _) (hy i0) aux_sym_8999) (h_step_22516 _)

lemma aeval_sum_eq_lem (X : Fin 3 → F) (B : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval X B = ∑ d ∈ B.support, ι (B.coeff d) * ∏ i, X i ^ d i := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']

def aux_sym_9454 (a : K) (w : Valuation F Γ) : Prop :=
  (∃ ρ, aux_sym_7570 c a ρ ∧ w = H.v a ρ) ∨ (∃ b, AuxStruct101 c b ∧ w = H.u b)

lemma aux_lem_27958 (a : K) {w : Valuation F Γ} (hw : aux_sym_9454 H a w) (s : K) (hs : ‖s‖ ≤ 1) :
    w (ι s) ≤ 1 := by
  rcases hw with ⟨ρ, -, rfl⟩ | ⟨b, hb, rfl⟩
  · exact le_of_norm_lem_16 H a ρ s hs
  · exact aux_le_lem_4761 H b hb s

lemma eq_of_valuation_norm_lem (a : K) {w : Valuation F Γ} (hw : aux_sym_9454 H a w) (s : K) (hs : ‖s‖ = 1) :
    w (ι s) = 1 := by
  rcases hw with ⟨ρ, -, rfl⟩ | ⟨b, hb, rfl⟩
  · exact eq_of_norm_lem_17 H a ρ s hs
  · exact aux_eq_lem_9489 H b hb s (by rintro rfl; simp at hs)

lemma le_of_valuation_lem_149 (a : K) {w : Valuation F Γ} (hw : aux_sym_9454 H a w) : w 2 ≤ 1 := by
  have := aux_lem_27958 H a hw 2 norm_le_lem_76
  rwa [map_ofNat] at this

lemma norm_lt_lem_25 {a ρ : K} (hA : aux_sym_7570 c a ρ) : ‖a‖ < 1 := by
  rcases hA.1 with h | rfl
  · exact h.1
  · simp

lemma aux_lt_lem_136 (a ρ : K) (hA : aux_sym_7570 c a ρ) : H.v a ρ z < 1 := by
  have := (H.v a ρ).map_add_lt (show H.v a ρ (z - ι a) < 1 by
      rw [aux_eq_lem_2263 H a ρ hA]; exact lt_of_norm_lem H a ρ ρ hA.2.2.1)
    (lt_of_norm_lem H a ρ a (norm_lt_lem_25 hA))
  rwa [sub_add_cancel] at this

lemma aux_lt_lem_755 (a ρ : K) (hA : aux_sym_7570 c a ρ) : H.v a ρ (ι c / z) < 1 := by
  obtain ⟨l1, aux_sym_1247⟩ := aux_le_lem_5159 H a ρ 0 hA
  simp only [sub_zero, map_zero] at l1 aux_sym_1247
  have hc : H.v a ρ (ι c) < H.v a ρ z := by
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · have h3 := hA.2.2.2
      rw [max_eq_right h] at h3
      exact lt_of_lt_of_le (lt_of_norm_lem_2 H a ρ c ρ h3) aux_sym_1247
    · have h3 := hA.2.2.2
      rw [max_eq_left h] at h3
      exact lt_of_lt_of_le (lt_of_norm_lem_2 H a ρ c a h3) l1
  have hz : H.v a ρ z ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
  rw [map_div₀]
  apply lt_of_not_ge
  intro h1
  have := mul_le_mul_left h1 (H.v a ρ z)
  rw [one_mul, div_mul_cancel₀ _ hz] at this
  exact absurd hc (not_lt.mpr this)


lemma aux_lem_29511 (t : F) (w : Valuation F Γ) (x : aux_sym_1065 F) (m m' : Γ) (h : Le t w x m) (hm : m ≤ m') :
    Le t w x m' := ⟨h.1.trans hm, h.2.1.trans hm, h.2.2.trans hm⟩

def aux_sym_638 (s : K) : K := (IsAlgClosed.exists_pow_nat_eq s two_pos).choose

lemma aux_sym_9091 (s : K) : aux_sym_638 s ^ 2 = s := (IsAlgClosed.exists_pow_nat_eq s two_pos).choose_spec

lemma norm_le_lem_190 (s : K) (hs : ‖s‖ ≤ 1) : ‖aux_sym_638 s‖ ≤ 1 := by
  have : ‖aux_sym_638 s‖ ^ 2 ≤ 1 := by rw [← norm_pow, aux_sym_9091]; exact hs
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

def auxDef_7619 (a : K) (y : F) : Prop :=
  ∃ x : aux_sym_1065 F, val (z - ι a) x = y ∧ ∀ w, aux_sym_9454 H a w → Le (z - ι a) w x 1

lemma aux_lem_13180 (a : K) {y y' : F} (h : auxDef_7619 H a y) (h' : auxDef_7619 H a y') : auxDef_7619 H a (y * y') := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨x', h_step_48525, h2'⟩ := h'
  refine ⟨aux_decl_118 _ x x', by rw [aux_lem_585, h1, h_step_48525], fun w hw => ?_⟩
  rw [← one_mul (1 : Γ)]; exact aux_lem_563 _ (le_of_valuation_lem_149 H a hw) _ _ _ _ (h2 w hw) (h2' w hw)

lemma aux_lem_28863 (a : K) {y y' : F} (h : auxDef_7619 H a y) (h' : auxDef_7619 H a y') : auxDef_7619 H a (y + y') := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨x', h_step_48525, h2'⟩ := h'
  exact ⟨aux_decl_728 _ x x', by rw [aux_lem_530, h1, h_step_48525], fun w hw =>
    aux_lem_398 _ (le_of_valuation_lem_149 H a hw) _ _ _ (h2 w hw) (h2' w hw)⟩

lemma aux_lem_27026 (a : K) (h : F) (hh : ∀ w, aux_sym_9454 H a w → w h ≤ 1) : auxDef_7619 H a (h ^ 2) :=
  ⟨auxDef_9615 h, aux_eq_lem_5946 _ _, fun w hw => aux_lem_29511 _ _ _ _ _ (of_valuation_lem_16 _ _ _)
    (by rw [map_pow]; exact pow_le_one' (hh w hw) 2)⟩

lemma aux_lem_28875 (a : K) : auxDef_7619 H a 0 := by
  have := aux_lem_27026 H a 0 (fun w _ => by rw [map_zero]; exact zero_le)
  rwa [sq, mul_zero] at this

lemma aux_lem_20135 (a : K) : auxDef_7619 H a 1 := by
  have := aux_lem_27026 H a 1 (fun w _ => by rw [map_one])
  rwa [one_pow] at this

lemma of_norm_lem_3 (a s : K) (hs : ‖s‖ ≤ 1) : auxDef_7619 H a (ι s) := by
  have := aux_lem_27026 H a (ι (aux_sym_638 s)) (fun w hw => aux_lem_27958 H a hw _ (norm_le_lem_190 s hs))
  rwa [← map_pow, aux_sym_9091] at this

lemma sum_mem_of_finset_lem_54 (a : K) {J : Type} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, auxDef_7619 H a (f j)) :
    auxDef_7619 H a (∑ j ∈ s, f j) :=
  Finset.sum_induction f (auxDef_7619 H a) (fun _ _ => aux_lem_28863 H a) (aux_lem_28875 H a) h

lemma prod_mem_of_finset_lem_23 (a : K) {J : Type} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, auxDef_7619 H a (f j)) :
    auxDef_7619 H a (∏ j ∈ s, f j) :=
  Finset.prod_induction f (auxDef_7619 H a) (fun _ _ => aux_lem_13180 H a) (aux_lem_20135 H a) h

lemma aux_lem_20011 (a : K) {y : F} (h : auxDef_7619 H a y) (n : ℕ) : auxDef_7619 H a (y ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact aux_lem_20135 H a
  | succ n ih => rw [pow_succ]; exact aux_lem_13180 H a ih h

lemma aux_lem_31705 (a : K) {y : F} (h : auxDef_7619 H a y) (h1 : ∀ w, aux_sym_9454 H a w → w y = 1) : auxDef_7619 H a y⁻¹ := by
  by_cases hy : y = 0
  · rw [hy, inv_zero]; exact aux_lem_28875 H a
  have := aux_lem_13180 H a h (aux_lem_27026 H a y⁻¹ (fun w hw => by rw [map_inv₀, h1 w hw, inv_one]))
  rwa [sq, ← mul_assoc, mul_inv_cancel₀ hy, one_mul] at this

def aux_decl_281 (a : K) : aux_sym_1065 F := ⟨ι (aux_sym_638 a), 1, 0⟩

lemma aux_eq_lem_746 (a : K) : val (z - ι a) (aux_decl_281 a) = z := by
  simp only [val, aux_decl_281]; rw [← map_pow, aux_sym_9091]; ring

lemma le_of_valuation_lem_304 (a : K) {w : Valuation F Γ} (hw : aux_sym_9454 H a w) : w (z - ι a) ≤ 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [aux_eq_lem_2263 H a ρ hρ]; exact le_of_norm_lem_16 H a ρ ρ hρ.2.2.1.le
  · exact (H.u b).map_sub_le (aux_le_lem_7903 H b hb) (aux_le_lem_4761 H b hb a)

lemma of_norm_lem_31 (a : K) (ha : ‖a‖ ≤ 1) : auxDef_7619 H a z :=
  ⟨aux_decl_281 a, aux_eq_lem_746 a, fun w hw =>
    ⟨by rw [map_pow]; exact pow_le_one' (aux_lem_27958 H a hw _ (norm_le_lem_190 a ha)) 2,
    by simp only [aux_decl_281]; rw [one_pow, mul_one]; exact le_of_valuation_lem_304 H a hw, by simp [aux_decl_281]⟩⟩

lemma of_valuation_lem_7 (a : K) (hc : c ≠ 0) {w : Valuation F Γ} (hw : aux_sym_9454 H a w) :
    Le (z - ι a) w (aux_decl_281 a) (w z) := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨l1, aux_sym_1247⟩ := aux_le_lem_5159 H a ρ 0 hρ
    simp only [sub_zero, map_zero] at l1 aux_sym_1247
    refine ⟨by simp only [aux_decl_281]; rw [← map_pow, aux_sym_9091]; exact l1, ?_, by simp [aux_decl_281]⟩
    simp only [aux_decl_281]; rw [one_pow, mul_one, aux_eq_lem_2263 H a ρ hρ]; exact aux_sym_1247
  · have aux_sym_989 : b ≠ 0 := by
      rintro rfl; rcases hb.2 with h | h
      · exact hc h
      · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
    have aux_sym_10234 : H.u b z = 1 := by simpa using aux_eq_lem_3407 H b hb 0 aux_sym_989.symm
    rw [aux_sym_10234]
    refine ⟨by simp only [aux_decl_281]; rw [map_pow]; exact pow_le_one' (aux_le_lem_4761 H b hb _) 2, ?_, by simp [aux_decl_281]⟩
    simp only [aux_decl_281]; rw [one_pow, mul_one]; exact (H.u b).map_sub_le (aux_le_lem_7903 H b hb) (aux_le_lem_4761 H b hb a)

lemma le_of_valuation_lem_419 (a : K) {w : Valuation F Γ} (hw : aux_sym_9454 H a w) : w (ι c / z) ≤ 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · exact (aux_lt_lem_755 H a ρ hρ).le
  · by_cases hc : c = 0
    · have e0 : ι c / z = 0 := by rw [hc, map_zero, zero_div]
      rw [e0, map_zero]; exact zero_le
    have aux_sym_989 : b ≠ 0 := by
      rintro rfl; rcases hb.2 with h | h
      · exact hc h
      · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
    have aux_sym_10234 : H.u b z = 1 := by simpa using aux_eq_lem_3407 H b hb 0 aux_sym_989.symm
    rw [map_div₀, aux_sym_10234, div_one]; exact aux_le_lem_4761 H b hb c

lemma aux_lem_4733 (a : K) (hz : z ≠ 0) : auxDef_7619 H a (ι c / z) := by
  by_cases hc : c = 0
  · have e0 : ι c / z = 0 := by rw [hc, map_zero, zero_div]
    rw [e0]; exact aux_lem_28875 H a
  have e : ι c / z = z * (ι (aux_sym_638 c) / z) ^ 2 := by
    rw [div_pow, ← map_pow, aux_sym_9091]; field_simp
  refine ⟨aux_decl_118 _ (aux_decl_281 a) (auxDef_9615 (ι (aux_sym_638 c) / z)), by rw [aux_lem_585, aux_eq_lem_746, aux_eq_lem_5946, ← e], fun w hw => ?_⟩
  refine aux_lem_29511 _ _ _ _ _ (aux_lem_563 _ (le_of_valuation_lem_149 H a hw) _ _ _ _ (of_valuation_lem_7 H a hc hw) (of_valuation_lem_16 _ _ _)) ?_
  rw [← map_mul, ← e]; exact le_of_valuation_lem_419 H a hw

def e2 (m : Fin 3 →₀ ℕ) : Fin 3 → ℕ := ![m 0, m 1, 2 * (m 2 / 2)]

def mvpolyCoeffSumDef_27 (Ψ : MvPolynomial (Fin 3) K) (X : Fin 3 → F) : F :=
  ∑ m ∈ Ψ.support.filter (fun m => m 2 % 2 = 1), ι (Ψ.coeff m) * ∏ i, X i ^ e2 m i

def mvpolyCoeffSumDef_21 (Ψ : MvPolynomial (Fin 3) K) (y : Fin 3 → K) : K :=
  ∑ m ∈ Ψ.support.filter (fun m => m 2 % 2 = 1), Ψ.coeff m * ∏ i, y i ^ e2 m i


variable {η : F} (hf : H.AuxNs1035 η)
include hf

lemma norm_lt_of_valuation_lem (a : K) {w : Valuation F Γ} (hw : aux_sym_9454 H a w) : ∃ y : Fin 3 → K, (∀ i, ‖y i‖ < 1) ∧
    ∀ i, w (![z, ι c / z, η] i - ι (y i)) < 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · refine ⟨fun _ => 0, fun _ => by simp, fun i => ?_⟩
    fin_cases i
    · simpa using aux_lt_lem_136 H a ρ hρ
    · simpa using aux_lt_lem_755 H a ρ hρ
    · simpa using hf.small a ρ hρ
  · obtain ⟨s, hs, h_step_24146⟩ := hf.value b hb
    by_cases hc : c = 0
    · refine ⟨![b, 0, s], fun i => ?_, fun i => ?_⟩
      · fin_cases i
        · simpa using hb.1
        · simp
        · simpa using hs
      · fin_cases i
        · simpa using aux_lt_lem_396 H b hb
        · simp [hc]
        · simpa using h_step_24146
    have hcb : ‖c‖ < ‖b‖ := hb.2.resolve_left hc
    have aux_sym_989 : b ≠ 0 := by rintro rfl; simp at hcb; exact absurd hcb (not_lt.mpr (norm_nonneg c))
    have aux_sym_10234 : H.u b z = 1 := by simpa using aux_eq_lem_3407 H b hb 0 aux_sym_989.symm
    have h_step_18726 : z ≠ 0 := by
      intro h
      have h2 : H.u b z = 0 := (Valuation.zero_iff _).mpr h
      rw [aux_sym_10234] at h2; exact one_ne_zero h2
    refine ⟨![b, c / b, s], fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · simpa using hb.1
      · show ‖c / b‖ < 1
        rw [norm_div, div_lt_one (norm_pos_iff.mpr aux_sym_989)]; exact hcb
      · simpa using hs
    · fin_cases i
      · simpa using aux_lt_lem_396 H b hb
      · show H.u b (ι c / z - ι (c / b)) < 1
        have e : ι c / z - ι (c / b) = -(ι (c / b)) * (z - ι b) / z := by
          have : (ι b) ≠ 0 := (map_ne_zero _).mpr aux_sym_989
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, Valuation.map_neg, aux_sym_10234, div_one,
          aux_eq_lem_9489 H b hb _ (div_ne_zero hc aux_sym_989), one_mul]
        exact aux_lt_lem_396 H b hb
      · simpa using h_step_24146

lemma le_of_valuation_lem_195 (a : K) {w : Valuation F Γ} (hw : aux_sym_9454 H a w) (i : Fin 3) :
    w (![z, ι c / z, η] i) ≤ 1 := by
  obtain ⟨y, hy, h⟩ := norm_lt_of_valuation_lem H hf a hw
  have := w.map_add_le (h i).le (aux_lem_27958 H a hw (y i) (hy i).le)
  rwa [sub_add_cancel] at this


lemma mvpoly_aeval_le_of_valuation_lem_20 (a : K) {w : Valuation F Γ} (hw : aux_sym_9454 H a w) (B : MvPolynomial (Fin 3) K)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : w (MvPolynomial.aeval ![z, ι c / z, η] B) ≤ 1 := by
  rw [aeval_sum_eq_lem]
  exact aux_lem_6541 B.support (fun d => B.coeff d) hB (fun d => ⇑d) _ (le_of_valuation_lem_195 H hf a hw)
    (aux_lem_27958 H a hw)

lemma mvpoly_aeval_eq_of_valuation_lem_2 (a : K) {w : Valuation F Γ} (hw : aux_sym_9454 H a w) (B : MvPolynomial (Fin 3) K)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (h0 : ‖B.coeff 0‖ = 1) :
    w (MvPolynomial.aeval ![z, ι c / z, η] B) = 1 := by
  obtain ⟨y, hy, hres⟩ := norm_lt_of_valuation_lem H hf a hw
  have hd := aux_lem_26996 B.support (fun d => B.coeff d) hB (fun d => ⇑d) _ y (le_of_valuation_lem_195 H hf a hw)
    (fun i => (hy i).le) hres (aux_lem_27958 H a hw)
  set S := ∑ d ∈ B.support, B.coeff d * ∏ i, y i ^ d i with hS
  have h_step_20301 : (0 : Fin 3 →₀ ℕ) ∈ B.support := MvPolynomial.mem_support_iff.mpr (by
    intro h; rw [h, norm_zero] at h0; exact zero_ne_one h0)
  have hn : ‖S‖ = 1 := by
    rw [hS, Finset.sum_eq_add_sum_sdiff_singleton_of_mem h_step_20301]
    have hr := sum_of_finset_lem_11 (B.support \ {0}) (fun d => B.coeff d) hB (fun d => ⇑d) y hy (fun d hd => by
      right; rw [Ne, Finsupp.coe_eq_zero]
      exact (Finset.mem_sdiff.mp hd).2 ∘ Finset.mem_singleton.mpr)
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h0]; exact hr.ne'), h0]
    exact max_eq_left hr.le
  rw [← aeval_sum_eq_lem] at hd
  have := (w).map_add_eq_of_lt_right (x := MvPolynomial.aeval ![z, ι c / z, η] B - ι S)
    (y := ι S) (by rw [eq_of_valuation_norm_lem H a hw S hn]; exact hd)
  rwa [sub_add_cancel, eq_of_valuation_norm_lem H a hw S hn] at this

omit hf in
lemma prod_eq_lem_145 (e : Fin 3 → ℕ) :
    ∏ i, ![z, ι c / z, η] i ^ e i = z ^ e 0 * (ι c / z) ^ e 1 * η ^ e 2 := by
  simp [Fin.prod_univ_three]

omit hf in
lemma mvpoly_coeff_eq_lem_14 (Φ : MvPolynomial (Fin 3) K) : MvPolynomial.aeval ![z, ι c / z, η] Φ =
    (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
      ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) +
    η * ∑ m ∈ Φ.support.filter (fun m => m 2 % 2 = 1),
      ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i := by
  rw [aeval_sum_eq_lem, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 2 % 2 = 1),
    add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ : ∃ k, m 2 = 2 * k := ⟨m 2 / 2, by omega⟩
    rw [prod_eq_lem_145, prod_eq_lem_145]
    simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hk, Nat.mul_div_cancel_left k two_pos]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ : ∃ k, m 2 = 2 * k + 1 := ⟨m 2 / 2, by omega⟩
    have aux_sym_969 : (2 * k + 1) / 2 = k := by omega
    rw [prod_eq_lem_145, prod_eq_lem_145]
    simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hk, aux_sym_969]
    ring

omit hf in
lemma aux_exists_lem_146 (a : K) (ha : AuxStruct101 c a ∨ a = 0) (hc1 : ‖c‖ < 1) : ∃ ρ, aux_sym_7570 c a ρ := by
  by_cases hc : c = 0
  · obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
    exact ⟨x, ha, norm_pos_iff.mp hx0, hx1, by rw [hc, norm_zero]; exact lt_max_of_lt_right hx0⟩
  have hr0 : aux_sym_638 c ≠ 0 := by intro h; apply hc; rw [← aux_sym_9091 c, h]; ring
  have hn : ‖aux_sym_638 c‖ ^ 2 = ‖c‖ := by rw [← norm_pow, aux_sym_9091]
  have hpos : 0 < ‖aux_sym_638 c‖ := norm_pos_iff.mpr hr0
  have hlt : ‖aux_sym_638 c‖ < 1 := by
    by_contra h; nlinarith [not_lt.mp h]
  refine ⟨aux_sym_638 c, ha, hr0, hlt, lt_max_of_lt_right ?_⟩
  rw [← hn]; nlinarith

variable {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (he : AuxNs454 z c η Φ)
include he

lemma coeff_prod_of_norm_lem (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (m : Fin 3 →₀ ℕ) :
    auxDef_7619 H a (ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) := by
  rw [prod_eq_lem_145]
  simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  rw [pow_mul']
  refine aux_lem_13180 H a (of_norm_lem_3 H a _ (he.int m)) (aux_lem_13180 H a (aux_lem_13180 H a
    (aux_lem_20011 H a (of_norm_lem_31 H a ha) _) (aux_lem_20011 H a (aux_lem_4733 H a hz) _)) (aux_lem_27026 H a _ fun w hw => ?_))
  rw [map_pow]; exact pow_le_one' (by simpa using le_of_valuation_lem_195 H hf a hw 2) _

lemma eq_of_valuation_lem_193 (a : K) {w : Valuation F Γ} (hw : aux_sym_9454 H a w) :
    w ((1 : F) - mvpolyCoeffSumDef_27 (p := p) (F := F) Φ (![z, ι c / z, η] : Fin 3 → F)) = 1 := by
  obtain ⟨y, hy, hres⟩ := norm_lt_of_valuation_lem H hf a hw
  have aux_sym_6653 := aux_lem_26996 (p := p) (Φ.support.filter (fun m => m 2 % 2 = 1)) (fun m => Φ.coeff m)
    he.int e2 _ y (le_of_valuation_lem_195 H hf a hw) (fun i => (hy i).le) hres (aux_lem_27958 H a hw)
  have hd : w (mvpolyCoeffSumDef_27 (p := p) (F := F) Φ ![z, ι c / z, η] - ι (mvpolyCoeffSumDef_21 (p := p) Φ y)) < 1 := aux_sym_6653
  have hS1 : ‖mvpolyCoeffSumDef_21 (p := p) Φ y‖ < 1 := sum_of_finset_lem_11 _ (fun m => Φ.coeff m) he.int e2 y hy (fun m hm => by
    by_cases he0 : e2 m = 0
    · left
      have h2 := (Finset.mem_filter.mp hm).2
      have c0 := congrFun he0 0
      have c1 := congrFun he0 1
      have c2 := congrFun he0 2
      simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] at c0 c1 c2
      have hm1 : m = Finsupp.single 2 1 := by
        ext i; fin_cases i <;> simp <;> omega
      rw [hm1]; exact he.one
    · exact Or.inr he0)
  have h_step_46688 : ‖1 - mvpolyCoeffSumDef_21 (p := p) Φ y‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by
      rw [norm_one, norm_neg]; exact hS1.ne'), norm_one, norm_neg]
    exact max_eq_left hS1.le
  have e : (1 : F) - mvpolyCoeffSumDef_27 (p := p) (F := F) Φ ![z, ι c / z, η] =
      ι (1 - mvpolyCoeffSumDef_21 (p := p) Φ y) +
        -(mvpolyCoeffSumDef_27 (p := p) (F := F) Φ ![z, ι c / z, η] - ι (mvpolyCoeffSumDef_21 (p := p) Φ y)) := by
    rw [map_sub, map_one]; ring
  rw [e, w.map_add_eq_of_lt_left, eq_of_valuation_norm_lem H a hw _ h_step_46688]
  rw [Valuation.map_neg, eq_of_valuation_norm_lem H a hw _ h_step_46688]; exact hd

lemma of_norm_lem_23 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, aux_sym_9454 H a w) : auxDef_7619 H a η := by
  have hsplit : MvPolynomial.aeval ![z, ι c / z, η] Φ =
      (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
        ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) +
      η * mvpolyCoeffSumDef_27 (p := p) (F := F) Φ ![z, ι c / z, η] := mvpoly_coeff_eq_lem_14 Φ
  have h1 : ∀ w, aux_sym_9454 H a w → w (1 - mvpolyCoeffSumDef_27 (p := p) (F := F) Φ ![z, ι c / z, η]) = 1 :=
    fun w hw => eq_of_valuation_lem_193 H hf he a hw
  have aux_sym_8036 : (1 : F) - mvpolyCoeffSumDef_27 (p := p) (F := F) Φ ![z, ι c / z, η] ≠ 0 := by
    obtain ⟨w, hw⟩ := hex
    intro h0; have := h1 w hw; rw [h0, map_zero] at this; exact zero_ne_one this
  have hodd : auxDef_7619 H a (mvpolyCoeffSumDef_27 (p := p) (F := F) Φ ![z, ι c / z, η]) :=
    sum_mem_of_finset_lem_54 H a _ _ fun m _ => coeff_prod_of_norm_lem H hf he a ha hz m
  have heq : η = (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
        ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) *
      (1 - mvpolyCoeffSumDef_27 (p := p) (F := F) Φ ![z, ι c / z, η])⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ aux_sym_8036]
    linear_combination he.root.trans hsplit
  rw [heq]
  refine aux_lem_13180 H a (sum_mem_of_finset_lem_54 H a _ _ fun m _ => coeff_prod_of_norm_lem H hf he a ha hz m) (aux_lem_31705 H a ?_ h1)
  have e : (1 : F) - mvpolyCoeffSumDef_27 (p := p) (F := F) Φ ![z, ι c / z, η] =
      1 + ι (-1) * mvpolyCoeffSumDef_27 (p := p) (F := F) Φ ![z, ι c / z, η] := by
    rw [map_neg, map_one]; ring
  rw [e]
  exact aux_lem_28863 H a (aux_lem_20135 H a) (aux_lem_13180 H a (of_norm_lem_3 H a _ (by simp)) hodd)

lemma of_norm_lem_52 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, aux_sym_9454 H a w) (i : Fin 3) :
    auxDef_7619 H a (![z, ι c / z, η] i) := by
  fin_cases i
  · exact of_norm_lem_31 H a ha
  · exact aux_lem_4733 H a hz
  · exact of_norm_lem_23 H hf he a ha hz hex

lemma mvpoly_aeval_of_norm_lem (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, aux_sym_9454 H a w)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    auxDef_7619 H a (MvPolynomial.aeval ![z, ι c / z, η] A) := by
  rw [aeval_sum_eq_lem]
  exact sum_mem_of_finset_lem_54 H a _ _ fun d _ => aux_lem_13180 H a (of_norm_lem_3 H a _ (hA d))
    (prod_mem_of_finset_lem_23 H a _ _ fun i _ => aux_lem_20011 H a (of_norm_lem_52 H hf he a ha hz hex i) _)

lemma le_of_norm_lem_18 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, aux_sym_9454 H a w) (g : F)
    (hg : g ∈ aux_decl_367 z c η) : auxDef_7619 H a g ∧ ∀ w, aux_sym_9454 H a w → w g ≤ 1 := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hg
  constructor
  · rw [div_eq_mul_inv]
    exact aux_lem_13180 H a (mvpoly_aeval_of_norm_lem H hf he a ha hz hex A hA) (aux_lem_31705 H a
      (mvpoly_aeval_of_norm_lem H hf he a ha hz hex B hB) (fun w hw => mvpoly_aeval_eq_of_valuation_lem_2 H hf a hw B hB hB0))
  · intro w hw
    rw [map_div₀, mvpoly_aeval_eq_of_valuation_lem_2 H hf a hw B hB hB0, div_one]
    exact mvpoly_aeval_le_of_valuation_lem_20 H hf a hw A hA

lemma aux_eq_lem_12255 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, aux_sym_9454 H a w) (g : F)
    (hg : g ∈ aux_decl_367 z c η) (hg' : g⁻¹ ∈ aux_decl_367 z c η) (hg0 : g ≠ 0) : ∀ w, aux_sym_9454 H a w → w g = 1 := by
  intro w hw
  have a1 := (le_of_norm_lem_18 H hf he a ha hz hex g hg).2 w hw
  have a2 := (le_of_norm_lem_18 H hf he a ha hz hex g⁻¹ hg').2 w hw
  rw [map_inv₀] at a2
  have hw0 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  apply le_antisymm a1
  by_contra hlt
  have := mul_lt_one_of_lt_of_le (not_le.mp hlt) a2
  rw [mul_inv_cancel₀ hw0] at this
  exact lt_irrefl _ this

lemma of_norm_lem_12 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, aux_sym_9454 H a w) (g : F)
    (hg : g ∈ aux_decl_367 z c η) (hg' : g⁻¹ ∈ aux_decl_367 z c η) (hg0 : g ≠ 0) : aux_sym_8606 H a ∅ g := by
  obtain ⟨x, hx1, hx2⟩ := (le_of_norm_lem_18 H hf he a ha hz hex g hg).1
  have h1 := aux_eq_lem_12255 H hf he a ha hz hex g hg hg' hg0
  refine ⟨x, hx1, fun ρ hρ => ?_, fun aux_sym_7472 => ?_, fun b hb _ => hx2 _ (Or.inr ⟨b, hb, rfl⟩)⟩
  · have hw : aux_sym_9454 H a (H.v a ρ) := Or.inl ⟨ρ, hρ, rfl⟩
    rw [h1 _ hw]; exact hx2 _ hw
  · have hw : aux_sym_9454 H a (H.u a) := Or.inr ⟨a, aux_sym_7472, rfl⟩
    rw [h1 _ hw]; exact hx2 _ hw

omit hf he in
lemma poly_aeval_eq_lem_32 (b : K) (hb : AuxStruct101 c b) (P : Polynomial K) (hP : P ≠ 0) (h_step_29513 : b ∉ P.roots) :
    H.u b (Polynomial.aeval z P) = 1 := by
  rw [aeval_lem_56, map_mul, aux_eq_lem_9489 H b hb _ (Polynomial.leadingCoeff_ne_zero.mpr hP), one_mul,
    map_multiset_prod, Multiset.map_map]
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact aux_eq_lem_3407 H b hb r (fun h => h_step_29513 (h ▸ hr))

omit hf he in
lemma poly_aeval_lt_lem_2 (b : K) (hb : AuxStruct101 c b) (Q : Polynomial K) (h_step_53993 : b ∈ Q.roots) :
    H.u b (Polynomial.aeval z Q) < 1 := by
  rw [aeval_lem_56]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h_step_53993
  rw [hs, Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul]
  have h2 : H.u b (s.map fun r => z - ι r).prod ≤ 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_induction (· ≤ 1) _ (fun x y hx hy => mul_le_one' hx hy) le_rfl ?_
    intro x hx
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
    show H.u b (z - ι r) ≤ 1
    exact (H.u b).map_sub_le (aux_le_lem_7903 H b hb) (aux_le_lem_4761 H b hb r)
  exact lt_of_le_of_lt (mul_le_mul' (aux_le_lem_4761 H b hb _) (mul_le_mul' le_rfl h2))
    (by rw [one_mul, mul_one]; exact aux_lt_lem_396 H b hb)

end

lemma aux_sym_8590 : AuxNs3808 := by
  intro p _ F _ _ D _ z c η Φ H he hf h_step_8756 a ha
  have hz : ∀ r : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F r ≠ 0 := by
    intro r h; apply he.free; rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap r
  have h_step_18726 : z ≠ 0 := by simpa using hz 0
  have hex : ∃ w, aux_sym_9454 H a w := by
    obtain ⟨ρ, hρ⟩ := aux_exists_lem_146 a ha H.thin
    exact ⟨_, Or.inl ⟨ρ, hρ, rfl⟩⟩
  have aux_sym_4153 : ‖a‖ ≤ 1 := by
    rcases ha with h | rfl
    · exact h.1.le
    · simp
  have hpz : ∀ P : Polynomial (PadicAlgCl p), P ≠ 0 → Polynomial.aeval z P ≠ 0 :=
    fun P hP h => he.free ⟨P, hP, h⟩
  have key : ∀ g : F, ∃ x : aux_sym_1065 F, val (z - algebraMap _ F a) x = g ∧
      (∀ ρ, aux_sym_7570 c a ρ → Le (z - algebraMap _ F a) (H.v a ρ) x (H.v a ρ g)) ∧
      (AuxStruct101 c a → Le (z - algebraMap _ F a) (H.u a) x (H.u a g)) ∧
      ∀ b, AuxStruct101 c b → H.u b g ≤ 1 → Le (z - algebraMap _ F a) (H.u b) x 1 := by
    intro g
    by_cases hg : g = 0
    · have e : ∀ w : Valuation F Γ, Le (z - algebraMap _ F a) w (auxDef_9615 0) (w g) := fun w => by
        have := of_valuation_lem_16 (z - algebraMap _ F a) w 0
        rw [sq, mul_zero] at this; rw [hg]; exact this
      refine ⟨auxDef_9615 0, by rw [aux_eq_lem_5946, hg]; ring, fun ρ _ => e _, fun _ => e _, fun b _ hgb => ?_⟩
      exact aux_lem_29511 _ _ _ _ _ (e _) hgb
    obtain ⟨P, Q, hcop, hP, hQ, hw0, h_step_27701⟩ := h_step_8756 g hg
    have hP' := hpz P hP
    have hQ' := hpz Q hQ
    set aux_sym_6643 := g * Polynomial.aeval z Q / Polynomial.aeval z P with h_step_42164
    have h_step_34961 : aux_sym_6643 ≠ 0 := div_ne_zero (mul_ne_zero hg hQ') hP'
    have h_step_32384 : aux_sym_6643⁻¹ ∈ aux_decl_367 z c η := by rw [h_step_42164, inv_div]; exact h_step_27701
    have h_step_41195 : g = Polynomial.aeval z P * (Polynomial.aeval z Q)⁻¹ * aux_sym_6643 := by
      rw [h_step_42164]; field_simp
    have h_step_52168 := aux_lem_25030 H a _ _ _ (aux_lem_25030 H a _ _ _
      (aux_lem_21967 H a ∅ _ (Set.empty_subset _) _ (aux_lem_13569 H a P)) (poly_aeval_mem_lem_6 H a Q hz))
      (aux_lem_21967 H a ∅ _ (Set.empty_subset _) _ (of_norm_lem_12 H hf he a aux_sym_4153 h_step_18726 hex aux_sym_6643 hw0 h_step_32384 h_step_34961))
    rw [← h_step_41195] at h_step_52168
    obtain ⟨x, hx1, hx2, hx3, h_step_28230⟩ := h_step_52168
    refine ⟨x, hx1, hx2, hx3, fun b hb hgb => h_step_28230 b hb fun h_step_53993 => ?_⟩
    have h_step_9004 : b ∈ Q.roots := h_step_53993
    have h_step_29513 : b ∉ P.roots := by
      intro h_step_29513
      obtain ⟨u, v, huv⟩ := hcop
      have := congrArg (Polynomial.eval b) huv
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        (Polynomial.mem_roots hP).mp h_step_29513, (Polynomial.mem_roots hQ).mp h_step_9004, Polynomial.eval_one]
        at this
      simp at this
    have h1 := poly_aeval_eq_lem_32 H b hb P hP h_step_29513
    have h2 := poly_aeval_lt_lem_2 H b hb Q h_step_9004
    have h3 := aux_eq_lem_12255 H hf he a aux_sym_4153 h_step_18726 hex aux_sym_6643 hw0 h_step_32384 h_step_34961 (H.u b) (Or.inr ⟨b, hb, rfl⟩)
    have e : g * Polynomial.aeval z Q = Polynomial.aeval z P * aux_sym_6643 := by
      rw [h_step_42164]; field_simp
    have := congrArg (H.u b) e
    rw [map_mul, map_mul, h1, h3, one_mul] at this
    have h4 := mul_le_mul' hgb (le_refl (H.u b (Polynomial.aeval z Q)))
    rw [this, one_mul] at h4
    exact absurd (lt_of_le_of_lt h4 h2) (lt_irrefl _)
  choose X hX using key
  refine ⟨fun g => (X g).A, fun g => (X g).B, fun g => (X g).C, fun g => (hX g).1.symm,
    fun ρ hρ g => (hX g).2.1 ρ hρ, fun aux_sym_7472 g => (hX g).2.2.1 aux_sym_7472, fun b g hb hgb => ?_⟩
  obtain ⟨l1, aux_sym_1247, aux_sym_2187⟩ := (hX g).2.2.2 b hb hgb
  refine ⟨(pow_le_one_iff two_ne_zero).mp (by rwa [map_pow] at l1), ?_, aux_sym_2187⟩
  by_cases hab : a = b
  · subst hab; exact aux_le_lem_9162 H a hb _ aux_sym_1247
  · rw [map_mul, aux_eq_lem_3407 H b hb a hab, one_mul, map_pow] at aux_sym_1247
    exact (pow_le_one_iff two_ne_zero).mp aux_sym_1247


end AuxNs1973

theorem AuxNs1973 : AuxNs3808 := by
  exact AuxNs1973.aux_sym_8590

end aux_sym_5167.aux_sym_6426
