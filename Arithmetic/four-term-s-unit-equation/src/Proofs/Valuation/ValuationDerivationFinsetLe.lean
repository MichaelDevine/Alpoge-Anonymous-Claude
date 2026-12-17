import Proofs.Valuation.ValuationDerivationAlgHomEq6
import Proofs.General.AlgHom22

noncomputable section
namespace aux_sym_5167.AuxNs1603.AuxNs567
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426 Equiv

macro "mon" : tactic => `(tactic| (apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; module))

theorem aux_sym_9569 {a b : Γ} (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := pow_le_pow_left₀ zero_le' h n

theorem drop {a b c : Γ} (e : c = a * b) (h : b ≤ 1) : c ≤ a := e ▸ mul_le_of_le_one_right' h

theorem aux_le_lem_2026 {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 h

theorem aux_lem_114 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := le_of_mul_le_mul_right h (zero_lt_iff.2 hc)

theorem low {a t τ Θ μ : Γ} (ha : a ≤ 1) (hτ : τ ≤ 1) (h1 : Θ ≤ 1) (h2 : Θ ≤ μ)
    (h : a * t ^ 7 ≤ max (τ ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7)) {n : ℕ} (hn : n ≤ 7) : a * t ^ n ≤ 1 := by
  rcases le_total t 1 with z | z
  · exact mul_le_one' ha (pow_le_one₀ zero_le' z)
  refine (mul_le_mul' le_rfl (pow_le_pow_right₀ z hn)).trans (h.trans (max_le (div_le_one_of_le₀ ?_ zero_le')
    (pow_le_one₀ zero_le' h1)))
  exact (drop (mul_comm _ _) (pow_le_one₀ zero_le' hτ)).trans ((drop (pow_succ Θ 3) h1).trans (aux_sym_9569 h2 3))

theorem aux_decl_137 {τ Θ μ L y l : Γ} (h0 : Θ ≠ 0) (h1 : Θ ≤ 1) (h2 : Θ ≤ μ) (hl : l ≤ L)
    (h : μ ^ 2 * y ^ 7 ≤ τ ^ 7 * Θ ^ 4 * L ^ 7) : μ ^ 2 * (τ * l * y ^ 2) ^ 4 ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 := by
  have q : Θ ^ 2 ≤ 1 := pow_le_one₀ zero_le' h1
  have hy : y ≤ τ * L := aux_le_lem_2026 (aux_lem_114 (pow_ne_zero 2 h0) (((mul_le_mul' le_rfl (aux_sym_9569 h2 2)).trans_eq
    (mul_comm _ _)).trans (h.trans (drop (by mon) q))))
  calc μ ^ 2 * (τ * l * y ^ 2) ^ 4 = τ ^ 4 * l ^ 4 * (μ ^ 2 * y ^ 7) * y := by mon
    _ ≤ τ ^ 4 * L ^ 4 * (τ ^ 7 * Θ ^ 4 * L ^ 7) * (τ * L) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (aux_sym_9569 hl 4)) h) hy
    _ ≤ _ := drop (by mon) q

theorem aux_decl_48 {a τ Θ L k z : Γ} (hk : k ≤ L) (h : a * z ^ 4 ≤ L ^ 4) :
    a * Θ ^ 2 * (τ * L * k * z) ^ 4 ≤ τ ^ 4 * Θ ^ 2 * L ^ 12 :=
  calc a * Θ ^ 2 * (τ * L * k * z) ^ 4 = τ ^ 4 * Θ ^ 2 * L ^ 4 * k ^ 4 * (a * z ^ 4) := by mon
    _ ≤ τ ^ 4 * Θ ^ 2 * L ^ 4 * L ^ 4 * L ^ 4 := mul_le_mul' (mul_le_mul' le_rfl (aux_sym_9569 hk 4)) h
    _ = _ := by mon

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
  (b : Fin 4 → F) (κ : F)
def aux_sym_9003 : F := aux_sym_165 D (b 0 / b 1)
def aux_sym_1100 (c : F) : F :=
  lam D b ^ 2 * aux_sym_9003 D b + (lam D b * D (aux_sym_9003 D b) - aux_sym_9003 D b * D (lam D b)) + c * lam D b * aux_sym_9003 D b ^ 2
def wt : F := b 0 / b 1 * ((b 1 / b 3) ^ 2 / (b 2 / b 3) ^ 3)
def aux_sym_5656 : F := 6 / 7 * lam D b * (aux_sym_9003 D b + κ) ^ 2
def aux_sym_3475 : F := wt b * aux_sym_1100 D b 1 ^ 4
def AuxNs30 : F := wt b * (aux_sym_1100 D b 1 - aux_sym_5656 D b κ) ^ 4
def aux_sym_2679 : F := lam D b * aux_sym_9003 D b ^ 2 / 56
def aux_sym_3150 : F := b 0 / b 3 * (b 1 / b 3) / (b 2 / b 3) * (aux_sym_9003 D b + κ) ^ 7
def aux_sym_4070 : List F :=
  [κ, lam D b, (aux_sym_9003 D b + κ) ^ 7, aux_sym_3150 D b κ, AuxNs30 D b κ, aux_sym_2679 D b / (aux_sym_1100 D b 1 - aux_sym_5656 D b κ - aux_sym_2679 D b)]
def aux_sym_9982 (m : Fin 4) : Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3], ![2, 3, 0, 1], ![3, 2, 0, 1]] m
def aux_sym_78 (m : Fin 4) : Fin 4 → F := fun j => b (aux_sym_9982 m j)
def aux_sym_178 (m : Fin 4) : F := ![κ, -κ, -κ, κ] m
def aux_decl_179 (x y z : F) : F := x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
  z * (D x * D (D y) - D y * D (D x))
def aux_sym_10149 : Prop := w (b 0) < w (b 3) ∧ w (b 1) < w (b 3)
structure aux_sym_1601 (N : Γ) : Prop where
  le : ∀ i, w (b i) ≤ N
  t0 : w (b 0) = N ↔ w (b 1) = N
  t2 : w (b 2) = N ↔ w (b 3) = N
  ex : w (b 1) = N ∨ w (b 3) = N

theorem aux_eq_lem_1636 : ∀ m i, ∃ j, aux_sym_9982 m j = i := by decide

theorem aux_le_lem_8308 (a x y : F) (n : ℕ) : w (a * (x + y) ^ n) ≤ max (w (a * x ^ n)) (w (a * y ^ n)) := by
  simp only [map_mul, map_pow]
  exact (le_max_iff.1 (w.map_add x y)).elim (fun h => le_max_of_le_left (mul_le_mul' le_rfl (aux_sym_9569 h n)))
    fun h => le_max_of_le_right (mul_le_mul' le_rfl (aux_sym_9569 h n))

variable {D w b κ}
theorem aux_sym_10012 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  rw [aux_sym_165, aux_sym_165, aux_sym_165, D.leibniz_div]; simp only [smul_eq_mul]; field_simp

theorem aux_sym_94 {x : F} (hx : x ≠ 0) : D (aux_sym_165 D x) = D (D x) / x - aux_sym_165 D x ^ 2 := by
  rw [aux_sym_165, D.leibniz_div]; simp only [smul_eq_mul]; field_simp

theorem aux_sym_192 (hb : ∀ i, b i ≠ 0) (h : ∃ i j, D (b i / b j) ≠ 0) :
    D (b 2 / b 0) ≠ 0 ∨ D (b 3 / b 0) ≠ 0 ∨ D (b 3 / b 1) ≠ 0 := by
  by_contra z
  simp only [not_or, not_not] at z
  have e : ∀ i j, D (b i / b j) = 0 ↔ aux_sym_165 D (b i) = aux_sym_165 D (b j) := fun i j => by
    rw [← sub_eq_zero (a := aux_sym_165 D (b i)), ← aux_sym_10012 (hb i) (hb j), aux_sym_165, div_eq_zero_iff,
      or_iff_left (div_ne_zero (hb i) (hb j))]
  obtain ⟨i, j, h⟩ := h
  rw [e, e, e] at z
  have a : ∀ i, aux_sym_165 D (b i) = aux_sym_165 D (b 0) := fun i => by
    fin_cases i
    exacts [rfl, z.2.2.symm.trans z.2.1, z.1, z.2.1]
  exact h ((e i j).2 ((a i).trans (a j).symm))

theorem aux_lt_lem_1036 (hb : ∀ i, b i ≠ 0) (aux_sym_7933 : lam D b ≠ 0) : aux_sym_6603 D w b * w (lam D b) ^ 12 =
    w (wt b * aux_sym_1100 D b (if w (b 0) < w (b 1) then 1 / 7 else 1) ^ 4) := by
  have e : ∀ c, aux_sym_364 D b c = aux_sym_1100 D b c / lam D b ^ 3 := fun c => by
    rw [aux_sym_364, aux_sym_6470, D.leibniz_div, aux_sym_1100, aux_sym_9003]; simp only [smul_eq_mul]; field_simp
  have := hb 1
  have := hb 2
  have := hb 3
  rw [aux_sym_6603, e, ← map_pow, ← map_mul, wt]
  congr 1; field_simp

theorem aux_eq_lem_8365 (hb : ∀ i, b i ≠ 0) : aux_sym_3475 D b = aux_decl_179 D (b 0) (b 1) (b 3) ^ 4 / (b 0 * b 1 * (b 2 * b 3)) ^ 3 := by
  have := hb 0
  have := hb 1
  have := hb 2
  have := hb 3
  have e : aux_decl_179 D (b 0) (b 1) (b 3) = -(b 0 * b 1 * b 3 * aux_sym_1100 D b 1) := by
    rw [aux_sym_1100, lam, aux_sym_9003, aux_sym_10012 (hb 0) (hb 1), aux_sym_10012 (hb 1) (hb 3), map_sub, map_sub, aux_sym_94 (hb 0), aux_sym_94 (hb 1), aux_sym_94 (hb 3), aux_decl_179]
    simp only [aux_sym_165]; field_simp; ring
  rw [e, aux_sym_3475, wt]; field_simp

theorem aux_lem_1210 (s : aux_sym_6426.aux_sym_9970 D b) (m : Fin 4) : (∀ i, aux_sym_78 b m i ≠ 0) ∧ aux_sym_78 b m 0 + aux_sym_78 b m 1 + aux_sym_78 b m 2 + aux_sym_78 b m 3 = 0 ∧
    aux_sym_3475 D (aux_sym_78 b m) = aux_sym_3475 D b := by
  have e := s.eq
  rw [Fin.sum_univ_four] at e
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination e
  have n : ∀ i, aux_sym_78 b m i ≠ 0 := fun _ => s.ne _
  refine ⟨n, ?_, ?_⟩
  · fin_cases m
    exacts [e, (by ring : b 1 + b 0 + b 2 + b 3 = _).trans e, (by ring : b 2 + b 3 + b 0 + b 1 = _).trans e,
      (by ring : b 3 + b 2 + b 0 + b 1 = _).trans e]
  rw [aux_eq_lem_8365 n, aux_eq_lem_8365 s.ne]
  have a1 : aux_decl_179 D (b 1) (b 0) (b 3) = -aux_decl_179 D (b 0) (b 1) (b 3) := by simp only [aux_decl_179]; ring
  have a2 : aux_decl_179 D (b 2) (b 3) (b 1) = aux_decl_179 D (b 0) (b 1) (b 3) := by simp only [aux_decl_179, e2, map_neg, map_add]; ring
  have a3 : aux_decl_179 D (b 3) (b 2) (b 1) = -aux_decl_179 D (b 0) (b 1) (b 3) := by simp only [aux_decl_179, e2, map_neg, map_add]; ring
  fin_cases m
  · rfl
  · show aux_decl_179 D (b 1) (b 0) (b 3) ^ 4 / (b 1 * b 0 * (b 2 * b 3)) ^ 3 = _
    rw [a1]; ring
  · show aux_decl_179 D (b 2) (b 3) (b 1) ^ 4 / (b 2 * b 3 * (b 0 * b 1)) ^ 3 = _
    rw [a2]; ring
  · show aux_decl_179 D (b 3) (b 2) (b 1) ^ 4 / (b 3 * b 2 * (b 0 * b 1)) ^ 3 = _
    rw [a3]; ring

theorem aux_sym_6453 {x y : F} {N : Γ} (hy : w y ≤ N) (h : w (x + y) < N) (e : w x = N) : w y = N :=
  hy.eq_of_not_lt fun z => h.ne (by rw [Valuation.map_add_eq_of_lt_left _ (e ▸ z), e])

theorem aux_lem_27832 (s : aux_sym_6426.aux_sym_9970 D b) (h : w (b 0 + b 1) < aux_sym_4 w b) : aux_sym_1601 w b (aux_sym_4 w b) := by
  have le : ∀ i, w (b i) ≤ aux_sym_4 w b := fun i => Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h' : w (b 2 + b 3) < aux_sym_4 w b := by
    have e := s.eq
    rw [Fin.sum_univ_four] at e
    rwa [show b 2 + b 3 = -(b 0 + b 1) by linear_combination e, w.map_neg]
  refine ⟨le, ⟨aux_sym_6453 (le 1) h, aux_sym_6453 (le 0) (add_comm (b 0) _ ▸ h)⟩, ⟨aux_sym_6453 (le 3) h', aux_sym_6453 (le 2) (add_comm (b 2) _ ▸ h')⟩, ?_⟩
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
  fin_cases i
  exacts [.inl (aux_sym_6453 (le 1) h e.symm), .inl e.symm, .inr (aux_sym_6453 (le 3) h' e.symm), .inr e.symm]

variable {N : Γ} (h : aux_sym_1601 w b N)
include h
theorem aux_sym_1601.aux_sym_78 (m : Fin 4) : aux_sym_1601 w (aux_sym_78 b m) N := by
  fin_cases m
  exacts [⟨fun _ => h.le _, h.t0, h.t2, h.ex⟩, ⟨fun _ => h.le _, h.t0.symm, h.t2, h.ex.imp_left h.t0.2⟩,
    ⟨fun _ => h.le _, h.t2, h.t0, h.ex.symm⟩, ⟨fun _ => h.le _, h.t2.symm, h.t0, h.ex.symm.imp_left h.t2.2⟩]

theorem aux_sym_1601.aux_sym_2268 : aux_sym_4 w b = N := le_antisymm (Finset.sup_le fun i _ => h.le i) (h.ex.elim
  (fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
  fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem aux_sym_1601.small (z : w (b 0) < N) : w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N :=
  have a := fun e => z.ne (h.t0.2 e)
  ⟨(h.le 1).lt_of_ne a, h.t2.2 (h.ex.resolve_left a), h.ex.resolve_left a⟩

theorem aux_sym_1601.aux_decl_166 (z : w (b 0) < w (b 1)) : w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N := h.small (z.trans_le (h.le 1))

theorem aux_sym_1601.all (z : ¬ aux_sym_10149 w b) (e : w (b 3) = N) (i : Fin 4) : w (b i) = N := by
  have a : w (b 0) = N := (h.le 0).eq_of_not_lt fun y => z ⟨e ▸ y, e ▸ (h.small y).1⟩
  fin_cases i
  exacts [a, h.t0.1 a, h.t2.2 e, e]

theorem aux_sym_1601.aux_lem_361 {m m' : Fin 4} (s : w (AuxNs567.aux_sym_78 b m 0) < w (AuxNs567.aux_sym_78 b m 1)) (s' : w (AuxNs567.aux_sym_78 b m' 0) < w (AuxNs567.aux_sym_78 b m' 1)) :
    m = m' := by
  have a := (h.aux_sym_78 m).aux_decl_166 s
  have a' := (h.aux_sym_78 m').aux_decl_166 s'
  fin_cases m <;> fin_cases m' <;>
    first | rfl | exact (lt_asymm s s').elim | exact absurd a'.2.1 a.1.ne | exact absurd a'.2.2 a.1.ne

theorem aux_sym_1601.aux_sym_9590 {m : Fin 4} (s : w (AuxNs567.aux_sym_78 b m 0) < w (AuxNs567.aux_sym_78 b m 1)) :
    AuxNs567.aux_sym_78 b m = if w (b 2) = w (b 3) then aux_sym_9590 w b else aux_sym_648 (aux_sym_9590 w b) := by
  have a := (h.aux_sym_78 m).aux_decl_166 s
  have e := a.2.1.trans a.2.2.symm
  unfold aux_sym_6426.aux_sym_9590
  fin_cases m
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_neg (show ¬ w (b 1) < w (b 0) from s.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_pos (show w (b 1) < w (b 0) from s),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from s.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne'), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_pos (show w (b 3) < w (b 2) from s)]
    funext i; fin_cases i <;> rfl

omit h in
theorem aux_eq_lem_10137 (z : ¬ ∃ m, w (aux_sym_78 b m 0) < w (aux_sym_78 b m 1)) : aux_sym_9590 w b = b ∧ w (b 0) = w (b 1) ∧ w (b 2) = w (b 3) := by
  have a : ∀ m, w (aux_sym_78 b m 1) ≤ w (aux_sym_78 b m 0) := fun m => not_lt.1 fun y => z ⟨m, y⟩
  refine ⟨?_, le_antisymm (a 1) (a 0), le_antisymm (a 3) (a 2)⟩
  unfold aux_sym_9590
  rw [if_neg (show ¬ w (b 1) < w (b 0) from (a 1).not_gt), if_neg (show ¬ w (b 3) < w (b 2) from (a 3).not_gt)]
  rfl

theorem aux_sym_1601.aux_decl_16 {c : Fin 4 → F} (hc : c ∈ [aux_sym_6426.aux_sym_9590 w b, aux_sym_648 (aux_sym_6426.aux_sym_9590 w b)]) (n : w (c 0) ≠ w (c 1)) :
    ∃ m, w (AuxNs567.aux_sym_78 b m 0) < w (AuxNs567.aux_sym_78 b m 1) ∧ c = AuxNs567.aux_sym_78 b m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  by_cases z : ∃ m, w (AuxNs567.aux_sym_78 b m 0) < w (AuxNs567.aux_sym_78 b m 1)
  · obtain ⟨m, s⟩ := z
    have a := (h.aux_sym_78 m).aux_decl_166 s
    have e := a.2.1.trans a.2.2.symm
    have r := h.aux_sym_9590 s
    refine ⟨m, s, ?_⟩
    split_ifs at r <;> rw [r] at e ⊢ <;> rcases hc with rfl | rfl
    exacts [rfl, absurd e n, absurd e n, rfl]
  · obtain ⟨a, a1, a2⟩ := aux_eq_lem_10137 z
    rw [a] at hc
    rcases hc with rfl | rfl
    exacts [absurd a1 n, absurd a2 n]
end

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
  {δ : F → F} {u b : Fin 4 → F} {κ : F} {L Θ : Γ}

theorem aux_sym_4409 (h : w 2 < 1) : w 7 = 1 ∧ w (6 / 7) = w 2 := by
  have a : w 3 = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have c : w 6 = w 2 := by rw [show (6 : F) = 2 * 3 by norm_num, map_mul, a, mul_one]
  have e : w 7 = 1 := by
    rw [show (7 : F) = 1 + 6 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one, c]), map_one]
  exact ⟨e, by rw [map_div₀, e, c, div_one]⟩

omit [CharZero F] in
theorem aux_lem_6361 {x y : F} (hy : y ≠ 0) (e : w x = w y) : w (x / y) = 1 := by
  rw [map_div₀, e, div_self ((Valuation.ne_zero_iff w).2 hy)]

omit [CharZero F] in
theorem aux_le_lem_3676 {x y : F} (e : w x ≤ w y) : w (x / y) ≤ 1 := by
  rw [map_div₀]; exact div_le_one_of_le₀ e zero_le'

omit [CharZero F] in
theorem aux_eq_lem_11898 (s : aux_sym_6426.aux_sym_9970 D u) (h : One D w δ u L Θ) {m : Fin 4} (z : w (aux_sym_78 u m 0) < w (aux_sym_78 u m 1)) :
    aux_sym_78 u m ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)] ∧ aux_sym_5578 D w u = aux_sym_6603 D w (aux_sym_78 u m) ∧ w (lam D (aux_sym_78 u m)) = L ∧
      AuxNs6656 D w δ (aux_sym_78 u m) Θ := by
  have r := (aux_lem_27832 s h.2.1).aux_sym_9590 z
  have n : ∀ i, aux_sym_9590 w u i ≠ 0 := fun _ => s.ne _
  unfold aux_sym_5578
  split_ifs at r ⊢ <;> rw [r]
  · exact ⟨by simp, rfl, h.1, h.2.2.1⟩
  · refine ⟨by simp, rfl, ?_, h.2.2.2⟩
    rw [← h.1, ← w.map_neg, lam, lam, aux_sym_10012 (n 1) (n 3)]
    show w (-aux_sym_165 D (aux_sym_9590 w u 3 / aux_sym_9590 w u 1)) = _
    rw [aux_sym_10012 (n 3) (n 1), neg_sub]

theorem aux_le_lem_9100 (hb : ∀ i, b i ≠ 0) (h2 : w 2 < 1) (e0 : w (b 0) = w (b 1)) (e2 : w (b 2) = w (b 3)) (h0 : Θ ≠ 0)
    (h1 : Θ ≤ 1) (hμ : Θ ≤ w (b 1 / b 3)) (hl : w (lam D b) ≤ L) (h : w (aux_sym_3150 D b κ) ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7) :
    w (wt b * aux_sym_5656 D b κ ^ 4) ≤ w 2 ^ 12 * Θ ^ 2 * L ^ 12 := by
  have e : w (b 0 / b 3) = w (b 1 / b 3) := by rw [map_div₀, map_div₀, e0]
  rw [aux_sym_3150, map_mul, map_div₀ w (_ * _), map_mul, map_pow, aux_lem_6361 (hb 3) e2, div_one, e, ← sq] at h
  rw [wt, aux_sym_5656, map_mul, map_mul, map_div₀ w (_ ^ 2), map_pow, map_pow, map_pow, map_mul, map_mul, map_pow,
    aux_lem_6361 (hb 3) e2, aux_lem_6361 (hb 1) e0, (aux_sym_4409 h2).2, one_pow, div_one, one_mul]
  exact aux_decl_137 h0 h1 hμ hl h

omit [CharZero F] in
theorem aux_sym_9560 (hb : ∀ i, b i ≠ 0) (e : b 0 + b 1 + b 2 + b 3 = 0) (h2 : w 2 < 1) {N : Γ} (z : aux_sym_1601 w b N)
    (aux_sym_3145 : w (b 0) ≤ w (b 1)) (aux_sym_7858 : w (b 3) = N) (aux_sym_7933 : lam D b ≠ 0) (h1 : Θ ≤ 1) (h : AuxNs6656 D w δ b Θ) :
    w (aux_sym_165 D (b 2 / b 3)) ≤ w (lam D b) := by
  obtain ⟨c1, -, aux_sym_10146, -⟩ := h (aux_sym_7858.trans z.aux_sym_2268.symm)
  have n0 := hb 0
  have n1 := hb 1
  have aux_sym_1186 := hb 3
  have aux_sym_3501 : D (b 1 / b 3) = b 1 / b 3 * lam D b := by rw [lam, aux_sym_165]; field_simp
  have dA : D (b 0 / b 1) = b 0 / b 1 * lam D b * aux_sym_6470 D b := by rw [aux_sym_6470, aux_sym_165]; field_simp
  have d2 : D (b 2 / b 3) = -(lam D b * (b 1 / b 3 * (1 + b 0 / b 1 + b 0 / b 1 * aux_sym_6470 D b))) := by
    rw [show b 2 / b 3 = -(1 + b 1 / b 3 * (1 + b 0 / b 1)) by field_simp; linear_combination e, map_neg, map_add,
      D.map_one_eq_zero, D.leibniz, map_add, D.map_one_eq_zero, dA, aux_sym_3501, smul_eq_mul, smul_eq_mul]
    ring
  rw [map_mul, map_pow] at aux_sym_10146
  have a := low (aux_le_lem_3676 aux_sym_3145) h2.le h1 c1 aux_sym_10146 (n := 1) (by norm_num)
  rw [pow_one, ← map_mul] at a
  rw [aux_sym_165, map_div₀, aux_lem_6361 aux_sym_1186 ((z.t2.2 aux_sym_7858).trans aux_sym_7858.symm), div_one, d2, w.map_neg, map_mul, map_mul]
  exact drop rfl (mul_le_one' (aux_le_lem_3676 (aux_sym_7858 ▸ z.le 1)) (w.map_add_le (w.map_add_le w.map_one.le (aux_le_lem_3676 aux_sym_3145)) a))

theorem aux_le_lem_4674 (hb : ∀ i, b i ≠ 0) (h2 : w 2 < 1) {N : Γ} (z : aux_sym_1601 w b N) (s : w (b 0) < w (b 1)) (h_step_43083 : L ≠ 0)
    (hl : w (lam D b) = L) (h1 : Θ ≤ 1) (h : AuxNs6656 D w δ b Θ) (hk : w κ ≤ L)
    (hp : w (AuxNs30 D b κ) ≤ w 2 ^ 12 * Θ ^ 2 * L ^ 12) : aux_sym_6603 D w b ≤ w 2 ^ 4 * Θ ^ 2 := by
  obtain ⟨-, e2, aux_sym_7858⟩ := z.aux_decl_166 s
  obtain ⟨c1, -, aux_sym_10146, -, aux_sym_4544⟩ := h (aux_sym_7858.trans z.aux_sym_2268.symm)
  rw [if_neg (Valuation.map_add_eq_of_lt_right _ s).not_lt] at aux_sym_4544
  have aux_sym_7933 : lam D b ≠ 0 := fun e => h_step_43083 (by rw [← hl, e, map_zero])
  refine aux_lem_114 (pow_ne_zero 12 h_step_43083) ?_
  have e := aux_lt_lem_1036 (w := w) hb aux_sym_7933
  rw [hl, if_pos s, show aux_sym_1100 D b (1 / 7) = aux_sym_1100 D b 1 - aux_sym_5656 D b κ + 6 / 7 * lam D b * κ * (2 * aux_sym_9003 D b + κ) by
    simp only [aux_sym_1100, aux_sym_5656]; ring] at e
  rw [map_mul, map_pow] at aux_sym_10146
  refine e.trans_le ((aux_le_lem_8308 w _ _ _ 4).trans (max_le (hp.trans (mul_le_mul' (mul_le_mul'
    (pow_le_pow_of_le_one zero_le' h2.le (by norm_num)) le_rfl) le_rfl)) ?_))
  rw [wt, map_mul, map_mul, map_div₀ w (_ ^ 2), map_pow, map_pow, map_pow, map_mul, map_mul, map_mul,
    aux_lem_6361 (hb 3) (e2.trans aux_sym_7858.symm), (aux_sym_4409 h2).2, one_pow, div_one, aux_sym_4544, hl]
  refine aux_decl_48 hk ?_
  rw [← map_pow, ← map_mul]
  refine (aux_le_lem_8308 w _ _ _ 4).trans (max_le ?_ ?_)
  · rw [show b 0 / b 1 * (2 * aux_sym_9003 D b) ^ 4 = lam D b ^ 4 * (2 ^ 4 * (b 0 / b 1 * aux_sym_6470 D b ^ 4)) by
      rw [aux_sym_6470, aux_sym_9003]; field_simp, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hl]
    exact drop rfl (mul_le_one' (pow_le_one₀ zero_le' h2.le) (low (aux_le_lem_3676 s.le) h2.le h1 c1 aux_sym_10146 (by norm_num)))
  · rw [map_mul, map_pow]
    exact (drop (mul_comm _ _) (aux_le_lem_3676 s.le)).trans (aux_sym_9569 hk 4)

end aux_sym_5167.AuxNs1603.AuxNs567
