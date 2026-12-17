import Proofs.Valuation.ValuationPrimeDistLe

noncomputable section
namespace aux_sym_5167.AuxNs899
open aux_sym_5167.AuxNs3564 Classical
namespace AuxNs3877

theorem aux_eq_lem_8966 (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (aux_sym_6360 x, -aux_sym_9748 x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold aux_sym_6360 aux_sym_9748
  rw [dif_neg hx, dif_neg hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem aux_eq_lem_3780 (r : ℝ) (n : ℤ) :
    aux_sym_6360 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold aux_sym_6360
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem aux_eq_lem_4291 (r : ℝ) (n : ℤ) :
    aux_sym_9748 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem aux_eq_lem_15264 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y ∧ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  rw [aux_eq_lem_8966 x hx, aux_eq_lem_8966 y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, aux_eq_lem_3780, aux_eq_lem_4291]
  exact ⟨trivial, by ring⟩

theorem aux_iff_lem_1333 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y ≤ aux_sym_9748 x) := by
  rw [aux_eq_lem_8966 x hx, aux_eq_lem_8966 y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [aux_eq_lem_3780, aux_eq_lem_4291, neg_le_neg_iff]

theorem aux_eq_zero_lem_432 : aux_sym_6360 1 = 0 ∧ aux_sym_9748 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, aux_eq_lem_3780, aux_eq_lem_4291]
  simp

theorem aux_eq_zero_lem_718 : aux_sym_6360 0 = 0 ∧ aux_sym_9748 0 = 0 := by
  unfold aux_sym_6360 aux_sym_9748
  simp

theorem aux_iff_lem_583 {x : Γ} (hx : x ≠ 0) (h0 : aux_sym_6360 x = 0) : x ≤ 1 ↔ 0 ≤ aux_sym_9748 x := by
  rw [aux_iff_lem_1333 hx one_ne_zero, aux_eq_zero_lem_432.1, aux_eq_zero_lem_432.2, h0]
  simp

theorem aux_eq_lem_7567 {x : Γ} (hx : x ≠ 0) (h0 : aux_sym_6360 x = 0) (h1 : aux_sym_9748 x = 0) : x = 1 := by
  rw [aux_eq_lem_8966 x hx, h0, h1, neg_zero]
  rfl

theorem eq_of_valuation_lem_299 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]


theorem poly_alg_hom_lem_16 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp


theorem alg_hom_norm_ne_zero_of_derivation_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      aux_sym_6360 (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem alg_hom_lt_of_derivation_prime_lem_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le' (alg_hom_norm_ne_zero_of_derivation_lem_5 H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [aux_iff_lem_1333 (alg_hom_norm_ne_zero_of_derivation_lem_5 H a ρ ht).1 (alg_hom_norm_ne_zero_of_derivation_lem_5 H a ρ hs).1,
    (alg_hom_norm_ne_zero_of_derivation_lem_5 H a ρ ht).2, (alg_hom_norm_ne_zero_of_derivation_lem_5 H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem norm_eq_of_prime_lem_22 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem log_iff_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem log_iff_of_prime_lem (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem norm_lt_of_prime_lem_18 (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have aux_sym_2101 : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right aux_sym_2101).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, norm_eq_of_prime_lem_22, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, log_iff_of_prime_lem_4 p q x hx]
    exact (div_lt_iff₀ aux_sym_2101).1 aux_sym_1386
  · rw [hnorm, log_iff_of_prime_lem p q y hy]
    exact (lt_div_iff₀ aux_sym_2101).1 aux_sym_5010


section Germ
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : AuxStruct121 l D z c) {a ρ : PadicAlgCl p} (h : aux_sym_7570 c a ρ) (o : Bool)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem ne_zero_of_valuation_lem_20 (v : Valuation F Γ) {g : F} (hg : g ≠ 0) : v g ≠ 0 := by rwa [Ne, Valuation.zero_iff]

theorem aux_lem_1355 {g k : F} {σ : K} (hk : k ≠ 0) (hg : g ≠ 0) :
    H.v a σ k < H.v a σ g ↔ aux_sym_6360 (H.v a σ k) < aux_sym_6360 (H.v a σ g) := by
  rw [← not_le, aux_iff_lem_1333 (ne_zero_of_valuation_lem_20 _ hg) (ne_zero_of_valuation_lem_20 _ hk), H.real, H.real]
  constructor
  · intro h; by_contra h'; exact h ((not_lt.1 h').lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)
  · rintro h (h' | h') <;> linarith [h'] <;> linarith [h'.1]

include h in
theorem aux_lem_1315 (α : K) : H.v a ρ (z - ι α) = H.v a ρ (ι (if ‖α - a‖ ≤ ‖ρ‖ then ρ else α - a)) := by
  have hρ : ι ρ ≠ 0 := by simpa using h.2.1
  have lo : ∀ β : K, H.v a ρ (ι ρ) ≤ H.v a ρ (z - ι β) := fun β => by
    have e := H.aux_sym_3533 a ρ h (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β))
    have e' : Polynomial.aeval ((z - ι a) / ι ρ) (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)) =
        z - ι β := by simp; field_simp; ring
    have c1 : (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff 1 = ρ := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
    rw [← e', e]
    refine le_trans (le_of_eq (by rw [c1])) (Finset.le_sup (f := fun n => H.v a ρ (ι
      ((Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff n))) (b := 1) ?_)
    rw [Polynomial.mem_support_iff, c1]; exact h.2.1
  have s : H.v a ρ (z - ι a) = H.v a ρ (ι ρ) := by
    have e := H.aux_sym_3533 a ρ h Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
      map_one, map_one, map_div₀] at e
    exact (div_eq_one_iff_eq (ne_zero_of_valuation_lem_20 _ hρ)).1 e
  have e : z - ι α = (z - ι a) - ι (α - a) := by rw [map_sub]; ring
  split_ifs with hα
  · refine le_antisymm ?_ (lo α)
    rw [e]
    refine (Valuation.map_sub _ _ _).trans (max_le s.le (not_lt.1 fun hlt => ?_))
    have h0 : α - a ≠ 0 := fun h0 => by simp [h0] at hlt
    rw [aux_lem_1355 H hρ ((map_ne_zero _).2 h0), H.norm, H.norm] at hlt
    exact absurd (Real.log_le_log (norm_pos_iff.2 h0) hα) (not_le.2 hlt)
  · rw [e, Valuation.map_sub_eq_of_lt_right _ (s ▸ alg_hom_lt_of_derivation_prime_lem_8 H.toAuxStruct28 a ρ (not_le.1 hα))]

include H h in
theorem aux_sym_2100 (α : K) : z - ι α ≠ 0 := fun e => by
  have := aux_lem_1315 H h α
  rw [e, map_zero, eq_comm, Valuation.zero_iff, map_eq_zero] at this
  split_ifs at this with hα
  · exact h.2.1 this
  · exact hα (by simp [this])

include h in
theorem aux_sym_294 (M : F → Prop) (m1 : ∀ t : K, t ≠ 0 → M (ι t)) (aux_sym_1112 : ∀ α : K, M (z - ι α))
    (aux_sym_9946 : ∀ x, (∀ b σ, aux_sym_7570 c b σ → H.v b σ (x - 1) < 1) → M x)
    (aux_sym_3185 : ∀ x y, x ≠ 0 → y ≠ 0 → M x → M y → M (x * y)) (aux_sym_8362 : ∀ x, x ≠ 0 → M x → M x⁻¹) (g : F) (hg : g ≠ 0) :
    M g := by
  have ms : ∀ s : Multiset K, (s.map fun α => z - ι α).prod ≠ 0 ∧ M (s.map fun α => z - ι α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (aux_sym_2100 H h α) ih.1, aux_sym_3185 _ _ (aux_sym_2100 H h α) ih.1 (aux_sym_1112 α) ih.2⟩
  have mp : ∀ P : Polynomial K, Polynomial.aeval z P ≠ 0 → M (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [poly_alg_hom_lem_16]
    exact aux_sym_3185 _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have := aux_sym_3185 _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (aux_sym_3185 _ _ hx hP (aux_sym_9946 _ h1) (mp P hP)) (aux_sym_8362 _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

def aux_sym_9184 (c a ρ : K) (o : Bool) (P : K → Prop) : Prop := ∃ ε > (0 : ℝ), ∀ σ, aux_sym_7570 c a σ →
  (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) → |Real.log ‖σ‖ - Real.log ‖ρ‖| < ε → P σ

variable {o} in
theorem aux_sym_9184.aux_decl_400 {P P' : K → Prop} (h1 : aux_sym_9184 c a ρ o P) (h2 : aux_sym_9184 c a ρ o P') : aux_sym_9184 c a ρ o fun σ => P σ ∧ P' σ := by
  obtain ⟨ε, e, h1⟩ := h1
  obtain ⟨ε', e', h2⟩ := h2
  exact ⟨min ε ε', lt_min e e', fun σ x y t =>
    ⟨h1 σ x y (t.trans_le (min_le_left _ _)), h2 σ x y (t.trans_le (min_le_right _ _))⟩⟩

variable {o} in
include h in
theorem aux_sym_9184.aux_lem_373 {P : K → Prop} (h1 : aux_sym_9184 c a ρ o P) :
    ∃ σ, aux_sym_7570 c a σ ∧ 0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| ∧ P σ := by
  obtain ⟨ε, e, h1⟩ := h1
  have aux_sym_6612 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hc : (if ‖c‖ < ‖a‖ then 0 else ‖c‖) < ‖ρ‖ := by
      split_ifs with h'
      exacts [aux_sym_6612, (lt_max_iff.1 h.2.2.2).resolve_left h']
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    obtain ⟨σ, s1, s2⟩ := norm_lt_of_prime_lem_18 p _ _ (lt_max_of_lt_left q0) (max_lt (div_lt_self aux_sym_6612 e1) hc)
    rw [max_lt_iff] at s1
    have s0 := q0.trans s1.1
    have l1 := Real.log_lt_log s0 s2
    have aux_sym_1247 := Real.log_lt_log q0 s1.1
    rw [Real.log_div aux_sym_6612.ne' (Real.exp_ne_zero _), Real.log_exp] at aux_sym_1247
    have ad : aux_sym_7570 c a σ := ⟨h.1, norm_pos_iff.1 s0, s2.trans h.2.2.1, by
      have := s1.2
      split_ifs at this with h'
      exacts [lt_max_of_lt_left h', lt_max_of_lt_right this]⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s2) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩
  · obtain ⟨σ, s1, s2⟩ := norm_lt_of_prime_lem_18 p _ _ aux_sym_6612 (lt_min h.2.2.1 (lt_mul_of_one_lt_right aux_sym_6612 e1))
    rw [lt_min_iff] at s2
    have l1 := Real.log_lt_log aux_sym_6612 s1
    have aux_sym_1247 := Real.log_lt_log (aux_sym_6612.trans s1) s2.2
    rw [Real.log_mul aux_sym_6612.ne' (Real.exp_ne_zero _), Real.log_exp] at aux_sym_1247
    have ad : aux_sym_7570 c a σ := ⟨h.1, norm_pos_iff.1 (aux_sym_6612.trans s1), s2.1, h.2.2.2.trans_le (max_le_max le_rfl s1.le)⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s1) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩

variable (a ρ) in
def aux_sym_9112 (g : F) (n : ℤ) : Prop := aux_sym_9184 c a ρ o fun σ =>
  aux_sym_6360 (H.v a σ g) = aux_sym_6360 (H.v a ρ g) - n * |Real.log ‖σ‖ - Real.log ‖ρ‖|

theorem aux_sym_7718 {x y : F} {m n : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : aux_sym_9112 H a ρ o x m) (h2 : aux_sym_9112 H a ρ o y n) :
    aux_sym_9112 H a ρ o (x * y) (m + n) := by
  obtain ⟨ε, e, h3⟩ := h1.aux_decl_400 h2
  refine ⟨ε, e, fun σ s1 s2 aux_sym_7098 => ?_⟩
  obtain ⟨e1, e2⟩ := h3 σ s1 s2 aux_sym_7098
  rw [map_mul, map_mul, (aux_eq_lem_15264 (ne_zero_of_valuation_lem_20 _ hx) (ne_zero_of_valuation_lem_20 _ hy)).1, (aux_eq_lem_15264 (ne_zero_of_valuation_lem_20 _ hx) (ne_zero_of_valuation_lem_20 _ hy)).1, e1, e2]
  push_cast; ring

theorem aux_eq_lem_10101 (v : Valuation F Γ) {x : F} (hx : x ≠ 0) : aux_sym_6360 (v x⁻¹) = -aux_sym_6360 (v x) ∧ aux_sym_9748 (v x⁻¹) = -aux_sym_9748 (v x) := by
  have := aux_eq_lem_15264 (ne_zero_of_valuation_lem_20 v hx) (ne_zero_of_valuation_lem_20 v (inv_ne_zero hx))
  rw [← map_mul, mul_inv_cancel₀ hx, map_one, aux_eq_zero_lem_432.1, aux_eq_zero_lem_432.2] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem aux_sym_5399 (t : K) : aux_sym_9112 H a ρ o (ι t) 0 := ⟨1, one_pos, fun σ _ _ _ => by simp [H.norm]⟩

include h in
theorem aux_lem_10484 {x : F} (hx : ∀ b σ, aux_sym_7570 c b σ → H.v b σ (x - 1) < 1) : aux_sym_9112 H a ρ o x 0 :=
  ⟨1, one_pos, fun σ s _ _ => by simp [eq_of_valuation_lem_299 _ (hx a σ s), eq_of_valuation_lem_299 _ (hx a ρ h)]⟩

include h in
theorem norm_le_lem_69 (α : K) : aux_sym_9112 H a ρ o (z - ι α)
    (if o then (if ‖α - a‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - a‖ < ‖ρ‖ then 1 else 0) := by
  have aux_sym_6612 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  refine ⟨if α - a = 0 ∨ ‖α - a‖ = ‖ρ‖ then 1 else |Real.log ‖α - a‖ - Real.log ‖ρ‖|, ?_, fun σ s1 s2 aux_sym_7098 => ?_⟩
  · split_ifs with h'
    · exact one_pos
    · push_neg at h'
      exact abs_pos.2 (sub_ne_zero.2 fun e => h'.2 (Real.log_injOn_pos (norm_pos_iff.2 h'.1) aux_sym_6612 e))
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s1.2.1
  beta_reduce
  rw [aux_lem_1315 H s1, aux_lem_1315 H h, H.norm, H.norm]
  cases o
  · have s2 : ‖σ‖ < ‖ρ‖ := by simpa using s2
    have l1 := Real.log_lt_log s0 s2
    rw [abs_of_neg (by linarith)] at aux_sym_7098 ⊢
    rcases lt_trichotomy ‖α - a‖ ‖ρ‖ with t | t | t
    · have : ‖α - a‖ ≤ ‖σ‖ := not_lt.1 fun t' => by
        have aux_sym_1247 := Real.log_lt_log s0 t'
        have aux_sym_2187 := Real.log_lt_log (s0.trans t') t
        rw [if_neg (not_or.2 ⟨norm_pos_iff.1 (s0.trans t'), t.ne⟩), abs_of_neg (by linarith)] at aux_sym_7098
        linarith
      simp [this, t, t.le]
    · simp [t, s2.not_ge]
    · simp [t.not_ge, (s2.trans t).not_ge, t.not_gt]
  · have s2 : ‖ρ‖ < ‖σ‖ := by simpa using s2
    have l1 := Real.log_lt_log aux_sym_6612 s2
    rw [abs_of_pos (by linarith)] at aux_sym_7098 ⊢
    by_cases t : ‖α - a‖ ≤ ‖ρ‖
    · simp [t, t.trans s2.le]
    · have t' := not_le.1 t
      have : ¬ ‖α - a‖ ≤ ‖σ‖ := fun t'' => by
        have aux_sym_1247 := Real.log_le_log (aux_sym_6612.trans t') t''
        have aux_sym_2187 := Real.log_lt_log aux_sym_6612 t'
        rw [if_neg (not_or.2 ⟨norm_pos_iff.1 (aux_sym_6612.trans t'), t'.ne'⟩), abs_of_pos (by linarith)] at aux_sym_7098
        linarith
      simp [t, this]

include h in
theorem aux_exists_lem_259 (g : F) (hg : g ≠ 0) : ∃ n, aux_sym_9112 H a ρ o g n := by
  refine aux_sym_294 H h (fun g => ∃ n, aux_sym_9112 H a ρ o g n) (fun t _ => ⟨_, aux_sym_5399 H o t⟩) (fun α => ⟨_, norm_le_lem_69 H h o α⟩)
    (fun x hx => ⟨_, aux_lem_10484 H h o hx⟩) (fun x y hx hy ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, aux_sym_7718 H o hx hy h1 h2⟩) ?_ g hg
  rintro x hx ⟨n, ε, e, h1⟩
  refine ⟨-n, ε, e, fun σ s1 s2 aux_sym_7098 => ?_⟩
  beta_reduce
  rw [(aux_eq_lem_10101 _ hx).1, (aux_eq_lem_10101 _ hx).1, h1 σ s1 s2 aux_sym_7098]
  push_cast; ring

def aux_sym_4045 (g : F) : Γ := if hg : g = 0 then 0 else
  ((Multiplicative.ofAdd (toLex (aux_sym_6360 (H.v a ρ g), -(aux_exists_lem_259 H h o g hg).choose)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_ne_zero_lem_376 {g : F} (hg : g ≠ 0) : aux_sym_4045 H h o g ≠ 0 ∧ aux_sym_6360 (aux_sym_4045 H h o g) = aux_sym_6360 (H.v a ρ g) ∧
    aux_sym_9112 H a ρ o g (aux_sym_9748 (aux_sym_4045 H h o g)) ∧ ∀ n, aux_sym_9112 H a ρ o g n → aux_sym_9748 (aux_sym_4045 H h o g) = n := by
  have s := (aux_exists_lem_259 H h o g hg).choose_spec
  rw [aux_sym_4045, dif_neg hg, aux_eq_lem_3780, aux_eq_lem_4291, neg_neg]
  refine ⟨WithZero.coe_ne_zero, rfl, s, fun n hn => ?_⟩
  obtain ⟨σ, -, t, e1, e2⟩ := (s.aux_decl_400 hn).aux_lem_373 h
  exact_mod_cast mul_right_cancel₀ t.ne' (sub_right_injective (e1.symm.trans e2))

theorem norm_log_lt_lem_2 {g k : F} (hlt : aux_sym_4045 H h o k < aux_sym_4045 H h o g) : aux_sym_9184 c a ρ o fun σ =>
    0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| → H.v a σ k < H.v a σ g := by
  have hg : g ≠ 0 := fun e => by simp [e, aux_sym_4045] at hlt
  by_cases hk : k = 0
  · exact ⟨1, one_pos, fun σ _ _ _ _ => by rw [hk, map_zero]; exact zero_lt_iff.2 (ne_zero_of_valuation_lem_20 _ hg)⟩
  obtain ⟨aux_sym_6713, g1, g2, -⟩ := aux_ne_zero_lem_376 H h o hg
  obtain ⟨aux_sym_5270, aux_sym_5336, aux_sym_5555, -⟩ := aux_ne_zero_lem_376 H h o hk
  rw [← not_le, aux_iff_lem_1333 aux_sym_6713 aux_sym_5270, g1, aux_sym_5336, not_or, not_lt, not_and, not_le] at hlt
  obtain ⟨ε, e, h3⟩ := g2.aux_decl_400 aux_sym_5555
  set N : ℝ := (aux_sym_9748 (aux_sym_4045 H h o g) : ℝ) - aux_sym_9748 (aux_sym_4045 H h o k) with hN
  rcases hlt.1.lt_or_eq with t | t
  · refine ⟨min ε ((aux_sym_6360 (H.v a ρ g) - aux_sym_6360 (H.v a ρ k)) / (|N| + 1)), lt_min e (by
      have := sub_pos.2 t; positivity), fun σ s1 s2 aux_sym_7098 aux_sym_9858 => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 (aux_sym_7098.trans_le (min_le_left _ _))
    have aux_sym_4813 := (lt_div_iff₀ (by positivity)).1 (aux_sym_7098.trans_le (min_le_right _ _))
    rw [aux_lem_1355 H hk hg, e1, e2]
    nlinarith [le_abs_self N]
  · refine ⟨ε, e, fun σ s1 s2 aux_sym_7098 aux_sym_9858 => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 aux_sym_7098
    have : (aux_sym_9748 (aux_sym_4045 H h o g) : ℝ) < aux_sym_9748 (aux_sym_4045 H h o k) := by exact_mod_cast hlt.2 t.symm
    rw [aux_lem_1355 H hk hg, e1, e2, t]
    nlinarith

theorem aux_le_lem_8506 {x y k : F} (aux_sym_6589 : ∀ σ, aux_sym_7570 c a σ → H.v a σ k ≤ max (H.v a σ x) (H.v a σ y)) :
    aux_sym_4045 H h o k ≤ max (aux_sym_4045 H h o x) (aux_sym_4045 H h o y) := by
  by_contra hn
  rw [not_le, max_lt_iff] at hn
  obtain ⟨σ, s, t, e1, e2⟩ := ((norm_log_lt_lem_2 H h o hn.1).aux_decl_400 (norm_log_lt_lem_2 H h o hn.2)).aux_lem_373 h
  exact absurd (aux_sym_6589 σ s) (not_le.2 (max_lt (e1 t) (e2 t)))

def aux_sym_10449 : Valuation F Γ where
  toFun := aux_sym_4045 H h o
  map_zero' := dif_pos rfl
  map_one' := aux_eq_lem_7567 (aux_ne_zero_lem_376 H h o one_ne_zero).1 (by rw [(aux_ne_zero_lem_376 H h o one_ne_zero).2.1, map_one, aux_eq_zero_lem_432.1])
    ((aux_ne_zero_lem_376 H h o one_ne_zero).2.2.2 0 (by simpa using aux_sym_5399 (a := a) (ρ := ρ) H o 1))
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx, aux_sym_4045]
    by_cases hy : y = 0
    · simp [hy, aux_sym_4045]
    obtain ⟨x0, x1, aux_sym_9368, -⟩ := aux_ne_zero_lem_376 H h o hx
    obtain ⟨aux_sym_3129, aux_sym_2778, y2, -⟩ := aux_ne_zero_lem_376 H h o hy
    obtain ⟨aux_sym_5270, aux_sym_5336, -, aux_sym_5555⟩ := aux_ne_zero_lem_376 H h o (mul_ne_zero hx hy)
    rw [aux_eq_lem_8966 _ aux_sym_5270, aux_eq_lem_8966 _ (mul_ne_zero x0 aux_sym_3129), (aux_eq_lem_15264 x0 aux_sym_3129).1, (aux_eq_lem_15264 x0 aux_sym_3129).2, aux_sym_5336,
      aux_sym_5555 _ (aux_sym_7718 H o hx hy aux_sym_9368 y2), x1, aux_sym_2778, map_mul, (aux_eq_lem_15264 (ne_zero_of_valuation_lem_20 _ hx) (ne_zero_of_valuation_lem_20 _ hy)).1]
  map_add_le_max' x y := aux_le_lem_8506 H h o fun σ _ => Valuation.map_add _ _ _

theorem aux_lem_2753 : aux_sym_49 p (aux_sym_10449 H h o) (H.δ a) := by
  refine ⟨fun x y => ?_, fun x y => ?_, ?_⟩
  · rw [mul_max, ← map_mul, ← map_mul]
    exact aux_le_lem_8506 H h o fun σ s => by rw [map_mul, map_mul, ← mul_max]; exact (H.ap a σ s).add x y
  · rw [← map_mul, ← map_mul, ← max_self (aux_sym_10449 H h o (_ * _))]
    exact aux_le_lem_8506 H h o fun σ s => by rw [max_self, map_mul, map_mul]; exact (H.ap a σ s).mul x y
  · rw [← map_mul, ← max_self (aux_sym_10449 H h o (_ * _))]
    exact aux_le_lem_8506 H h o fun σ s => by rw [max_self, map_mul]; exact (H.ap a σ s).prime
end Germ

end AuxNs3877

end aux_sym_5167.AuxNs899
