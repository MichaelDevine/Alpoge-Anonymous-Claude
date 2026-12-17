import Proofs.Valuation.ValuationDerivationPolyEq20

noncomputable section
namespace aux_sym_5167.AuxNs899
open aux_sym_5167.AuxNs3564 Classical
namespace AuxNs3877

section Star
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : AuxStruct121 l D z c) {a ρ : PadicAlgCl p} (h : aux_sym_7570 c a ρ) (o : Bool)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem aux_eq_lem_8909 (g : F) : aux_sym_6360 (aux_sym_10449 H h o g) = aux_sym_6360 (H.v a ρ g) := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero]
  · exact (aux_ne_zero_lem_376 H h o hg).2.1

theorem aux_eq_lem_13764 {g : F} (hg : g ≠ 0) {n : ℤ} (hn : aux_sym_9112 H a ρ o g n) : aux_sym_9748 (aux_sym_10449 H h o g) = n :=
  (aux_ne_zero_lem_376 H h o hg).2.2.2 n hn

theorem aux_eq_zero_lem_912 (t : K) : aux_sym_9748 (aux_sym_10449 H h o (ι t)) = 0 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]; exact aux_eq_zero_lem_718.2
  · exact aux_eq_lem_13764 H h o ((map_ne_zero _).2 ht) (aux_sym_5399 H o t)

theorem aux_lt_lem_356 {x : F} (hx : H.v a ρ x < 1) : aux_sym_10449 H h o x < 1 := by
  by_cases h0 : x = 0
  · rw [h0, map_zero]; exact zero_lt_one
  rw [← map_one (H.v a ρ), aux_lem_1355 H h0 one_ne_zero, map_one, aux_eq_zero_lem_432.1] at hx
  rw [← not_le, aux_iff_lem_1333 one_ne_zero (ne_zero_of_valuation_lem_20 _ h0), aux_eq_lem_8909, aux_eq_zero_lem_432.1]
  rintro (h' | h')
  exacts [absurd h' hx.not_gt, absurd h'.1 hx.ne']

theorem aux_eq_lem_522 (w : Valuation F Γ) {s : F} (hs : s ≠ 0) (n : ℤ) : aux_sym_9748 (w (s ^ n)) = n * aux_sym_9748 (w s) := by
  induction n using Int.induction_on with
  | zero => simp [aux_eq_zero_lem_432.2]
  | succ n ih =>
    rw [zpow_add_one₀ hs, map_mul, (aux_eq_lem_15264 (ne_zero_of_valuation_lem_20 _ (zpow_ne_zero _ hs)) (ne_zero_of_valuation_lem_20 _ hs)).2, ih]; ring
  | pred n ih =>
    rw [zpow_sub_one₀ hs, map_mul, (aux_eq_lem_15264 (ne_zero_of_valuation_lem_20 _ (zpow_ne_zero _ hs)) (ne_zero_of_valuation_lem_20 _ (inv_ne_zero hs))).2, ih,
      (aux_eq_lem_10101 w hs).2]; ring

theorem aux_lt_lem_284 (g : F) (hg : aux_sym_10449 H h o g ≤ 1) : ∃ t : K, aux_sym_10449 H h o (g - ι t) < 1 := by
  rcases hg.lt_or_eq with hg | hg
  · exact ⟨0, by simpa using hg⟩
  have aux_sym_6713 : g ≠ 0 := fun e => by simp [e] at hg
  have s0 := aux_sym_2100 H h a
  have aux_sym_4919 : aux_sym_9748 (aux_sym_10449 H h o (z - ι a)) ≠ 0 := by
    rw [aux_eq_lem_13764 H h o s0 (norm_le_lem_69 H h o a)]
    have := norm_pos_iff.2 h.2.1
    cases o <;> simp [this]
  have key := aux_sym_294 H h (fun g => ∃ (t : K) (n : ℤ) (x : F), t ≠ 0 ∧ aux_sym_10449 H h o (x - 1) < 1 ∧
      g = ι t * (z - ι a) ^ n * x) (fun t ht => ⟨t, 0, 1, ht, by simp, by simp⟩) ?_
    (fun x hx => ⟨1, 0, x, one_ne_zero, aux_lt_lem_356 H h o (hx a ρ h), by simp⟩) ?_ ?_ g aux_sym_6713
  · obtain ⟨t, n, x, ht, hx, e⟩ := key
    have t0 : ι t ≠ 0 := (map_ne_zero _).2 ht
    have e1 : aux_sym_10449 H h o (ι t) * aux_sym_10449 H h o ((z - ι a) ^ n) = 1 := by
      rw [← hg, e, map_mul, map_mul, eq_of_valuation_lem_299 _ hx, mul_one]
    have e2 := (aux_eq_lem_15264 (ne_zero_of_valuation_lem_20 (aux_sym_10449 H h o) t0) (ne_zero_of_valuation_lem_20 (aux_sym_10449 H h o) (zpow_ne_zero n s0))).2
    rw [e1, aux_eq_zero_lem_432.2, aux_eq_zero_lem_912, aux_eq_lem_522 _ s0, zero_add, eq_comm, mul_eq_zero] at e2
    obtain rfl := e2.resolve_right aux_sym_4919
    rw [zpow_zero, map_one, mul_one] at e1
    refine ⟨t, ?_⟩
    rw [e, zpow_zero, mul_one, ← mul_sub_one, map_mul, e1, one_mul]
    exact hx
  · intro α
    rcases lt_trichotomy (aux_sym_10449 H h o (ι (a - α))) (aux_sym_10449 H h o (z - ι a)) with t | t | t
    · refine ⟨1, 1, 1 + ι (a - α) / (z - ι a), one_ne_zero, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (ne_zero_of_valuation_lem_20 _ s0))).2 t
      · rw [map_one, one_mul, zpow_one, mul_add, mul_one, mul_div_cancel₀ _ s0, map_sub]; ring
    · exact absurd (t ▸ aux_eq_zero_lem_912 H h o _) aux_sym_4919
    · have t0 : ι (a - α) ≠ 0 := fun e => by rw [e, map_zero] at t; exact not_lt_zero' t
      refine ⟨a - α, 0, 1 + (z - ι a) / ι (a - α), (map_ne_zero ι).1 t0, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (ne_zero_of_valuation_lem_20 _ t0))).2 t
      · rw [zpow_zero, mul_one, mul_add, mul_one, mul_div_cancel₀ _ t0, map_sub]; ring
  · rintro _ _ - - ⟨t, n, x, ht, hx, rfl⟩ ⟨t', n', x', ht', hx', rfl⟩
    refine ⟨t * t', n + n', x * x', mul_ne_zero ht ht', ?_, by rw [map_mul, zpow_add₀ s0]; ring⟩
    have e : x * x' - 1 = x * (x' - 1) + (x - 1) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (by rw [map_mul, eq_of_valuation_lem_299 _ hx, one_mul]; exact hx') hx
  · rintro _ - ⟨t, n, x, ht, hx, rfl⟩
    have x1 := eq_of_valuation_lem_299 _ hx
    have x0 : x ≠ 0 := fun e => by simp [e] at x1
    refine ⟨t⁻¹, -n, x⁻¹, inv_ne_zero ht, ?_, by rw [map_inv₀, zpow_neg, mul_inv, mul_inv]⟩
    have e : x⁻¹ - 1 = -((x - 1) / x) := by field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, x1, div_one]
    exact hx

include h in
theorem aux_eq_lem_7193 (g : F) : ∃ t : K, H.v a ρ g = H.v a ρ (ι t) := by
  by_cases aux_sym_6713 : g = 0
  · exact ⟨0, by simp [aux_sym_6713]⟩
  refine aux_sym_294 H h (fun g => ∃ t : K, H.v a ρ g = H.v a ρ (ι t)) (fun t _ => ⟨t, rfl⟩) (fun α => ⟨_, aux_lem_1315 H h α⟩)
    (fun x hx => ⟨1, by rw [eq_of_valuation_lem_299 _ (hx a ρ h), map_one, map_one]⟩) ?_ ?_ g aux_sym_6713
  · rintro x y - - ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s * t, by rw [map_mul, map_mul, map_mul, hs, ht]⟩
  · rintro x - ⟨s, hs⟩
    exact ⟨s⁻¹, by rw [map_inv₀, map_inv₀, map_inv₀, hs]⟩

variable (pick : PadicAlgCl p → PadicAlgCl p)
  (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (AuxStruct101 c (pick b) ∨ pick b = 0))
  (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b')

variable (a ρ) in
abbrev aux_sym_10287 : Type := Option {b : PadicAlgCl p // ‖b - a‖ ≤ ‖ρ‖ ∧ pick b = b}
def aux_sym_10287.aux_sym_1771 (d : aux_sym_10287 a ρ pick) : K := Option.elim d a (·.1)

include h h1 in
theorem aux_sym_10287.aux_decl_282 (d : aux_sym_10287 a ρ pick) : aux_sym_7570 c (aux_sym_10287.aux_sym_1771 pick d) ρ ∧ ‖a - aux_sym_10287.aux_sym_1771 pick d‖ ≤ ‖ρ‖ := by
  rcases d with _ | ⟨b, hb, e⟩
  · exact ⟨h, by simp [aux_sym_10287.aux_sym_1771]⟩
  · have hb' : ‖a - b‖ ≤ ‖ρ‖ := by rwa [norm_sub_rev]
    have hi := (h1 b hb).2
    rw [e] at hi
    exact ⟨⟨hi, h.2.1, h.2.2.1, move h.2.2.2 hb'⟩, hb'⟩

def aux_sym_10287.aux_sym_9054 (b : K) : aux_sym_10287 a ρ pick := if hb : ‖b - a‖ ≤ ‖ρ‖ then
  some ⟨pick b, (aux_sym_9805 _ b a).trans (max_le (h1 b hb).1.le hb), h2 _ _ (h1 b hb).1⟩ else none

def aux_sym_10287.aux_decl_88 (d : aux_sym_10287 a ρ pick) : Valuation F Γ := aux_sym_10449 H (aux_sym_10287.aux_decl_282 h pick h1 d).1 (Option.isNone d)

include h2 in
theorem aux_sym_10287.aux_sym_39 (g : F) (hg : g ≠ 0) : (Function.support fun d => aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d g)).Finite ∧
    ∑ᶠ d, aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d g) = 0 := by
  have zero : ∀ g : F, (∀ d, aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d g) = 0) →
      (Function.support fun d => aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d g)).Finite ∧ ∑ᶠ d, aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d g) = 0 :=
    fun g e => by simp [e]
  refine aux_sym_294 H h (fun g => (Function.support fun d => aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d g)).Finite ∧
    ∑ᶠ d, aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d g) = 0) (fun t _ => zero _ fun d => aux_eq_zero_lem_912 H _ _ t) (fun α => ?_)
    (fun x hx => zero _ fun d => (congrArg aux_sym_9748 (eq_of_valuation_lem_299 (aux_sym_10287.aux_decl_88 H h pick h1 d)
      (aux_lt_lem_356 H (aux_sym_10287.aux_decl_282 h pick h1 d).1 _ (hx _ _ (aux_sym_10287.aux_decl_282 h pick h1 d).1)))).trans aux_eq_zero_lem_432.2) ?_ ?_ g hg
  · have e : ∀ d, aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d (z - ι α)) = if Option.isNone d then
        (if ‖α - aux_sym_10287.aux_sym_1771 pick d‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - aux_sym_10287.aux_sym_1771 pick d‖ < ‖ρ‖ then 1 else 0 := fun d =>
      aux_eq_lem_13764 H (aux_sym_10287.aux_decl_282 h pick h1 d).1 _ (aux_sym_2100 H h α) (norm_le_lem_69 H (aux_sym_10287.aux_decl_282 h pick h1 d).1 _ α)
    by_cases hα : ‖α - a‖ ≤ ‖ρ‖
    · have sub : (Function.support fun d => aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d (z - ι α))) ⊆
          ({none, aux_sym_10287.aux_sym_9054 pick h1 h2 α} : Finset (aux_sym_10287 a ρ pick)) := by
        rintro (_ | ⟨b, hb, aux_sym_8738⟩) hd
        · simp
        · have : ‖α - b‖ < ‖ρ‖ := by_contra fun hn => hd ((e _).trans (if_neg hn))
          simp [aux_sym_10287.aux_sym_9054, hα, h2 _ _ this, aux_sym_8738]
      refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
      have hp : ‖α - pick α‖ < ‖ρ‖ := by rw [norm_sub_rev]; exact (h1 α hα).1
      rw [finsum_eq_sum_of_support_subset _ sub, Finset.sum_pair (by simp [aux_sym_10287.aux_sym_9054, hα]), e, e]
      simp [aux_sym_10287.aux_sym_9054, aux_sym_10287.aux_sym_1771, hα, hp]
    · refine zero _ ?_
      rintro (_ | ⟨b, hb, aux_sym_8738⟩)
      · simp [e, aux_sym_10287.aux_sym_1771, hα]
      · have : ¬ ‖α - b‖ < ‖ρ‖ := fun hn => hα ((aux_sym_9805 α b a).trans (max_le hn.le hb))
        simp [e, aux_sym_10287.aux_sym_1771, this]
  · rintro x y hx hy ⟨f1, s1⟩ ⟨f2, s2⟩
    have e : (fun d => aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d (x * y))) =
        fun d => aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d x) + aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d y) :=
      funext fun d => by rw [map_mul, (aux_eq_lem_15264 (ne_zero_of_valuation_lem_20 _ hx) (ne_zero_of_valuation_lem_20 _ hy)).2]
    beta_reduce
    rw [e, finsum_add_distrib f1 f2, s1, s2]
    exact ⟨(f1.union f2).subset (Function.support_add _ _), rfl⟩
  · rintro x hx ⟨f1, s1⟩
    have e : (fun d => aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d x⁻¹)) = fun d => -aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d x) :=
      funext fun d => (aux_eq_lem_10101 _ hx).2
    beta_reduce
    rw [e, finsum_neg_distrib, s1]
    exact ⟨f1.subset fun d hd e => hd (by simp only [e, neg_zero]), rfl⟩

theorem aux_sym_10287.size (d : aux_sym_10287 a ρ pick) (g : F) : aux_sym_6360 (aux_sym_10287.aux_decl_88 H h pick h1 d g) = aux_sym_6360 (H.v a ρ g) := by
  rw [H.aux_sym_1626 a ρ _ ρ h (aux_sym_10287.aux_decl_282 h pick h1 d).1 rfl (aux_sym_10287.aux_decl_282 h pick h1 d).2]
  exact aux_eq_lem_8909 H _ _ g

include h2 in
theorem aux_sym_10287.aux_decl_46 (g : F) (hg : ∀ d, aux_sym_10287.aux_decl_88 H h pick h1 d g ≤ 1) : ∃ t : K, H.v a ρ (g - ι t) < 1 := by
  obtain ⟨t, ht⟩ : ∃ t : K, aux_sym_10287.aux_decl_88 H h pick h1 none (g - ι t) < 1 := aux_lt_lem_284 H _ _ g (hg none)
  refine ⟨t, not_le.1 fun hn => ?_⟩
  have aux_sym_6713 : g - ι t ≠ 0 := fun e => by simp [e] at hn
  have aux_sym_1771 : ∀ d, aux_sym_10287.aux_decl_88 H h pick h1 d (ι t) ≤ 1 := fun d => by
    have e : ι t = g - (g - ι t) := by ring
    have h0 : aux_sym_10287.aux_decl_88 H h pick h1 none (ι t) ≤ 1 := by
      rw [e]; exact Valuation.map_sub_le _ (hg none) ht.le
    by_cases t0 : ι t = 0
    · simp [t0]
    have o : ∀ d, aux_sym_9748 (aux_sym_10287.aux_decl_88 H h pick h1 d (ι t)) = 0 := fun d => aux_eq_zero_lem_912 H _ _ t
    rw [aux_iff_lem_1333 (ne_zero_of_valuation_lem_20 _ t0) one_ne_zero, aux_sym_10287.size, o] at h0 ⊢
    exact h0
  rw [aux_iff_lem_1333 one_ne_zero (ne_zero_of_valuation_lem_20 _ aux_sym_6713), aux_eq_zero_lem_432.1] at hn
  rw [← not_le, aux_iff_lem_1333 one_ne_zero (ne_zero_of_valuation_lem_20 _ aux_sym_6713), aux_eq_zero_lem_432.1, aux_eq_zero_lem_432.2, aux_sym_10287.size, not_or, not_and, not_le] at ht
  have aux_sym_7933 := (hn.resolve_left ht.1).1
  obtain ⟨f, s⟩ := aux_sym_10287.aux_sym_39 H h pick h1 h2 _ aux_sym_6713
  have := single_le_finsum none f fun d => (aux_iff_lem_583 (ne_zero_of_valuation_lem_20 _ aux_sym_6713) ((aux_sym_10287.size H h pick h1 d _).trans aux_sym_7933.symm)).1
    (Valuation.map_sub_le _ (hg d) (aux_sym_1771 d))
  exact absurd (ht.2 aux_sym_7933) (not_lt.2 (s ▸ this))

def aux_sym_10287.star : aux_sym_348 p K F D where
  Dir := aux_sym_10287 a ρ pick
  aux_sym_6643 := H.v a ρ
  w := aux_sym_10287.aux_decl_88 H h pick h1
  δ0 := H.δ a
  δ d := H.δ (aux_sym_10287.aux_sym_1771 pick d)
  small := by
    have := alg_hom_lt_of_derivation_prime_lem_8 H.toAuxStruct28 a ρ (s := (p : K)) (t := 1) (by
      rw [norm_eq_of_prime_lem_22, norm_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
    simpa using this
  aux_sym_4058 := H.real a ρ
  size := aux_sym_10287.size H h pick h1
  const d t := aux_eq_zero_lem_912 H _ _ t
  scale := aux_eq_lem_7193 H h
  value d g hg := aux_lt_lem_284 H _ _ g hg
  fin g := by
    by_cases aux_sym_6713 : g = 0
    · simp [aux_sym_6713, aux_eq_zero_lem_718.2]
    · exact (aux_sym_10287.aux_sym_39 H h pick h1 h2 g aux_sym_6713).1
  sum g := by
    by_cases aux_sym_6713 : g = 0
    · simp [aux_sym_6713, aux_eq_zero_lem_718.2]
    · exact (aux_sym_10287.aux_sym_39 H h pick h1 h2 g aux_sym_6713).2
  regular := aux_sym_10287.aux_decl_46 H h pick h1 h2
  aux_sym_1668 := H.ap a ρ h
  ap d := aux_lem_2753 H _ _
  compat d := H.compat a _ ρ h (aux_sym_10287.aux_decl_282 h pick h1 d).1 (aux_sym_10287.aux_decl_282 h pick h1 d).2
end Star

theorem nonempty_of_derivation_prime_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : AuxStruct20 l D) (j : A.I)
    {a ρ : PadicAlgCl p} (h : aux_sym_7570 (A.c j) a ρ) (pick : PadicAlgCl p → PadicAlgCl p)
    (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (AuxStruct101 (A.c j) (pick b) ∨ pick b = 0))
    (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b') : Nonempty (NormStruct A j a ρ pick) := by
  refine ⟨{
    S := aux_sym_10287.star (A.H j) h pick h1 h2
    aux_sym_2728 := aux_sym_10287.aux_sym_1771 pick
    top := none
    aux_sym_9054 := aux_sym_10287.aux_sym_9054 pick h1 h2
    aux_sym_6643 := rfl
    side := fun d => ⟨?_, rfl⟩
    fld_108 := rfl
    norm_fld_2 := fun b hb => by rw [aux_sym_10287.aux_sym_9054, dif_pos hb]; exact ⟨Option.some_ne_none _, rfl⟩
    all := ?_ }⟩
  · have key : AuxNs421 A j (aux_sym_10287.aux_sym_1771 pick d) ρ (Option.isNone d) (aux_sym_10287.aux_decl_88 (A.H j) h pick h1 d) := fun g hg => by
      obtain ⟨-, e1, e2, -⟩ := aux_ne_zero_lem_376 (A.H j) (aux_sym_10287.aux_decl_282 h pick h1 d).1 (Option.isNone d) hg
      rw [aux_sym_9112, ← e1] at e2
      exact e2
    convert key using 1
    · rcases d with _ | b
      · exact decide_eq_true rfl
      · exact decide_eq_false (Option.some_ne_none _)
    · rfl
  · rintro (_ | ⟨b, hb, e⟩) hd
    · exact absurd rfl hd
    · refine ⟨hb, ?_⟩
      show _ = aux_sym_10287.aux_sym_9054 pick h1 h2 b
      rw [aux_sym_10287.aux_sym_9054, dif_pos hb]
      exact congrArg some (Subtype.ext e.symm)

end AuxNs3877

end aux_sym_5167.AuxNs899
