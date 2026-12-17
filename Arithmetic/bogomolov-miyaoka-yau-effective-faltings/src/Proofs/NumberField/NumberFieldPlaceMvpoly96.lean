import Proofs.NumberField.NumberFieldPlaceMvpoly72
import Proofs.NumberField.NumberFieldFinrankRingHomLt

open scoped BigOperators
open Classical
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21
open MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

namespace AuxNs2294
variable {F : Type} [Field F] [NumberField F]

section AuxStruct299
variable {r : ℕ}

theorem aux_lem_29233 (h2 : AuxNs4999) (hloc : AuxNs2682) {x : 𝓞 F} (hx : x ∈ numberFieldIdealDef_3 F) : auxDef_11231 2 x := by
  refine h2 _ x (hloc F x fun v e he _ => ?_)
  have aux_sym_6589 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  refine ⟨0, Ideal.absNorm v.asIdeal ^ (e - 1), ?_, Nat.pos_of_ne_zero (pow_ne_zero _ aux_sym_6589), ?_⟩
  · push_cast; exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
  · rw [zero_pow (pow_ne_zero _ aux_sym_6589), sub_zero]; exact Ideal.le_of_dvd he hx

theorem aux_lem_30658 : aux_sym_2211 (1 : 𝓞 F) = 0 := by
  simp [aux_sym_2211, house_eq_sup']

theorem aux_lem_4545 (x y : 𝓞 F) : aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := (AuxNs781.aux_sym_8249 F x y).1

theorem aux_lem_26450 (x : 𝓞 F) (n : ℕ) : aux_sym_2211 (x ^ n) ≤ n * aux_sym_2211 x := by
  induction n with
  | zero => simp [aux_lem_30658]
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [aux_lem_4545 (x ^ n) x]

theorem sum_prod_lem_17 (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) : aux_sym_2211 (∏ i ∈ s, g i) ≤ ∑ i ∈ s, aux_sym_2211 (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [aux_lem_30658]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    linarith [aux_lem_4545 (g i) (∏ i ∈ s, g i)]

theorem aux_lem_136 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_61 v (x * y) = aux_sym_61 v x + aux_sym_61 v y := by
  unfold aux_sym_61
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy

theorem aux_lem_603 (v : HeightOneSpectrum (𝓞 F)) : aux_sym_61 v (1 : 𝓞 F) = 0 := by
  unfold aux_sym_61; rw [Ideal.span_singleton_one]
  have h_step_13830 : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit h_step_13830 (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))

theorem aux_lem_108 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : aux_sym_61 v (x ^ n) = n * aux_sym_61 v x := by
  induction n with
  | zero => simp [aux_lem_603]
  | succ n ih => rw [pow_succ, aux_lem_136 v (pow_ne_zero _ hx) hx, ih]; ring

theorem prod_of_finset_lem_6 (v : HeightOneSpectrum (𝓞 F)) (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) (hg : ∀ i, g i ≠ 0) :
    aux_sym_61 v (∏ i ∈ s, g i) = ∑ i ∈ s, aux_sym_61 v (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [aux_lem_603]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, aux_lem_136 v (hg i) (Finset.prod_ne_zero_iff.2 fun j _ => hg j), ih]

theorem aux_mem_lem_897 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ aux_sym_61 v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

theorem aux_ne_zero_lem_5 (f : aux_sym_371 r) : f.e ≠ 0 := by
  rcases f with f | f <;> simp [aux_sym_371.e]

def aux_sym_1139 (f : aux_sym_371 r) : AuxNs4792 r → AuxNs4792 r := Sum.map id fun x => (f, x.2)

theorem aux_eq_lem_13932 (f : aux_sym_371 r) (i : Fin 5) : rename (aux_sym_1139 f) (f.aux_sym_2394 i) = f.aux_sym_2394 i := by
  simp [aux_sym_371.aux_sym_2394, aux_sym_1139]

theorem aux_eq_lem_13024 (f : aux_sym_371 r) : rename (aux_sym_1139 f) f.aux_decl_90 = f.aux_decl_90 := by
  unfold aux_sym_371.aux_decl_90; generalize f.aux_sym_288 = j; fin_cases j <;> simp [aux_sym_1139]

theorem aux_eq_lem_13389 (f : aux_sym_371 r) : rename (aux_sym_1139 f) f.snd = f.snd := by
  unfold aux_sym_371.snd; generalize f.aux_sym_288 = j; fin_cases j <;> simp [aux_sym_1139]

theorem aux_eq_lem_4215 (f : aux_sym_371 r) : rename (aux_sym_1139 f) f.aux_sym_303 = f.aux_sym_303 := by
  unfold aux_sym_371.aux_sym_303; split_ifs <;> simp [aux_eq_lem_13932]

theorem aux_eq_lem_985 (f : aux_sym_371 r) : rename (aux_sym_1139 f) f.top = f.top := by
  unfold aux_sym_371.top; split_ifs <;> simp [aux_eq_lem_13932, aux_eq_lem_13024, aux_eq_lem_13389]

theorem aux_eq_lem_10044 (f : aux_sym_371 r) : rename (aux_sym_1139 f) f.aux_sym_282 = f.aux_sym_282 := by
  simp [aux_sym_371.aux_sym_282, aux_eq_lem_13932, aux_eq_lem_985, aux_eq_lem_4215, aux_eq_lem_13389]

theorem aux_eq_lem_5052 (f : aux_sym_371 r) (s : Fin 6) : rename (aux_sym_1139 f) (f.aux_sym_198 s) = f.aux_sym_198 s := by
  fin_cases s <;> simp [aux_sym_371.aux_sym_198, aux_eq_lem_13932, aux_eq_lem_985, aux_eq_lem_13024, aux_eq_lem_13389]

theorem aux_eq_lem_771 (f : aux_sym_371 r) : rename (aux_sym_1139 f) f.lead = f.lead := by
  simp [aux_sym_371.lead, aux_eq_lem_13932, aux_eq_lem_985, aux_eq_lem_4215]


theorem aux_lt_lem_28 (r : ℕ) (hr : 1 ≤ r) : 0 < aux_decl_196 r := by unfold aux_decl_196; omega

theorem aux_lem_621 (r : ℕ) (hr : 1 ≤ r) : 50 * aux_decl_196 r * auxDef_11620 r ≤ auxDef_10076 r := by
  unfold auxDef_10076
  have h1 : 50 ≤ aux_decl_196 r * auxDef_11620 r := by
    unfold aux_decl_196 auxDef_11620; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 50 * aux_decl_196 r * auxDef_11620 r = 50 * (aux_decl_196 r * auxDef_11620 r) := by ring
    _ ≤ (aux_decl_196 r * auxDef_11620 r + 1) ^ 2 := by nlinarith
    _ ≤ (aux_decl_196 r * auxDef_11620 r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem aux_le_lem_10322 (r : ℕ) (hr : 1 ≤ r) : aux_decl_196 r * auxDef_11620 r + 1 ≤ auxDef_10076 r := by
  unfold auxDef_10076; exact Nat.le_self_pow (by norm_num) _

theorem aux_lem_576 (r : ℕ) (hr : 1 ≤ r) : 250000 * r + 1 ≤ auxDef_10076 r := by
  have := aux_le_lem_10322 r hr
  have h_step_21241 : 8 ≤ auxDef_11620 r := by unfold auxDef_11620; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  unfold aux_decl_196 at this; nlinarith

theorem aux_lem_13978 (r : ℕ) (hr : 1 ≤ r) : 3 * aux_decl_196 r * auxDef_11620 r + 12 ≤ auxDef_10076 r := by
  unfold auxDef_10076
  have h1 : 50 ≤ aux_decl_196 r * auxDef_11620 r := by
    unfold aux_decl_196 auxDef_11620; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 3 * aux_decl_196 r * auxDef_11620 r + 12 = 3 * (aux_decl_196 r * auxDef_11620 r) + 12 := by ring
    _ ≤ (aux_decl_196 r * auxDef_11620 r + 1) ^ 2 := by nlinarith
    _ ≤ (aux_decl_196 r * auxDef_11620 r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem aux_sym_2272 (r : ℕ) (hr : 1 ≤ r) (f : aux_sym_371 r) : f.e < auxDef_10076 r := by
  have hD : r ^ 2 ≤ aux_decl_196 r * auxDef_11620 r := by
    unfold aux_decl_196 auxDef_11620; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  have := aux_le_lem_10322 r hr
  have he : f.e ≤ r ^ 2 := by
    rcases f with ⟨_, _, i, _⟩ | j
    · simp only [aux_sym_371.e, Sum.elim_inl]; exact i.isLt
    · simp only [aux_sym_371.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)
  omega
end AuxStruct299

def top (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : Fin 3 :=
  (Finset.univ.exists_max_image (fun i => aux_sym_61 v (![a, b, a + b] i)) Finset.univ_nonempty).choose

theorem aux_sym_232 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (i : Fin 3) :
    aux_sym_61 v (![a, b, a + b] i) ≤ aux_sym_61 v (![a, b, a + b] (top a b v)) :=
  (Finset.univ.exists_max_image (fun i => aux_sym_61 v (![a, b, a + b] i)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

def low (a b : 𝓞 F) (v : InfinitePlace F) : Fin 3 :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose

theorem aux_sym_7602 (a b : 𝓞 F) (v : InfinitePlace F) (i : Fin 3) :
    v ((![a, b, a + b] (low a b v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F) :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

def aux_sym_5624 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  aux_sym_61 v (![a, b, a + b] (top a b v)) - aux_sym_61 v (![b, a, a] (top a b v))

theorem aux_lem_1211 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (j : Fin 3) :
    ∃ i, ![b, a, a] j = ![a, b, a + b] i := by
  fin_cases j
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩

theorem aux_eq_lem_3611 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    aux_sym_61 v (![a, b, a + b] (top a b v)) = aux_sym_61 v (![b, a, a] (top a b v)) + aux_sym_5624 a b v := by
  obtain ⟨i, hi⟩ := aux_lem_1211 a b v (top a b v)
  have := aux_sym_232 a b v i
  rw [← hi] at this
  unfold aux_sym_5624
  omega

def aux_sym_5528 (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (Ideal.finite_factors (I := Ideal.span {a * b * (a + b)}) (by simpa using h)).toFinset

theorem aux_iff_lem_533 (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ aux_sym_5528 a b h ↔ a * b * (a + b) ∈ v.asIdeal := by
  simp [aux_sym_5528, Ideal.dvd_span_singleton]


theorem aux_le_lem_5105 (r d ht θ finrankIdealLogDef_6 finrankLogDef_3 aux_sym_5618 AuxNs6524 SL h_step_5545 h_step_6034 h_step_42708 P : ℝ) (hr : 10 ≤ r) (hd : 0 < d) (hθ : θ ≤ 500 * ht)
    (h_step_43670 : 40 * r ^ 2 ≤ ht) (hineq : finrankIdealLogDef_6 + (1 + 2 / r) * finrankLogDef_3 ≤ (1 / 2 - 4 / r) * ht) (hSM : 0 ≤ aux_sym_5618) (hP : 0 ≤ P)
    (hL : r * SL ≤ r * h_step_6034 + (r + 2) * h_step_42708 + aux_sym_5618) (aux_sym_2099 : h_step_6034 ≤ d * finrankIdealLogDef_6) (hδ : h_step_42708 ≤ d * finrankLogDef_3)
    (hX : d * (θ - ht - 4) ≤ AuxNs6524) (hM : d * (3 * ht - 8) ≤ aux_sym_5618 + P) (hN : h_step_5545 + P ≤ d * (3 * θ)) :
    d * ((250000 * r + 1 + 4) * θ) ≤ 100000 * r * aux_sym_5618 + (250000 * r - 1 / 2) * AuxNs6524 - (100000 * r + 3) * SL -
      6 * h_step_5545 + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d := by
  have hr0 : 0 < r := by linarith
  have h_step_54839 : r * finrankIdealLogDef_6 + (r + 2) * finrankLogDef_3 ≤ (r / 2 - 4) * ht := by
    have := mul_le_mul_of_nonneg_left hineq hr0.le
    have e1 : r * (finrankIdealLogDef_6 + (1 + 2 / r) * finrankLogDef_3) = r * finrankIdealLogDef_6 + (r + 2) * finrankLogDef_3 := by field_simp; try ring
    have e2 : r * ((1 / 2 - 4 / r) * ht) = (r / 2 - 4) * ht := by field_simp; try ring
    linarith
  have hL2 : r * SL ≤ d * ((r / 2 - 4) * ht) + aux_sym_5618 := by
    have h1 : r * h_step_6034 ≤ r * (d * finrankIdealLogDef_6) := mul_le_mul_of_nonneg_left aux_sym_2099 hr0.le
    have h2 : (r + 2) * h_step_42708 ≤ (r + 2) * (d * finrankLogDef_3) := mul_le_mul_of_nonneg_left hδ (by linarith)
    have h3 : d * (r * finrankIdealLogDef_6 + (r + 2) * finrankLogDef_3) ≤ d * ((r / 2 - 4) * ht) := mul_le_mul_of_nonneg_left h_step_54839 hd.le
    ring_nf at h1 h2 h3 hL ⊢
    linarith
  have h_step_40671 : 0 ≤ ht := by nlinarith [sq_nonneg r]
  suffices h : r * (d * ((250000 * r + 1 + 4) * θ)) ≤ r * (100000 * r * aux_sym_5618 + (250000 * r - 1 / 2) * AuxNs6524 -
      (100000 * r + 3) * SL - 6 * h_step_5545 + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d) from
    le_of_mul_le_mul_left h hr0
  have c0 : 0 ≤ 100000 * r ^ 2 - 100003 * r := by nlinarith
  have aux_sym_5336 : (100000 * r ^ 2 - 100003 * r) * (d * (3 * ht - 8)) ≤ (100000 * r ^ 2 - 100003 * r) * (aux_sym_5618 + P) :=
    mul_le_mul_of_nonneg_left hM c0
  have aux_sym_5555 : r * (250000 * r - 1 / 2) * (d * (θ - ht - 4)) ≤ r * (250000 * r - 1 / 2) * AuxNs6524 :=
    mul_le_mul_of_nonneg_left hX (by nlinarith)
  have aux_sym_3657 : (100000 * r + 3) * (r * SL) ≤ (100000 * r + 3) * (d * ((r / 2 - 4) * ht) + aux_sym_5618) :=
    mul_le_mul_of_nonneg_left hL2 (by linarith)
  have aux_sym_9236 : 6 * r * (h_step_5545 + P) ≤ 6 * r * (d * (3 * θ)) := mul_le_mul_of_nonneg_left hN (by linarith)
  have aux_sym_4183 : 0 ≤ (3 * r - 3) * aux_sym_5618 := mul_nonneg (by linarith) hSM
  have aux_sym_7150 : 0 ≤ 6 * r * P := by positivity
  have aux_sym_9378 : d * ((47 / 2) * r * θ) ≤ d * ((47 / 2) * r * (500 * ht)) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have aux_sym_7587 : d * (88240 * r * (40 * r ^ 2)) ≤ d * (88240 * r * ht) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have aux_sym_1301 : d * (1800020 * r ^ 2) ≤ d * (2929600 * r ^ 3) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have aux_sym_1847 : 0 ≤ d * (800026 * r + 12 * ht) := by positivity
  ring_nf at aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183 aux_sym_7150 aux_sym_9378 aux_sym_7587 aux_sym_1301 aux_sym_1847 ⊢
  linarith

end AuxNs2294
end aux_sym_5167.Flat.AuxNs21
