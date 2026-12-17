module
public import Proofs.Measure.MeasurePolyZmodLt2
public import Proofs.Polynomial.PolyZmodPrime7

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs1091

namespace PolyZmodNs

theorem aux_le_lem_6311 (a b : ℤ) : min a (2 * b - a) ≤ b := by
  rcases le_total a b with h | h
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (by linarith)

section Field

variable {k : Type} [Field k]

theorem sum_le_of_poly_finset_lem_2 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    aux_sym_2569 a N f g ≤ ∑ v ∈ N, (a v : ℤ) - 2 * (aux_sym_6382 f g : ℤ) := by
  have h : ∑ v ∈ N, aux_sym_2126 (a v) v v f g ≤ ∑ v ∈ N, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => le_of_poly_lem_75 (a v) v v f g
  show ∑ v ∈ N, aux_sym_2126 (a v) (id v) (id v) f g - 2 * (aux_sym_6382 f g : ℤ) ≤ _
  exact sub_le_sub_right h _

theorem poly_exists_of_finset_lem (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) :
    ∃ f g : k[X], auxDef_13083 a N f g := by
  classical
  obtain ⟨m, ⟨f, g, hfg, rfl⟩, hm⟩ :=
    Int.exists_greatest_of_bdd (P := fun z => ∃ f g : k[X], IsCoprime f g ∧ aux_sym_2569 a N f g = z)
      ⟨∑ v ∈ N, (a v : ℤ), by
        rintro z ⟨f, g, -, rfl⟩
        have h1 := sum_le_of_poly_finset_lem_2 a N f g
        have h2 : (0 : ℤ) ≤ (aux_sym_6382 f g : ℤ) := by positivity
        linarith⟩
      ⟨_, 1, 0, isCoprime_one_left, rfl⟩
  exact ⟨f, g, hfg, fun f' g' h' => hm _ ⟨f', g', h', rfl⟩⟩

theorem sum_le_of_poly_finset_lem_6 (a : OnePoint k → ℕ) {N : Finset (OnePoint k)} (hN : N.Nonempty)
    {f g : k[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g = 0) :
    ∃ v ∈ N, aux_sym_2569 a N f g ≤ 2 * (a v : ℤ) - ∑ u ∈ N, (a u : ℤ) := by
  classical
  have aux_sym_8036 : ∀ u, aux_sym_5435 u f g ≠ 0 → aux_sym_2126 (a u) u u f g ≤ -(a u : ℤ) := by
    intro u hu
    rw [eq_of_poly_lem_194 _ _ _ hu]
    have h1 := aux_sym_10210 hu (poly_le_lem_77 u f g) u
    have h2 : (aux_sym_7900 u (aux_sym_6382 f g) (aux_sym_5435 u f g) : ℤ) ≤ 0 := by
      have : aux_sym_7900 u (aux_sym_6382 f g) (aux_sym_5435 u f g) = 0 := by omega
      rw [this]; rfl
    exact min_le_of_right_le (by linarith)
  have aux_sym_3898 : aux_sym_2569 a N f g = ∑ u ∈ N, aux_sym_2126 (a u) u u f g := by
    show ∑ u ∈ N, aux_sym_2126 (a u) (id u) (id u) f g - 2 * (aux_sym_6382 f g : ℤ) = _
    rw [hD]; simp
  by_cases hz : ∃ v ∈ N, aux_sym_5435 v f g = 0
  · obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := hz
    refine ⟨v, aux_sym_6589, ?_⟩
    rw [aux_sym_3898]
    have hs : ∑ u ∈ N, aux_sym_2126 (a u) u u f g ≤
        ∑ u ∈ N, ((if u = v then 2 * (a u : ℤ) else 0) - (a u : ℤ)) := by
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs with huv
      · have := le_of_poly_lem_75 (a u) u u f g
        linarith
      · have := aux_sym_8036 u fun h0 => huv (eq_of_poly_lem_285 h h0 aux_sym_10642)
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos aux_sym_6589] at hs
    exact hs
  · push_neg at hz
    obtain ⟨v, aux_sym_6589⟩ := hN
    refine ⟨v, aux_sym_6589, ?_⟩
    rw [aux_sym_3898]
    have hs : ∑ u ∈ N, aux_sym_2126 (a u) u u f g ≤ ∑ u ∈ N, -(a u : ℤ) :=
      Finset.sum_le_sum fun u hu => aux_sym_8036 u (hz u hu)
    rw [Finset.sum_neg_distrib] at hs
    have : (0 : ℤ) ≤ a v := Int.natCast_nonneg _
    linarith

end Field

variable {p : ℕ} [Fact p.Prime]

theorem sum_le_of_zmod_finset_lem_10 (a : OnePoint (ZMod p) → ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3)
    {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g ≠ 0) :
    ∃ i : ℕ, aux_sym_2569 a N f g ≤ (p : ℤ) ^ i ∧ aux_sym_2569 a N f g ≤ ∑ v ∈ N, (a v : ℤ) - 2 * (p : ℤ) ^ i := by
  classical
  have hl : ∀ v, aux_sym_5435 v f g ≠ 0 := fun v h0 => hD (eq_zero_of_poly_lem_30 h h0)
  have aux_sym_3898 : aux_sym_2569 a N f g = ∑ v ∈ N, min (a v : ℤ) (2 * (aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) : ℤ) - a v) -
      2 * (aux_sym_6382 f g : ℤ) := by
    show ∑ v ∈ N, aux_sym_2126 (a v) (id v) (id v) f g - 2 * (aux_sym_6382 f g : ℤ) = _
    congr 1
    exact Finset.sum_congr rfl fun v _ => eq_of_poly_lem_194 _ _ _ (hl v)
  rw [aux_sym_3898]
  obtain ⟨i, f₀, g₀, rfl, rfl, hc, hW⟩ := aux_ne_zero_lem_754 h hD
  have h_step_19176 : aux_sym_6382 f₀ g₀ ≠ 0 := by
    intro h0; apply hD; rw [aux_sym_4180, h0, mul_zero]
  refine ⟨i, ?_⟩
  simp_rw [of_zmod_lem_195 hc h_step_19176 i, aux_sym_4180]
  have h_step_2868 := card_sum_le_of_poly_lem hW N
  rw [h3] at h_step_2868
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  simp only [Finset.sum_insert (show x ∉ ({y, z} : Finset _) by simp [hxy, hxz]),
    Finset.sum_insert (show y ∉ ({z} : Finset _) by simp [hyz]), Finset.sum_singleton] at h_step_2868 ⊢
  push_cast
  have aux_sym_2439 : (0 : ℤ) ≤ (p : ℤ) ^ i := by positivity
  generalize aux_sym_7900 x (aux_sym_6382 f₀ g₀) (aux_sym_5435 x f₀ g₀) = o₁ at h_step_2868 ⊢
  generalize aux_sym_7900 y (aux_sym_6382 f₀ g₀) (aux_sym_5435 y f₀ g₀) = o₂ at h_step_2868 ⊢
  generalize aux_sym_7900 z (aux_sym_6382 f₀ g₀) (aux_sym_5435 z f₀ g₀) = aux_sym_2174 at h_step_2868 ⊢
  generalize aux_sym_6382 f₀ g₀ = D at h_step_2868 h_step_19176 ⊢
  generalize (p : ℤ) ^ i = q at aux_sym_2439 ⊢
  have hs : (o₁ : ℤ) + o₂ + aux_sym_2174 ≤ 2 * D + 1 := by omega
  have hD1 : (1 : ℤ) ≤ D := by omega
  have hqs := mul_le_mul_of_nonneg_left hs aux_sym_2439
  have h_step_45902 := mul_le_mul_of_nonneg_left hD1 aux_sym_2439
  have m₁ := aux_le_lem_6311 (a x : ℤ) (q * o₁)
  have m₂ := aux_le_lem_6311 (a y : ℤ) (q * o₂)
  have m₃ := aux_le_lem_6311 (a z : ℤ) (q * aux_sym_2174)
  have n₁ := min_le_left (a x : ℤ) (2 * (q * o₁) - a x)
  have n₂ := min_le_left (a y : ℤ) (2 * (q * o₂) - a y)
  have n₃ := min_le_left (a z : ℤ) (2 * (q * aux_sym_2174) - a z)
  constructor <;> nlinarith

theorem le_of_zmod_nnreal_lem_13 {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) {ω : OnePoint (ZMod p) → ℝ≥0}
    (hsum : ∑ v ∈ N, ω v ≤ 1) (h_step_35581 : ∀ v ∈ N, 2 * ω v ≤ ∑ u ∈ N, ω u) (e : ℕ) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) : (aux_sym_2569 (wt p ω e) N f g : ℝ) ≤ 1 / p * (p : ℝ) ^ e + 6 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
  have aux_sym_989 : 0 ≤ 1 / (p : ℝ) * (p : ℝ) ^ e := by positivity
  have h_step_33349 : ∑ v ∈ N, (ω v : ℝ) ≤ 1 := by exact_mod_cast hsum
  have aux_sym_10764 : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => aux_sym_10111 p (ω v) e
  have hlo : (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) + 6 := by
    have hs : ∑ v ∈ N, (p : ℝ) ^ e * (ω v : ℝ) ≤ ∑ v ∈ N, ((wt p ω e v : ℝ) + 2) :=
      Finset.sum_le_sum fun v _ => (lt_of_nnreal_lem_15 p (ω v) e).le
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hN] at hs
    norm_num at hs
    linarith
  by_cases hD : aux_sym_6382 f g = 0
  · obtain ⟨v, aux_sym_6589, hle⟩ :=
      sum_le_of_poly_finset_lem_6 (wt p ω e) (Finset.card_pos.mp (by rw [hN]; norm_num)) h hD
    have h_step_117 : (aux_sym_2569 (wt p ω e) N f g : ℝ) ≤ 2 * (wt p ω e v : ℝ) - ∑ u ∈ N, (wt p ω e u : ℝ) := by
      exact_mod_cast hle
    have hv1 : (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ω v := aux_sym_10111 p (ω v) e
    have ht : 2 * (ω v : ℝ) ≤ ∑ u ∈ N, (ω u : ℝ) := by exact_mod_cast h_step_35581 v aux_sym_6589
    have ht' := mul_le_mul_of_nonneg_left ht hpe.le
    linarith
  · obtain ⟨i, h1, h2⟩ := sum_le_of_zmod_finset_lem_10 (wt p ω e) hN h hD
    have h_step_55855 : (aux_sym_2569 (wt p ω e) N f g : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast h1
    have h_step_7402 : (aux_sym_2569 (wt p ω e) N f g : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) - 2 * (p : ℝ) ^ i := by
      exact_mod_cast h2
    rcases lt_or_ge i e with hi | hi
    · have hpi : (p : ℝ) ^ i * p ≤ (p : ℝ) ^ e := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
      have h3 : (p : ℝ) ^ i ≤ 1 / p * (p : ℝ) ^ e := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]; linarith
      linarith
    · have hpi : (p : ℝ) ^ e ≤ (p : ℝ) ^ i := pow_le_pow_right₀ hp1 hi
      have h3 := mul_le_mul_of_nonneg_left h_step_33349 hpe.le
      linarith

end PolyZmodNs

open PolyZmodNs

variable {p : ℕ} [Fact p.Prime]

theorem le_of_zmod_nnreal_lem_31 (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    {ω : OnePoint (ZMod p) → ℝ≥0} (hsum : ∑ v ∈ N, ω v ≤ 1) (h_step_35581 : ∀ v ∈ N, 2 * ω v ≤ ∑ u ∈ N, ω u) :
    (aux_sym_3839 N ω : ℝ) ≤ 1 / p := by
  have h_step_6270 : ∀ e, ∃ f g : (ZMod p)[X], auxDef_13083 (wt p ω e) N f g := fun e => poly_exists_of_finset_lem _ N
  choose f g hfg using h_step_6270
  have hlim := (tendsto_eventually_lt_of_zmod_lem N ω f g hfg).1
  have hR : Tendsto (fun e : ℕ => 1 / (p : ℝ) + 6 / (p : ℝ) ^ e) atTop (𝓝 (1 / (p : ℝ))) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => 1 / (p : ℝ)) atTop (𝓝 (1 / (p : ℝ)))).add
      (aux_sym_7972 (p := p) 6)
    rwa [add_zero] at this
  refine le_of_tendsto_of_tendsto' hlim hR fun e => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
  have hb := le_of_zmod_nnreal_lem_13 hN hsum h_step_35581 e (hfg e).1
  rw [div_le_iff₀ hpe, add_mul, div_mul_cancel₀ (6 : ℝ) hpe.ne']
  linarith

end aux_sym_10207.Filter
