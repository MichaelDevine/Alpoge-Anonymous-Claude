module

public import Proofs.Polynomial.PolyZmodPrimeEq

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6564

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

section auxDef_2810
theorem of_zmod_finset_lem_3 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : aux_sym_2569 (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * aux_sym_2569 a N f g := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := eq_of_zmod_finset_lem (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g)
    simp only [expand_expand, ← mul_assoc, ← pow_succ', ih] at h
    exact h

theorem eq_of_zmod_lem_28 (f g : (ZMod p)[X]) (j : ℕ) :
    polyCoeffEvalDef_11 (expand _ (p ^ j) f) (expand _ (p ^ j) g) = polyCoeffEvalDef_11 f g := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', ← expand_expand, ← expand_expand, eq_of_zmod_lem_9, ih]

theorem aux_lem_32391 (ha : ∀ v, Even (a v)) (h : auxDef_13083 a N f g) (j : ℕ) :
    auxDef_13083 (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h := of_zmod_finset_lem_18 (fun v => (ha v).mul_left (p ^ j)) ih
    simp only [expand_expand, ← mul_assoc, ← pow_succ'] at h
    exact h

theorem aux_eq_lem_1651 (ha : ∀ v, Even (a v)) (j : ℕ) : polyFinsetDef_2 (fun v => p ^ j * a v) N = p ^ j * polyFinsetDef_2 a N := by
  obtain ⟨f, g, h, -⟩ := aux_lem_23328 a ha N
  rw [aux_eq_lem_12561 (aux_lem_32391 ha h j), of_zmod_finset_lem_3, aux_eq_lem_12561 h]
end auxDef_2810

section auxDef_515
theorem aux_lt_lem_883 (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem sum_le_lem_339 {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have he := aux_lt_lem_883 (p := p) e
  have hj := aux_lt_lem_883 (p := p) j
  have hs : ∀ s t : ℝ, |s / p ^ (e + j) - t / p ^ e| = |s - p ^ j * t| / p ^ (e + j) := fun s t => by
    rw [← abs_of_pos (aux_lt_lem_883 (p := p) (e + j)), ← abs_div, abs_of_pos (aux_lt_lem_883 (p := p) (e + j)), pow_add]
    congr 1
    field_simp
  simp only [hs, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (aux_lt_lem_883 _).le
  exact_mod_cast h

theorem sum_le_lem_165 (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(polyFinsetDef_2 a' N : ℝ) / p ^ (e + j) - polyFinsetDef_2 a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine sum_le_lem_339 ?_
  rw [← aux_eq_lem_1651 ha j]
  exact sum_le_lem_285 ha' fun v => (ha v).mul_left _

theorem sum_le_of_zmod_lem_5 (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(aux_sym_2569 a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - aux_sym_2569 a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine sum_le_lem_339 ?_
  rw [← of_zmod_finset_lem_3]
  exact sum_le_of_poly_finset_lem_9 _ _ N _ _
end auxDef_515

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem of_zmod_lem_112 (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

theorem aux_sym_6537 (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [div_le_iff₀ (aux_lt_lem_883 e), wt]
  push_cast at h ⊢
  linarith

theorem le_of_zmod_lem_72 (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  have h : (((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (aux_lt_lem_883 e), wt]
  push_cast at h ⊢
  linarith

theorem aux_sym_7972 (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem tendsto_nhds_of_zmod_lem_2 (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) := by
  have h : Tendsto (fun e : ℕ => (ω v : ℝ) - 2 / p ^ e) atTop (𝓝 (ω v)) := by
    simpa using tendsto_const_nhds.sub (aux_sym_7972 (p := p) 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun e => le_of_zmod_lem_72 ω e v) fun e => aux_sym_6537 ω e v

omit [Fact p.Prime] in
theorem aux_lem_18987 (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v
  simp only [wt, pow_succ, mul_assoc]

theorem tendsto_filter_lem_4 (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem tendsto_nhds_mem_of_zmod_lem_2 (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) := by
  refine tendsto_finsetSum _ fun v _ => Tendsto.abs (Tendsto.sub_const ?_ _)
  exact (tendsto_nhds_of_zmod_lem_2 ω v).comp (tendsto_filter_lem_4 e)

theorem tendsto_nhds_mem_of_zmod_lem (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum _ fun v _ => ((tendsto_nhds_of_zmod_lem_2 ω v).sub (tendsto_nhds_of_zmod_lem_2 ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

theorem tendsto_nhds_exists_of_zmod_lem (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (polyFinsetDef_2 (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (polyFinsetDef_2 (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0' (fun e => (N.card * 2 : ℝ) / p ^ e) (fun e m hm => ?_) (aux_sym_7972 _)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [dist_comm, Real.dist_eq]
    refine (sum_le_lem_165 (of_zmod_lem_112 ω e) (of_zmod_lem_112 ω (e + j)) e j).trans ?_
    rw [mul_div_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_le.2 ?_
    have h2 : (2 : ℝ) / p ^ (e + j) ≤ 2 / p ^ e :=
      div_le_div_of_nonneg_left zero_le_two (aux_lt_lem_883 e)
        (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) hm)
    constructor <;> linarith [aux_sym_6537 ω e v, le_of_zmod_lem_72 ω e v, aux_sym_6537 ω (e + j) v, le_of_zmod_lem_72 ω (e + j) v]
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  have h0 : 0 ≤ δ := by
    refine ge_of_tendsto' hδ fun e => div_nonneg ?_ (aux_lt_lem_883 e).le
    obtain ⟨f, g, h, h0⟩ := aux_lem_23328 _ (of_zmod_lem_112 ω e) N
    rw [aux_eq_lem_12561 h]
    exact_mod_cast h0
  exact ⟨⟨δ, h0⟩, hδ⟩

theorem eventually_filter_eq_of_zmod_lem (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < aux_sym_2569 a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, auxDef_13083 (wt p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, polyCoeffEvalDef_11 (F m) (G m) = polyCoeffEvalDef_11 f g := by
  obtain ⟨j₀, aux_sym_1391⟩ := eventually_atTop.1 ((tendsto_nhds_mem_of_zmod_lem_2 ω _ e).eventually_lt_const hlt)
  refine eventually_atTop.2 ⟨e + j₀, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hm)
  have h1 := aux_sym_1391 j (by omega)
  have h2 := (abs_le.1 (sum_le_of_zmod_lem_5 (N := N) a (wt p ω (e + j)) f g e j)).1
  have h3 : (0 : ℝ) < (aux_sym_2569 (wt p ω (e + j)) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) := by
    linarith
  rw [← eq_of_zmod_lem_28 f g j]
  refine aux_eq_lem_396 (of_zmod_lem_112 ω _) (hFG _) (h.map (expand (ZMod p) (p ^ j)).toRingHom) ?_
  exact_mod_cast (div_pos_iff_of_pos_right (aux_lt_lem_883 _)).1 h3

theorem zmod_eventually_eq_of_tendsto_lem {δ : ℝ} (hδ : Tendsto (fun e => (polyFinsetDef_2 (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, auxDef_13083 (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, polyCoeffEvalDef_11 (F m) (G m) = φ := by
  have hz : Tendsto (fun e => ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e|) atTop (𝓝 0) := by
    simpa [abs_sub_comm] using tendsto_nhds_mem_of_zmod_lem_2 (N := N) ω (fun v => ω v) 0
  obtain ⟨e, he⟩ := (hz.eventually_lt hδ h0).exists
  obtain ⟨f, g, h, -⟩ := aux_lem_23328 _ (of_zmod_lem_112 ω e) N
  rw [aux_eq_lem_12561 h] at he
  exact ⟨polyCoeffEvalDef_11 f g, fun F G hFG => eventually_filter_eq_of_zmod_lem ω h.1 he hFG⟩

theorem zmod_exists_lem_2 (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, auxDef_13083 (wt p ω m) N (F m) (G m) := by
  choose F G h _ using fun m => aux_lem_23328 _ (of_zmod_lem_112 ω m) N
  exact ⟨F, G, h⟩
end Limit

end aux_sym_4249.aux_sym_1256.AuxNs6564
