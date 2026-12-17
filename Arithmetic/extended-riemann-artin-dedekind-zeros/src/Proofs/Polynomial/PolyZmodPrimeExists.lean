module
public import Proofs.Polynomial.PolyZmodPrimeEq5

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6564

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

private theorem poly_exists_of_finset_lem_2 {k : Type} [Field k] (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) :
    ∃ f g : k[X], auxDef_13083 a N f g := by
  set S := {x | ∃ f g : k[X], IsCoprime f g ∧ aux_sym_2569 a N f g = x}
  have aux_sym_8036 : S.Nonempty := ⟨_, 1, 0, isCoprime_one_left, rfl⟩
  have aux_sym_7917 : BddAbove S := ⟨_, by rintro _ ⟨f, g, -, rfl⟩; exact aux_sym_2644 a N f g⟩
  obtain ⟨f, g, hc, hfg⟩ := Int.csSup_mem aux_sym_8036 aux_sym_7917
  exact ⟨f, g, hc, fun f' g' h' => hfg ▸ le_csSup aux_sym_7917 ⟨f', g', h', rfl⟩⟩

section auxDef_2810
theorem of_zmod_finset_lem_3 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : aux_sym_2569 (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * aux_sym_2569 a N f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', mul_assoc, expand_mul, eq_of_zmod_finset_lem, ih]

theorem eq_of_zmod_lem_28 (f g : (ZMod p)[X]) (j : ℕ) :
    polyCoeffEvalDef_11 (expand _ (p ^ j) f) (expand _ (p ^ j) g) = polyCoeffEvalDef_11 f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', expand_mul, eq_of_zmod_lem_9, ih]

theorem aux_lem_32391 (ha : ∀ v, Even (a v)) (h : auxDef_13083 a N f g) (j : ℕ) :
    auxDef_13083 (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa [expand_one] using h
  | succ j ih => simpa [pow_succ', mul_assoc, expand_mul] using of_zmod_finset_lem_18 (fun v => (ha v).mul_left _) ih

theorem aux_eq_lem_1651 (ha : ∀ v, Even (a v)) (j : ℕ) : polyFinsetDef_2 (fun v => p ^ j * a v) N = p ^ j * polyFinsetDef_2 a N := by
  obtain ⟨f, g, h⟩ := poly_exists_of_finset_lem_2 a N
  rw [aux_eq_lem_12561 (aux_lem_32391 ha h j), aux_eq_lem_12561 h, of_zmod_finset_lem_3]
end auxDef_2810

section auxDef_515
theorem aux_lt_lem_883 (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e

theorem sum_le_lem_339 {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have hP := aux_lt_lem_883 (p := p) (e + j)
  have key : ∀ u w : ℝ, u / p ^ (e + j) - w / p ^ e = (u - p ^ j * w) / p ^ (e + j) := fun u w => by
    rw [pow_add]; field_simp [(aux_lt_lem_883 (p := p) e).ne', (aux_lt_lem_883 (p := p) j).ne']
  simp_rw [key, abs_div, abs_of_pos hP, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hP.le

theorem sum_le_lem_165 (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(polyFinsetDef_2 a' N : ℝ) / p ^ (e + j) - polyFinsetDef_2 a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply sum_le_lem_339
  rw [← aux_eq_lem_1651 ha j]
  exact sum_le_lem_285 ha' fun v => (ha v).mul_left _

theorem sum_le_of_zmod_lem_5 (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(aux_sym_2569 a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - aux_sym_2569 a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply sum_le_lem_339
  rw [← of_zmod_finset_lem_3]
  unfold aux_sym_2569 auxDef_1133
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  unfold aux_sym_2126
  split_ifs
  · exact le_rfl
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm (_ : ℤ), max_self]
end auxDef_515

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem of_zmod_lem_112 (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

omit [Fact p.Prime] in
private theorem le_of_zmod_lem_13 (e : ℕ) (v : OnePoint (ZMod p)) :
    (wt p ω e v : ℝ) ≤ p ^ e * ω v ∧ (p : ℝ) ^ e * ω v < wt p ω e v + 2 := by
  have h1 := NNReal.coe_le_coe.mpr (Nat.floor_le (show (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2 from zero_le))
  have h2 := NNReal.coe_lt_coe.mpr (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  push_cast at h1 h2
  unfold wt; push_cast; constructor <;> linarith

theorem aux_sym_6537 (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  rw [div_le_iff₀ (aux_lt_lem_883 e)]; linarith [(le_of_zmod_lem_13 ω e v).1]

theorem le_of_zmod_lem_72 (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  rw [le_div_iff₀ (aux_lt_lem_883 e), sub_mul, div_mul_cancel₀ _ (aux_lt_lem_883 e).ne']
  linarith [(le_of_zmod_lem_13 ω e v).2]

theorem aux_sym_7972 (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem tendsto_nhds_of_zmod_lem_2 (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub (aux_sym_7972 (p := p) 2))
    tendsto_const_nhds (le_of_zmod_lem_72 ω · v) (aux_sym_6537 ω · v)

omit [Fact p.Prime] in
theorem aux_lem_18987 (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v; simp only [wt, pow_succ, mul_assoc]

theorem tendsto_filter_lem_4 (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem tendsto_nhds_mem_of_zmod_lem_2 (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) :=
  tendsto_finsetSum N fun v _ => (((tendsto_nhds_of_zmod_lem_2 ω v).comp (tendsto_filter_lem_4 e)).sub tendsto_const_nhds).abs

theorem tendsto_nhds_mem_of_zmod_lem (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum N fun v _ => ((tendsto_nhds_of_zmod_lem_2 ω v).sub (tendsto_nhds_of_zmod_lem_2 ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

private theorem dist_card_le_of_zmod_lem_8 (N : Finset (OnePoint (ZMod p))) {e m : ℕ} (hm : e ≤ m) :
    dist ((polyFinsetDef_2 (wt p ω m) N : ℝ) / p ^ m) (polyFinsetDef_2 (wt p ω e) N / p ^ e) ≤ N.card * (2 / p ^ e) := by
  rw [Real.dist_eq]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine (sum_le_lem_165 (of_zmod_lem_112 ω e) (of_zmod_lem_112 ω _) e j).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_sub_le_iff.2 ?_).trans_eq (nsmul_eq_mul _ _)
  have hle : 2 / (p : ℝ) ^ (e + j) ≤ 2 / p ^ e := by
    gcongr
    exacts [aux_lt_lem_883 e, by exact_mod_cast (Fact.out : p.Prime).one_lt.le]
  constructor <;> linarith [aux_sym_6537 ω (e + j) v, le_of_zmod_lem_72 ω (e + j) v, aux_sym_6537 ω e v, le_of_zmod_lem_72 ω e v]

theorem tendsto_nhds_exists_of_zmod_lem (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (polyFinsetDef_2 (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (polyFinsetDef_2 (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0 (fun e => 2 * (N.card * (2 / (p : ℝ) ^ e))) (fun n m e hn hm => ?_) ?_
    · rw [two_mul]
      exact (dist_triangle_right _ _ _).trans (add_le_add (dist_card_le_of_zmod_lem_8 ω N hn) (dist_card_le_of_zmod_lem_8 ω N hm))
    · simpa using ((aux_sym_7972 (p := p) 2).const_mul (N.card : ℝ)).const_mul 2
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨⟨δ, ge_of_tendsto' hδ fun e => div_nonneg ?_ (aux_lt_lem_883 e).le⟩, hδ⟩
  obtain ⟨f, g, h⟩ := poly_exists_of_finset_lem_2 (wt p ω e) N
  exact_mod_cast aux_eq_lem_12561 h ▸ aux_sym_3894 (of_zmod_lem_112 ω e) h

theorem eventually_filter_eq_of_zmod_lem (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < aux_sym_2569 a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, auxDef_13083 (wt p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, polyCoeffEvalDef_11 (F m) (G m) = polyCoeffEvalDef_11 f g := by
  obtain ⟨J, aux_sym_5952⟩ := eventually_atTop.1 ((tendsto_nhds_mem_of_zmod_lem_2 ω (fun v => (a v : ℝ) / p ^ e) e).eventually
    (gt_mem_nhds hlt))
  refine eventually_atTop.2 ⟨e + J, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ m by omega)
  have hd := (abs_le.1 (sum_le_of_zmod_lem_5 (N := N) a (wt p ω (e + j)) f g e j)).1
  have hpos := (div_pos_iff_of_pos_right (aux_lt_lem_883 (e + j))).1 (by linarith [aux_sym_5952 j (by omega)])
  rw [aux_eq_lem_396 (of_zmod_lem_112 ω _) (hFG _) (by simpa using h.map (expand (ZMod p) (p ^ j)).toRingHom)
    (by exact_mod_cast hpos), eq_of_zmod_lem_28]

theorem zmod_eventually_eq_of_tendsto_lem {δ : ℝ} (hδ : Tendsto (fun e => (polyFinsetDef_2 (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, auxDef_13083 (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, polyCoeffEvalDef_11 (F m) (G m) = φ := by
  obtain ⟨e, he1, aux_sym_5187⟩ := ((hδ.eventually (lt_mem_nhds (half_lt_self h0))).and
    ((aux_sym_7972 (p := p) (N.card * 2)).eventually (gt_mem_nhds (half_pos h0)))).exists
  obtain ⟨f, g, hb⟩ := poly_exists_of_finset_lem_2 (wt p ω e) N
  refine ⟨polyCoeffEvalDef_11 f g, fun F G hFG => eventually_filter_eq_of_zmod_lem (a := wt p ω e) (e := e) ω hb.1 ?_ hFG⟩
  rw [aux_eq_lem_12561 hb] at he1
  have : ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e| ≤ N.card * (2 / p ^ e) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_sub_le_iff.2 ⟨?_, ?_⟩).trans_eq (nsmul_eq_mul _ _) <;>
      linarith [aux_sym_6537 ω e v, le_of_zmod_lem_72 ω e v, div_pos two_pos (aux_lt_lem_883 (p := p) e)]
  rw [mul_div_assoc] at aux_sym_5187; linarith

theorem zmod_exists_lem_2 (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, auxDef_13083 (wt p ω m) N (F m) (G m) := by
  choose F G h using fun m => poly_exists_of_finset_lem_2 (wt p ω m) N
  exact ⟨F, G, h⟩
end Limit

end aux_sym_4249.aux_sym_1256.AuxNs6564
