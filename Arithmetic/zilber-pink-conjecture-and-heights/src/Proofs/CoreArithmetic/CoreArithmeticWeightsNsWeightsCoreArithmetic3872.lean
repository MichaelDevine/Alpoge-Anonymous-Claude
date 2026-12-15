module
public import Proofs.CoreArithmetic.CoreArithmeticWeightsNsExpandCoprimeExists26

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticWeightsNs

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

private theorem core_arithmetic_prop_lem_3872 {k : Type} [Field k] (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) :
    ∃ f g : k[X], IsCoprimeLePred18 a N f g := by
  set S := {x | ∃ f g : k[X], IsCoprime f g ∧ convexMeasureDef_200 a N f g = x}
  have coeff_ne_zero_of_val_lem : S.Nonempty := ⟨_, 1, 0, isCoprime_one_left, rfl⟩
  have supp_coeff_le_of_mvpoly_poly_lem_80 : BddAbove S := ⟨_, by rintro _ ⟨f, g, -, rfl⟩; exact sum_le_lem_344 a N f g⟩
  obtain ⟨f, g, hc, hfg⟩ := Int.csSup_mem coeff_ne_zero_of_val_lem supp_coeff_le_of_mvpoly_poly_lem_80
  exact ⟨f, g, hc, fun f' g' h' => hfg ▸ le_csSup supp_coeff_le_of_mvpoly_poly_lem_80 ⟨f', g', h', rfl⟩⟩

section IsArtinGaloisLePred26
theorem core_arithmetic_eq_of_zmod_lem_16 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : convexMeasureDef_200 (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * convexMeasureDef_200 a N f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', mul_assoc, expand_mul, combinatorics_graph_eq_of_zmod_lem_22, ih]

theorem core_arithmetic_eq_of_zmod_lem_20 (f g : (ZMod p)[X]) (j : ℕ) :
    coeffDef_78 (expand _ (p ^ j) f) (expand _ (p ^ j) g) = coeffDef_78 f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', expand_mul, combinatorics_graph_lt_of_zmod_lem, ih]

theorem core_arithmetic_eq_lem_24984 (ha : ∀ v, Even (a v)) (h : IsCoprimeLePred18 a N f g) (j : ℕ) :
    IsCoprimeLePred18 (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa [expand_one] using h
  | succ j ih => simpa [pow_succ', mul_assoc, expand_mul] using combinatorics_graph_eq_of_zmod_lem_122 (fun v => (ha v).mul_left _) ih

theorem core_arithmetic_eq_lem_2356 (ha : ∀ v, Even (a v)) (j : ℕ) : IsCoprimeAbsExistsPred (fun v => p ^ j * a v) N = p ^ j * IsCoprimeAbsExistsPred a N := by
  obtain ⟨f, g, h⟩ := core_arithmetic_prop_lem_3872 a N
  rw [abs_sum_le_lem_188 (core_arithmetic_eq_lem_24984 ha h j), abs_sum_le_lem_188 h, core_arithmetic_eq_of_zmod_lem_16]
end IsArtinGaloisLePred26

section convexMeasureDef_66
theorem core_arithmetic_le_lem_4584 (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e

theorem abs_sum_le_lem_184 {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have hP := core_arithmetic_le_lem_4584 (p := p) (e + j)
  have key : ∀ u w : ℝ, u / p ^ (e + j) - w / p ^ e = (u - p ^ j * w) / p ^ (e + j) := fun u w => by
    rw [pow_add]; field_simp [(core_arithmetic_le_lem_4584 (p := p) e).ne', (core_arithmetic_le_lem_4584 (p := p) j).ne']
  simp_rw [key, abs_div, abs_of_pos hP, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hP.le

theorem abs_sum_le_lem_82 (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(IsCoprimeAbsExistsPred a' N : ℝ) / p ^ (e + j) - IsCoprimeAbsExistsPred a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply abs_sum_le_lem_184
  rw [← core_arithmetic_eq_lem_2356 ha j]
  exact abs_sum_le_lem_144 ha' fun v => (ha v).mul_left _

theorem abs_sum_le_of_zmod_lem_8 (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(convexMeasureDef_200 a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - convexMeasureDef_200 a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply abs_sum_le_lem_184
  rw [← core_arithmetic_eq_of_zmod_lem_16]
  unfold convexMeasureDef_200 sumDef_72
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  unfold convex_measure_eq_lem_1400
  split_ifs
  · exact le_rfl
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm (_ : ℤ), max_self]
end convexMeasureDef_66

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem zmod_le_lem_60 (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

omit [Fact p.Prime] in
private theorem core_arithmetic_le_of_zmod_lem_2 (e : ℕ) (v : OnePoint (ZMod p)) :
    (wt p ω e v : ℝ) ≤ p ^ e * ω v ∧ (p : ℝ) ^ e * ω v < wt p ω e v + 2 := by
  have h1 := NNReal.coe_le_coe.mpr (Nat.floor_le (show (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2 from zero_le))
  have h2 := NNReal.coe_lt_coe.mpr (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  push_cast at h1 h2
  unfold wt; push_cast; constructor <;> linarith

theorem core_arithmetic_le_lem_4040 (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  rw [div_le_iff₀ (core_arithmetic_le_lem_4584 e)]; linarith [(core_arithmetic_le_of_zmod_lem_2 ω e v).1]

theorem core_arithmetic_le_of_zmod_lem_18 (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  rw [le_div_iff₀ (core_arithmetic_le_lem_4584 e), sub_mul, div_mul_cancel₀ _ (core_arithmetic_le_lem_4584 e).ne']
  linarith [(core_arithmetic_le_of_zmod_lem_2 ω e v).2]

theorem tendsto_prime_eq_lem_8 (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem tendsto_eq_of_zmod_lem_6 (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub (tendsto_prime_eq_lem_8 (p := p) 2))
    tendsto_const_nhds (core_arithmetic_le_of_zmod_lem_18 ω · v) (core_arithmetic_le_lem_4040 ω · v)

omit [Fact p.Prime] in
theorem linear_recurrence_prop_lem_98 (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v; simp only [wt, pow_succ, mul_assoc]

theorem tendsto_eq_of_abs_lem_6 (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem tendsto_abs_mem_of_zmod_lem_2 (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) :=
  tendsto_finsetSum N fun v _ => (((tendsto_eq_of_zmod_lem_6 ω v).comp (tendsto_eq_of_abs_lem_6 e)).sub tendsto_const_nhds).abs

theorem tendsto_abs_mem_of_zmod_lem (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum N fun v _ => ((tendsto_eq_of_zmod_lem_6 ω v).sub (tendsto_eq_of_zmod_lem_6 ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

private theorem card_le_of_zmod_lem_2 (N : Finset (OnePoint (ZMod p))) {e m : ℕ} (hm : e ≤ m) :
    dist ((IsCoprimeAbsExistsPred (wt p ω m) N : ℝ) / p ^ m) (IsCoprimeAbsExistsPred (wt p ω e) N / p ^ e) ≤ N.card * (2 / p ^ e) := by
  rw [Real.dist_eq]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine (abs_sum_le_lem_82 (zmod_le_lem_60 ω e) (zmod_le_lem_60 ω _) e j).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_sub_le_iff.2 ?_).trans_eq (nsmul_eq_mul _ _)
  have hle : 2 / (p : ℝ) ^ (e + j) ≤ 2 / p ^ e := by
    gcongr
    exacts [core_arithmetic_le_lem_4584 e, by exact_mod_cast (Fact.out : p.Prime).one_lt.le]
  constructor <;> linarith [core_arithmetic_le_lem_4040 ω (e + j) v, core_arithmetic_le_of_zmod_lem_18 ω (e + j) v, core_arithmetic_le_lem_4040 ω e v, core_arithmetic_le_of_zmod_lem_18 ω e v]

theorem tendsto_eq_of_zmod_lem_2 (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (IsCoprimeAbsExistsPred (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (IsCoprimeAbsExistsPred (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0 (fun e => 2 * (N.card * (2 / (p : ℝ) ^ e))) (fun n m e hn hm => ?_) ?_
    · rw [two_mul]
      exact (dist_triangle_right _ _ _).trans (add_le_add (card_le_of_zmod_lem_2 ω N hn) (card_le_of_zmod_lem_2 ω N hm))
    · simpa using ((tendsto_prime_eq_lem_8 (p := p) 2).const_mul (N.card : ℝ)).const_mul 2
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨⟨δ, ge_of_tendsto' hδ fun e => div_nonneg ?_ (core_arithmetic_le_lem_4584 e).le⟩, hδ⟩
  obtain ⟨f, g, h⟩ := core_arithmetic_prop_lem_3872 (wt p ω e) N
  exact_mod_cast abs_sum_le_lem_188 h ▸ combinatorics_graph_le_lem_1016 (zmod_le_lem_60 ω e) h

theorem core_arithmetic_eventually_of_coprime_abs_lem (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < convexMeasureDef_200 a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, IsCoprimeLePred18 (wt p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, coeffDef_78 (F m) (G m) = coeffDef_78 f g := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := eventually_atTop.1 ((tendsto_abs_mem_of_zmod_lem_2 ω (fun v => (a v : ℝ) / p ^ e) e).eventually
    (gt_mem_nhds hlt))
  refine eventually_atTop.2 ⟨e + J, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ m by omega)
  have hd := (abs_le.1 (abs_sum_le_of_zmod_lem_8 (N := N) a (wt p ω (e + j)) f g e j)).1
  have hpos := (div_pos_iff_of_pos_right (core_arithmetic_le_lem_4584 (e + j))).1 (by linarith [matrix_eq_zero_lem_168 j (by omega)])
  rw [combinatorics_graph_eq_of_coprime_lem (zmod_le_lem_60 ω _) (hFG _) (by simpa using h.map (expand (ZMod p) (p ^ j)).toRingHom)
    (by exact_mod_cast hpos), core_arithmetic_eq_of_zmod_lem_20]

theorem zmod_eventually_of_tendsto_lem {δ : ℝ} (hδ : Tendsto (fun e => (IsCoprimeAbsExistsPred (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, IsCoprimeLePred18 (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, coeffDef_78 (F m) (G m) = φ := by
  obtain ⟨e, he1, matrix_linear_eq_lem_6442⟩ := ((hδ.eventually (lt_mem_nhds (half_lt_self h0))).and
    ((tendsto_prime_eq_lem_8 (p := p) (N.card * 2)).eventually (gt_mem_nhds (half_pos h0)))).exists
  obtain ⟨f, g, hb⟩ := core_arithmetic_prop_lem_3872 (wt p ω e) N
  refine ⟨coeffDef_78 f g, fun F G hFG => core_arithmetic_eventually_of_coprime_abs_lem (a := wt p ω e) (e := e) ω hb.1 ?_ hFG⟩
  rw [abs_sum_le_lem_188 hb] at he1
  have : ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e| ≤ N.card * (2 / p ^ e) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_sub_le_iff.2 ⟨?_, ?_⟩).trans_eq (nsmul_eq_mul _ _) <;>
      linarith [core_arithmetic_le_lem_4040 ω e v, core_arithmetic_le_of_zmod_lem_18 ω e v, div_pos two_pos (core_arithmetic_le_lem_4584 (p := p) e)]
  rw [mul_div_assoc] at matrix_linear_eq_lem_6442; linarith

theorem coprime_zmod_le_lem (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, IsCoprimeLePred18 (wt p ω m) N (F m) (G m) := by
  choose F G h using fun m => core_arithmetic_prop_lem_3872 (wt p ω m) N
  exact ⟨F, G, h⟩
end Limit

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticWeightsNs
