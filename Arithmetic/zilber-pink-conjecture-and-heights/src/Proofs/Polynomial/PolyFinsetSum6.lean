module
public import Proofs.Polynomial.PolyFinsetCoeffDefs2

@[expose] public section

open Polynomial
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6099

variable {k : Type} [Field k] {ι : Type}

open Classical in
def polyDef_14 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℕ :=
  if aux_sym_5435 l f g = 0 then 0 else a - aux_sym_7900 b (aux_sym_6382 f g) (aux_sym_5435 l f g)

def polyFinsetSumDef_17 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℕ :=
  ∑ v ∈ N, polyDef_14 (a v) (b v) (l v) f g + aux_sym_6382 f g

theorem eq_of_poly_lem_167 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : aux_sym_2126 a b l f g = a - 2 * polyDef_14 a b l f g := by
  unfold aux_sym_2126 polyDef_14
  split_ifs <;> omega

theorem sum_eq_of_poly_finset_lem_8 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    auxDef_1133 a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * polyFinsetSumDef_17 a N b l f g := by
  simp only [auxDef_1133, polyFinsetSumDef_17, eq_of_poly_lem_167, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast; ring

theorem poly_le_lem_144 (l : OnePoint k) (f g : k[X]) : (aux_sym_5435 l f g).natDegree ≤ aux_sym_6382 f g :=
  poly_le_lem_45 (D := aux_sym_6382 f g) l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem poly_ne_zero_of_finset_lem (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ aux_sym_4509 a N b l (polyFinsetSumDef_17 a N b l f g) (c * f) (c * g) := by
  set m : ι → ℕ := fun v => polyDef_14 (a v) (b v) (l v) f g
  have hc := poly_sum_le_of_finset_lem_7 m N b
  refine ⟨polyDef_6 m N b, ne_zero_of_finset_lem_40 m N b, ⟨?_, ?_, fun v aux_sym_6589 => ?_⟩⟩
  · exact natDegree_mul_le.trans (add_le_add hc (le_max_left _ _))
  · exact natDegree_mul_le.trans (add_le_add hc (le_max_right _ _))
  rw [eq_of_poly_lem_259]
  by_cases h0 : aux_sym_5435 (l v) f g = 0
  · rw [h0, mul_zero]; exact aux_lem_30857 _ _ _
  have hq := poly_le_lem_144 (l v) f g
  refine ((sum_mem_of_finset_lem_71 m b aux_sym_6589).mul hc hq ((aux_iff_lem_1017 hq).2 (Or.inr le_rfl))).mono ?_
  simp only [m, polyDef_14, h0, ↓reduceIte]; omega

theorem sum_le_lem_176 (hb : Set.InjOn b N) (h : aux_sym_4509 a N b l D x y) (aux_sym_8036 : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ polyFinsetSumDef_17 a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := poly_ne_zero_of_finset_lem a N b l f g
  refine hs.aux_lem_504 hb h ?_
  rw [show c * f * y - c * g * x = c * (f * y - g * x) by ring]
  exact mul_ne_zero hc (sub_ne_zero.2 aux_sym_8036)

theorem aux_eq_lem_2731 (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨u, w, huw⟩ := hfg
  exact ⟨u * x + w * y, by linear_combination (-x) * huw - w * e, by linear_combination (-y) * huw + u * e⟩

theorem poly_eq_lem_179 {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    aux_sym_6382 (c * f) (c * g) = c.natDegree + aux_sym_6382 f g := by
  have h_step_44196 : ¬ (f = 0 ∧ g = 0) := fun ⟨hf, hg⟩ => not_isCoprime_zero_zero (hf ▸ hg ▸ hfg)
  unfold aux_sym_6382
  by_cases hf : f = 0
  · have hg : g ≠ 0 := fun hg => h_step_44196 ⟨hf, hg⟩
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]; omega

theorem le_of_poly_lem_46 (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : aux_sym_4509 a N b l D (c * f) (c * g)) : polyFinsetSumDef_17 a N b l f g ≤ D := by
  have hl : aux_sym_6382 (c * f) (c * g) ≤ D := max_le h.aux_sym_3501 h.aux_sym_8322
  rw [poly_eq_lem_179 hc hfg] at hl
  obtain ⟨E, rfl⟩ : ∃ E, D = E + aux_sym_6382 f g := ⟨D - aux_sym_6382 f g, by omega⟩
  have h_step_34580 : c.natDegree ≤ E := by omega
  have aux_sym_6589 : ∀ v ∈ N, AuxNs6466 (b v) E (polyDef_14 (a v) (b v) (l v) f g) c := by
    intro v aux_sym_6589
    by_cases h0 : aux_sym_5435 (l v) f g = 0
    · simp only [polyDef_14, h0, ↓reduceIte]; exact of_poly_lem_184 _ _ _
    have hq := poly_le_lem_144 (l v) f g
    have h1 := h.aux_sym_7754 v aux_sym_6589
    rw [eq_of_poly_lem_259, iff_of_poly_lem_9 (mul_ne_zero hc h0) (natDegree_mul_le.trans (add_le_add h_step_34580 hq)),
      aux_eq_lem_4329 _ h_step_34580 hq hc h0] at h1
    rw [iff_of_poly_lem_9 hc h_step_34580]; simp only [polyDef_14, h0, ↓reduceIte]; omega
  obtain ⟨e, -, he, -, -⟩ := poly_sum_le_of_finset_lem_6 (fun v => polyDef_14 (a v) (b v) (l v) f g) b N hb hc h_step_34580 aux_sym_6589
  simp only [polyFinsetSumDef_17]; omega

theorem eq_of_sum_lem_39 (hb : Set.InjOn b N) (h : aux_sym_4509 a N b l D x y) (h' : aux_sym_4509 a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    polyFinsetSumDef_17 a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := aux_eq_lem_2731 hfg e
  have hc : c ≠ 0 := by rintro rfl; simp at hd
  have aux_sym_8036 : f * y' ≠ g * x' := fun e' => hd (by linear_combination c * e')
  have := sum_le_lem_176 hb h' aux_sym_8036
  have := le_of_poly_lem_46 hb hfg hc h
  omega

theorem aux_lem_52 (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hx, hy, hu⟩ := extract_gcd x y
  refine ⟨f, g, (gcd_isUnit_iff f g).1 hu, ?_⟩
  conv_lhs => rw [hy]
  conv_rhs => rw [hx]
  ring

theorem aux_lem_206 {u : k} (hu : u ≠ 0) (s t : k) : aux_sym_177 (u * s) (u * t) = aux_sym_177 s t := by
  unfold aux_sym_177
  rw [mul_div_mul_left _ _ hu]
  split_ifs <;> simp_all

theorem eq_of_poly_lem_72 {u : k} (hu : u ≠ 0) (f g : k[X]) : polyCoeffEvalDef_11 (C u * f) (C u * g) = polyCoeffEvalDef_11 f g := by
  funext s
  simp only [polyCoeffEvalDef_11, aux_sym_6382, natDegree_C_mul hu, coeff_C_mul, eval_mul, eval_C, aux_lem_206 hu]

theorem le_of_poly_lem_95 (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |aux_sym_2126 a b l f g - aux_sym_2126 a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold aux_sym_2126
  split_ifs
  · exact le_rfl
  rw [abs_le, min_def, min_def]
  rcases abs_cases ((a : ℤ) - a') with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> split_ifs <;> constructor <;> omega

end aux_sym_4249.aux_sym_1256.AuxNs6099
