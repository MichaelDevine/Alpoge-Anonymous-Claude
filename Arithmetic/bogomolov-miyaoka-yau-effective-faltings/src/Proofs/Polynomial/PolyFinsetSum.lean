module

public import Proofs.Polynomial.PolyFinsetSumDefs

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
  split_ifs
  · simp
  · omega

theorem sum_eq_of_poly_finset_lem_8 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    auxDef_1133 a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * polyFinsetSumDef_17 a N b l f g := by
  simp only [auxDef_1133, polyFinsetSumDef_17, eq_of_poly_lem_167, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  ring

theorem poly_le_lem_144 (l : OnePoint k) (f g : k[X]) : (aux_sym_5435 l f g).natDegree ≤ aux_sym_6382 f g :=
  poly_le_lem_45 l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem poly_ne_zero_of_finset_lem (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ aux_sym_4509 a N b l (polyFinsetSumDef_17 a N b l f g) (c * f) (c * g) := by
  classical
  have h : aux_sym_4509 (fun v => a v - polyDef_14 (a v) (b v) (l v) f g) N b l (aux_sym_6382 f g) f g := by
    refine ⟨le_max_left _ _, le_max_right _ _, fun v _ => (aux_iff_lem_1017 (poly_le_lem_144 _ f g)).2 ?_⟩
    unfold polyDef_14
    split_ifs with h0
    · exact Or.inl h0
    · exact Or.inr (by omega)
  exact ⟨_, ne_zero_of_finset_lem_40 _ N b, h.mul (poly_sum_le_of_finset_lem_7 _ N b) (fun v aux_sym_6589 => sum_mem_of_finset_lem_71 _ b aux_sym_6589)
    fun v _ => by omega⟩

theorem sum_le_lem_176 (hb : Set.InjOn b N) (h : aux_sym_4509 a N b l D x y) (aux_sym_8036 : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ polyFinsetSumDef_17 a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := poly_ne_zero_of_finset_lem a N b l f g
  refine hs.aux_lem_504 hb h fun e => mul_ne_zero hc (sub_ne_zero.2 aux_sym_8036) ?_
  rw [← e]
  ring

theorem aux_eq_lem_2731 (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨p, q, hpq⟩ := hfg
  exact ⟨p * x + q * y, by linear_combination (-x) * hpq - q * e, by linear_combination (-y) * hpq + p * e⟩

theorem poly_eq_lem_179 {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    aux_sym_6382 (c * f) (c * g) = c.natDegree + aux_sym_6382 f g := by
  unfold aux_sym_6382
  by_cases hf : f = 0
  · have hg : g ≠ 0 := hfg.ne_zero_or_ne_zero.resolve_left (not_not.2 hf)
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]
  omega

theorem le_of_poly_lem_46 (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : aux_sym_4509 a N b l D (c * f) (c * g)) : polyFinsetSumDef_17 a N b l f g ≤ D := by
  have hD : c.natDegree + aux_sym_6382 f g ≤ D := poly_eq_lem_179 hc hfg ▸ max_le h.aux_sym_3501 h.aux_sym_8322
  obtain ⟨E, rfl⟩ : ∃ E, D = E + aux_sym_6382 f g := ⟨D - aux_sym_6382 f g, by omega⟩
  have hE : c.natDegree ≤ E := by omega
  have aux_sym_6589 : ∀ v ∈ N, AuxNs6466 (b v) E (polyDef_14 (a v) (b v) (l v) f g) c := fun v aux_sym_6589 => by
    unfold polyDef_14
    split_ifs with h0
    · exact of_poly_lem_184 _ _ _
    · have h1 := (iff_of_poly_lem_9 (eq_of_poly_lem_259 (l v) c f g ▸ mul_ne_zero hc h0) (h.aux_decl_102 v)).1 (h.aux_sym_7754 v aux_sym_6589)
      rw [eq_of_poly_lem_259, aux_eq_lem_4329 _ hE (poly_le_lem_144 _ f g) hc h0] at h1
      exact (iff_of_poly_lem_9 hc hE).2 (by omega)
  obtain ⟨e, -, he, -⟩ := poly_sum_le_of_finset_lem_6 _ b N hb hc hE aux_sym_6589
  unfold polyFinsetSumDef_17
  omega

theorem eq_of_sum_lem_39 (hb : Set.InjOn b N) (h : aux_sym_4509 a N b l D x y) (h' : aux_sym_4509 a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    polyFinsetSumDef_17 a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := aux_eq_lem_2731 hfg e
  have hc : c ≠ 0 := fun e => hd (by simp [e])
  have aux_sym_8036 : f * y' ≠ g * x' := fun e => hd (by linear_combination c * e)
  have h1 := sum_le_lem_176 hb h' aux_sym_8036
  have h2 := le_of_poly_lem_46 hb hfg hc h
  omega

theorem aux_lem_52 (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hf, hg, hu⟩ := extract_gcd x y
  exact ⟨f, g, (gcd_isUnit_iff f g).1 hu, by linear_combination f * hg - g * hf⟩

theorem aux_lem_206 {u : k} (hu : u ≠ 0) (s t : k) : aux_sym_177 (u * s) (u * t) = aux_sym_177 s t := by
  unfold aux_sym_177
  by_cases hs : s = 0
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right (mul_ne_zero hu hs), mul_div_mul_left _ _ hu]

theorem eq_of_poly_lem_72 {u : k} (hu : u ≠ 0) (f g : k[X]) : polyCoeffEvalDef_11 (C u * f) (C u * g) = polyCoeffEvalDef_11 f g := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [polyCoeffEvalDef_11, aux_sym_6382, natDegree_C_mul hu, aux_lem_206 hu]
  | coe v => simp [polyCoeffEvalDef_11, aux_lem_206 hu]

theorem le_of_poly_lem_95 (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |aux_sym_2126 a b l f g - aux_sym_2126 a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold aux_sym_2126
  split_ifs
  · exact le_rfl
  · rw [abs_le]
    rcases abs_cases ((a : ℤ) - a') with h | h <;> omega

end aux_sym_4249.aux_sym_1256.AuxNs6099
