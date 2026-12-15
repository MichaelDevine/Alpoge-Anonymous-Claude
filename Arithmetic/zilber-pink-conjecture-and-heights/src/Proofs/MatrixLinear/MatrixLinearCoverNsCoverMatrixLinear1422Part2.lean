module
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
public import Proofs.MatrixLinear.MatrixLinearNs2036RingCoreArithmetic62Part2

@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearCoverNs
open MatrixLinearNs370
variable {p m d : ℕ}

theorem matrix_linear_prop_lem_1422 {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite)
    (le : a ≤ b) : Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  let := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  refine ((le_iff_reflTransGen_covBy (x := (⟨a, le_rfl, le⟩ : Set.Icc a b))
    (y := ⟨b, le, le_rfl⟩)).1 le).lift Subtype.val fun x y h => ⟨h.1, fun c hx hy => ?_⟩
  exact h.2 (c := ⟨c, x.2.1.trans hx.le, hy.le.trans y.2.2⟩) hx hy
def gen (g : MatrixLinearNs806 p m) (j : Fin d → ℕ) (l : Fin d) : IsSubmoduleIffPred42 p m :=
  (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • matrix_linear_exists_lem g l
theorem matrix_linear_eventually_of_ideal_lem (g : MatrixLinearNs806 p m) (j : Fin d → ℕ) (l : Fin d) : gen g j l ∈ prod_eq_lem_8 g j :=
  le_iSup (fun l : Fin d => mvpolyPolyDef_42 (matrix_linear_exists_lem g l) (j l)) l (Submodule.mem_span_singleton_self _)
theorem core_arithmetic_le_lem_3728 {g : MatrixLinearNs806 p m} {j : Fin d → ℕ} {N : CoreArithmeticNs3798 p m} : prod_eq_lem_8 g j ≤ N ↔ ∀ l, gen g j l ∈ N := by
  simp only [prod_eq_lem_8, mvpolyPolyDef_42, iSup_le_iff, Submodule.span_singleton_le_iff_mem]; rfl
theorem zmod_exists_lem_24 : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]
theorem combinatorics_graph_eq_lem_4516 (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : MatrixLinearNs806 p m, MatrixLinearDigitsNs.ArtinGaloisNs846 h d ∧ ∀ l : Fin d, matrix_linear_exists_lem h l = convexMeasureDef_40 l - c l • convexMeasureDef_40 l₀ := by
  classical
  let ψ : Module.Dual _ (IsSubmoduleIffPred42 p m) := -∑ k : Fin d, c k • Finsupp.lapply (k : ℕ)
  have log_eventually_lem_8 : ∀ l : ℕ, d ≤ l → ψ (convexMeasureDef_40 l) = 0 := fun l hl => by
    simp only [ψ, LinearMap.neg_apply, neg_eq_zero, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun (k : Fin d) _ => by simp [(k.2.trans_le hl).ne']
  have sum_ne_zero_of_abs_lem : ∀ l : Fin d, ψ (convexMeasureDef_40 l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  refine ⟨MatrixLinearNs2036.matrixLinearDef_462 ψ (convexMeasureDef_40 l₀) (by rw [sum_ne_zero_of_abs_lem, h₀, neg_zero, add_zero]; exact isUnit_one)
    (eventually_atTop.2 ⟨d, log_eventually_lem_8⟩), MatrixLinearNs2036.matrix_linear_prop_lem_632 _ _ log_eventually_lem_8
    (MatrixLinearNs2036.supp_mem_lem_20 (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [matrix_linear_exists_lem, MatrixLinearNs2036.matrix_linear_eq_lem_7828, sum_ne_zero_of_abs_lem, neg_smul, ← sub_eq_add_neg]
theorem matrix_linear_eq_of_zmod_lem_108 (g : MatrixLinearNs806 p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : MatrixLinearNs806 p m, MatrixLinearDigitsNs.ArtinGaloisNs846 h d ∧ ∀ l, gen (g * h) j l = gen g j l - χ l • gen g j l₀ := by
  classical
  obtain ⟨h, core_arithmetic_prop_lem_2620, hh⟩ := combinatorics_graph_eq_lem_4516 l₀
    (fun l => if j l₀ ≤ j l then χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀) else 0)
    (by simp [h₀])
  refine ⟨h, core_arithmetic_prop_lem_2620, fun l => ?_⟩
  change _ • g.1 (matrix_linear_exists_lem h l) = _
  rw [hh, map_sub, map_smul, smul_sub, smul_smul, gen, gen, smul_smul]
  split_ifs with hl
  · rw [mul_left_comm, ← pow_add, tsub_add_tsub_cancel (hj l) hl]
  · simp [(hχ l).resolve_right hl]

variable [Fact p.Prime]

theorem zmod_dvd_lem_22 (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val c]
  by_cases h : p ∣ c.val
  · exact Or.inr (Nat.cast_dvd_cast h)
  · exact Or.inl ((ZMod.isUnit_iff_coprime _ _).2
      (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm))

section Cover
variable {N₁ N : CoreArithmeticNs3798 p m} {v : IsSubmoduleIffPred42 p m}
omit [Fact p.Prime]

theorem matrix_linear_exists_of_mvpoly_poly_lem_14 (polynomial_rings_iff_lem_290 : N₁ ⋖ N) (core_arithmetic_eq_lem_15176 : v ∈ N) (hv₁ : v ∉ N₁) {x : IsSubmoduleIffPred42 p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have top : N₁ ⊔ Submodule.span _ {v} = N :=
    (polynomial_rings_iff_lem_290.wcovBy.eq_or_eq le_sup_left
      (sup_le polynomial_rings_iff_lem_290.le ((Submodule.span_singleton_le_iff_mem _ _).2 core_arithmetic_eq_lem_15176))).resolve_left
      fun e => hv₁ (e.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (top.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by rwa [add_sub_cancel_right]⟩
theorem zmod_mem_lem_16 (polynomial_rings_iff_lem_290 : N₁ ⋖ N) (core_arithmetic_eq_lem_15176 : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra h
  obtain ⟨c, hc⟩ := matrix_linear_exists_of_mvpoly_poly_lem_14 polynomial_rings_iff_lem_290 (N.smul_mem _ core_arithmetic_eq_lem_15176) h core_arithmetic_eq_lem_15176
  have hu : IsUnit (1 - c * p) :=
    IsNilpotent.isUnit_one_sub ⟨m + 1, by rw [mul_pow, zmod_exists_lem_24, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul] at hc
  exact h (N₁.smul_mem _ ((N₁.smul_mem_iff' hu.unit).1 hc))

end Cover
theorem matrix_linear_lt_lem_440 {g : MatrixLinearNs806 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : CoreArithmeticNs3798 p m}
    (polynomial_rings_iff_lem_290 : N₁ ⋖ prod_eq_lem_8 g j) {l₀ : Fin d} (h₀ : gen g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = prod_eq_lem_8 g (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by
    rw [gen, e, Nat.sub_zero, zmod_exists_lem_24, zero_smul]; exact N₁.zero_mem)
  have hg : ∀ l, gen g (Function.update j l₀ (j l₀ - 1)) l =
      if l = l₀ then (p : ZMod (p ^ (m + 1))) • gen g j l₀ else gen g j l := fun l => by
    split_ifs with hl
    · subst hl
      rw [gen, gen, Function.update_self, smul_smul, ← pow_succ',
        show m + 1 - (j l - 1) = m + 1 - j l + 1 by have := hj l; omega]
    · rw [gen, gen, Function.update_of_ne hl]
  have low : prod_eq_lem_8 g (Function.update j l₀ (j l₀ - 1)) ≤ N₁ := core_arithmetic_le_lem_3728.2 fun l => by
    rw [hg]
    split_ifs with hl
    exacts [zmod_mem_lem_16 polynomial_rings_iff_lem_290 (matrix_linear_eventually_of_ideal_lem g j l₀), h l hl]
  refine ⟨pos, le_antisymm (fun x hx => ?_) low⟩
  have up : prod_eq_lem_8 g j ≤ prod_eq_lem_8 g (Function.update j l₀ (j l₀ - 1)) ⊔ Submodule.span _ {gen g j l₀} :=
    core_arithmetic_le_lem_3728.2 fun l => by
      by_cases hl : l = l₀
      · exact hl ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left
          (by simpa [hg, hl] using matrix_linear_eventually_of_ideal_lem g (Function.update j l₀ (j l₀ - 1)) l)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (up (polynomial_rings_iff_lem_290.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine add_mem hy ?_
  rcases zmod_dvd_lem_22 c with hc | ⟨k, rfl⟩
  · exact (h₀ ((N₁.smul_mem_iff' hc.unit).1 (by simpa using N₁.sub_mem hx (low hy)))).elim
  · rw [mul_comm, ← smul_smul]
    exact Submodule.smul_mem _ k
      (by simpa [hg] using matrix_linear_eventually_of_ideal_lem g (Function.update j l₀ (j l₀ - 1)) l₀)
theorem matrix_linear_exists_lem_32 {g : MatrixLinearNs806 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : CoreArithmeticNs3798 p m}
    (polynomial_rings_iff_lem_290 : N₁ ⋖ prod_eq_lem_8 g j) :
    ∃ (h : MatrixLinearNs806 p m) (l₀ : Fin d), MatrixLinearDigitsNs.ArtinGaloisNs846 h d ∧ 0 < j l₀ ∧ prod_eq_lem_8 g j = prod_eq_lem_8 (g * h) j ∧
      N₁ = prod_eq_lem_8 (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have hS : ∃ l, gen g j l ∉ N₁ := by
    by_contra hc
    exact lt_irrefl _ (polynomial_rings_iff_lem_290.lt.trans_le (core_arithmetic_le_lem_3728.2 fun l => not_not.1 fun h => hc ⟨l, h⟩))
  obtain ⟨l₀, hl₀, artin_galois_exists_of_submodule_matrix_lem⟩ := (Finset.univ.filter fun l => gen g j l ∉ N₁).exists_min_image j
    (let ⟨l, hl⟩ := hS; ⟨l, by simpa using hl⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₀ artin_galois_exists_of_submodule_matrix_lem
  choose c hc using fun l => matrix_linear_exists_of_mvpoly_poly_lem_14 polynomial_rings_iff_lem_290 (matrix_linear_eventually_of_ideal_lem g j l₀) hl₀ (matrix_linear_eventually_of_ideal_lem g j l)
  obtain ⟨h, core_arithmetic_prop_lem_2620, hh⟩ := matrix_linear_eq_of_zmod_lem_108 g hj l₀
    (fun l => if l = l₀ ∨ gen g j l ∈ N₁ then 0 else c l) (by simp) fun l => by
      split_ifs with hl
      exacts [Or.inl rfl, Or.inr (artin_galois_exists_of_submodule_matrix_lem l (not_or.1 hl).2)]
  have e0 : gen (g * h) j l₀ = gen g j l₀ := by simp [hh]
  have heq : prod_eq_lem_8 g j = prod_eq_lem_8 (g * h) j := by
    refine le_antisymm (core_arithmetic_le_lem_3728.2 fun l => ?_) (core_arithmetic_le_lem_3728.2 fun l => ?_)
    · rw [← sub_add_cancel (gen g j l) ((if l = l₀ ∨ gen g j l ∈ N₁ then 0 else c l) • gen g j l₀),
        ← hh, ← e0]
      exact add_mem (matrix_linear_eventually_of_ideal_lem _ _ _) (Submodule.smul_mem _ _ (matrix_linear_eventually_of_ideal_lem _ _ _))
    · rw [hh]
      exact sub_mem (matrix_linear_eventually_of_ideal_lem _ _ _) (Submodule.smul_mem _ _ (matrix_linear_eventually_of_ideal_lem _ _ _))
  obtain ⟨pos, hN⟩ := matrix_linear_lt_lem_440 hj (heq ▸ polynomial_rings_iff_lem_290) (by rwa [e0]) fun l hl => by
    rw [hh]
    split_ifs with h'
    exacts [by simpa using h'.resolve_left hl, hc l]
  exact ⟨h, l₀, core_arithmetic_prop_lem_2620, pos, heq, hN⟩

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearCoverNs
