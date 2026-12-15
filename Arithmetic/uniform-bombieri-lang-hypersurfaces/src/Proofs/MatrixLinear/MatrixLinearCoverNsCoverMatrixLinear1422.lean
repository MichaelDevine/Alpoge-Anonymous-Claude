module
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
public import Proofs.MatrixLinear.MatrixLinearNs2036RingCoreArithmetic62

@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearCoverNs
open MatrixLinearNs370
variable {p m d : ℕ}

theorem matrix_linear_prop_lem_1422 {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite) (le : a ≤ b) :
    Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  have := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  have chain := le_iff_reflTransGen_covBy.1 (show (⟨a, le_rfl, le⟩ : Set.Icc a b) ≤ ⟨b, le, le_rfl⟩ from le)
  exact chain.lift Subtype.val fun _ _ h =>
    h.image (OrderEmbedding.subtype _) (Subtype.range_coe.symm ▸ Set.ordConnected_Icc)

def gen (g : MatrixLinearNs806 p m) (j : Fin d → ℕ) (l : Fin d) : IsSubmoduleIffPred42 p m := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • matrix_linear_exists_lem g l

theorem matrix_linear_eventually_of_ideal_lem (g : MatrixLinearNs806 p m) (j : Fin d → ℕ) (l : Fin d) : gen g j l ∈ prod_eq_lem_8 g j :=
  Submodule.mem_iSup_of_mem l (Submodule.mem_span_singleton_self _)

theorem core_arithmetic_le_lem_3728 {g : MatrixLinearNs806 p m} {j : Fin d → ℕ} {N : CoreArithmeticNs3798 p m} : prod_eq_lem_8 g j ≤ N ↔ ∀ l, gen g j l ∈ N :=
  iSup_le_iff.trans (forall_congr' fun _ => Submodule.span_singleton_le_iff_mem _ _)

theorem zmod_exists_lem_24 : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem combinatorics_graph_eq_lem_4516 (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : MatrixLinearNs806 p m, MatrixLinearDigitsNs.ArtinGaloisNs846 h d ∧ ∀ l : Fin d, matrix_linear_exists_lem h l = convexMeasureDef_40 l - c l • convexMeasureDef_40 l₀ := by
  let ψ : Module.Dual (ZMod (p ^ (m + 1))) (IsSubmoduleIffPred42 p m) := -∑ l : Fin d, c l • Finsupp.lapply (l : ℕ)
  have sum_ne_zero_of_abs_lem : ∀ l : Fin d, ψ (convexMeasureDef_40 l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  have log_eventually_lem_8 : ∀ l, d ≤ l → ψ (convexMeasureDef_40 l) = 0 := fun l hl => by
    have ne : ∀ k : Fin d, l ≠ k := fun k => (k.2.trans_le hl).ne'
    simp [ψ, ne]
  have unit : IsUnit (1 + ψ (convexMeasureDef_40 l₀)) := by simp [sum_ne_zero_of_abs_lem, h₀]
  refine ⟨MatrixLinearNs2036.matrixLinearDef_462 ψ (convexMeasureDef_40 l₀) unit (eventually_atTop.2 ⟨d, log_eventually_lem_8⟩),
    MatrixLinearNs2036.matrix_linear_prop_lem_632 _ _ log_eventually_lem_8 (MatrixLinearNs2036.supp_mem_lem_20 (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [matrix_linear_exists_lem, MatrixLinearNs2036.matrix_linear_eq_lem_7828, sum_ne_zero_of_abs_lem, neg_smul, sub_eq_add_neg]

theorem matrix_linear_eq_of_zmod_lem_108 (g : MatrixLinearNs806 p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : MatrixLinearNs806 p m, MatrixLinearDigitsNs.ArtinGaloisNs846 h d ∧ ∀ l, gen (g * h) j l = gen g j l - χ l • gen g j l₀ := by
  obtain ⟨h, core_arithmetic_prop_lem_2620, hfr⟩ := combinatorics_graph_eq_lem_4516 l₀ (fun l => χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) (by simp [h₀])
  have IsSumEqZeroPred6 : ∀ l : Fin d, matrix_linear_exists_lem (g * h) l = matrix_linear_exists_lem g l - (χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) • matrix_linear_exists_lem g l₀ :=
    fun l => by rw [show matrix_linear_exists_lem (g * h) l = g.1 (matrix_linear_exists_lem h l) from rfl, hfr, map_sub, map_smul]
  refine ⟨h, core_arithmetic_prop_lem_2620, fun l => ?_⟩
  rw [gen, IsSumEqZeroPred6, smul_sub, gen, gen, smul_smul, smul_smul]
  rcases hχ l with zero | le
  · simp [zero]
  · have := hj l
    rw [mul_left_comm, ← pow_add, show m + 1 - j l + (j l - j l₀) = m + 1 - j l₀ by omega]

variable [Fact p.Prime]

theorem zmod_dvd_lem_22 (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  by_cases h : p ∣ n
  · exact .inr (Nat.cast_dvd_cast h)
  · exact .inl ((ZMod.isUnit_iff_coprime _ _).2
      (((Fact.out : p.Prime).coprime_iff_not_dvd.2 h).symm.pow_right _))

section Cover
variable {N₁ N : CoreArithmeticNs3798 p m} {v : IsSubmoduleIffPred42 p m}
omit [Fact p.Prime]

theorem matrix_linear_exists_of_mvpoly_poly_lem_14 (polynomial_rings_iff_lem_290 : N₁ ⋖ N) (core_arithmetic_eq_lem_15176 : v ∈ N) (hv₁ : v ∉ N₁) {x : IsSubmoduleIffPred42 p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have lt : N₁ < N₁ ⊔ .span _ {v} := left_lt_sup.2 fun h => hv₁ (h (Submodule.mem_span_singleton_self v))
  have eq := (polynomial_rings_iff_lem_290.eq_or_eq lt.le (sup_le polynomial_rings_iff_lem_290.le ((Submodule.span_singleton_le_iff_mem _ _).2 core_arithmetic_eq_lem_15176))).resolve_left lt.ne'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (eq.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by simpa using hy⟩

theorem zmod_mem_lem_16 (polynomial_rings_iff_lem_290 : N₁ ⋖ N) (core_arithmetic_eq_lem_15176 : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra hp
  obtain ⟨c, hc⟩ := matrix_linear_exists_of_mvpoly_poly_lem_14 polynomial_rings_iff_lem_290 (N.smul_mem _ core_arithmetic_eq_lem_15176) hp core_arithmetic_eq_lem_15176
  have nil : IsNilpotent (c * (p : ZMod (p ^ (m + 1)))) :=
    ⟨m + 1, by rw [mul_pow, zmod_exists_lem_24, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul,
    N₁.smul_mem_iff_of_isUnit nil.isUnit_one_sub] at hc
  exact hp (N₁.smul_mem _ hc)
end Cover

theorem matrix_linear_lt_lem_440 {g : MatrixLinearNs806 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : CoreArithmeticNs3798 p m} (polynomial_rings_iff_lem_290 : N₁ ⋖ prod_eq_lem_8 g j)
    {l₀ : Fin d} (h₀ : gen g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = prod_eq_lem_8 g (Function.update j l₀ (j l₀ - 1)) := by
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by simp [gen, e, zmod_exists_lem_24])
  set j' := Function.update j l₀ (j l₀ - 1)
  have statement_type_bridge : ∀ l, l ≠ l₀ → gen g j' l = gen g j l := fun l hl => by simp [gen, j', hl]
  have lower : gen g j' l₀ = (p : ZMod (p ^ (m + 1))) • gen g j l₀ := by
    have := hj l₀
    rw [gen, gen, smul_smul, ← pow_succ', show j' l₀ = j l₀ - 1 by simp [j'],
      show m + 1 - (j l₀ - 1) = m + 1 - j l₀ + 1 by omega]
  have le : prod_eq_lem_8 g j' ≤ N₁ := core_arithmetic_le_lem_3728.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact lower ▸ zmod_mem_lem_16 polynomial_rings_iff_lem_290 (matrix_linear_eventually_of_ideal_lem g j l)
    · exact (statement_type_bridge l hl).symm ▸ h l hl
  have span : prod_eq_lem_8 g j ≤ prod_eq_lem_8 g j' ⊔ .span _ {gen g j l₀} := core_arithmetic_le_lem_3728.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (statement_type_bridge l hl ▸ matrix_linear_eventually_of_ideal_lem g j' l)
  refine ⟨pos, le_antisymm (fun x hx => ?_) le⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (span (polynomial_rings_iff_lem_290.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases zmod_dvd_lem_22 c with unit | ⟨c, rfl⟩
  · exact absurd ((N₁.smul_mem_iff_of_isUnit unit).1 ((N₁.add_mem_iff_right (le hy)).1 hx)) h₀
  · rw [mul_comm, mul_smul, ← lower]
    exact add_mem hy (Submodule.smul_mem _ _ (matrix_linear_eventually_of_ideal_lem g j' l₀))

theorem matrix_linear_exists_lem_32 {g : MatrixLinearNs806 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : CoreArithmeticNs3798 p m} (polynomial_rings_iff_lem_290 : N₁ ⋖ prod_eq_lem_8 g j) :
    ∃ (h : MatrixLinearNs806 p m) (l₀ : Fin d), MatrixLinearDigitsNs.ArtinGaloisNs846 h d ∧ 0 < j l₀ ∧ prod_eq_lem_8 g j = prod_eq_lem_8 (g * h) j ∧
      N₁ = prod_eq_lem_8 (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have some : (Finset.univ.filter fun l => gen g j l ∉ N₁).Nonempty := by
    obtain ⟨l, hl⟩ := not_forall.1 (mt core_arithmetic_le_lem_3728.2 polynomial_rings_iff_lem_290.lt.not_ge)
    exact ⟨l, by simpa using hl⟩
  obtain ⟨l₀, h₀, least⟩ := Finset.exists_min_image _ j some
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀ least
  have choice : ∀ l, ∃ c : ZMod (p ^ (m + 1)), (l = l₀ → c = 0) ∧ (c = 0 ∨ j l₀ ≤ j l) ∧
      (l ≠ l₀ → gen g j l - c • gen g j l₀ ∈ N₁) := fun l => by
    by_cases hl : l = l₀ ∨ gen g j l ∈ N₁
    · exact ⟨0, fun _ => rfl, .inl rfl, fun ne => by simpa using hl.resolve_left ne⟩
    · obtain ⟨c, hc⟩ := matrix_linear_exists_of_mvpoly_poly_lem_14 polynomial_rings_iff_lem_290 (matrix_linear_eventually_of_ideal_lem g j l₀) h₀ (matrix_linear_eventually_of_ideal_lem g j l)
      exact ⟨c, fun e => (hl (.inl e)).elim, .inr (least l fun e => hl (.inr e)), fun _ => hc⟩
  choose χ χ₀ h_step_hyp_25592 h_step_hyp_1880 using choice
  obtain ⟨h, core_arithmetic_prop_lem_2620, hgen⟩ := matrix_linear_eq_of_zmod_lem_108 g hj l₀ χ (χ₀ l₀ rfl) h_step_hyp_25592
  have fixed : gen (g * h) j l₀ = gen g j l₀ := by simp [hgen, χ₀ l₀ rfl]
  have statement_type_bridge : prod_eq_lem_8 g j = prod_eq_lem_8 (g * h) j := le_antisymm
    (core_arithmetic_le_lem_3728.2 fun l => by
      rw [← sub_add_cancel (gen g j l) (χ l • gen g j l₀), ← hgen, ← fixed]
      exact add_mem (matrix_linear_eventually_of_ideal_lem _ j l) (Submodule.smul_mem _ _ (matrix_linear_eventually_of_ideal_lem _ j l₀)))
    (core_arithmetic_le_lem_3728.2 fun l => hgen l ▸ sub_mem (matrix_linear_eventually_of_ideal_lem g j l) (Submodule.smul_mem _ _ (matrix_linear_eventually_of_ideal_lem g j l₀)))
  obtain ⟨pos, eq⟩ := matrix_linear_lt_lem_440 hj (statement_type_bridge ▸ polynomial_rings_iff_lem_290) (fixed ▸ h₀) fun l hl => hgen l ▸ h_step_hyp_1880 l hl
  exact ⟨h, l₀, core_arithmetic_prop_lem_2620, pos, statement_type_bridge, eq⟩

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearCoverNs
