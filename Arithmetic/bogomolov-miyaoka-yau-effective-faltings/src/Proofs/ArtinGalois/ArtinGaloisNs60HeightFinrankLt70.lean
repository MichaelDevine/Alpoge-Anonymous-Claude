module
public import Proofs.WittSubspace.ArtinGaloisNs60Frames2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs60
open NumberField Height Module AbcStatement

section Height
variable {F : Type} [Field F] [NumberField F]

private lemma finrank_lt_lem_70 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private lemma finrank_eq_zero_lem_10 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

private lemma log_height_le_lem_88 (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrank_lt_lem_70.le

private lemma mvpoly_poly_sum_ne_zero_lem_2 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

private lemma log_height_log_eq_zero_lem_2 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

private lemma log_le_lem_156 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_lt_lem_70 (F := F)
  have h := logHeight₁_add_le x y
  rw [finrank_eq_zero_lem_10] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private lemma log_height_le_lem_132 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

private lemma log_height_eq_lem_14 (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

private lemma log_height_le_lem_20 (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

private lemma log_abs_le_lem_140 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, mvpoly_poly_sum_ne_zero_lem_2, le_refl]
  | succ n ih =>
    push_cast
    have h := log_le_lem_156 (n : F) 1
    rw [log_height_log_eq_zero_lem_2] at h
    linarith

private lemma log_abs_le_lem_132 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact log_abs_le_lem_140 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, log_height_le_lem_20]
    exact log_abs_le_lem_140 _

private lemma log_le_lem_158 (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  rw [Rat.cast_def, div_eq_mul_inv]
  have h1 := log_height_le_lem_132 (r.num : F) (r.den : F)⁻¹
  rw [log_height_eq_lem_14] at h1
  have h2 := log_abs_le_lem_132 (F := F) r.num
  have h3 := log_abs_le_lem_140 (F := F) r.den
  linarith

end Height

section Value
variable {K F : Type} [Field K] [Field F]

private lemma polynomial_rings_eq_lem_4206 (z : CoreArithmeticNs62 K F) {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [CoreArithmeticNs62.val, hx]

private lemma artin_galois_eq_zero_lem_6 (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem _)]
  exact map_zero z.φ

private lemma tensor_liouville_eq_zero_lem_2 (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z (one_mem _)]
  exact map_one z.φ

private lemma artin_galois_mem_lem_22 (z : CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (add_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, ← map_add]
  rfl

private lemma artin_galois_mem_lem_24 (z : CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (mul_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, ← map_mul]
  rfl

private lemma abs_ne_zero_lem (z : CoreArithmeticNs62 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, artin_galois_eq_zero_lem_6, inv_zero]
  · have h : z.val x * z.val x⁻¹ = 1 := by rw [← artin_galois_mem_lem_24 z hx hx', mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2]
    exact (inv_eq_of_mul_eq_one_right h).symm

private lemma sum_mem_lem (z : CoreArithmeticNs62 K F) (n : ℕ) : z.val (n : K) = n := by
  rw [polynomial_rings_eq_lem_4206 z (natCast_mem _ n)]
  have e : (⟨(n : K), natCast_mem _ n⟩ : z.A) = (n : z.A) := Subtype.ext (by simp)
  rw [e, map_natCast]

private lemma artin_galois_eq_lem_28 (z : CoreArithmeticNs62 K F) (a : ℤ) : z.val (a : K) = a := by
  rw [polynomial_rings_eq_lem_4206 z (intCast_mem _ a)]
  have e : (⟨(a : K), intCast_mem _ a⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
  rw [e, map_intCast]

private lemma polynomial_rings_mem_lem_162 [CharZero K] [CharZero F] (z : CoreArithmeticNs62 K F) (r : ℚ) (hr : (r : K) ∈ z.A) :
    z.val (r : K) = (r : F) := by
  have e1 := artin_galois_mem_lem_24 z hr (natCast_mem _ r.den)
  have e2 : (r : K) * r.den = r.num := by
    rw [Rat.cast_def, div_mul_cancel₀]
    exact_mod_cast r.den_nz
  rw [e2, artin_galois_eq_lem_28, sum_mem_lem] at e1
  have matrix_linear_eq_lem_9940 : (r : F) = r.num / r.den := Rat.cast_def r
  rw [matrix_linear_eq_lem_9940, eq_div_iff (by exact_mod_cast r.den_nz)]
  exact e1.symm

end Value

private theorem sum_exists_lem_200 {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] (y : τ → K) {f : K}
    (hf : f ∈ IntermediateField.adjoin ℚ (Set.range y)) :
    ∃ (G : Finset K) (C : ℝ), 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K F),
      (∀ g ∈ G, g ∈ z.A) → f ∈ z.A ∧ ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i))) := by
  classical
  have hS : ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K F), 0 ≤ ∑ i, ht (z.val (y i)) :=
    fun F _ _ z => Finset.sum_nonneg fun i _ => log_height_le_lem_88 _
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨{y i}, 1, zero_le_one, fun F _ _ z hz => ⟨hz _ (Finset.mem_singleton_self _), ?_⟩⟩
    have h : ht (z.val (y i)) ≤ ∑ j, ht (z.val (y j)) :=
      Finset.single_le_sum (f := fun j => ht (z.val (y j))) (fun j _ => log_height_le_lem_88 _) (Finset.mem_univ i)
    linarith
  | algebraMap r =>
    rw [eq_ratCast (algebraMap ℚ K) r]
    refine ⟨{(r : K)}, (r.num.natAbs + r.den) * Real.log 2, mul_nonneg (by positivity) diff_on_diff_exists_lem_8,
      fun F _ _ z hz => ⟨hz _ (Finset.mem_singleton_self _), ?_⟩⟩
    rw [polynomial_rings_mem_lem_162 z r (hz _ (Finset.mem_singleton_self _))]
    have h := log_le_lem_158 (F := F) r
    have h' := hS F z
    have hc : 0 ≤ ((r.num.natAbs : ℝ) + r.den) * Real.log 2 := mul_nonneg (by positivity) diff_on_diff_exists_lem_8
    nlinarith [mul_nonneg hc h']
  | add x x' _ _ ih ih' =>
    obtain ⟨G, C, hC, h⟩ := ih
    obtain ⟨G', C', hC', h'⟩ := ih'
    refine ⟨G ∪ G', Real.log 2 + C + C', by linarith, fun F _ _ z hz => ?_⟩
    obtain ⟨hx, b⟩ := h F z fun g hg => hz g (Finset.mem_union_left _ hg)
    obtain ⟨hx', b'⟩ := h' F z fun g hg => hz g (Finset.mem_union_right _ hg)
    refine ⟨add_mem hx hx', ?_⟩
    rw [artin_galois_mem_lem_22 z hx hx']
    have s := log_le_lem_156 (z.val x) (z.val x')
    have h0 := hS F z
    nlinarith [mul_nonneg diff_on_diff_exists_lem_8 h0]
  | mul x x' _ _ ih ih' =>
    obtain ⟨G, C, hC, h⟩ := ih
    obtain ⟨G', C', hC', h'⟩ := ih'
    refine ⟨G ∪ G', C + C', by linarith, fun F _ _ z hz => ?_⟩
    obtain ⟨hx, b⟩ := h F z fun g hg => hz g (Finset.mem_union_left _ hg)
    obtain ⟨hx', b'⟩ := h' F z fun g hg => hz g (Finset.mem_union_right _ hg)
    refine ⟨mul_mem hx hx', ?_⟩
    rw [artin_galois_mem_lem_24 z hx hx']
    have s := log_height_le_lem_132 (z.val x) (z.val x')
    nlinarith
  | inv x _ ih =>
    obtain ⟨G, C, hC, h⟩ := ih
    refine ⟨insert x⁻¹ G, C, hC, fun F _ _ z hz => ?_⟩
    obtain ⟨hx, b⟩ := h F z fun g hg => hz g (Finset.mem_insert_of_mem hg)
    have hx' := hz _ (Finset.mem_insert_self _ _)
    refine ⟨hx', ?_⟩
    rw [abs_ne_zero_lem z hx hx', log_height_eq_lem_14]
    exact b

theorem sum_le_lem_1128 : SumStruct46 := by
  intro K _ _ τ _ y E hE
  classical
  choose G C hC h using fun f : E => sum_exists_lem_200 y (hE f f.2)
  refine ⟨Finset.univ.biUnion G, ∑ f, C f, Finset.sum_nonneg fun f _ => hC f, ?_⟩
  intro F _ _ z hz f hf
  have hS : 0 ≤ 1 + ∑ i, ht (z.val (y i)) := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => log_height_le_lem_88 (z.val (y i))
    linarith
  obtain ⟨-, b⟩ := h ⟨f, hf⟩ F z fun g hg => hz g (Finset.mem_biUnion.mpr ⟨⟨f, hf⟩, Finset.mem_univ _, hg⟩)
  calc ht (z.val f) ≤ C ⟨f, hf⟩ * (1 + ∑ i, ht (z.val (y i))) := b
    _ ≤ (∑ f, C f) * (1 + ∑ i, ht (z.val (y i))) :=
      mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun f _ => hC f) (Finset.mem_univ _)) hS

end Arithmetic2.V.ArtinGaloisNs60
