module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs296
open NumberField Height Module aux_sym_4157

section Height
variable {F : Type} [Field F] [NumberField F]

private lemma finrank_lt_lem_8 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private lemma finrank_eq_lem_62 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

private lemma aux_sym_6339 (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrank_lt_lem_8.le

private lemma aux_sym_2091 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

private lemma aux_sym_7452 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

private lemma aux_le_lem_992 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_lt_lem_8 (F := F)
  have h := logHeight₁_add_le x y
  rw [finrank_eq_lem_62] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private lemma aux_sym_8418 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

private lemma aux_lem_7544 (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

private lemma aux_sym_1665 (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

private lemma aux_lem_21960 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, aux_sym_2091, le_refl]
  | succ n ih =>
    push_cast
    have h := aux_le_lem_992 (n : F) 1
    rw [aux_sym_7452] at h
    linarith

private lemma log_lem_44 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact aux_lem_21960 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, aux_sym_1665]
    exact aux_lem_21960 _

private lemma aux_lem_3285 (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  rw [Rat.cast_def, div_eq_mul_inv]
  have h1 := aux_sym_8418 (r.num : F) (r.den : F)⁻¹
  rw [aux_lem_7544] at h1
  have h2 := log_lem_44 (F := F) r.num
  have h3 := aux_lem_21960 (F := F) r.den
  linarith

end Height

section Value
variable {K F : Type} [Field K] [Field F]

private lemma aux_sym_6400 (z : AuxStruct13 K F) {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [AuxStruct13.val, hx]

private lemma aux_sym_290 (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem _)]
  exact map_zero z.φ

private lemma aux_lem_319 (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z (one_mem _)]
  exact map_one z.φ

private lemma aux_lem_530 (z : AuxStruct13 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [aux_sym_6400 z (add_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy, ← map_add]
  rfl

private lemma aux_lem_585 (z : AuxStruct13 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [aux_sym_6400 z (mul_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy, ← map_mul]
  rfl

private lemma aux_sym_63 (z : AuxStruct13 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, aux_sym_290, inv_zero]
  · have h : z.val x * z.val x⁻¹ = 1 := by rw [← aux_lem_585 z hx hx', mul_inv_cancel₀ h0, aux_lem_319]
    exact (inv_eq_of_mul_eq_one_right h).symm

private lemma aux_eq_lem_4 (z : AuxStruct13 K F) (n : ℕ) : z.val (n : K) = n := by
  rw [aux_sym_6400 z (natCast_mem _ n)]
  have e : (⟨(n : K), natCast_mem _ n⟩ : z.A) = (n : z.A) := Subtype.ext (by simp)
  rw [e, map_natCast]

private lemma aux_eq_lem_60 (z : AuxStruct13 K F) (a : ℤ) : z.val (a : K) = a := by
  rw [aux_sym_6400 z (intCast_mem _ a)]
  have e : (⟨(a : K), intCast_mem _ a⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
  rw [e, map_intCast]

private lemma aux_eq_lem_4002 [CharZero K] [CharZero F] (z : AuxStruct13 K F) (r : ℚ) (hr : (r : K) ∈ z.A) :
    z.val (r : K) = (r : F) := by
  have e1 := aux_lem_585 z hr (natCast_mem _ r.den)
  have e2 : (r : K) * r.den = r.num := by
    rw [Rat.cast_def, div_mul_cancel₀]
    exact_mod_cast r.den_nz
  rw [e2, aux_eq_lem_60, aux_eq_lem_4] at e1
  have aux_sym_7858 : (r : F) = r.num / r.den := Rat.cast_def r
  rw [aux_sym_7858, eq_div_iff (by exact_mod_cast r.den_nz)]
  exact e1.symm

end Value

private theorem number_field_finset_le_of_intermediate_field_lem {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] (y : τ → K) {f : K}
    (hf : f ∈ IntermediateField.adjoin ℚ (Set.range y)) :
    ∃ (G : Finset K) (C : ℝ), 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 K F),
      (∀ g ∈ G, g ∈ z.A) → f ∈ z.A ∧ ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i))) := by
  classical
  have hS : ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 K F), 0 ≤ ∑ i, ht (z.val (y i)) :=
    fun F _ _ z => Finset.sum_nonneg fun i _ => aux_sym_6339 _
  have aux_sym_5417 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨{y i}, 1, zero_le_one, fun F _ _ z hz => ⟨hz _ (Finset.mem_singleton_self _), ?_⟩⟩
    have h : ht (z.val (y i)) ≤ ∑ j, ht (z.val (y j)) :=
      Finset.single_le_sum (f := fun j => ht (z.val (y j))) (fun j _ => aux_sym_6339 _) (Finset.mem_univ i)
    linarith
  | algebraMap r =>
    rw [eq_ratCast (algebraMap ℚ K) r]
    refine ⟨{(r : K)}, (r.num.natAbs + r.den) * Real.log 2, mul_nonneg (by positivity) aux_sym_5417,
      fun F _ _ z hz => ⟨hz _ (Finset.mem_singleton_self _), ?_⟩⟩
    rw [aux_eq_lem_4002 z r (hz _ (Finset.mem_singleton_self _))]
    have h := aux_lem_3285 (F := F) r
    have h' := hS F z
    have hc : 0 ≤ ((r.num.natAbs : ℝ) + r.den) * Real.log 2 := mul_nonneg (by positivity) aux_sym_5417
    nlinarith [mul_nonneg hc h']
  | add x x' _ _ ih ih' =>
    obtain ⟨G, C, hC, h⟩ := ih
    obtain ⟨G', C', hC', h'⟩ := ih'
    refine ⟨G ∪ G', Real.log 2 + C + C', by linarith, fun F _ _ z hz => ?_⟩
    obtain ⟨hx, b⟩ := h F z fun g hg => hz g (Finset.mem_union_left _ hg)
    obtain ⟨hx', b'⟩ := h' F z fun g hg => hz g (Finset.mem_union_right _ hg)
    refine ⟨add_mem hx hx', ?_⟩
    rw [aux_lem_530 z hx hx']
    have s := aux_le_lem_992 (z.val x) (z.val x')
    have h0 := hS F z
    nlinarith [mul_nonneg aux_sym_5417 h0]
  | mul x x' _ _ ih ih' =>
    obtain ⟨G, C, hC, h⟩ := ih
    obtain ⟨G', C', hC', h'⟩ := ih'
    refine ⟨G ∪ G', C + C', by linarith, fun F _ _ z hz => ?_⟩
    obtain ⟨hx, b⟩ := h F z fun g hg => hz g (Finset.mem_union_left _ hg)
    obtain ⟨hx', b'⟩ := h' F z fun g hg => hz g (Finset.mem_union_right _ hg)
    refine ⟨mul_mem hx hx', ?_⟩
    rw [aux_lem_585 z hx hx']
    have s := aux_sym_8418 (z.val x) (z.val x')
    nlinarith
  | inv x _ ih =>
    obtain ⟨G, C, hC, h⟩ := ih
    refine ⟨insert x⁻¹ G, C, hC, fun F _ _ z hz => ?_⟩
    obtain ⟨hx, b⟩ := h F z fun g hg => hz g (Finset.mem_insert_of_mem hg)
    have hx' := hz _ (Finset.mem_insert_self _ _)
    refine ⟨hx', ?_⟩
    rw [aux_sym_63 z hx hx', aux_lem_7544]
    exact b

theorem aux_sym_8184 : numberFieldDef_66 := by
  intro K _ _ τ _ y E hE
  classical
  choose G C hC h using fun f : E => number_field_finset_le_of_intermediate_field_lem y (hE f f.2)
  refine ⟨Finset.univ.biUnion G, ∑ f, C f, Finset.sum_nonneg fun f _ => hC f, ?_⟩
  intro F _ _ z hz f hf
  have hS : 0 ≤ 1 + ∑ i, ht (z.val (y i)) := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => aux_sym_6339 (z.val (y i))
    linarith
  obtain ⟨-, b⟩ := h ⟨f, hf⟩ F z fun g hg => hz g (Finset.mem_biUnion.mpr ⟨⟨f, hf⟩, Finset.mem_univ _, hg⟩)
  calc ht (z.val f) ≤ C ⟨f, hf⟩ * (1 + ∑ i, ht (z.val (y i))) := b
    _ ≤ (∑ f, C f) * (1 + ∑ i, ht (z.val (y i))) :=
      mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun f _ => hC f) (Finset.mem_univ _)) hS

end aux_sym_5167.V.AuxNs296
