import Proofs.WittSubspace.ArtinGaloisNs3042WittSubspaceNs70
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open NumberField Height Module PolynomialRingsNs ENNReal
noncomputable section

section
variable {ι ι' B κ : Type} [Fintype ι] [Fintype ι'] [Fintype B] [Fintype κ]
def WittSubspaceNs766 (j : B → ArtinGaloisStruct462) (u : B → κ → ArtinGaloisStruct462) (c : ℝ) : Prop := ∃ (K : WittSubspaceNs70) (j' : B → K.F) (u' : B → κ → K.F),
  (∀ β, j β = j' β) ∧ (∀ β i, u β i = u' β i) ∧ (∀ β, j' β ≠ 0 ∧ ∀ i, u' β i ≠ 0) ∧
    ∀ a b, artin_galois_lt_of_sum_lem (fun w => Real.log (norm_integral_eq_of_measurable_lem w)) j' u' a b ≤ c * finrank ℚ K.F
theorem witt_subspace_ne_zero_lem_70 : WittSubspaceNs766 (fun _ : Unit => 1) (fun _ (_ : Unit) => 1) 0 := ⟨WittSubspaceNs70.gen fun _ : Unit => 1, fun _ => 1, fun _ _ => 1, fun _ => rfl, fun _ _ => rfl,
  fun _ => ⟨one_ne_zero, fun _ => one_ne_zero⟩, fun a b => by simp [artin_galois_lt_of_sum_lem]⟩
theorem witt_subspace_lt_lem_76 {F : Type} [Field F] (w : F → ℝ) (hw : ∀ x, x ≠ 0 → 0 < w x) {a : ι → F} (ha : a ≠ 0) :
    0 < ⨆ i, w (a i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  exact (hw _ hi).trans_le (le_ciSup (f := fun i => w (a i)) (Finite.bddAbove_range _) i)
theorem fin_place_abs_eventually_lem {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (N : ℕ) : w N ≤ 1 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact (w.add_le _ _).trans (max_le ih (map_one w).le)
theorem fin_place_eq_lem_40 {F : Type} [Field F] [NumberField F] (j : B → F) (u : B → κ → F) (h0 : ∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) :
    ∀ᶠ w : FinitePlace F in Filter.cofinite, ∀ β, w (j β) = 1 ∧ ∀ i, w (u β i) = 1 :=
  Filter.eventually_all.2 fun β => (Filter.eventually_cofinite.2 (fin_place_log_height_abs_exists_lem (h0 β).1)).and
    (Filter.eventually_all.2 fun i => Filter.eventually_cofinite.2 (fin_place_log_height_abs_exists_lem ((h0 β).2 i)))
theorem witt_subspace_prop_of_inf_place_fin_place_lem_18 {F : Type} [Field F] [NumberField F] {a : ι → F} {b : ι' → F} (ha : a ≠ 0) (hb : b ≠ 0) (j : B → F)
    (u : B → κ → F) (h0 : ∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) (c : ℝ) (hc : ∀ a b, artin_galois_lt_of_sum_lem convexMeasureDef_42 j u a b ≤ c) (r M N : ℕ) (hN : 0 < N)
    (hi : ∀ v : InfinitePlace F, ∃ β, ⨆ i, v (a i) ≤ N * (v (j β ^ r) * ⨆ i, v (b i)))
    (hf : ∀ w : FinitePlace F, ∃ β, w N * ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)) (W W' : Finset (FinitePlace F))
    (hW : ∀ w ∈ W, ∃ β, ⨆ i, w (a i) ≤ w (j β ^ r * (IsFinPlaceAbsFinPlaceLtPred w : F) ^ (r + M)) * ⨆ i, w (b i))
    (hW' : ∀ w ∉ W', ∃ β, (∀ i, w (u β i) = 1) ∧ ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)) :
    logHeight a + M * ∑ w ∈ W, convexMeasureDef_42 w ≤ logHeight b + r * c + 2 * finrank ℚ F * Real.log N + r * ∑ w ∈ W', convexMeasureDef_42 w := by
  classical
  have MatrixLinearNs996 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have abelianHeightsDef_526 : (0 : ℝ) ≤ r := r.cast_nonneg
  have key : ∀ w : FinitePlace F, ∃ β, Real.log (⨆ i, w (a i)) + M * (if w ∈ W then convexMeasureDef_42 w else 0) ≤
      Real.log (⨆ i, w (b i)) + r * (Real.log (w (j β)) - if ∃ i, w (u β i) ≠ 1 then convexMeasureDef_42 w else 0) - Real.log (w N) +
        r * (if w ∈ W' then convexMeasureDef_42 w else 0) := fun w => by
    have p : ∀ x, x ≠ 0 → 0 < w x := fun x => FinitePlace.pos_iff.2
    have pa := witt_subspace_lt_lem_76 w p ha
    have pb := witt_subspace_lt_lem_76 w p hb
    have convexMeasureDef_642 := (log_le_of_fin_place_lem_6 w).2.2.le
    have idealNormIdealDiscrDef_2 := Real.log_nonpos (p _ MatrixLinearNs996).le (fin_place_abs_eventually_lem w N)
    have e1 : ∀ β, r * (if ∃ i, w (u β i) ≠ 1 then convexMeasureDef_42 w else 0) ≤ r * convexMeasureDef_42 w := fun β =>
      mul_le_mul_of_nonneg_left (by split_ifs; exacts [le_rfl, convexMeasureDef_642]) abelianHeightsDef_526
    have e2 : 0 ≤ r * (if w ∈ W' then convexMeasureDef_42 w else 0) := mul_nonneg abelianHeightsDef_526 (by split_ifs; exacts [convexMeasureDef_642, le_rfl])
    by_cases h1 : w ∈ W
    · obtain ⟨β, h⟩ := hW w h1
      have c0 := p _ (Nat.cast_ne_zero.2 (witt_subspace_iff_of_fin_place_prime_lem_2 w).1.ne_zero)
      have ideal_zmod_eventually_lem := p _ (h0 β).1
      replace h := Real.log_le_log pa h
      rw [map_mul, map_pow, map_pow, Real.log_mul (by positivity) pb.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, show Real.log (w (IsFinPlaceAbsFinPlaceLtPred w : F)) = -convexMeasureDef_42 w from (neg_neg _).symm] at h
      refine ⟨β, ?_⟩
      rw [if_pos h1]; push_cast at h; linarith [e1 β]
    rw [if_neg h1]
    by_cases h2 : w ∈ W'
    · obtain ⟨β, h⟩ := hf w
      have ideal_zmod_eventually_lem := p _ (h0 β).1
      replace h := Real.log_le_log (mul_pos (p _ MatrixLinearNs996) pa) h
      rw [map_pow, Real.log_mul (p _ MatrixLinearNs996).ne' pa.ne', Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
      refine ⟨β, ?_⟩
      rw [if_pos h2]; linarith [e1 β]
    · obtain ⟨β, hu, h⟩ := hW' w h2
      have ideal_zmod_eventually_lem := p _ (h0 β).1
      replace h := Real.log_le_log pa h
      rw [map_pow, Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
      refine ⟨β, ?_⟩
      rw [if_neg fun ⟨i, e⟩ => e (hu i)]; linarith
  choose β hβ using key
  choose α hα using hi
  have finrank_log_ne_zero_of_inf_place_lem : ∀ v : InfinitePlace F, v N = N := fun v => by rw [← v.norm_embedding_eq]; simp
  have inf : ∀ v : InfinitePlace F, v.mult * Real.log (⨆ i, v (a i)) ≤ v.mult * Real.log (v N) +
      r * (v.mult * Real.log (v (j (α v)))) + v.mult * Real.log (⨆ i, v (b i)) := fun v => by
    have p : ∀ x, x ≠ 0 → 0 < v x := fun x => InfinitePlace.pos_iff.2
    have pb := witt_subspace_lt_lem_76 v p hb
    have ideal_zmod_eventually_lem := p _ (h0 (α v)).1
    have h := Real.log_le_log (witt_subspace_lt_lem_76 v p ha) (hα v)
    rw [map_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
    rw [finrank_log_ne_zero_of_inf_place_lem]; linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg v.mult)]
  obtain ⟨fa, matrix_linear_eq_lem_13958⟩ := fin_place_log_finite_of_inf_place_lem ha
  obtain ⟨fb, artin_galois_le_lem_2990⟩ := fin_place_log_finite_of_inf_place_lem hb
  have fj := Filter.eventually_cofinite.1 (fin_place_eq_lem_40 j u h0)
  obtain ⟨S, hS⟩ := (((fa.union fb).union
    (fj.union (fin_place_log_height_abs_exists_lem MatrixLinearNs996))).union (W.finite_toSet.union W'.finite_toSet)).exists_finset
  have coreArithmeticDef_782 := fin_place_log_eq_zero_of_inf_place_lem MatrixLinearNs996
  have coreArithmeticDef_1900 := hc α β
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inl h)))] at matrix_linear_eq_lem_13958
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inr h)))] at artin_galois_le_lem_2990
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inr fun e => h (by
    simp only [e, Real.log_one]))))] at coreArithmeticDef_782
  rw [artin_galois_lt_of_sum_lem, finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inl fun e => h (by
    simp [e]))))] at coreArithmeticDef_1900
  replace coreArithmeticDef_1900 : ∑ v : InfinitePlace F, v.mult * Real.log (v (j (α v))) +
    ∑ w ∈ S, (Real.log (w (j (β w))) - if ∃ i, w (u (β w) i) ≠ 1 then convexMeasureDef_42 w else 0) ≤ c := by convert coreArithmeticDef_1900
  have s1 := Finset.sum_le_sum (s := S) fun w _ => hβ w
  have s2 := Finset.sum_le_sum (s := Finset.univ) fun v _ => inf v
  have witt_subspace_eq_lem_2272 : ∑ v : InfinitePlace F, v.mult * Real.log (v N) = finrank ℚ F * Real.log N := by
    simp only [finrank_log_ne_zero_of_inf_place_lem]; rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 fun w h => (hS w).2 (.inr (.inl h)),
    Finset.inter_eq_right.2 fun w h => (hS w).2 (.inr (.inr h))] at s1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at s2
  linarith [mul_le_mul_of_nonneg_left coreArithmeticDef_1900 abelianHeightsDef_526]
theorem WittSubspaceNs70.witt_subspace_eq_lem_3072 (K : WittSubspaceNs70) (O : WittSubspaceNs26) (a : ι → K.F) : ∃ x : K.F, ⨆ i, K.tensor_liouville_le_lem_2 O (a i) = K.tensor_liouville_le_lem_2 O x ∧
    valDef_34 O.1 (fun i => (a i : ArtinGaloisStruct462)) = O.v x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, by simp, by simp [valDef_34]; rfl⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => K.tensor_liouville_le_lem_2 O (a i)
  exact ⟨a i, le_antisymm (ciSup_le hi) (le_ciSup (f := fun i => K.tensor_liouville_le_lem_2 O (a i)) (Finite.bddAbove_range _) i),
    le_antisymm (Finset.sup_le fun j _ => (K.witt_subspace_iff_lem_32 O _ _).1 (hi j))
      (Finset.le_sup (f := fun i => O.v (a i)) (Finset.mem_univ i))⟩
theorem WittSubspaceNs70.witt_subspace_iff_lem_80 (K : WittSubspaceNs70) (O : WittSubspaceNs26) (a : ι → K.F) (b : ι' → K.F) (x y : K.F) :
    K.tensor_liouville_le_lem_2 O x * ⨆ i, K.tensor_liouville_le_lem_2 O (a i) ≤ K.tensor_liouville_le_lem_2 O y * ⨆ i, K.tensor_liouville_le_lem_2 O (b i) ↔
      O.v x * valDef_34 O.1 (fun i => (a i : ArtinGaloisStruct462)) ≤ O.v y * valDef_34 O.1 fun i => (b i : ArtinGaloisStruct462) := by
  obtain ⟨a', h1, h2⟩ := K.witt_subspace_eq_lem_3072 O a
  obtain ⟨b', h3, h4⟩ := K.witt_subspace_eq_lem_3072 O b
  rw [h1, h2, h3, h4, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact K.witt_subspace_iff_lem_32 O _ _
theorem WittSubspaceNs766.lift {j : B → ArtinGaloisStruct462} {u : B → κ → ArtinGaloisStruct462} {c : ℝ} (hc : WittSubspaceNs766 j u c) (K₁ : WittSubspaceNs70) :
    ∃ (K : WittSubspaceNs70) (j' : B → K.F) (u' : B → κ → K.F), K₁.F ≤ K.F ∧ (j = fun β => (j' β : ArtinGaloisStruct462)) ∧
      (u = fun β i => (u' β i : ArtinGaloisStruct462)) ∧ (∀ β, j' β ≠ 0 ∧ ∀ i, u' β i ≠ 0) ∧
      ∀ a b, artin_galois_lt_of_sum_lem convexMeasureDef_42 j' u' a b ≤ c * finrank ℚ K.F := by
  obtain ⟨K₀, j', u', hj, hu, h0, h⟩ := hc
  let : Algebra K₀.F (K₀.abs_eq_lem_14 K₁).F :=
    (IntermediateField.inclusion (le_sup_left : K₀.F ≤ (K₀.abs_eq_lem_14 K₁).F)).toRingHom.toAlgebra
  refine ⟨K₀.abs_eq_lem_14 K₁, fun β => algebraMap K₀.F _ (j' β), fun β i => algebraMap K₀.F _ (u' β i), le_sup_right, funext hj,
    funext₂ hu, fun β => ⟨(map_ne_zero _).2 (h0 β).1, fun i => (map_ne_zero _).2 ((h0 β).2 i)⟩, fun a b =>
      (finrank_le_of_log_lem j' u' h0 _ h a b).trans_eq ?_⟩
  rw [← finrank_mul_finrank ℚ K₀.F (K₀.abs_eq_lem_14 K₁).F]; push_cast; ring
theorem abs_exists_of_inf_place_lem {a : ι → ArtinGaloisStruct462} {b : ι' → ArtinGaloisStruct462} (ha : a ≠ 0) {j : B → ArtinGaloisStruct462} {u : B → κ → ArtinGaloisStruct462} {c : ℝ}
    (hc : WittSubspaceNs766 j u c) (r M N : ℕ) (hN : 0 < N)
    (hi : ∀ v : InfinitePlace ArtinGaloisStruct462, ∃ β, ⨆ i, v (a i) ≤ N * (v (j β ^ r) * ⨆ i, v (b i)))
    (hf : ∀ O : WittSubspaceNs26, ∃ β, O.v N * valDef_34 O.1 a ≤ O.v (j β ^ r) * valDef_34 O.1 b) :
    ENNReal.ofReal (affineHeight a) + M * cont_eq_lem {O | ∃ β, valDef_34 O.1 a ≤ O.v (j β ^ r * (O.complex_analytic_eq_lem_4 : ArtinGaloisStruct462) ^ (r + M)) * valDef_34 O.1 b} ≤
      ENNReal.ofReal (affineHeight b + r * c + 2 * Real.log N) +
        r * cont_eq_lem {O | ¬ ∃ β, (∀ i, O.v (u β i) = 1) ∧ valDef_34 O.1 a ≤ O.v (j β ^ r) * valDef_34 O.1 b} := by
  classical
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨v⟩ : Nonempty (InfinitePlace ArtinGaloisStruct462) := ⟨.mk (IsAlgClosed.lift (R := ℚ) (S := ArtinGaloisStruct462) (M := ℂ)).toRingHom⟩
    obtain ⟨β, h⟩ := hi v
    simpa using (witt_subspace_lt_lem_76 v (fun x => InfinitePlace.pos_iff.2) ha).trans_le h
  obtain ⟨K, j, u, hK, rfl, rfl, h0, hc⟩ := hc.lift ((WittSubspaceNs70.gen a).abs_eq_lem_14 (WittSubspaceNs70.gen b))
  obtain ⟨a, rfl⟩ : ∃ a' : ι → K.F, a = fun i => (a' i : ArtinGaloisStruct462) :=
    ⟨fun i => ⟨a i, hK ((le_sup_left : (WittSubspaceNs70.gen a).F ≤ _) (WittSubspaceNs70.witt_subspace_mem_lem_370 a i))⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b' : ι' → K.F, b = fun i => (b' i : ArtinGaloisStruct462) :=
    ⟨fun i => ⟨b i, hK ((le_sup_right : (WittSubspaceNs70.gen b).F ≤ _) (WittSubspaceNs70.witt_subspace_mem_lem_370 b i))⟩, rfl⟩
  replace ha : a ≠ 0 := by rintro rfl; exact ha rfl
  replace hb : b ≠ 0 := by rintro rfl; exact hb rfl
  have one : ∀ {τ : Type} [Fintype τ] {x : τ → K.F}, x ≠ 0 → ∀ᶠ w : FinitePlace K.F in Filter.cofinite, ⨆ i, w (x i) = 1 :=
    fun hx => Filter.eventually_cofinite.2 ((fin_place_log_finite_of_inf_place_lem hx).1.subset fun w h e =>
      h (Real.eq_one_of_pos_of_log_eq_zero (witt_subspace_lt_lem_76 w (fun x => FinitePlace.pos_iff.2) hx) e))
  have tac_step_4 := Filter.eventually_cofinite.1 ((fin_place_eq_lem_40 j u h0).and ((one ha).and (one hb)))
  have dom : ∀ O (y : K.F), ⨆ i, K.tensor_liouville_le_lem_2 O (a i) ≤ K.tensor_liouville_le_lem_2 O y * ⨆ i, K.tensor_liouville_le_lem_2 O (b i) ↔
      valDef_34 O.1 (fun i => (a i : ArtinGaloisStruct462)) ≤ O.v y * valDef_34 O.1 fun i => (b i : ArtinGaloisStruct462) := fun O y => by
    simpa using K.witt_subspace_iff_lem_80 O a b 1 y
  have un : ∀ O (y : K.F), K.tensor_liouville_le_lem_2 O y = 1 ↔ O.v y = 1 := fun O y => by
    simpa [le_antisymm_iff] using and_congr (K.witt_subspace_iff_lem_32 O y 1) (K.witt_subspace_iff_lem_32 O 1 y)
  have d0 : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast finrank_pos
  have sqrt_norm_le_lem_4 : ∀ W, 0 ≤ K.wt W := fun W => div_nonneg (Finset.sum_nonneg fun w _ => (log_le_of_fin_place_lem_6 w).2.2.le) d0.le
  obtain ⟨W, hW, h_step_hyp_40694⟩ : ∃ W : Finset (FinitePlace K.F), (∀ w ∈ W, ∃ β,
      ⨆ i, w (a i) ≤ w (j β ^ r * (IsFinPlaceAbsFinPlaceLtPred w : K.F) ^ (r + M)) * ⨆ i, w (b i)) ∧ M * cont_eq_lem {O | ∃ β,
        valDef_34 O.1 (fun i => (a i : ArtinGaloisStruct462)) ≤ O.v ((j β : ArtinGaloisStruct462) ^ r * (O.complex_analytic_eq_lem_4 : ArtinGaloisStruct462) ^ (r + M)) *
          valDef_34 O.1 fun i => (b i : ArtinGaloisStruct462)} = M * ENNReal.ofReal (K.wt W) := by
    rcases eq_or_ne M 0 with rfl | hM
    · exact ⟨∅, by simp, by simp⟩
    have : {w : FinitePlace K.F | ∃ β, ⨆ i, w (a i) ≤ w (j β ^ r * (IsFinPlaceAbsFinPlaceLtPred w : K.F) ^ (r + M)) * ⨆ i, w (b i)}.Finite :=
      tac_step_4.subset fun w ⟨β, h⟩ e => by
        rw [e.2.1, e.2.2, map_mul, map_pow, map_pow, (e.1 β).1, one_pow, one_mul, mul_one] at h
        exact (pow_lt_one₀ (apply_nonneg _ _) (((witt_subspace_iff_of_fin_place_prime_lem_2 w).2 _).2 dvd_rfl) (by omega)).not_ge h
    refine ⟨this.toFinset, fun w h => this.mem_toFinset.1 h, ?_⟩
    rw [← abs_mem_of_fin_place_lem]
    congr 3 with O
    rw [this.mem_toFinset]
    refine exists_congr fun β => ?_
    rw [dom, K.witt_subspace_exists_lem_48]; simp
  obtain ⟨β₀, -⟩ := hf (Classical.arbitrary WittSubspaceNs26)
  have f' : {w : FinitePlace K.F | ¬ ∃ β, (∀ i, w (u β i) = 1) ∧ ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)}.Finite :=
    tac_step_4.subset fun w h e => h ⟨β₀, (e.1 _).2, by rw [e.2.1, e.2.2, map_pow, (e.1 _).1, one_pow, one_mul]⟩
  have h_step_hyp_58006 : cont_eq_lem {O | ¬ ∃ β, (∀ i, O.v (u β i) = 1) ∧ valDef_34 O.1 (fun i => (a i : ArtinGaloisStruct462)) ≤ O.v ((j β : ArtinGaloisStruct462) ^ r) *
      valDef_34 O.1 fun i => (b i : ArtinGaloisStruct462)} = ENNReal.ofReal (K.wt f'.toFinset) := by
    rw [← abs_mem_of_fin_place_lem]
    congr 2 with O
    rw [f'.mem_toFinset]
    refine not_congr (exists_congr fun β => and_congr (forall_congr' fun i => (un O _).symm) ?_)
    rw [dom]; simp
  have m := witt_subspace_prop_of_inf_place_fin_place_lem_18 ha hb j u h0 _ hc r M N hN (fun v => by
      obtain ⟨v, rfl⟩ := InfinitePlace.comap_surjective (K := ArtinGaloisStruct462) v
      simpa using hi v)
    (fun w => by
      obtain ⟨O, rfl⟩ := K.surj_iff_lem_28 w
      exact (hf O).imp fun β h => (K.witt_subspace_iff_lem_80 O a b N (j β ^ r)).2 (by simpa using h))
    W f'.toFinset hW fun w h => not_not.1 fun e => h (f'.mem_toFinset.2 e)
  rw [h_step_hyp_40694, h_step_hyp_58006, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_mul M.cast_nonneg,
    ← ENNReal.ofReal_mul r.cast_nonneg, ← ENNReal.ofReal_add (witt_subspace_le_lem_930 _) (mul_nonneg M.cast_nonneg (sqrt_norm_le_lem_4 _))]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  rw [matrix_linear_exists_lem_724, matrix_linear_exists_lem_724, WittSubspaceNs70.wt, WittSubspaceNs70.wt]
  refine le_of_mul_le_mul_right ?_ d0
  field_simp
  linarith
end

end
end ArtinGaloisNs3042
