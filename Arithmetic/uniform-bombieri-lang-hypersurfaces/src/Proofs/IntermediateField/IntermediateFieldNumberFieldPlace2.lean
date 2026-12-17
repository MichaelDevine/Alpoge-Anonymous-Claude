import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs3
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open NumberField Height Module AuxNs ENNReal
noncomputable section

section
variable {ι ι' B κ : Type} [Fintype ι] [Fintype ι'] [Fintype B] [Fintype κ]
def AuxNs4479 (j : B → aux_sym_7787) (u : B → κ → aux_sym_7787) (c : ℝ) : Prop := ∃ (K : aux_sym_349) (j' : B → K.F) (u' : B → κ → K.F),
  (∀ β, j β = j' β) ∧ (∀ β i, u β i = u' β i) ∧ (∀ β, j' β ≠ 0 ∧ ∀ i, u' β i ≠ 0) ∧
    ∀ a b, aux_sym_5526 (fun w => Real.log (aux_sym_2804 w)) j' u' a b ≤ c * finrank ℚ K.F
theorem aux_lem_6877 : AuxNs4479 (fun _ : Unit => 1) (fun _ (_ : Unit) => 1) 0 := ⟨aux_sym_349.gen fun _ : Unit => 1, fun _ => 1, fun _ _ => 1, fun _ => rfl, fun _ _ => rfl,
  fun _ => ⟨one_ne_zero, fun _ => one_ne_zero⟩, fun a b => by simp [aux_sym_5526]⟩
theorem i_sup_lt_lem_3 {F : Type} [Field F] (w : F → ℝ) (hw : ∀ x, x ≠ 0 → 0 < w x) {a : ι → F} (ha : a ≠ 0) :
    0 < ⨆ i, w (a i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  exact (hw _ hi).trans_le (le_ciSup (f := fun i => w (a i)) (Finite.bddAbove_range _) i)
theorem le_of_number_field_place_lem_7 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (N : ℕ) : w N ≤ 1 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact (w.add_le _ _).trans (max_le ih (map_one w).le)
theorem place_eventually_eq_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] (j : B → F) (u : B → κ → F) (h0 : ∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) :
    ∀ᶠ w : FinitePlace F in Filter.cofinite, ∀ β, w (j β) = 1 ∧ ∀ i, w (u β i) = 1 :=
  Filter.eventually_all.2 fun β => (Filter.eventually_cofinite.2 (aux_ne_lem_176 (h0 β).1)).and
    (Filter.eventually_all.2 fun i => Filter.eventually_cofinite.2 (aux_ne_lem_176 ((h0 β).2 i)))
theorem finrank_log_le_of_number_field_lem_26 {F : Type} [Field F] [NumberField F] {a : ι → F} {b : ι' → F} (ha : a ≠ 0) (hb : b ≠ 0) (j : B → F)
    (u : B → κ → F) (h0 : ∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) (c : ℝ) (hc : ∀ a b, aux_sym_5526 aux_decl_299 j u a b ≤ c) (r M N : ℕ) (hN : 0 < N)
    (hi : ∀ v : InfinitePlace F, ∃ β, ⨆ i, v (a i) ≤ N * (v (j β ^ r) * ⨆ i, v (b i)))
    (hf : ∀ w : FinitePlace F, ∃ β, w N * ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)) (W W' : Finset (FinitePlace F))
    (hW : ∀ w ∈ W, ∃ β, ⨆ i, w (a i) ≤ w (j β ^ r * (aux_sym_1999 w : F) ^ (r + M)) * ⨆ i, w (b i))
    (hW' : ∀ w ∉ W', ∃ β, (∀ i, w (u β i) = 1) ∧ ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)) :
    logHeight a + M * ∑ w ∈ W, aux_decl_299 w ≤ logHeight b + r * c + 2 * finrank ℚ F * Real.log N + r * ∑ w ∈ W', aux_decl_299 w := by
  classical
  have aux_sym_3759 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have aux_sym_6612 : (0 : ℝ) ≤ r := r.cast_nonneg
  have key : ∀ w : FinitePlace F, ∃ β, Real.log (⨆ i, w (a i)) + M * (if w ∈ W then aux_decl_299 w else 0) ≤
      Real.log (⨆ i, w (b i)) + r * (Real.log (w (j β)) - if ∃ i, w (u β i) ≠ 1 then aux_decl_299 w else 0) - Real.log (w N) +
        r * (if w ∈ W' then aux_decl_299 w else 0) := fun w => by
    have p : ∀ x, x ≠ 0 → 0 < w x := fun x => FinitePlace.pos_iff.2
    have pa := i_sup_lt_lem_3 w p ha
    have pb := i_sup_lt_lem_3 w p hb
    have aux_sym_7933 := (log_le_of_place_lem_11 w).2.2.le
    have aux_sym_9989 := Real.log_nonpos (p _ aux_sym_3759).le (le_of_number_field_place_lem_7 w N)
    have e1 : ∀ β, r * (if ∃ i, w (u β i) ≠ 1 then aux_decl_299 w else 0) ≤ r * aux_decl_299 w := fun β =>
      mul_le_mul_of_nonneg_left (by split_ifs; exacts [le_rfl, aux_sym_7933]) aux_sym_6612
    have e2 : 0 ≤ r * (if w ∈ W' then aux_decl_299 w else 0) := mul_nonneg aux_sym_6612 (by split_ifs; exacts [aux_sym_7933, le_rfl])
    by_cases h1 : w ∈ W
    · obtain ⟨β, h⟩ := hW w h1
      have c0 := p _ (Nat.cast_ne_zero.2 (prime_iff_of_place_lem_2 w).1.ne_zero)
      have aux_sym_3336 := p _ (h0 β).1
      replace h := Real.log_le_log pa h
      rw [map_mul, map_pow, map_pow, Real.log_mul (by positivity) pb.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, show Real.log (w (aux_sym_1999 w : F)) = -aux_decl_299 w from (neg_neg _).symm] at h
      refine ⟨β, ?_⟩
      rw [if_pos h1]; push_cast at h; linarith [e1 β]
    rw [if_neg h1]
    by_cases h2 : w ∈ W'
    · obtain ⟨β, h⟩ := hf w
      have aux_sym_3336 := p _ (h0 β).1
      replace h := Real.log_le_log (mul_pos (p _ aux_sym_3759) pa) h
      rw [map_pow, Real.log_mul (p _ aux_sym_3759).ne' pa.ne', Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
      refine ⟨β, ?_⟩
      rw [if_pos h2]; linarith [e1 β]
    · obtain ⟨β, hu, h⟩ := hW' w h2
      have aux_sym_3336 := p _ (h0 β).1
      replace h := Real.log_le_log pa h
      rw [map_pow, Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
      refine ⟨β, ?_⟩
      rw [if_neg fun ⟨i, e⟩ => e (hu i)]; linarith
  choose β hβ using key
  choose α hα using hi
  have aux_sym_8466 : ∀ v : InfinitePlace F, v N = N := fun v => by rw [← v.norm_embedding_eq]; simp
  have inf : ∀ v : InfinitePlace F, v.mult * Real.log (⨆ i, v (a i)) ≤ v.mult * Real.log (v N) +
      r * (v.mult * Real.log (v (j (α v)))) + v.mult * Real.log (⨆ i, v (b i)) := fun v => by
    have p : ∀ x, x ≠ 0 → 0 < v x := fun x => InfinitePlace.pos_iff.2
    have pb := i_sup_lt_lem_3 v p hb
    have aux_sym_3336 := p _ (h0 (α v)).1
    have h := Real.log_le_log (i_sup_lt_lem_3 v p ha) (hα v)
    rw [map_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
    rw [aux_sym_8466]; linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg v.mult)]
  obtain ⟨fa, aux_sym_10896⟩ := place_log_lem_3 ha
  obtain ⟨fb, aux_sym_8738⟩ := place_log_lem_3 hb
  have fj := Filter.eventually_cofinite.1 (place_eventually_eq_of_number_field_lem_2 j u h0)
  obtain ⟨S, hS⟩ := (((fa.union fb).union
    (fj.union (aux_ne_lem_176 aux_sym_3759))).union (W.finite_toSet.union W'.finite_toSet)).exists_finset
  have aux_sym_2971 := place_log_lem_5 aux_sym_3759
  have aux_sym_7117 := hc α β
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inl h)))] at aux_sym_10896
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inr h)))] at aux_sym_8738
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inr fun e => h (by
    simp only [e, Real.log_one]))))] at aux_sym_2971
  rw [aux_sym_5526, finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inl fun e => h (by
    simp [e]))))] at aux_sym_7117
  replace aux_sym_7117 : ∑ v : InfinitePlace F, v.mult * Real.log (v (j (α v))) +
    ∑ w ∈ S, (Real.log (w (j (β w))) - if ∃ i, w (u (β w) i) ≠ 1 then aux_decl_299 w else 0) ≤ c := by convert aux_sym_7117
  have s1 := Finset.sum_le_sum (s := S) fun w _ => hβ w
  have s2 := Finset.sum_le_sum (s := Finset.univ) fun v _ => inf v
  have aux_sym_7098 : ∑ v : InfinitePlace F, v.mult * Real.log (v N) = finrank ℚ F * Real.log N := by
    simp only [aux_sym_8466]; rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 fun w h => (hS w).2 (.inr (.inl h)),
    Finset.inter_eq_right.2 fun w h => (hS w).2 (.inr (.inr h))] at s1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at s2
  linarith [mul_le_mul_of_nonneg_left aux_sym_7117 aux_sym_6612]
theorem aux_sym_349.i_sup_eq_lem_68 (K : aux_sym_349) (O : aux_sym_122) (a : ι → K.F) : ∃ x : K.F, ⨆ i, K.aux_sym_81 O (a i) = K.aux_sym_81 O x ∧
    aux_sym_9734 O.1 (fun i => (a i : aux_sym_7787)) = O.v x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, by simp, by simp [aux_sym_9734]; rfl⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => K.aux_sym_81 O (a i)
  exact ⟨a i, le_antisymm (ciSup_le hi) (le_ciSup (f := fun i => K.aux_sym_81 O (a i)) (Finite.bddAbove_range _) i),
    le_antisymm (Finset.sup_le fun j _ => (K.aux_lem_6753 O _ _).1 (hi j))
      (Finset.le_sup (f := fun i => O.v (a i)) (Finset.mem_univ i))⟩
theorem aux_sym_349.i_sup_iff_lem_2 (K : aux_sym_349) (O : aux_sym_122) (a : ι → K.F) (b : ι' → K.F) (x y : K.F) :
    K.aux_sym_81 O x * ⨆ i, K.aux_sym_81 O (a i) ≤ K.aux_sym_81 O y * ⨆ i, K.aux_sym_81 O (b i) ↔
      O.v x * aux_sym_9734 O.1 (fun i => (a i : aux_sym_7787)) ≤ O.v y * aux_sym_9734 O.1 fun i => (b i : aux_sym_7787) := by
  obtain ⟨a', h1, h2⟩ := K.i_sup_eq_lem_68 O a
  obtain ⟨b', h3, h4⟩ := K.i_sup_eq_lem_68 O b
  rw [h1, h2, h3, h4, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact K.aux_lem_6753 O _ _
theorem AuxNs4479.lift {j : B → aux_sym_7787} {u : B → κ → aux_sym_7787} {c : ℝ} (hc : AuxNs4479 j u c) (K₁ : aux_sym_349) :
    ∃ (K : aux_sym_349) (j' : B → K.F) (u' : B → κ → K.F), K₁.F ≤ K.F ∧ (j = fun β => (j' β : aux_sym_7787)) ∧
      (u = fun β i => (u' β i : aux_sym_7787)) ∧ (∀ β, j' β ≠ 0 ∧ ∀ i, u' β i ≠ 0) ∧
      ∀ a b, aux_sym_5526 aux_decl_299 j' u' a b ≤ c * finrank ℚ K.F := by
  obtain ⟨K₀, j', u', hj, hu, h0, h⟩ := hc
  let : Algebra K₀.F (K₀.aux_decl_213 K₁).F :=
    (IntermediateField.inclusion (le_sup_left : K₀.F ≤ (K₀.aux_decl_213 K₁).F)).toRingHom.toAlgebra
  refine ⟨K₀.aux_decl_213 K₁, fun β => algebraMap K₀.F _ (j' β), fun β i => algebraMap K₀.F _ (u' β i), le_sup_right, funext hj,
    funext₂ hu, fun β => ⟨(map_ne_zero _).2 (h0 β).1, fun i => (map_ne_zero _).2 ((h0 β).2 i)⟩, fun a b =>
      (finrank_alg_hom_le_of_log_lem j' u' h0 _ h a b).trans_eq ?_⟩
  rw [← finrank_mul_finrank ℚ K₀.F (K₀.aux_decl_213 K₁).F]; push_cast; ring
theorem log_ennreal_le_of_place_lem {a : ι → aux_sym_7787} {b : ι' → aux_sym_7787} (ha : a ≠ 0) {j : B → aux_sym_7787} {u : B → κ → aux_sym_7787} {c : ℝ}
    (hc : AuxNs4479 j u c) (r M N : ℕ) (hN : 0 < N)
    (hi : ∀ v : InfinitePlace aux_sym_7787, ∃ β, ⨆ i, v (a i) ≤ N * (v (j β ^ r) * ⨆ i, v (b i)))
    (hf : ∀ O : aux_sym_122, ∃ β, O.v N * aux_sym_9734 O.1 a ≤ O.v (j β ^ r) * aux_sym_9734 O.1 b) :
    ENNReal.ofReal (aux_decl_372 a) + M * aux_decl_22 {O | ∃ β, aux_sym_9734 O.1 a ≤ O.v (j β ^ r * (O.aux_sym_78 : aux_sym_7787) ^ (r + M)) * aux_sym_9734 O.1 b} ≤
      ENNReal.ofReal (aux_decl_372 b + r * c + 2 * Real.log N) +
        r * aux_decl_22 {O | ¬ ∃ β, (∀ i, O.v (u β i) = 1) ∧ aux_sym_9734 O.1 a ≤ O.v (j β ^ r) * aux_sym_9734 O.1 b} := by
  classical
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨v⟩ : Nonempty (InfinitePlace aux_sym_7787) := ⟨.mk (IsAlgClosed.lift (R := ℚ) (S := aux_sym_7787) (M := ℂ)).toRingHom⟩
    obtain ⟨β, h⟩ := hi v
    simpa using (i_sup_lt_lem_3 v (fun x => InfinitePlace.pos_iff.2) ha).trans_le h
  obtain ⟨K, j, u, hK, rfl, rfl, h0, hc⟩ := hc.lift ((aux_sym_349.gen a).aux_decl_213 (aux_sym_349.gen b))
  obtain ⟨a, rfl⟩ : ∃ a' : ι → K.F, a = fun i => (a' i : aux_sym_7787) :=
    ⟨fun i => ⟨a i, hK ((le_sup_left : (aux_sym_349.gen a).F ≤ _) (aux_sym_349.aux_sym_6336 a i))⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b' : ι' → K.F, b = fun i => (b' i : aux_sym_7787) :=
    ⟨fun i => ⟨b i, hK ((le_sup_right : (aux_sym_349.gen b).F ≤ _) (aux_sym_349.aux_sym_6336 b i))⟩, rfl⟩
  replace ha : a ≠ 0 := by rintro rfl; exact ha rfl
  replace hb : b ≠ 0 := by rintro rfl; exact hb rfl
  have one : ∀ {τ : Type} [Fintype τ] {x : τ → K.F}, x ≠ 0 → ∀ᶠ w : FinitePlace K.F in Filter.cofinite, ⨆ i, w (x i) = 1 :=
    fun hx => Filter.eventually_cofinite.2 ((place_log_lem_3 hx).1.subset fun w h e =>
      h (Real.eq_one_of_pos_of_log_eq_zero (i_sup_lt_lem_3 w (fun x => FinitePlace.pos_iff.2) hx) e))
  have aux_sym_1573 := Filter.eventually_cofinite.1 ((place_eventually_eq_of_number_field_lem_2 j u h0).and ((one ha).and (one hb)))
  have dom : ∀ O (y : K.F), ⨆ i, K.aux_sym_81 O (a i) ≤ K.aux_sym_81 O y * ⨆ i, K.aux_sym_81 O (b i) ↔
      aux_sym_9734 O.1 (fun i => (a i : aux_sym_7787)) ≤ O.v y * aux_sym_9734 O.1 fun i => (b i : aux_sym_7787) := fun O y => by
    simpa using K.i_sup_iff_lem_2 O a b 1 y
  have un : ∀ O (y : K.F), K.aux_sym_81 O y = 1 ↔ O.v y = 1 := fun O y => by
    simpa [le_antisymm_iff] using and_congr (K.aux_lem_6753 O y 1) (K.aux_lem_6753 O 1 y)
  have d0 : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast finrank_pos
  have aux_sym_4381 : ∀ W, 0 ≤ K.wt W := fun W => div_nonneg (Finset.sum_nonneg fun w _ => (log_le_of_place_lem_11 w).2.2.le) d0.le
  obtain ⟨W, hW, h_step_35953⟩ : ∃ W : Finset (FinitePlace K.F), (∀ w ∈ W, ∃ β,
      ⨆ i, w (a i) ≤ w (j β ^ r * (aux_sym_1999 w : K.F) ^ (r + M)) * ⨆ i, w (b i)) ∧ M * aux_decl_22 {O | ∃ β,
        aux_sym_9734 O.1 (fun i => (a i : aux_sym_7787)) ≤ O.v ((j β : aux_sym_7787) ^ r * (O.aux_sym_78 : aux_sym_7787) ^ (r + M)) *
          aux_sym_9734 O.1 fun i => (b i : aux_sym_7787)} = M * ENNReal.ofReal (K.wt W) := by
    rcases eq_or_ne M 0 with rfl | hM
    · exact ⟨∅, by simp, by simp⟩
    have : {w : FinitePlace K.F | ∃ β, ⨆ i, w (a i) ≤ w (j β ^ r * (aux_sym_1999 w : K.F) ^ (r + M)) * ⨆ i, w (b i)}.Finite :=
      aux_sym_1573.subset fun w ⟨β, h⟩ e => by
        rw [e.2.1, e.2.2, map_mul, map_pow, map_pow, (e.1 β).1, one_pow, one_mul, mul_one] at h
        exact (pow_lt_one₀ (apply_nonneg _ _) (((prime_iff_of_place_lem_2 w).2 _).2 dvd_rfl) (by omega)).not_ge h
    refine ⟨this.toFinset, fun w h => this.mem_toFinset.1 h, ?_⟩
    rw [← ennreal_eq_of_place_finset_lem]
    congr 3 with O
    rw [this.mem_toFinset]
    refine exists_congr fun β => ?_
    rw [dom, K.aux_eq_lem_4162]; simp
  obtain ⟨β₀, -⟩ := hf (Classical.arbitrary aux_sym_122)
  have f' : {w : FinitePlace K.F | ¬ ∃ β, (∀ i, w (u β i) = 1) ∧ ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)}.Finite :=
    aux_sym_1573.subset fun w h e => h ⟨β₀, (e.1 _).2, by rw [e.2.1, e.2.2, map_pow, (e.1 _).1, one_pow, one_mul]⟩
  have h_step_51314 : aux_decl_22 {O | ¬ ∃ β, (∀ i, O.v (u β i) = 1) ∧ aux_sym_9734 O.1 (fun i => (a i : aux_sym_7787)) ≤ O.v ((j β : aux_sym_7787) ^ r) *
      aux_sym_9734 O.1 fun i => (b i : aux_sym_7787)} = ENNReal.ofReal (K.wt f'.toFinset) := by
    rw [← ennreal_eq_of_place_finset_lem]
    congr 2 with O
    rw [f'.mem_toFinset]
    refine not_congr (exists_congr fun β => and_congr (forall_congr' fun i => (un O _).symm) ?_)
    rw [dom]; simp
  have m := finrank_log_le_of_number_field_lem_26 ha hb j u h0 _ hc r M N hN (fun v => by
      obtain ⟨v, rfl⟩ := InfinitePlace.comap_surjective (K := aux_sym_7787) v
      simpa using hi v)
    (fun w => by
      obtain ⟨O, rfl⟩ := K.aux_surjective_lem_48 w
      exact (hf O).imp fun β h => (K.i_sup_iff_lem_2 O a b N (j β ^ r)).2 (by simpa using h))
    W f'.toFinset hW fun w h => not_not.1 fun e => h (f'.mem_toFinset.2 e)
  rw [h_step_35953, h_step_51314, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_mul M.cast_nonneg,
    ← ENNReal.ofReal_mul r.cast_nonneg, ← ENNReal.ofReal_add (aux_le_lem_7207 _) (mul_nonneg M.cast_nonneg (aux_sym_4381 _))]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  rw [aux_eq_lem_7967, aux_eq_lem_7967, aux_sym_349.wt, aux_sym_349.wt]
  refine le_of_mul_le_mul_right ?_ d0
  field_simp
  linarith
end

end
end aux_sym_10583
