import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val.IntermediateFieldPolyNs29

open Module AuxNs6291 IntermediateField Polynomial
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem poly_aeval_eq_lem_29 (X : Frame k K) {s : ℕ} (b : Fin s → k) :
    aeval X.x (∏ j, (Polynomial.X - C (b j))) = aux_sym_310 X b := by
  simp [aux_sym_310, map_prod]

variable [AuxNs699 k K]

theorem aux_lem_8473 (hC : AuxNs2638) (X : Frame k K) {η : K} (hη : η ∈ X.R 2 0) (y : aux_sym_9762 k K) :
    y.aux_decl_218 (-(2 * X.K y)) η := by
  have h := (hC.aux_sym_3971 k K _ η).mp hη y
  simpa [Frame.R] using h

theorem prod_eq_of_finset_lem_27 (hC : AuxNs2638) (y : aux_sym_9762 k K) {ι : Type} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, y.aux_decl_218 0 (f i)) : y.aux_decl_218 0 (∏ i ∈ t, f i) ∧ y.val (∏ i ∈ t, f i) = ∏ i ∈ t, y.val (f i) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨by simpa using y.aux_sym_1816 hC.fld_124 (1 : k), by simpa using y.aux_lem_319 hC⟩
  | insert j t hj ih =>
    have hj' := h j (Finset.mem_insert_self j t)
    obtain ⟨ih1, ih2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    refine ⟨by simpa using y.aux_sym_1014 hC.aux_sym_7194 hj' ih1, ?_⟩
    rw [y.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 hj' ih1, ih2]

theorem alg_hom_lem_74 (hC : AuxNs2638) (X : Frame k K) (y : aux_sym_9762 k K) (hy : y.aux_decl_218 0 X.x) (a : k) :
    y.aux_decl_218 0 (X.x - algebraMap k K a) :=
  y.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 hy (y.aux_sym_1816 hC.fld_124 a)

theorem aux_lem_24638 (hC : AuxNs2638) (hO : AuxNs6470) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : AuxNs364 X b) {η : K} (hη : η ∈ X.R 2 0) (y : aux_sym_9762 k K) (hy : y.aux_decl_218 0 X.x) :
    y.aux_decl_218 0 (η * aux_sym_310 X b ^ 2) := by
  obtain ⟨-, -, -, -, hy'⟩ := hO k K X s b hB
  have h1 : y.aux_decl_218 1 (X.x - algebraMap k K (y.val X.x)) := y.alg_hom_lem_99 hC hy
  obtain ⟨-, -, hK, h_step_47719, -⟩ := (hy' y).2 (y.val X.x) h1
  have h_step_28447 := aux_lem_8473 hC X hη y
  by_cases hc : y.val X.x ∈ Set.range b
  · obtain ⟨i, hi⟩ := hc
    have hsplit : aux_sym_310 X b = (X.x - algebraMap k K (b i)) *
        ∏ j ∈ Finset.univ.erase i, (X.x - algebraMap k K (b j)) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have he : y.aux_decl_218 (y.aux_sym_61 (X.x - algebraMap k K (b i))) (X.x - algebraMap k K (b i)) := Or.inr le_rfl
    have h_step_12352 := (prod_eq_of_finset_lem_27 hC y (Finset.univ.erase i) (fun j => X.x - algebraMap k K (b j))
      fun j _ => alg_hom_lem_74 hC X y hy (b j)).1
    have h_step_25383 := y.aux_sym_1014 hC.aux_sym_7194 he h_step_12352
    rw [← hsplit] at h_step_25383
    have h_step_1668 := y.aux_sym_1014 hC.aux_sym_7194 h_step_25383 h_step_25383
    rw [← pow_two] at h_step_1668
    have aux_sym_3246 := y.aux_sym_1014 hC.aux_sym_7194 h_step_28447 h_step_1668
    rw [hK, ← hi] at aux_sym_3246
    exact y.aux_lem_27824 (by omega) aux_sym_3246
  · have hK0 := h_step_47719 hc
    rw [hK0] at h_step_28447
    have h_step_25383 : y.aux_decl_218 0 (aux_sym_310 X b) := (prod_eq_of_finset_lem_27 hC y Finset.univ (fun j => X.x - algebraMap k K (b j))
      fun j _ => alg_hom_lem_74 hC X y hy (b j)).1
    have h_step_1668 := y.aux_sym_1014 hC.aux_sym_7194 h_step_25383 h_step_25383
    rw [← pow_two] at h_step_1668
    simpa using y.aux_sym_1014 hC.aux_sym_7194 h_step_28447 h_step_1668

theorem prod_eq_of_alg_hom_lem_2 (hC : AuxNs2638) (hO : AuxNs6470) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : AuxNs364 X b) {η : K} (hη : η ∈ X.R 2 0) {c : k} (hc : c ∉ Set.range b) (y : aux_sym_9762 k K)
    (hy : y.aux_decl_218 1 (X.x - algebraMap k K c)) :
    y.val (η * aux_sym_310 X b ^ 2) = y.val η * (∏ j, (c - b j)) ^ 2 := by
  obtain ⟨-, -, -, -, hy'⟩ := hO k K X s b hB
  obtain ⟨hx, hxv, -, h_step_47719, -⟩ := (hy' y).2 c hy
  have h_step_28447 := aux_lem_8473 hC X hη y
  rw [h_step_47719 hc] at h_step_28447
  have h_step_25833 : y.aux_decl_218 0 η := by simpa using h_step_28447
  obtain ⟨hd, h_step_37899⟩ : y.aux_decl_218 0 (aux_sym_310 X b) ∧ y.val (aux_sym_310 X b) = ∏ j, y.val (X.x - algebraMap k K (b j)) :=
    prod_eq_of_finset_lem_27 hC y Finset.univ (fun j => X.x - algebraMap k K (b j))
    fun j _ => alg_hom_lem_74 hC X y hx (b j)
  have h_step_25847 : y.val (aux_sym_310 X b) = ∏ j, (c - b j) := by
    rw [h_step_37899]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [y.aux_lem_432 hC hx (y.aux_sym_1816 hC.fld_124 (b j)), hxv,
      y.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
  rw [y.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 h_step_25833 (y.aux_lem_14900 hC hd 2),
    y.aux_lem_531 hC hd, h_step_25847]

theorem finset_sum_mem_lem_49 {s : ℕ} (b r : Fin s → k) {c : k} (hc : c ∉ Set.range b) :
    (∑ i, r i / (c - b i)) * (∏ j, (c - b j)) ^ 2 =
      (∑ i, r i * ∏ j ∈ Finset.univ.erase i, (c - b j)) * ∏ j, (c - b j) := by
  rw [pow_two, ← mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : c - b i ≠ 0 := sub_ne_zero.mpr fun h => hc ⟨i, h.symm⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  field_simp

theorem finset_eval_eq_lem {s : ℕ} (b r : Fin s → k) (i : Fin s) :
    (aux_sym_4111 b r).eval (b i) = r i * ∏ j ∈ Finset.univ.erase i, (b i - b j) := by
  simp only [aux_sym_4111, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.sum_eq_single i]
  · intro l _ hl
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hl h.symm, Finset.mem_univ i⟩) (sub_self _),
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem aux_decl_21 (hC : AuxNs2638) (hO : AuxNs6470) (h_step_13802 : polyDef_199) (h_step_24441 : algHomEvalSumDef_4) (hRS : algHomSumDef)
    (X : Frame k K) {s : ℕ} (b : Fin s → k) (hB : AuxNs364 X b) {η : K} (hη : η ∈ X.R 2 0) :
    traceAevalDef X (η * aux_sym_310 X b) ∧
      aux_sym_79 X (η * aux_sym_310 X b) = aux_sym_4111 b (fun i => aux_sym_4713 X (b i) η) ∧
      aux_sym_79 X (η * aux_sym_310 X b ^ 2) = aux_sym_4111 b (fun i => aux_sym_4713 X (b i) η) * ∏ j, (Polynomial.X - C (b j)) ∧
      ∀ u, aux_sym_352 X b u η = ∑ i, u i * aux_sym_4713 X (b i) η := by
  have : IsAlgClosed k := AuxNs699.fld_78 (F := K)
  obtain ⟨hT, -, -, -, -⟩ := hO k K X s b hB
  set r : Fin s → k := fun i => aux_sym_4713 X (b i) η with hr
  set P : k[X] := ∏ j, (Polynomial.X - C (b j)) with hP
  have hreg : ∀ y : aux_sym_9762 k K, y.aux_decl_218 0 X.x → y.aux_decl_218 0 (η * aux_sym_310 X b ^ 2) :=
    aux_lem_24638 hC hO X b hB hη
  have key : aux_sym_79 X (η * aux_sym_310 X b ^ 2) = aux_sym_4111 b r * P := by
    apply eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_range b).infinite_compl
    intro c hc
    have hc' : c ∉ Set.range b := hc
    show (aux_sym_79 X (η * aux_sym_310 X b ^ 2)).eval c = (aux_sym_4111 b r * P).eval c
    rw [h_step_24441 k K X s b hB _ hreg c hc']
    have aux_sym_6822 : (∑ᶠ (y : aux_sym_9762 k K) (_ : y.aux_decl_218 1 (X.x - algebraMap k K c)), y.val (η * aux_sym_310 X b ^ 2)) =
        ∑ᶠ (y : aux_sym_9762 k K) (_ : y.aux_decl_218 1 (X.x - algebraMap k K c)), y.val η * (∏ j, (c - b j)) ^ 2 :=
      finsum_congr fun y => finsum_congr fun hy => prod_eq_of_alg_hom_lem_2 hC hO X b hB hη hc' y hy
    rw [aux_sym_6822]
    have hm : (∑ᶠ (y : aux_sym_9762 k K) (_ : y.aux_decl_218 1 (X.x - algebraMap k K c)), y.val η) * (∏ j, (c - b j)) ^ 2 =
        ∑ᶠ (y : aux_sym_9762 k K) (_ : y.aux_decl_218 1 (X.x - algebraMap k K c)), y.val η * (∏ j, (c - b j)) ^ 2 := by
      rw [finsum_mul]
      refine finsum_congr fun y => ?_
      rw [finsum_eq_if, finsum_eq_if]
      split_ifs <;> simp
    rw [← hm, ((hRS k K X s b hB η hη).2 c hc'), finset_sum_mem_lem_49 b r hc']
    simp [hP, aux_sym_4111, eval_finsetSum, eval_prod]
  have hinj : Function.Injective (aeval (R := k) (AdjoinSimple.gen k X.x)) := by
    rw [← transcendental_iff_injective,
      ← transcendental_algebraMap_iff (algebraMap k⟮X.x⟯ K).injective, AdjoinSimple.algebraMap_gen]
    exact hT
  have hd : algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P) = aux_sym_310 X b := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, hP, poly_aeval_eq_lem_29]
  have aux_sym_6653 : aeval (AdjoinSimple.gen k X.x) P ≠ 0 := by
    intro h
    have hP0 : P ≠ 0 := (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (b j)).ne_zero
    exact hP0 (hinj (h.trans (map_zero _).symm))
  have h_step_2428 : traceAevalDef X (η * aux_sym_310 X b ^ 2) := (h_step_13802 k K X _ hreg).1
  have h_step_37980 : Algebra.trace k⟮X.x⟯ K (η * aux_sym_310 X b ^ 2) =
      aeval (AdjoinSimple.gen k X.x) P * Algebra.trace k⟮X.x⟯ K (η * aux_sym_310 X b) := by
    rw [← hd, show η * (algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P)) ^ 2 =
      algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P) *
        (η * algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P)) by ring,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  have h_step_9945 : Algebra.trace k⟮X.x⟯ K (η * aux_sym_310 X b) = aeval (AdjoinSimple.gen k X.x) (aux_sym_4111 b r) := by
    have h := h_step_2428
    rw [traceAevalDef, key, map_mul, h_step_37980] at h
    apply mul_left_cancel₀ aux_sym_6653
    rw [← h, mul_comm]
  have h_step_8110 : traceAevalDef X (η * aux_sym_310 X b) := Classical.epsilon_spec (p := fun p =>
    aeval (AdjoinSimple.gen k X.x) p = Algebra.trace k⟮X.x⟯ K (η * aux_sym_310 X b)) ⟨aux_sym_4111 b r, h_step_9945.symm⟩
  have h_step_15718 : aux_sym_79 X (η * aux_sym_310 X b) = aux_sym_4111 b r := hinj (by rw [h_step_8110, h_step_9945])
  refine ⟨h_step_8110, h_step_15718, key, fun u => ?_⟩
  simp only [aux_sym_352, h_step_15718]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hQ : ∏ j ∈ Finset.univ.erase i, (b i - b j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => Finset.ne_of_mem_erase hj (hB.inj h).symm
  rw [finset_eval_eq_lem, mul_div_assoc, mul_div_assoc, div_self hQ, mul_one]

end aux_sym_5167.AuxNs6225.Val.IntermediateFieldPolyNs29

namespace aux_sym_5167.AuxNs6225.Val

theorem aux_lem_6346 : auxDef_4114 := by
  intro hC hO h_step_13802 h_step_24441 hRS k K _ _ _ _ X s b hB η hη
  exact IntermediateFieldPolyNs29.aux_decl_21 hC hO h_step_13802 h_step_24441 hRS X b hB hη

end aux_sym_5167.AuxNs6225.Val
