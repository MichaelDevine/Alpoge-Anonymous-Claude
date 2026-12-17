module
public import Proofs.WittVector.WittMvpolyMatrix6
public import Proofs.MvPolynomial.MvpolySubmodulePrimeLe6
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5276
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309 aux_sym_5167.aux_sym_10678.AuxNs2143

namespace AuxNs2960

section aux_sym_6286
variable {p : ℕ} {K : Type} [Field K] {ι : Type}

theorem coeff_eq_lem_18 (m : ℕ) (l : ι) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : ι => m + 1) := by
  simp only [aux_sym_3790, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]
  try rfl

theorem aux_eq_lem_1574 (m : ℕ) (l : ι) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : ι => m + 1) ^ p ^ m := by
  rw [aux_sym_2528, aeval_X, coeff_eq_lem_18, Nat.add_sub_cancel]
  try rfl

variable [Fact p.Prime]

theorem aux_eq_lem_5212 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * aux_sym_3308 (dep := fun _ : ι => m + 1) p (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : ι => m + 1)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308, Nat.cast_pow, zero_add]
  rw [pow_succ]
  field_simp
  ring

theorem mvpoly_mem_lem_6 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    aux_sym_2528 p (fun _ : ι => m + 1) K F ∈ submoduleDef_45 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine aux_sym_6919.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := aux_sym_9444.aux_lem_6521
    (f := fun l => (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : ι => m + 1)) (e := fun _ => p ^ m)
    (fun l => aux_eq_lem_1574 m l) hb
  have hw : aux_sym_377 (dep := fun _ : ι => m + 1) p τ (aux_sym_9444.up (fun l => (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : ι => m + 1))
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    aux_sym_9444.finsupp_eq_lem_128 (fun l => aux_eq_lem_5212 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht

theorem aux_mem_lem_2213 (m : ℕ) (ω : ι → ℝ) {t₀ : ℝ} (l : ι) (h0 : 0 ≤ ω l) (hl : ω l ≤ t₀) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) ∈ submoduleDef_45 p _ K ω t₀ := by
  have h := mvpoly_mem_lem_6 (p := p) (K := K) m (X l) ω (ω l) h0 (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rw [totalDegree_X, Nat.cast_one, mul_one] at h
  exact aux_le_lem_9650 hl h
end aux_sym_6286

section aux_sym_10970
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem prod_mem_lem_31 {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → AuxStruct4 K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (b i)) : ∏ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact aux_mem_lem_2416 le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact aux_sym_3570 (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem submodule_le_lem_18 {M : Submodule K (AuxStruct4 K dep)} {y : AuxStruct4 K dep} {s t : ℝ} (hy : y ∈ M * submoduleDef_45 p dep K 1 s) :
    Submodule.span K {y} * submoduleDef_45 p dep K 1 t ≤ M * submoduleDef_45 p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (mem_of_submodule_lem_61 hy hb)

theorem mem_of_submodule_lem_77 {A I S : Submodule K (AuxStruct4 K dep)} {x y : AuxStruct4 K dep} {k c₁ k' : ℕ} (hk : k + c₁ ≤ k')
    (hy : y ∈ (A ⊔ I ⊔ Submodule.span K {x}) * submoduleDef_45 p dep K 1 k) (hx : x ∈ (S ⊔ I) * submoduleDef_45 p dep K 1 c₁) :
    y ∈ (A ⊔ I ⊔ S) * submoduleDef_45 p dep K 1 k' := by
  rw [Submodule.sup_mul] at hy
  refine (show _ ≤ (A ⊔ I ⊔ S) * submoduleDef_45 p dep K 1 k' from sup_le ?_ ?_) hy
  · exact mul_le_mul' le_sup_left (aux_le_lem_9650 (by exact_mod_cast (by omega : k ≤ k')))
  · refine (submodule_le_lem_18 hx).trans (mul_le_mul' (sup_le le_sup_right
      ((le_sup_right : I ≤ A ⊔ I).trans le_sup_left)) (aux_le_lem_9650 ?_))
    exact_mod_cast (by omega : c₁ + k ≤ k')

theorem coeff_eq_zero_lem_13 {ω : ι → ℝ} {γ : ℝ} (hγ : γ < 0) {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) :
    Q.coeff 0 = 0 := by
  by_contra h
  have h' := (aux_sym_6919.1 hQ) 0 (mem_support_iff.2 h)
  rw [aux_sym_377, map_zero] at h'
  linarith

theorem aux_eq_zero_lem_2070 [IsEmpty (aux_sym_384 dep)] {ω : ι → ℝ} {P : AuxStruct4 K dep} (hP : P ∈ submoduleDef_52 p dep K ω 1) : P = 0 := by
  rw [eq_C_of_isEmpty P]
  by_cases h : P.coeff 0 = 0
  · rw [h, map_zero]
  · have h' := (aux_iff_lem_1923.1 hP) 0 (mem_support_iff.2 h)
    rw [aux_sym_377, map_zero] at h'
    linarith
end aux_sym_10970

section aux_sym_10018

theorem finset_sum_le_lem_63 {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i : Fin d, (if (i : ℕ) < j then f i else x) ≤ ∑ i ∈ Finset.range j, f i + d * x := by
  calc ∑ i : Fin d, (if (i : ℕ) < j then f i else x) = ∑ i ∈ Finset.range d, (if i < j then f i else x) :=
        Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else x) d
    _ = ∑ i ∈ (Finset.range d).filter (· < j), f i + ∑ i ∈ (Finset.range d).filter (fun i => ¬ i < j), x :=
        Finset.sum_ite _ _
    _ ≤ ∑ i ∈ Finset.range j, f i + d * x := by
        have h1 : (Finset.range d).filter (· < j) = Finset.range j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [h1, Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range d).le
end aux_sym_10018


section frobenius
variable {p : ℕ} [Fact p.Prime]

def wittRingHomDef_2 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_10 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittRingHomDef_2 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem witt_eval_of_mvpoly_lem_5 {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    wittRingHomDef_2 (AuxStruct4 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : ι => m + 1) K (y l)) P) =
      aux_sym_2528 p (fun _ : ι => m + 1) K (rename y (map (wittRingHomDef_2 K m) P)) := by
  have h : (wittRingHomDef_2 (AuxStruct4 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => aux_sym_3790 p (fun _ : ι => m + 1) K (y l)) =
      (aux_sym_2528 p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (wittRingHomDef_2 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, coeff_eq_of_witt_lem_10, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, aux_sym_2528, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', coeff_eq_of_witt_lem_10, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, aux_sym_2528, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem mvpoly_le_lem_341 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)
end frobenius

section aux_sym_4531
variable {K σ μ : Type} [Field K]

theorem coeff_sum_eq_of_mvpoly_lem_61 [Fintype μ] {κ : ℕ} (mon : μ → σ →₀ ℕ) (h_step_16576 : Function.Injective mon)
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ) :
    f = ∑ j, f.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  conv_lhs => rw [as_sum f]
  rw [Finset.sum_subset (s₂ := Finset.univ.image mon) ?_ ?_, Finset.sum_image (fun x _ y _ h => h_step_16576 h)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  · intro x hx
    obtain ⟨j, rfl⟩ := hsurj x (by rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.1 hx))
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · intro x _ hx
    rw [notMem_support_iff.1 hx, monomial_zero]
end aux_sym_4531

def mvpolyPrimeCoeffDef_22 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ} [Fintype μ]
    (mon : μ → σ →₀ ℕ) (h : MvPolynomial σ K) (b : μ) (i : Fin d) : AuxNs536 K n (auxDef_117 α β μ × Fin d) :=
  ∑ j, h.coeff (mon j) • aux_sym_2528 p _ K (X ((.inr (.inr (.inr (b, j, false))) : auxDef_117 α β μ), i))

def finsetProdDef_27 {K : Type} [Field K] {n d : ℕ} {ι : Type} (g : AuxNs536 K n ι) (h ℓ w : Fin d → AuxNs536 K n ι) (a : ℕ)
    (G : ℕ → ℕ) (j : ℕ) : AuxNs536 K n ι :=
  g * ∏ i : Fin d, if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

theorem sum_lt_lem {ι : Type} {n : ℕ} (ω : ι → ℝ) (g : AuxNs536 K n ι) (h ℓ w : Fin d → AuxNs536 K n ι) (a : ℕ)
    (G : ℕ → ℕ) (j : ℕ) {cg ch h_step_1639 aux_sym_4323 : ℝ} (hg : g ∈ submoduleDef_45 p _ K ω cg) (hh : ∀ i, h i ∈ submoduleDef_45 p _ K ω ch)
    (hℓ : ∀ i, ℓ i ∈ submoduleDef_45 p _ K ω h_step_1639) (hw : ∀ i, w i ∈ submoduleDef_45 p _ K ω aux_sym_4323) :
    finsetProdDef_27 g h ℓ w a G j ∈ submoduleDef_45 p _ K ω (cg + ∑ i : Fin d,
      if (i : ℕ) < j then ((a + G i) * h_step_1639 + G i * (d - 1) * aux_sym_4323) else a * ch) := by
  unfold finsetProdDef_27
  refine aux_sym_3570 hg (prod_mem_lem_31 _ _ _ fun i _ => ?_)
  split_ifs
  · refine aux_sym_3570 ?_ ?_
    · have h1 := aux_mem_lem_1507 (hℓ i) (a + G i)
      push_cast at h1
      exact h1
    · have h1 := prod_mem_lem_31 (Finset.univ.erase i) (fun i' => w i' ^ G i) (fun _ => (G i : ℝ) * aux_sym_4323)
        fun i' _ => aux_mem_lem_1507 (hw i') (G i)
      refine aux_le_lem_9650 (le_of_eq ?_) h1
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Fin.pos i)]
      push_cast
      ring
  · exact aux_mem_lem_1507 (hh i) a
end degrees

section aux_sym_5050
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {α β σ μ : Type} {d m : ℕ}

theorem aux_mem_lem_555 (ω : auxDef_117 α β μ × Fin d → ℝ) {t₀ : ℝ} (hω : ∀ q, 0 ≤ ω q ∧ ω q ≤ t₀) (j : Fin 4)
    (i : Fin d) : auxDef_7583 (α := α) (β := β) (μ := μ) p K (m + 1) j i ∈ submoduleDef_45 p _ K ω t₀ :=
  aux_mem_lem_2213 m ω _ (hω _).1 (hω _).2

theorem mem_of_witt_mvpoly_lem_8 [CharP K p] (ω : auxDef_117 α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀) (hω : ∀ q, ω q ≤ t₀)
    (den : Fin d → MvPolynomial α (WittVector p K)) {N : ℕ} (hN : ∀ i, (den i).totalDegree ≤ N) (i : Fin d) :
    wittMvpolyCoeffDef_4 (β := β) (μ := μ) p K (m + 1) den i ∈ submoduleDef_45 p _ K ω (t₀ * N) := by
  have h := witt_eval_of_mvpoly_lem_5 (K := K) m (fun l => (((.inl (.inl l)) : auxDef_117 α β μ), i)) (den i)
  rw [coeff_eq_of_witt_lem_10] at h
  rw [wittMvpolyCoeffDef_4, Nat.add_sub_cancel, h]
  refine aux_le_lem_9650 (mul_le_mul_of_nonneg_left ?_ ht) (mvpoly_mem_lem_6 m _ ω t₀ ht fun l _ => hω l)
  exact_mod_cast (totalDegree_rename_le _ _).trans ((mvpoly_le_lem_341 _ _).trans (hN i))

theorem mem_of_witt_mvpoly_lem_6 [CharP K p] (ω : auxDef_117 α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀)
    (hω : ∀ q, 0 ≤ ω q ∧ ω q ≤ t₀) (den : Fin d → MvPolynomial α (WittVector p K)) {N : ℕ}
    (hN : ∀ i, (den i).totalDegree ≤ N) (E : ℕ) :
    wittMvpolyProdDef (β := β) (μ := μ) p K (m + 1) den E ∈ submoduleDef_45 p _ K ω (d * (E * (t₀ + t₀ * N))) := by
  have h := prod_mem_lem_31 Finset.univ
    (fun i => (auxDef_7583 (α := α) (β := β) (μ := μ) p K (m + 1) 1 i * wittMvpolyCoeffDef_4 (β := β) (μ := μ) p K (m + 1) den i) ^ E)
    (fun _ => E * (t₀ + t₀ * N))
    fun i _ => aux_mem_lem_1507 (aux_sym_3570 (aux_mem_lem_555 ω hω 1 i) (mem_of_witt_mvpoly_lem_8 ω ht (fun q => (hω q).2) den hN i)) E
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

theorem mem_of_mvpoly_lem_53 (ω : auxDef_117 α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀) (hω : ∀ q, ω q ≤ t₀)
    (e : σ → α) {κ : ℕ} {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ) (i : Fin d) :
    mvpolyDef_312 (β := β) (μ := μ) p K (m + 1) e f i ∈ submoduleDef_45 p _ K ω (t₀ * κ) := by
  unfold mvpolyDef_312
  refine aux_le_lem_9650 (mul_le_mul_of_nonneg_left ?_ ht) (mvpoly_mem_lem_6 m _ ω t₀ ht fun l _ => hω l)
  exact_mod_cast (totalDegree_rename_le _ _).trans hf.totalDegree_le

theorem sum_mem_lem_17 [Fintype μ] (ω : auxDef_117 α β μ × Fin d → ℝ) {s' : ℝ} (c : μ → K)
    (y : μ → auxDef_117 α β μ) (i : Fin d) (h : ∀ j, 0 ≤ ω (y j, i) ∧ ω (y j, i) ≤ s') :
    ∑ j, c j • aux_sym_2528 p (fun _ : auxDef_117 α β μ × Fin d => m + 1) K (X (y j, i)) ∈ submoduleDef_45 p _ K ω s' :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (aux_mem_lem_2213 m ω _ (h j).1 (h j).2)

theorem mem_of_witt_mvpoly_lem [CharP K p] (aux_sym_6286 : AuxNs3903) [Fintype α] [Fintype β] [Fintype μ] {k a E κ : ℕ} (hk : 1 ≤ k)
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ) (h_step_16576 : Function.Injective mon)
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ)
    (b : μ) (i : Fin d) :
    mvpolyCoeffSumDef_16 (α := α) (β := β) p K (m + 1) mon f b i -
        (aux_sym_2528 p _ K (X ((.inr (.inr (.inl b)) : auxDef_117 α β μ), i)) * mvpolyDef_312 (β := β) (μ := μ) p K (m + 1) e f i +
          auxDef_7583 (α := α) (β := β) (μ := μ) p K (m + 1) 3 i * mvpolyPrimeCoeffDef_22 p K (m + 1) mon f b i) ∈
      aux_sym_8787 p K (m + 1) k (wittMvpolyEvalDef_2 p K (m + 1) den num e u a E mon) := by
  have hrel := (aux_sym_6286 p K α β σ μ (m + 1) d k a E den num e u mon (Nat.succ_pos m) hk i).2.2.1 b
  have aux_sym_4336 : mvpolyDef_312 (β := β) (μ := μ) p K (m + 1) e f i =
      ∑ j, f.coeff (mon j) • mvpolyDef_312 (β := β) (μ := μ) p K (m + 1) e (monomial (mon j) (1 : K)) i := by
    conv_lhs => rw [coeff_sum_eq_of_mvpoly_lem_61 mon h_step_16576 hsurj hf]
    simp only [mvpolyDef_312, map_sum, map_smul]
  rw [aux_sym_4336]
  simp only [mvpolyCoeffSumDef_16, mvpolyPrimeCoeffDef_22, Finset.mul_sum, mul_smul_comm, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← smul_add, ← smul_sub]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hrel j)
end aux_sym_5050

section aux_sym_7389
variable {p : ℕ} {K : Type} [Field K] {n : ℕ}

theorem aux_le_lem_9599 {ι κ φ : Type} {k : ℕ} (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → AuxStruct4 K fun _ : ι => n) : null p K n k r τ γ U 1 ≤ submoduleDef_45 p _ K τ (γ 0) := by
  show null p K n k r τ γ U (0 + 1) ≤ _
  rw [null, null, bot_sup_eq]
  exact inf_le_left.trans inf_le_right

variable {α β σ μ : Type} {d : ℕ}

theorem prod_lem_73 (G : ℕ → ℕ) (j : ℕ) :
    aux_sym_195 (α := α) (β := β) (μ := μ) (d := d) p K n G (j + 1) () =
      (∏ i, auxDef_7583 (α := α) (β := β) (μ := μ) p K n 3 i) ^ G j := by
  simp [aux_sym_195, auxDef_7583]

variable [Fact p.Prime]

theorem mem_of_witt_mvpoly_lem_2 [Fintype μ] {k' a E : ℕ} {den : Fin d → MvPolynomial α (WittVector p K)}
    {num : Fin d → β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α} {mon : μ → σ →₀ ℕ}
    {τ : auxDef_117 α β μ → ℝ} {γ : ℕ → ℝ} {G : ℕ → ℕ} {j : ℕ} {y : AuxNs536 K n (auxDef_117 α β μ × Fin d)}
    (h1 : y ∈ submoduleDef_45 p _ K 1 k') (h2 : y ∈ submoduleDef_45 p _ K (fun q : auxDef_117 α β μ × Fin d => τ q.1) (γ (j + 1)))
    (h3 : y ∈ (Submodule.span K {aux_sym_195 (α := α) (β := β) (μ := μ) (d := d) p K n G (j + 1) ()} ⊔
      aux_sym_8787 p K n k' (wittMvpolyEvalDef_2 p K n den num e u a E mon) ⊔ aux_sym_8607 p K n k' den num e u a E mon τ γ G (j + 1)) *
        submoduleDef_45 p _ K 1 k') :
    y ∈ aux_sym_8607 p K n k' den num e u a E mon τ γ G (j + 1 + 1) := by
  unfold aux_sym_8607
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
    Submodule.mem_iInf _ |>.2 fun _ => h3⟩)
end aux_sym_7389

end AuxNs2960

open AuxNs2960 in
theorem aux_lem_3328 : auxDef_4303 := by
  intro aux_sym_7831 aux_sym_6286 d N n a' κ E c₁ hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d * (E * (N + 1) + a' * κ), fun G => ?_⟩
  obtain ⟨k, hk⟩ := aux_sym_7831 d a' (d * (E * (N + 1)) + κ + 1) (fun i => G i)
  refine ⟨k + c₁ + 1, fun k' hk' p _ K α β σ μ _ _ _ _ _ _ den num e u a mon h τ t s γ hden h_step_16576 hsurj hhom hτ hs hγ
    hstart b => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have e0 : wittMvpolyFinsetDef_2 (β := β) p K (m + 1) den mon h a' E G b = 1 := by simp [wittMvpolyFinsetDef_2, wittMvpolyProdDef]
    have e1 : wittMvpolyProdDef (β := β) (μ := μ) p K (m + 1) den E *
        ∏ i, mvpolyDef_312 (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a' = 1 := by simp [wittMvpolyProdDef]
    rw [e0]
    by_cases h_step_29846 : 0 ≤ γ 0
    · unfold aux_sym_8607
      rw [null, null, bot_sup_eq]
      refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨aux_mem_lem_2416 (Nat.cast_nonneg _), aux_mem_lem_2416 h_step_29846⟩,
        Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
      have hp : aux_sym_195 (α := α) (β := β) (μ := μ) (d := 0) p K (m + 1) G 0 () = 1 := by simp [aux_sym_195]
      rw [hp]
      exact mem_of_submodule_lem_53 (Nat.cast_nonneg _)
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    · exfalso
      rw [e1] at hstart
      have hS : ∀ y ∈ aux_sym_8607 p K (m + 1) k' den num e u a E mon τ γ G 1 ⊔
          aux_sym_8787 p K (m + 1) k' (wittMvpolyEvalDef_2 p K (m + 1) den num e u a E mon), constantCoeff y = 0 := by
        intro y hy
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
        obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy₂
        have : IsEmpty (aux_sym_384 fun _ : (β ⊕ Bool ⊕ μ × μ) × Fin 0 => m + 1) := ⟨fun v => v.1.1.2.elim0⟩
        rw [aux_eq_zero_lem_2070 (Submodule.mem_inf.1 hP).1, map_zero, add_zero, constantCoeff_eq]
        exact coeff_eq_zero_lem_13 (lt_of_not_ge h_step_29846) (aux_le_lem_9599 _ _ _ _ hy₁)
      have h1 : constantCoeff (1 : AuxNs536 K (m + 1) (auxDef_117 α β μ × Fin 0)) = 0 :=
        Submodule.mul_induction_on hstart (fun y hy z _ => by rw [map_mul, hS y hy, zero_mul])
          (fun y z hy hz => by rw [map_add, hy, hz, add_zero])
      simp at h1
  · have ht : 0 ≤ t := (hτ (.inr (.inl 0))).1.trans (hτ _).2
    have aux_sym_6640 : 1 ≤ k' := by omega
    have aux_sym_3753 : ∀ q : auxDef_117 α β μ × Fin d,
        0 ≤ (1 : auxDef_117 α β μ × Fin d → ℝ) q ∧ (1 : auxDef_117 α β μ × Fin d → ℝ) q ≤ 1 := fun q => by simp
    have hc : (1 : ℝ) ≤ ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ d * (E * (N + 1)) + κ + 1)
    have h_step_12345 : ∀ q : auxDef_117 α β μ × Fin d, 0 ≤ (1 : auxDef_117 α β μ × Fin d → ℝ) q ∧
        (1 : auxDef_117 α β μ × Fin d → ℝ) q ≤ ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) :=
      fun q => ⟨(aux_sym_3753 q).1, (aux_sym_3753 q).2.trans hc⟩
    let g := wittMvpolyProdDef (β := β) (μ := μ) p K (m + 1) den E
    let hb : Fin d → AuxNs536 K (m + 1) (auxDef_117 α β μ × Fin d) :=
      fun i => mvpolyDef_312 (β := β) (μ := μ) p K (m + 1) e (h i) i
    let ℓ : Fin d → AuxNs536 K (m + 1) (auxDef_117 α β μ × Fin d) :=
      fun i => mvpolyCoeffSumDef_16 (β := β) p K (m + 1) mon (h i) (b i) i
    let tb : Fin d → AuxNs536 K (m + 1) (auxDef_117 α β μ × Fin d) :=
      fun i => aux_sym_2528 p _ K (X ((.inr (.inr (.inl (b i))) : auxDef_117 α β μ), i))
    let aux_sym_9191 : Fin d → AuxNs536 K (m + 1) (auxDef_117 α β μ × Fin d) :=
      fun i => auxDef_7583 (α := α) (β := β) (μ := μ) p K (m + 1) 3 i
    let vb : Fin d → AuxNs536 K (m + 1) (auxDef_117 α β μ × Fin d) :=
      fun i => mvpolyPrimeCoeffDef_22 p K (m + 1) mon (h i) (b i) i
    have hg : g ∈ submoduleDef_45 p _ K 1 ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) := by
      refine aux_le_lem_9650 ?_ (mem_of_witt_mvpoly_lem_6 1 zero_le_one aux_sym_3753 den hden E)
      push_cast
      nlinarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
    have aux_sym_5024 : ∀ j : Fin d, finsetProdDef_27 g hb ℓ aux_sym_9191 a' G (j + 1) ∈ submoduleDef_45 p _ K 1 k ∧
        finsetProdDef_27 g hb ℓ aux_sym_9191 a' G (j + 1) ∈ (Submodule.span K {(∏ i, aux_sym_9191 i) ^ G j} ⊔
          aux_sym_8787 p K (m + 1) k' (wittMvpolyEvalDef_2 p K (m + 1) den num e u a E mon) ⊔
            Submodule.span K {finsetProdDef_27 g hb ℓ aux_sym_9191 a' G j}) * submoduleDef_45 p _ K 1 k :=
      hk p K _ (m + 1) (aux_sym_8787 p K (m + 1) k' (wittMvpolyEvalDef_2 p K (m + 1) den num e u a E mon)) g hb ℓ tb aux_sym_9191 vb hg
        fun i => ⟨aux_le_lem_9650 (by
            push_cast
            have : (0 : ℝ) ≤ d * (E * (N + 1)) := by positivity
            linarith)
            (mem_of_mvpoly_lem_53 1 zero_le_one (fun q => (aux_sym_3753 q).2) e (hhom i) i),
          sum_mem_lem_17 1 _ _ i fun _ => h_step_12345 _,
          aux_mem_lem_2213 m 1 _ (h_step_12345 _).1 (h_step_12345 _).2,
          aux_mem_lem_555 1 h_step_12345 3 i,
          sum_mem_lem_17 1 _ _ i fun _ => h_step_12345 _,
          mem_of_witt_mvpoly_lem aux_sym_6286 aux_sym_6640 den num e u mon h_step_16576 hsurj (hhom i) (b i) i⟩
    have h_step_25017 : ∀ j, j < d → finsetProdDef_27 g hb ℓ aux_sym_9191 a' G j ∈
        (aux_sym_8607 p K (m + 1) k' den num e u a E mon τ γ G (j + 1) ⊔
          aux_sym_8787 p K (m + 1) k' (wittMvpolyEvalDef_2 p K (m + 1) den num e u a E mon)) * submoduleDef_45 p _ K 1 c₁ →
        finsetProdDef_27 g hb ℓ aux_sym_9191 a' G (j + 1) ∈ aux_sym_8607 p K (m + 1) k' den num e u a E mon τ γ G (j + 1 + 1) := by
      intro j hj hx
      obtain ⟨h1, h2⟩ := aux_sym_5024 ⟨j, hj⟩
      refine mem_of_witt_mvpoly_lem_2 (aux_le_lem_9650 (by exact_mod_cast (by omega : k ≤ k')) h1) ?_ ?_
      · have hF := sum_lt_lem (fun q : auxDef_117 α β μ × Fin d => τ q.1) g hb ℓ aux_sym_9191 a' G (j + 1)
          (cg := d * (E * (t + t * N))) (ch := t * κ) (h_step_1639 := s) (aux_sym_4323 := τ (.inr (.inl 3)))
          (mem_of_witt_mvpoly_lem_6 _ ht (fun q => hτ q.1) den hden E)
          (fun i => mem_of_mvpoly_lem_53 _ ht (fun q => (hτ q.1).2) e (hhom i) i)
          (fun i => sum_mem_lem_17 _ _ _ i fun j => ⟨(hτ _).1, hs (b i) j⟩)
          (fun i => aux_mem_lem_2213 m _ _ (hτ _).1 le_rfl)
        refine aux_le_lem_9650 ?_ hF
        have hsum := finset_sum_le_lem_63 (d := d) (j := j + 1) hj
          (fun i => ((a' : ℝ) + G i) * s + G i * ((d : ℝ) - 1) * τ (.inr (.inl 3))) (x := a' * (t * κ))
          (by positivity)
        have h_step_30391 := hγ j hj
        have hc₀ : ((d * (E * (N + 1) + a' * κ) : ℕ) : ℝ) * t = d * (E * (t + t * N)) + d * (a' * (t * κ)) := by
          push_cast
          ring
        linarith
      · rw [prod_lem_73]
        exact mem_of_submodule_lem_77 (by omega) h2 hx
    have aux_sym_3246 : ∀ j, j < d → finsetProdDef_27 g hb ℓ aux_sym_9191 a' G (j + 1) ∈
        aux_sym_8607 p K (m + 1) k' den num e u a E mon τ γ G (j + 1 + 1) := by
      intro j
      induction j with
      | zero =>
        intro hj
        refine h_step_25017 0 hj ?_
        have e0 : finsetProdDef_27 g hb ℓ aux_sym_9191 a' G 0 = g * ∏ i, hb i ^ a' := by simp [finsetProdDef_27]
        rw [e0]
        exact hstart
      | succ j ih =>
        intro hj
        exact h_step_25017 (j + 1) hj (mem_of_submodule_lem_53 (Nat.cast_nonneg _) (Submodule.mem_sup_left (ih (by omega))))
    have hlast : finsetProdDef_27 g hb ℓ aux_sym_9191 a' G d = wittMvpolyFinsetDef_2 (β := β) p K (m + 1) den mon h a' E G b := by
      unfold finsetProdDef_27 wittMvpolyFinsetDef_2
      exact congrArg (fun x => g * x) (Finset.prod_congr rfl fun i _ => ite_eq_left_of_eq_true _ _ (eq_true i.isLt))
    have := aux_sym_3246 (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega, hlast] at this
    exact this

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5276
