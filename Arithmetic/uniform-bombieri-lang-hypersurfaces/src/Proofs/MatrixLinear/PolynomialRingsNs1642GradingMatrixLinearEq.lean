import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists

open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718 MatrixLinearNs1280 InjSurjStruct)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (CombinatoricsGraphNs4 ConvexMeasureNs106 CoreArithmeticNs16 matrixLinearDef_1512 wittSubspaceDef_564)

noncomputable section
namespace Arithmetic2.EffectiveAbcEngine.PolynomialRingsNs1642

section Grading
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {κ : Type} (G : MatrixLinearNs1280 M κ)

theorem matrix_linear_eq_zero_lem_1066 : G.card_abs_prod_le_lem ∅ = 0 := by simp [MatrixLinearNs1280.card_abs_prod_le_lem]

open Classical in
theorem matrix_linear_mem_lem_1570 (s : Set κ) (t : κ) :
    G.card_abs_prod_le_lem s * G.π t = if t ∈ s then G.π t else 0 := by
  rw [← G.supp_eq_lem_60 t, G.matrix_linear_lt_lem_34]
  split_ifs with h
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]
  · rw [Set.inter_singleton_eq_empty.2 h, matrix_linear_eq_zero_lem_1066]

open Classical in
theorem supp_sum_mem_lem_22 (t' t : κ) : G.π t' * G.π t = if t' = t then G.π t else 0 := by
  split_ifs with h
  · rw [h, G.idem]
  · exact G.matrix_linear_eq_zero_lem_1342 _ _ h

theorem supp_sum_mem_lem_26 : ∑ u ∈ G.π.support, G.π u = 1 := G.total

theorem supp_abs_sum_mem_lem (s : Finset κ) : G.card_abs_prod_le_lem ↑s = ∑ u ∈ s, G.π u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrix_linear_eq_zero_lem_1066]
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, G.matrix_linear_lt_of_disjoint_lem (by simpa using ha), G.supp_eq_lem_60, ih,
      Finset.sum_insert ha]

theorem supp_sum_mem_lem_38 (x y : M.toCoreArithmeticNs170.matrixLinearDef_1282) (t t'' : κ) : G.π t'' * (x * y) * G.π t =
    ∑ u ∈ G.π.support, G.π t'' * x * G.π u * (G.π u * y * G.π t) := by
  calc G.π t'' * (x * y) * G.π t = G.π t'' * (x * (∑ u ∈ G.π.support, G.π u) * y) * G.π t := by
        rw [supp_sum_mem_lem_26, mul_one]
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        calc G.π t'' * (x * G.π u * y) * G.π t = G.π t'' * x * (G.π u * G.π u) * y * G.π t := by
              rw [G.idem]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]

theorem matrix_linear_eq_zero_lem_910 {x : M.toCoreArithmeticNs170.matrixLinearDef_1282} {t : κ} (h : ∀ t', G.π t' * x * G.π t = 0) :
    x * G.π t = 0 := by
  calc x * G.π t = (∑ u ∈ G.π.support, G.π u) * x * G.π t := by rw [supp_sum_mem_lem_26, one_mul]
    _ = 0 := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_eq_zero fun u _ => h u

theorem matrix_linear_eq_zero_lem_62 {x : M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : ∀ t t', G.π t' * x * G.π t = 0) :
    x = 0 := by
  calc x = x * ∑ u ∈ G.π.support, G.π u := by rw [supp_sum_mem_lem_26, mul_one]
    _ = 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun u _ => matrix_linear_eq_zero_lem_910 G (h u)

theorem matrix_linear_iff_lem_884 {s : Set κ} {x : Unit → M.toCoreArithmeticNs170.W} :
    x ∈ (G.core_arithmetic_prop_lem_12 s).1 ↔ ∀ i, (G.card_abs_prod_le_lem s).1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  have e := congrArg (fun f : M.toCoreArithmeticNs170.matrixLinearDef_1282 => f.1 (y i)) (G.matrix_linear_lt_lem_34 s s)
  simpa [Set.inter_self] using e

def MatrixLinearGradingNs [Add κ] (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (δ : κ) : Prop := ∀ t, f * G.π t = G.π (t + δ) * f

theorem abs_mem_lem_308 [Add κ] {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {δ : κ} (hf : MatrixLinearGradingNs G f δ)
    (s : Set κ) : G.card_abs_prod_le_lem s * f = f * G.card_abs_prod_le_lem {t | t + δ ∈ s} := by
  classical
  calc G.card_abs_prod_le_lem s * f = ∑ u ∈ G.π.support, G.card_abs_prod_le_lem s * (f * G.π u) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, supp_sum_mem_lem_26, mul_one]
    _ = ∑ u ∈ G.π.support, f * (if u + δ ∈ s then G.π u else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hf u, ← mul_assoc, matrix_linear_mem_lem_1570]
        split_ifs
        · exact (hf u).symm
        · simp
    _ = f * G.card_abs_prod_le_lem {t | t + δ ∈ s} := by
        rw [← Finset.mul_sum]; simp [MatrixLinearNs1280.card_abs_prod_le_lem, Finsupp.sum]

theorem matrix_linear_prop_lem_1570 [Add κ] {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {δ : κ} (hf : MatrixLinearGradingNs G f δ)
    {s : Set κ} (hs : ∀ t, t + δ ∈ s ↔ t ∈ s) : Commute f (G.card_abs_prod_le_lem s) := by
  rw [Commute, SemiconjBy, abs_mem_lem_308 G hf, show {t | t + δ ∈ s} = s from Set.ext hs]

theorem MatrixLinearGradingNs.mul [AddSemigroup κ] {f g : M.toCoreArithmeticNs170.matrixLinearDef_1282} {δ δ' : κ} (hf : MatrixLinearGradingNs G f δ)
    (hg : MatrixLinearGradingNs G g δ') : MatrixLinearGradingNs G (f * g) (δ' + δ) := fun t => by
  rw [mul_assoc, hg t, ← mul_assoc, hf, mul_assoc, add_assoc]

theorem MatrixLinearGradingNs.pow [AddMonoid κ] {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {δ : κ} (hf : MatrixLinearGradingNs G f δ) (n : ℕ) :
    MatrixLinearGradingNs G (f ^ n) (n • δ) := by
  induction n with
  | zero => intro t; simp
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul G hf

theorem submodule_iff_lem_32 {x : Unit → M.toCoreArithmeticNs170.W} : x ∈ (⊥ : M.Sub Unit).1 ↔ x = 0 := by
  rw [Sub.matrix_eq_lem_10, Submodule.mem_bot]

theorem matrix_linear_eq_lem_3748 (f g : M.toCoreArithmeticNs170.matrixLinearDef_1282) (w : M.toCoreArithmeticNs170.W) : (f * g).1 w = f.1 (g.1 w) := rfl
end Grading

section MatrixLinearGradingNs2
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι : Type} {dep : ι → ℕ} (G : MatrixLinearNs1280 M (ConvexMeasureNs106 dep → ℕ))
  {V : Type} [AddCommGroup V] [PartialOrder V] (wt : ConvexMeasureNs106 dep → V)

def MatrixLinearGradingNs2 (c c' : (ConvexMeasureNs106 dep → ℕ) → V) (F : AddMonoidAlgebra M.toCoreArithmeticNs170.matrixLinearDef_1282 (CombinatoricsGraphNs4 dep))
    (w : V) : Prop :=
  ∀ a t t', G.π t' * F.coeff a * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt a + c' t'

variable {G wt} {c c' c'' : (ConvexMeasureNs106 dep → ℕ) → V} {F F' : AddMonoidAlgebra M.toCoreArithmeticNs170.matrixLinearDef_1282 (CombinatoricsGraphNs4 dep)}
  {w w' : V}

theorem MatrixLinearGradingNs2.mono [IsOrderedAddMonoid V] (h : MatrixLinearGradingNs2 G wt c c' F w) (hw : w' ≤ w) :
    MatrixLinearGradingNs2 G wt c c' F w' :=
  fun a t t' coeff_ne_zero_of_val_lem => (add_le_add_right hw _).trans (h a t t' coeff_ne_zero_of_val_lem)

theorem matrix_linear_eq_lem_5298 : MatrixLinearGradingNs2 G wt c c' 0 w := fun a t t' coeff_ne_zero_of_val_lem => by simp at coeff_ne_zero_of_val_lem

theorem MatrixLinearGradingNs2.add (h : MatrixLinearGradingNs2 G wt c c' F w) (h' : MatrixLinearGradingNs2 G wt c c' F' w) :
    MatrixLinearGradingNs2 G wt c c' (F + F') w := by
  intro a t t' coeff_ne_zero_of_val_lem
  by_contra hlt
  apply coeff_ne_zero_of_val_lem
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, add_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), add_zero]

theorem MatrixLinearGradingNs2.core_arithmetic_prop_lem_12 (h : MatrixLinearGradingNs2 G wt c c' F w) (h' : MatrixLinearGradingNs2 G wt c c' F' w) :
    MatrixLinearGradingNs2 G wt c c' (F - F') w := by
  intro a t t' coeff_ne_zero_of_val_lem
  by_contra hlt
  apply coeff_ne_zero_of_val_lem
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub, sub_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), sub_zero]

theorem sum_mem_lem_1842 {κ : Type} (s : Finset κ)
    {F : κ → AddMonoidAlgebra M.toCoreArithmeticNs170.matrixLinearDef_1282 (CombinatoricsGraphNs4 dep)} (h : ∀ k ∈ s, MatrixLinearGradingNs2 G wt c c' (F k) w) :
    MatrixLinearGradingNs2 G wt c c' (∑ k ∈ s, F k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (matrix_linear_eq_lem_5298 : MatrixLinearGradingNs2 G wt c c' 0 w)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem matrix_linear_prop_lem_1920 {m : CombinatoricsGraphNs4 dep} {f : M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (h : ∀ t t', G.π t' * f * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt m + c' t') :
    MatrixLinearGradingNs2 G wt c c' (AddMonoidAlgebra.single m f) w := by
  classical
  intro a t t' coeff_ne_zero_of_val_lem
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at coeff_ne_zero_of_val_lem
  split_ifs at coeff_ne_zero_of_val_lem with ha
  · subst ha; exact h t t' coeff_ne_zero_of_val_lem
  · simp at coeff_ne_zero_of_val_lem

theorem MatrixLinearGradingNs2.mul [IsOrderedAddMonoid V] (h' : MatrixLinearGradingNs2 G wt c' c'' F' w')
    (h : MatrixLinearGradingNs2 G wt c c' F w) : MatrixLinearGradingNs2 G wt c c'' (F' * F) (w + w') := by
  classical
  intro a t t'' coeff_ne_zero_of_val_lem
  by_contra hlt
  apply coeff_ne_zero_of_val_lem
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
  split_ifs with ha
  · rw [supp_sum_mem_lem_38]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra hu
    have h₁ := h' a₁ u t'' (left_ne_zero_of_mul hu)
    have h₂ := h a₂ t u (right_ne_zero_of_mul hu)
    apply hlt
    rw [← ha, map_add]
    calc c t + (w + w') = c t + w + w' := (add_assoc _ _ _).symm
      _ ≤ Finsupp.weight wt a₂ + c' u + w' := by gcongr
      _ = Finsupp.weight wt a₂ + (c' u + w') := add_assoc _ _ _
      _ ≤ Finsupp.weight wt a₂ + (Finsupp.weight wt a₁ + c'' t'') := by gcongr
      _ = Finsupp.weight wt a₁ + Finsupp.weight wt a₂ + c'' t'' := by abel
  · simp

theorem matrix_linear_eq_lem_5344 (hc : ∀ t, c t ≤ c' t) : MatrixLinearGradingNs2 G wt c c' 1 0 := by
  rw [AddMonoidAlgebra.one_def]
  refine matrix_linear_prop_lem_1920 fun t t' coeff_ne_zero_of_val_lem => ?_
  rw [mul_one, supp_sum_mem_lem_22] at coeff_ne_zero_of_val_lem
  split_ifs at coeff_ne_zero_of_val_lem with ht
  · subst ht; simpa using hc t'
  · exact absurd rfl coeff_ne_zero_of_val_lem

theorem MatrixLinearGradingNs2.pow [IsOrderedAddMonoid V] (h : MatrixLinearGradingNs2 G wt c c F w) (n : ℕ) :
    MatrixLinearGradingNs2 G wt c c (F ^ n) (n • w) := by
  induction n with
  | zero => simpa using (matrix_linear_eq_lem_5344 fun _ => le_rfl : MatrixLinearGradingNs2 G wt c c 1 0)
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul h

theorem MatrixLinearGradingNs2.matrix_linear_prop_lem_22 [IsOrderedAddMonoid V]
    {A B : AddMonoidAlgebra M.toCoreArithmeticNs170.matrixLinearDef_1282 (CombinatoricsGraphNs4 dep)} {x : V} (hA : MatrixLinearGradingNs2 G wt c c A x)
    (hB : MatrixLinearGradingNs2 G wt c c B x) (hAB : MatrixLinearGradingNs2 G wt c c (A - B) (x + x)) (v : ℕ) :
    MatrixLinearGradingNs2 G wt c c (A ^ v - B ^ v) ((v + 1) • x) := by
  induction v with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact matrix_linear_eq_lem_5298
  | succ v ih =>
    have e : A ^ (v + 1) - B ^ (v + 1) = A * (A ^ v - B ^ v) + (A - B) * B ^ v := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    refine ((hA.mul ih).mono (le_of_eq ?_)).add (((hAB.mul (hB.pow v))).mono (le_of_eq ?_))
    · rw [succ_nsmul _ (v + 1)]
    · simp only [add_smul, one_smul, add_assoc]

theorem matrix_linear_prop_lem_584 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {δ : ConvexMeasureNs106 dep → ℕ} (hf : MatrixLinearGradingNs G f δ)
    (h : ∀ t, c t + w ≤ c' (t + δ)) : MatrixLinearGradingNs2 G wt c c' (AddMonoidAlgebra.single 0 f) w := by
  refine matrix_linear_prop_lem_1920 fun t t' coeff_ne_zero_of_val_lem => ?_
  rw [mul_assoc, hf t, ← mul_assoc, supp_sum_mem_lem_22] at coeff_ne_zero_of_val_lem
  split_ifs at coeff_ne_zero_of_val_lem with ht
  · subst ht; simpa using h t
  · simp at coeff_ne_zero_of_val_lem

theorem matrix_linear_prop_lem_658 {s : Set (ConvexMeasureNs106 dep → ℕ)} (h : ∀ t ∈ s, c t + w ≤ c' t) :
    MatrixLinearGradingNs2 G wt c c' (AddMonoidAlgebra.single 0 (G.card_abs_prod_le_lem s)) w := by
  refine matrix_linear_prop_lem_1920 fun t t' coeff_ne_zero_of_val_lem => ?_
  rw [mul_assoc, matrix_linear_mem_lem_1570] at coeff_ne_zero_of_val_lem
  split_ifs at coeff_ne_zero_of_val_lem with hs
  · rw [supp_sum_mem_lem_22] at coeff_ne_zero_of_val_lem
    split_ifs at coeff_ne_zero_of_val_lem with ht
    · subst ht; simpa using h _ hs
    · simp at coeff_ne_zero_of_val_lem
  · simp at coeff_ne_zero_of_val_lem

theorem matrix_linear_prop_lem_1598 [IsOrderedAddMonoid V] (β : ConvexMeasureNs106 dep) :
    MatrixLinearGradingNs2 G wt c c (AddMonoidAlgebra.single (Finsupp.single β 1) 1) (wt β) := by
  refine matrix_linear_prop_lem_1920 fun t t' coeff_ne_zero_of_val_lem => ?_
  rw [mul_one, supp_sum_mem_lem_22] at coeff_ne_zero_of_val_lem
  split_ifs at coeff_ne_zero_of_val_lem with ht
  · subst ht
    rw [Finsupp.weight_single, one_smul, add_comm]
  · simp at coeff_ne_zero_of_val_lem

theorem matrix_linear_eq_lem_10728 [IsOrderedAddMonoid V] (hw : ∀ a : CombinatoricsGraphNs4 dep, 0 ≤ Finsupp.weight wt a)
    (hc : ∀ t, 0 ≤ c' t) (F : AddMonoidAlgebra M.toCoreArithmeticNs170.matrixLinearDef_1282 (CombinatoricsGraphNs4 dep)) :
    MatrixLinearGradingNs2 G wt (fun _ => 0) c' F 0 :=
  fun a _ t' _ => by simpa using add_nonneg (hw a) (hc t')
end MatrixLinearGradingNs2

section Weight
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {V : Type} [AddCommGroup V] (wt : ConvexMeasureNs106 dep → V)

def sumDef_222 (S : Finset (ConvexMeasureNs106 dep)) (t : ConvexMeasureNs106 dep → ℕ) : V := ∑ β ∈ Sᶜ, t β • wt β

theorem matrix_linear_eq_zero_lem_1154 (t : ConvexMeasureNs106 dep → ℕ) : sumDef_222 wt Finset.univ t = 0 := by
  simp [sumDef_222]

theorem matrix_linear_eq_lem_10224 {S : Finset (ConvexMeasureNs106 dep)} {β : ConvexMeasureNs106 dep} (hβ : β ∈ S) (n : ℕ)
    (t : ConvexMeasureNs106 dep → ℕ) : sumDef_222 wt S (t + Pi.single β n) = sumDef_222 wt S t := by
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have : γ ≠ β := fun e => (Finset.mem_compl.1 hγ) (e ▸ hβ)
  simp [this]

theorem matrix_linear_eq_lem_10094 {S : Finset (ConvexMeasureNs106 dep)} {β : ConvexMeasureNs106 dep} (hβ : β ∉ S)
    (t : ConvexMeasureNs106 dep → ℕ) : sumDef_222 wt (insert β S) t = sumDef_222 wt S t - t β • wt β := by
  rw [sumDef_222, sumDef_222, Finset.compl_insert, Finset.sum_erase_eq_sub (Finset.mem_compl.2 hβ)]

theorem matrix_linear_eq_of_supp_lem_24 {S : Finset (ConvexMeasureNs106 dep)} (s : CombinatoricsGraphNs4 dep)
    (hs : ∀ γ ∈ s.support, γ ∉ S) (t : ConvexMeasureNs106 dep → ℕ) :
    sumDef_222 wt S (t + s) = sumDef_222 wt S t + Finsupp.weight wt s := by
  rw [Finsupp.weight_eq_sum, sumDef_222, sumDef_222]
  rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) fun γ _ hγ => ?_]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by simp [add_smul]
  · have : γ ∉ s.support := fun h => hs γ h (by simpa using hγ)
    simp [Finsupp.notMem_support_iff.1 this]
end Weight

end Arithmetic2.EffectiveAbcEngine.PolynomialRingsNs1642
