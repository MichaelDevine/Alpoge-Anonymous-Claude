module

public import Proofs.CoreArithmetic.TensorLiouvilleNs140CoreArithmeticExistsPart2
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiAbsNeZeroPart2
import Proofs.CoreArithmetic.CombinatoricsGraphNs770CoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCoreArithmeticLe

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs140
open CoreArithmeticNs662
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset matrixDef_658} {j : ℕ} (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E))

open Classical in
private def absMatrixDef (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    CombinatoricsGraphStruct42 E → AbsStruct24 ρ' κ' I j → AbsStruct24 ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem sum_prod_mem_of_matrix_lem {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (p : Matrix ρ' ρ ℤ)
    (q : Matrix κ κ' ℤ) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ)
    (ω : CMFieldProperties I j) (m : κ') (x : CombinatoricsGraphStruct42 E → AbsStruct24 ρ' κ' I j) :
    ∏ v, absMatrixDef p q v (x v) (absDef_214 s I E j r i ω v, if v ∈ ArtinGaloisStruct12 E then m else m₀) =
      ∑ r', if x = absDef_214 s' I E j r' m ω then p r' r * q i m else 0 := by
  by_cases hqm : q i m = 0
  · rw [prod_eq_zero (mem_univ (.inl false : CombinatoricsGraphStruct42 E))]
    · simp [hqm]
    · simp [absMatrixDef, absDef_214, ArtinGaloisStruct12, hqm]
  have hx := hq i m hqm
  by_cases hx' : ∃ r', x = absDef_214 s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx'
    rw [sum_eq_single r' ?_ (by simp), if_pos rfl, Fintype.prod_sum_type, Fintype.prod_bool]
    · simp [absMatrixDef, absDef_214, ArtinGaloisStruct12, hx, mul_comm]
    · exact fun b _ hb => if_neg fun h => hb (CombinatoricsGraphNs770.core_arithmetic_eq_of_inj_lem_46 h).1.symm
  rw [sum_eq_zero fun r' _ => ?_]
  swap
  · exact if_neg fun h => hx' ⟨r', h⟩
  by_contra coeff_ne_zero_of_val_lem
  have core_arithmetic_eq_lem_15176 := fun v => prod_ne_zero_iff.1 coeff_ne_zero_of_val_lem v (mem_univ v)
  have ho := core_arithmetic_eq_lem_15176 (.inl false)
  have ht := core_arithmetic_eq_lem_15176 (.inl true)
  rcases h : x (.inl true) with ⟨_ | r', l'⟩ <;> simp [absMatrixDef, absDef_214, ArtinGaloisStruct12, h] at ho ht
  refine hx' ⟨r', funext fun v => ?_⟩
  rcases v with (_ | _) | e
  · simpa [absDef_214] using ho.1
  · simp [absDef_214, h, ht.1]
  · simpa [absMatrixDef, absDef_214, ArtinGaloisStruct12, hx] using core_arithmetic_eq_lem_15176 (.inr e)

theorem log_card_le_of_matrix_lem_10 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (core_arithmetic_eq_lem_15176 : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i)
    (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ s' I j ≤ IsCoreArithmeticExistsPred372 φ s I j + φ.g (ArtinGaloisStruct12 E) * Real.log (Fintype.card κ') := by
  obtain ⟨m₀, -⟩ := Function.ne_iff.1 (Function.ne_iff.1 hs').choose_spec
  letI := Classical.decEq κ'
  refine ((core_arithmetic_eq_lem_25142 φ s').symm.trans_le (core_arithmetic_le_of_sum_prod_lem (N := coreArithmeticDef_2096 core_arithmetic_iff_lem_454 m₀
    (coreArithmeticDef_950 s I E j)) (N' := coreArithmeticDef_950 s' I E j) (w := fun a => absDef_148 s I E j (.inl false) a.1) φ
    (.inl false) (absMatrixDef p q) (fun u' u => if u'.2.1 = u.2 ∧ u'.2.2 = u.1.2.2 then
      p u'.1 u.1.1 * q u.1.2.1 u.2 else 0) ?_ ?_ (combinatorics_graph_exists_lem_68 hs' hj) ?_)).trans_eq
    ((log_card_eq_lem_36 φ core_arithmetic_iff_lem_454 m₀ (combinatorics_graph_exists_lem_68 hs hj) _).trans
      (congrArg (· + φ.g (ArtinGaloisStruct12 E) * Real.log (Fintype.card κ')) (core_arithmetic_eq_lem_25142 φ s)))
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (sum_prod_mem_of_matrix_lem p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    show _ = ∑ u' : ρ' × κ' × CMFieldProperties I j, _
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun r' _ => ?_
    rw [sum_eq_single_of_mem m (mem_univ _), sum_eq_single_of_mem ω (mem_univ _)]
    · congr 1 <;> simp
    all_goals intro b _ hb; simp [hb]
  · rintro ⟨r', m', ω'⟩
    show (s'.v r' m' : ℚ) = ∑ u : (ρ × κ × CMFieldProperties I j) × κ', _
    simp [coreArithmeticDef_2096, coreArithmeticDef_950, core_arithmetic_eq_lem_15176, Matrix.mul_apply, Fintype.sum_prod_type, sum_mul, ite_and]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ hk
    simp only [ne_eq, ite_eq_right_iff, not_imp] at hk
    obtain ⟨⟨rfl, rfl⟩, hk⟩ := hk
    obtain ⟨hx, hb⟩ := hq i _ (right_ne_zero_of_mul hk)
    simpa [coreArithmeticDef_950, coreArithmeticDef_2096, absDef_148, absDef_214, hx] using hb

private theorem combinatorics_graph_eq_lem_5322 {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  have key (k : A → B) : #(univ.image k) = Nat.card (Quotient (Setoid.ker k)) := by
    rw [Nat.card_congr (Setoid.quotientKerEquivRange k), Nat.card_eq_card_toFinset,
      Set.toFinset_range]
  have hk : Setoid.ker (f ∘ e) = Setoid.ker g := Setoid.ext h
  have h1 : #(univ.image f) = #(univ.image (f ∘ e)) := by
    classical
    rw [← image_image, image_univ_equiv]
  rw [h1, key, key, hk]

theorem combinatorics_graph_eq_lem_4548 {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) (x : ConvexMeasureNs406 matrixDef_658) :
    integralDef_22 (x.move g) I j = integralDef_22 x I j := by
  obtain ⟨e, he⟩ := combinatorics_graph_iff_lem_18 hg j
  have key (Y : ConvexMeasureNs106 matrixDef_658) : logDef_70 (Y.move g) I j = logDef_70 Y I j := by
    unfold logDef_70
    rw [combinatorics_graph_eq_lem_5322 e (he Y)]
  simp only [integralDef_22, ConvexMeasureNs406.move, key]

theorem combinatorics_graph_eq_lem_2906 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)}
    (hg : Renaming g I) (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ ((s.convexMeasureDef_724 (ConvexMeasureNs406.move g)).core_arithmetic_prop_lem_8 s') I j = IsCoreArithmeticExistsPred372 φ (s.core_arithmetic_prop_lem_8 s') I j := by
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  have h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (coreArithmeticDef_950 s' I E j).c u ≠ 0 := hs.imp (fun h => by
    obtain ⟨r, hr⟩ := Function.ne_iff.1 h
    exact ⟨r, Function.ne_iff.1 hr⟩) fun h => combinatorics_graph_exists_lem_68 h hj
  obtain ⟨e, he⟩ := combinatorics_graph_iff_lem_18 hg j
  unfold IsCoreArithmeticExistsPred372
  rw [core_arithmetic_eq_lem_21440 φ (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)) s' hj h, core_arithmetic_eq_lem_21440 φ s s' hj h]
  simp only [WittSubspaceNs1120.convexMeasureDef_724, combinatorics_graph_eq_lem_4548 hg]
  refine (CoreArithmeticNs104.core_arithmetic_eq_lem_19246 _ e (fun q a b => ?_) _).symm
  rcases q with _ | ⟨i, e'⟩
  · exact e.injective.eq_iff
  · exact he (s.x i e') a b

section combinatorics_graph_eq_lem_4342
variable [DecidableEq κ] (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem combinatorics_graph_eq_lem_5134 (z : CombinatoricsGraphStruct42 E → AbsStruct24 ρ κ I j) :
    absDef_114 (s.combinatorics_graph_eq_lem_4342 i a c) I E j z =
      (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * absDef_114 s I E j z := by
  simp only [absDef_114, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  rw [show absDef_214 (s.combinatorics_graph_eq_lem_4342 i a c) I E j r i' ω = absDef_214 s I E j r i' ω from rfl]
  by_cases hz : z = absDef_214 s I E j r i' ω
  · subst hz
    by_cases hi : i' = i <;> simp [WittSubspaceNs1120.combinatorics_graph_eq_lem_4342, absDef_214, hi]
  · simp [hz]

private theorem combinatorics_graph_eq_lem_1570 (n : ℕ) (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) :
    coreArithmeticDef_476 (s.combinatorics_graph_eq_lem_4342 i a c) I E j n τ = (a : ℚ) ^ coreArithmeticDef_958 τ i • coreArithmeticDef_476 s I E j n τ := by
  funext z
  simp only [coreArithmeticDef_476, poly_tot_deg_mem_of_mvpoly_lem, Pi.smul_apply, smul_eq_mul]
  split_ifs with hτ
  · simp only [tensorPower, combinatorics_graph_eq_lem_5134, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one]
    congr 2
    convert hτ (.inl false) (.inl i)
  · simp

private theorem combinatorics_graph_prop_lem_1298 (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) :
    IsSumEqPred24 (Λ := fun _ => κ ⊕ ρ) (absDef_160 (s.combinatorics_graph_eq_lem_4342 i a c) I E j) τ =
      IsSumEqPred24 (Λ := fun _ => κ ⊕ ρ) (absDef_160 s I E j) τ + c * coreArithmeticDef_958 τ i := by
  have key (i' : κ) : ((if i' = i then s.β i' + c else s.β i') - integralDef_22 (s.x i') I j) *
      (τ (.inl false) (.inl i') : ℝ) = (s.β i' - integralDef_22 (s.x i') I j) * τ (.inl false) (.inl i') +
      if i' = i then c * τ (.inl false) (.inl i') else 0 := by
    split_ifs <;> ring
  simp [IsSumEqPred24, absDef_160, Fintype.sum_sum_type, WittSubspaceNs1120.combinatorics_graph_eq_lem_4342, key, sum_add_distrib, coreArithmeticDef_958]

theorem combinatorics_graph_eq_lem_2940 (ha : a ≠ 0)
    (h : ∀ {X : CombinatoricsGraphStruct42 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.combinatorics_graph_eq_lem_4342 i a 1).v ≠ 0)
    (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ (s.combinatorics_graph_eq_lem_4342 i a 1) I j = IsCoreArithmeticExistsPred372 φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have coeff_ne_zero_of_val_lem (n : ℕ) (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) :
      coreArithmeticDef_476 (s.combinatorics_graph_eq_lem_4342 i a 1) I E j n τ ≠ 0 ↔ coreArithmeticDef_476 s I E j n τ ≠ 0 := by
    rw [combinatorics_graph_eq_lem_1570]
    exact smul_ne_zero_iff_right (pow_ne_zero _ ha')
  have key (n : ℕ) (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) (hp : coreArithmeticDef_476 s I E j n τ ≠ 0) :
      φ.val (coreArithmeticDef_476 (s.combinatorics_graph_eq_lem_4342 i a 1) I E j n τ) +
        IsSumEqPred24 (Λ := fun _ => κ ⊕ ρ) (absDef_160 (s.combinatorics_graph_eq_lem_4342 i a 1) I E j) τ =
      φ.val (coreArithmeticDef_476 s I E j n τ) + IsSumEqPred24 (Λ := fun _ => κ ⊕ ρ) (absDef_160 s I E j) τ := by
    rw [combinatorics_graph_eq_lem_1570, core_arithmetic_eq_lem_11370 φ ha' h hp, combinatorics_graph_prop_lem_1298]
    ring
  rw [IsCoreArithmeticExistsPred372, IsCoreArithmeticExistsPred372, abs_ne_zero_lem_218, abs_ne_zero_lem_218]
  exact le_antisymm
    (core_arithmetic_le_lem_5426 φ _ _ _ _ (core_arithmetic_ne_zero_lem_288 hs' hj) fun n τ hp =>
      ⟨(coeff_ne_zero_of_val_lem n τ).1 hp, (key n τ ((coeff_ne_zero_of_val_lem n τ).1 hp)).le⟩)
    (core_arithmetic_le_lem_5426 φ _ _ _ _ (core_arithmetic_ne_zero_lem_288 hs hj) fun n τ hp =>
      ⟨(coeff_ne_zero_of_val_lem n τ).2 hp, (key n τ hp).ge⟩)

end combinatorics_graph_eq_lem_4342
end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs140
