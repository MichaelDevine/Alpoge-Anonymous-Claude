module

public import Proofs.CoreArithmetic.TensorLiouvilleNs140CoreArithmeticExists
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiAbsNeZero
import Proofs.CoreArithmetic.CombinatoricsGraphNs770CoreArithmeticEq
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLe

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs140
open CoreArithmeticNs662
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset matrixDef_658} {j : ℕ}
  (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E))

open Classical in
private def absMatrixDef (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    CombinatoricsGraphStruct42 E → AbsStruct24 ρ' κ' I j → AbsStruct24 ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem sum_prod_mem_of_matrix_lem {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ) (ω : CMFieldProperties I j) (m : κ')
    (x : CombinatoricsGraphStruct42 E → AbsStruct24 ρ' κ' I j) :
    ∏ v, absMatrixDef p q v (x v) (absDef_214 s I E j r i ω v, if v ∈ ArtinGaloisStruct12 E then m else m₀) =
      ∑ r', if x = absDef_214 s' I E j r' m ω then p r' r * q i m else 0 := by
  have ho : absMatrixDef p q (E := E) (.inl false) (x (.inl false)) ((.inl i, ω.convexMeasureDef_462 ⊥), m) =
      if x (.inl false) = (.inl m, ω.convexMeasureDef_462 ⊥) then q i m else 0 := rfl
  rcases eq_or_ne (q i m) 0 with h0 | h0
  · rw [prod_eq_zero (mem_univ (.inl false)) (by simp [absDef_214, ArtinGaloisStruct12, ho, h0])]
    simp [h0]
  by_cases hx : ∃ r', x = absDef_214 s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx
    refine Eq.trans ?_ (sum_eq_single r' (fun _ _ h => ite_eq_right fun e => h (CombinatoricsGraphNs770.core_arithmetic_eq_of_inj_lem_46 e).1.symm)
      (by simp)).symm
    simp [Fintype.prod_sum_type, absDef_214, ArtinGaloisStruct12, absMatrixDef, hq i m h0]
  · refine Eq.trans ?_ (sum_eq_zero fun r' _ => ite_eq_right fun e => hx ⟨r', e⟩).symm
    by_contra coeff_ne_zero_of_val_lem
    have h := fun v => prod_ne_zero_iff.1 coeff_ne_zero_of_val_lem v (mem_univ v)
    obtain ⟨r', hr'⟩ : ∃ r', x (.inl true) = (.inr r', ω.convexMeasureDef_462 ⊥) := by
      have ht := h (.inl true)
      rcases hx' : x (.inl true) with ⟨a | r', l⟩ <;> simp [hx', absDef_214, absMatrixDef] at ht
      exact ⟨r', by rw [ht.1]⟩
    refine hx ⟨r', funext ?_⟩
    rintro ((_ | _) | a)
    · exact (by simpa [absDef_214, ArtinGaloisStruct12, ho] using h (.inl false) : _ ∧ _).1
    · exact hr'
    · simpa [absDef_214, ArtinGaloisStruct12, absMatrixDef, hq i m h0] using h (.inr a)

theorem log_card_le_of_matrix_lem_10 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (core_arithmetic_eq_lem_15176 : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) (hs : s.v ≠ 0)
    (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ s' I j ≤ IsCoreArithmeticExistsPred372 φ s I j + φ.g (ArtinGaloisStruct12 E) * Real.log (Fintype.card κ') := by
  classical
  obtain ⟨⟨-, m₀, -⟩, -⟩ := combinatorics_graph_exists_lem_68 (E := E) hs' hj
  rw [← log_card_eq_lem_34 φ core_arithmetic_iff_lem_454 m₀ hs hj, IsCoreArithmeticExistsPred372, ← core_arithmetic_eq_lem_25142]
  refine core_arithmetic_le_of_sum_prod_lem (N := coreArithmeticDef_2096 core_arithmetic_iff_lem_454 m₀ (coreArithmeticDef_950 s I E j)) (N' := coreArithmeticDef_950 s' I E j) φ _ (absMatrixDef p q)
    (fun u' u => if u'.2 = (u.2, u.1.2.2) then p u'.1 u.1.1 * q u.1.2.1 u.2 else 0)
    ?_ ?_ (combinatorics_graph_exists_lem_68 hs' hj) ?_
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (sum_prod_mem_of_matrix_lem p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    refine Eq.trans (sum_congr rfl fun r' _ => ?_) (Fintype.sum_prod_type _).symm
    rw [sum_eq_single (m, ω) (fun _ _ h => by simp [h]) (by simp)]
    simp [coreArithmeticDef_950]
  · rintro ⟨r', m, ω⟩
    have h : s'.v r' m = ∑ r, ∑ i, p r' r * q i m * s.v r i := by
      simp only [core_arithmetic_eq_lem_15176, Matrix.mul_apply, sum_mul, mul_right_comm _ (s.v _ _)]
      exact sum_comm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    simp [coreArithmeticDef_950, coreArithmeticDef_2096, Fintype.sum_prod_type, h, ite_and]
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ h
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    obtain ⟨h3, h4⟩ := hq _ _ (right_ne_zero_of_mul h2)
    exact sub_le_sub h4 (congrArg (integralDef_22 · I j) h3).le

private theorem combinatorics_graph_eq_lem_5322 {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  refine card_bij (fun b hb => g (e.symm (mem_image.1 hb).choose)) (fun _ _ => mem_image_of_mem _ (mem_univ _))
    (fun b hb b' hb' hg => ?_) fun c hc => ?_
  · rw [← (mem_image.1 hb).choose_spec.2, ← (mem_image.1 hb').choose_spec.2]
    simpa using (h _ _).2 hg
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hc
    have hm : f (e a) ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
    exact ⟨_, hm, (h _ _).1 (by rw [e.apply_symm_apply, (mem_image.1 hm).choose_spec.2])⟩

theorem combinatorics_graph_eq_lem_4548 {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) (x : ConvexMeasureNs406 matrixDef_658) :
    integralDef_22 (x.move g) I j = integralDef_22 x I j := by
  obtain ⟨e, he⟩ := combinatorics_graph_iff_lem_18 hg j
  simp only [integralDef_22, logDef_70, ConvexMeasureNs406.move, combinatorics_graph_eq_lem_5322 e (he _)]

theorem combinatorics_graph_eq_lem_2906 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I)
    (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ ((s.convexMeasureDef_724 (ConvexMeasureNs406.move g)).core_arithmetic_prop_lem_8 s') I j = IsCoreArithmeticExistsPred372 φ (s.core_arithmetic_prop_lem_8 s') I j := by
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  obtain ⟨e, he⟩ := combinatorics_graph_iff_lem_18 hg j
  have coeff_ne_zero_of_val_lem : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (coreArithmeticDef_950 s' I E j).c u ≠ 0 :=
    hs.imp (fun h => (Function.ne_iff.1 h).imp fun _ => Function.ne_iff.1) fun h => combinatorics_graph_exists_lem_68 h hj
  rw [IsCoreArithmeticExistsPred372, IsCoreArithmeticExistsPred372, core_arithmetic_eq_lem_21440 φ s s' hj coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_21440 φ (s.convexMeasureDef_724 _) s' hj coeff_ne_zero_of_val_lem]
  simp only [WittSubspaceNs1120.convexMeasureDef_724, combinatorics_graph_eq_lem_4548 hg]
  refine (CoreArithmeticNs104.core_arithmetic_eq_lem_19246 _ e ?_ _).symm
  rintro (_ | q) a b
  · exact e.injective.eq_iff
  · exact he ..

section combinatorics_graph_eq_lem_4342
variable [DecidableEq κ] (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem combinatorics_graph_eq_lem_5134 (z : CombinatoricsGraphStruct42 E → AbsStruct24 ρ κ I j) :
    absDef_114 (s.combinatorics_graph_eq_lem_4342 i a c) I E j z = (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * absDef_114 s I E j z := by
  simp only [absDef_114, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = absDef_214 s I E j r i' ω
  · rw [ite_eq_left (by exact h), ite_eq_left h, h]
    by_cases hi : i' = i <;> simp [WittSubspaceNs1120.combinatorics_graph_eq_lem_4342, absDef_214, hi]
  · rw [ite_eq_right (by exact h), ite_eq_right h, mul_zero]

private theorem combinatorics_graph_eq_lem_1570 (n : ℕ) (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) :
    coreArithmeticDef_476 (s.combinatorics_graph_eq_lem_4342 i a c) I E j n τ = (a : ℚ) ^ coreArithmeticDef_958 τ i • coreArithmeticDef_476 s I E j n τ := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hz : ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a : AbsStruct24 ρ κ I j => a.1) (z v) = τ v
  · rw [coreArithmeticDef_476, coreArithmeticDef_476, core_arithmetic_eq_lem_2220 _ _ hz, core_arithmetic_eq_lem_2220 _ _ hz, coreArithmeticDef_958, ← hz]
    simp only [tensorPower, combinatorics_graph_eq_lem_5134, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one, card_le_of_mvpoly_poly_lem_20]
    congr
  · rw [coreArithmeticDef_476, coreArithmeticDef_476, core_arithmetic_eq_zero_lem_242 _ _ hz, core_arithmetic_eq_zero_lem_242 _ _ hz, mul_zero]

private theorem combinatorics_graph_prop_lem_1298 (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) :
    IsSumEqPred24 (Λ := fun _ => κ ⊕ ρ) (absDef_160 (s.combinatorics_graph_eq_lem_4342 i a c) I E j) τ =
      IsSumEqPred24 (Λ := fun _ => κ ⊕ ρ) (absDef_160 s I E j) τ + c * coreArithmeticDef_958 τ i := by
  have h (i' : κ) : (s.combinatorics_graph_eq_lem_4342 i a c).β i' = s.β i' + if i' = i then c else 0 := by
    by_cases hi : i' = i <;> simp [WittSubspaceNs1120.combinatorics_graph_eq_lem_4342, hi]
  have hx : (s.combinatorics_graph_eq_lem_4342 i a c).x = s.x := rfl
  simp [IsSumEqPred24, Fintype.sum_sum_type, absDef_160, h, hx, add_sub_right_comm, add_mul, sum_add_distrib]

theorem combinatorics_graph_eq_lem_2940 (ha : a ≠ 0)
    (h : ∀ {X : CombinatoricsGraphStruct42 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.combinatorics_graph_eq_lem_4342 i a 1).v ≠ 0) (hj : #I ≤ j) :
    IsCoreArithmeticExistsPred372 φ (s.combinatorics_graph_eq_lem_4342 i a 1) I j = IsCoreArithmeticExistsPred372 φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have coeff_ne_zero_of_val_lem (n τ) : coreArithmeticDef_476 (s.combinatorics_graph_eq_lem_4342 i a 1) I E j n τ ≠ 0 ↔ coreArithmeticDef_476 s I E j n τ ≠ 0 := by
    rw [combinatorics_graph_eq_lem_1570, smul_ne_zero_iff, and_iff_right (pow_ne_zero _ ha')]
  have zmodDef_48 (n τ) (hτ : coreArithmeticDef_476 s I E j n τ ≠ 0) :
      φ.val (coreArithmeticDef_476 (s.combinatorics_graph_eq_lem_4342 i a 1) I E j n τ) + IsSumEqPred24 (Λ := fun _ => κ ⊕ ρ) (absDef_160 (s.combinatorics_graph_eq_lem_4342 i a 1) I E j) τ =
        φ.val (coreArithmeticDef_476 s I E j n τ) + IsSumEqPred24 (Λ := fun _ => κ ⊕ ρ) (absDef_160 s I E j) τ := by
    rw [combinatorics_graph_eq_lem_1570, combinatorics_graph_prop_lem_1298, core_arithmetic_eq_lem_11370 φ ha' h hτ]
    ring
  rw [IsCoreArithmeticExistsPred372, IsCoreArithmeticExistsPred372, abs_ne_zero_lem_218, abs_ne_zero_lem_218]
  exact le_antisymm
    (core_arithmetic_le_lem_5426 φ _ _ _ _ (core_arithmetic_ne_zero_lem_288 hs' hj) fun n τ hτ =>
      ⟨(coeff_ne_zero_of_val_lem n τ).1 hτ, (zmodDef_48 n τ ((coeff_ne_zero_of_val_lem n τ).1 hτ)).le⟩)
    (core_arithmetic_le_lem_5426 φ _ _ _ _ (core_arithmetic_ne_zero_lem_288 hs hj) fun n τ hτ => ⟨(coeff_ne_zero_of_val_lem n τ).2 hτ, (zmodDef_48 n τ hτ).ge⟩)

end combinatorics_graph_eq_lem_4342
end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs140
