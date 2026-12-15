module

public import Proofs.CoreArithmetic.TensorLiouvilleNs74CoreArithmeticNs882
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTellTensorLiouville14

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74

variable {A B ι κ : Type}

def CoreArithmeticTellNs (e : TensorLiouvilleTellNs A) (ψ : A → ∀ l, e.X l) : Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0

theorem core_arithmetic_prop_lem_3556 {e : TensorLiouvilleTellNs A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) = 1) (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) :
    CoreArithmeticTellNs e ψ := fun ω z => by
  split_ifs with h
  · rw [h, h1]
  · exact not_not.1 fun coeff_ne_zero_of_val_lem => h (h0 ω z coeff_ne_zero_of_val_lem)

theorem CoreArithmeticTellNs.mvpoly_poly_eq_lem {e : TensorLiouvilleTellNs A} {ψ : A → ∀ l, e.X l} (h : CoreArithmeticTellNs e ψ) (ω : A) : e.T ω (ψ ω) = 1 :=
  (h ω _).trans (ite_eq_left rfl)

theorem CoreArithmeticTellNs.eq {e : TensorLiouvilleTellNs A} {ψ : A → ∀ l, e.X l} (h : CoreArithmeticTellNs e ψ) {ω : A} {z} (hz : e.T ω z ≠ 0) : z = ψ ω :=
  not_not.1 fun coeff_ne_zero_of_val_lem => hz ((h ω z).trans (ite_eq_right coeff_ne_zero_of_val_lem))

section tell
variable {e : TensorLiouvilleTellNs A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
  (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2)

def IsCoreArithmeticEqPred2194 (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).X l := Sum.rec (ψ ω) fun p => convexMeasureDef_462 p ω

theorem CoreArithmeticTellNs.tensorLiouvilleDef_14 (h : CoreArithmeticTellNs e ψ) : CoreArithmeticTellNs (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q) (IsCoreArithmeticEqPred2194 M convexMeasureDef_462 q ψ) := by
  refine core_arithmetic_prop_lem_3556 (fun ω => (ite_eq_left fun _ => rfl).trans (h.mvpoly_poly_eq_lem ω)) fun ω z hz => ?_
  have h1 : ∀ p, z (.inr p) = convexMeasureDef_462 p ω := not_not.1 fun coeff_ne_zero_of_val_lem => hz (ite_eq_right coeff_ne_zero_of_val_lem)
  have h2 := h.eq fun h0 => hz ((ite_eq_left h1).trans h0)
  funext l
  rcases l with l | p
  exacts [congrFun h2 l, h1 p]

theorem tensor_liouville_eq_lem_886 (ω : A) : (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q).witt_subspace_eq_lem_40 (IsCoreArithmeticEqPred2194 M convexMeasureDef_462 q ψ ω) = e.witt_subspace_eq_lem_40 (ψ ω) :=
  congrArg (· + e.polynomial_rings_lt_lem_158) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)
end tell

section core_arithmetic_eq_lem_17920
variable [Fintype ι] {a : ι → TensorLiouvilleTellNs A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
def IsCoreArithmeticEqPred1542 (a : ι → TensorLiouvilleTellNs A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem core_arithmetic_ne_lem_186 (i : ι) (ω : A) (l : (a i).L) : IsCoreArithmeticEqPred1542 a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem core_arithmetic_eq_lem_8268 {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) : IsCoreArithmeticEqPred1542 a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem core_arithmetic_eq_lem_23654 (h : ∀ i, CoreArithmeticTellNs (a i) (ψ i)) : CoreArithmeticTellNs (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) (IsCoreArithmeticEqPred1542 a ψ) := by
  classical
  refine core_arithmetic_prop_lem_3556 (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans ((ite_eq_left fun j l hj => core_arithmetic_eq_lem_8268 hj ω l).trans ?_)
    refine (sum_eq_single (ψ i ω) (fun x _ coeff_ne_zero_of_val_lem => ?_) (by simp)).trans
      ((ite_eq_left fun l => core_arithmetic_ne_lem_186 i ω l).trans ((h i).mvpoly_poly_eq_lem ω))
    exact ite_eq_right fun hx => coeff_ne_zero_of_val_lem (funext fun l => Option.some.inj ((hx l).symm.trans (core_arithmetic_ne_lem_186 i ω l)))
  · have h1 : z none = i := not_not.1 fun coeff_ne_zero_of_val_lem => hz (ite_eq_right coeff_ne_zero_of_val_lem)
    have matrix_linear_eq_lem_13028 := fun h0 => hz ((ite_eq_left h1).trans h0)
    have h2 : ∀ j l, j ≠ i → z (some ⟨j, l⟩) = none := not_not.1 fun coeff_ne_zero_of_val_lem => matrix_linear_eq_lem_13028 (ite_eq_right coeff_ne_zero_of_val_lem)
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero fun h0 => matrix_linear_eq_lem_13028 ((ite_eq_left h2).trans h0)
    have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun coeff_ne_zero_of_val_lem => hx (ite_eq_right coeff_ne_zero_of_val_lem)
    obtain rfl := (h i).eq fun h0 => hx ((ite_eq_left h3).trans h0)
    funext l
    rcases l with _ | ⟨j, l⟩
    · exact h1
    · by_cases hj : j = i
      · subst hj
        exact (h3 l).trans (core_arithmetic_ne_lem_186 j ω l).symm
      · exact (h2 j l hj).trans (core_arithmetic_eq_lem_8268 hj ω l).symm

theorem core_arithmetic_eq_lem_13870 (i : ι) (ω : A) : (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).witt_subspace_eq_lem_40 (IsCoreArithmeticEqPred1542 a ψ (i, ω)) = (a i).witt_subspace_eq_lem_40 (ψ i ω) := by
  classical
  refine (add_zero _).trans ((Fintype.sum_option _).trans ((add_comm _ _).trans (congrArg (· + (a i).polynomial_rings_lt_lem_158) ?_)))
  rw [Fintype.sum_sigma, sum_eq_single i (fun j _ hj => sum_eq_zero fun l _ => ?_) (by simp)]
  · exact sum_congr rfl fun l _ => congrArg (fun o : Option _ => o.elim 0 ((a i).wt l)) (core_arithmetic_ne_lem_186 i ω l)
  · exact congrArg (fun o : Option _ => o.elim 0 ((a j).wt l)) (core_arithmetic_eq_lem_8268 hj ω l)

theorem core_arithmetic_eq_lem_2492 {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : IsCoreArithmeticEqPred1542 a ψ (i, ω) (some ⟨i, l⟩) = IsCoreArithmeticEqPred1542 a ψ s' (some ⟨i, l⟩)) : i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  obtain rfl : i = j := not_not.1 fun coeff_ne_zero_of_val_lem => by
    cases ((core_arithmetic_ne_lem_186 i ω l).symm.trans h).trans (core_arithmetic_eq_lem_8268 coeff_ne_zero_of_val_lem ω' l)
  exact ⟨rfl, Option.some.inj (((core_arithmetic_ne_lem_186 i ω l).symm.trans h).trans (core_arithmetic_ne_lem_186 i ω' l))⟩

theorem core_arithmetic_eq_lem_21260 {a' : ι → TensorLiouvilleTellNs A} {ψ' : ∀ i, A → ∀ l, (a' i).X l} {j : ι} {l : (a j).L} {l' : (a' j).L}
    (hl : ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s' : ι × A}
    (h : IsCoreArithmeticEqPred1542 a' ψ' s (some ⟨j, l'⟩) = IsCoreArithmeticEqPred1542 a' ψ' s' (some ⟨j, l'⟩)) :
    IsCoreArithmeticEqPred1542 a ψ s (some ⟨j, l⟩) = IsCoreArithmeticEqPred1542 a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi : j = i
  · subst hi
    obtain ⟨rfl, h2⟩ : j = i' ∧ _ := core_arithmetic_eq_lem_2492 h
    exact (core_arithmetic_ne_lem_186 j ω l).trans ((congrArg some (hl _ _ h2)).trans (core_arithmetic_ne_lem_186 j ω' l).symm)
  · have hi' : j ≠ i' := by
      rintro rfl
      exact hi (core_arithmetic_eq_lem_2492 h.symm).1
    exact (core_arithmetic_eq_lem_8268 hi ω l).trans (core_arithmetic_eq_lem_8268 hi' ω' l).symm
end core_arithmetic_eq_lem_17920

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : TensorLiouvilleTellNs B} {u : TensorLiouvilleTellNs A} {χ : B → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def IsCoreArithmeticEqPred1850 (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) : ∀ v, (core_arithmetic_eq_of_matrix_zmod_lem s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem core_arithmetic_eq_lem_18298 (k : B → A → ℚ) (ht : CoreArithmeticTellNs t χ) (hu : CoreArithmeticTellNs u ψ) :
    CoreArithmeticNs882 (core_arithmetic_eq_of_matrix_zmod_lem s t u k) (fun σ => k σ.1 σ.2) (IsCoreArithmeticEqPred1850 s k χ ψ) := fun z => by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  split_ifs with h
  · subst h
    exact (congrArg₂ (k β α * · * ·) (ht.mvpoly_poly_eq_lem β) (hu.mvpoly_poly_eq_lem α)).trans (by ring)
  · by_contra coeff_ne_zero_of_val_lem
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 coeff_ne_zero_of_val_lem
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (ht.eq (right_ne_zero_of_mul h1)) v, congrFun (hu.eq h2) v]

theorem core_arithmetic_eq_lem_524 (k : B → A → ℚ) (σ : B × A) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t u k).witt_subspace_eq_lem_40 (IsCoreArithmeticEqPred1850 s k χ ψ σ) = t.witt_subspace_eq_lem_40 (χ σ.1) + u.witt_subspace_eq_lem_40 (ψ σ.2) :=
  (congrArg (· + (t.polynomial_rings_lt_lem_158 + u.polynomial_rings_lt_lem_158)) (Fintype.sum_sum_type _)).trans (add_add_add_comm _ _ _ _)
end link

section pair
variable [Fintype A] (s : ℝ) {t u : TensorLiouvilleTellNs A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def IsCoreArithmeticEqPred2060 (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (mvpoly_poly_eq_lem_28 s t u).X v := Sum.rec (χ ω) (ψ ω)

theorem core_arithmetic_eq_lem_1196 (ht : CoreArithmeticTellNs t χ) (hu : CoreArithmeticTellNs u ψ) : CoreArithmeticNs882 (mvpoly_poly_eq_lem_28 s t u) (fun _ => 1) (IsCoreArithmeticEqPred2060 s χ ψ) := by
  classical
  have h := (core_arithmetic_eq_lem_18298 s (fun β α => if β = α then 1 else 0) ht hu).core_arithmetic_prop_of_inj_lem (f := fun ω : A => (ω, ω))
    (fun _ _ h => congrArg Prod.fst h) fun σ hσ => ite_eq_right fun h => hσ ⟨σ.1, Prod.ext rfl h⟩
  have hμ : ((fun σ : A × A => if σ.1 = σ.2 then (1 : ℚ) else 0) ∘ fun ω : A => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem log_card_eq_lem_30 (ω : A) :
    (mvpoly_poly_eq_lem_28 s t u).witt_subspace_eq_lem_40 (IsCoreArithmeticEqPred2060 s χ ψ ω) = t.witt_subspace_eq_lem_40 (χ ω) + u.witt_subspace_eq_lem_40 (ψ ω) - s * Real.log (Fintype.card A) :=
  (core_arithmetic_eq_lem_6570 _ _ _).trans (congrArg (· + _) (core_arithmetic_eq_lem_524 s _ (ω, ω)))
end pair

section poly_exists_lem_16
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → TensorLiouvilleTellNs A} {a : ι → TensorLiouvilleTellNs A} (m : Matrix κ ι ℚ)
  {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

def IsCoreArithmeticPropPred90 (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (poly_exists_lem_16 s b a m).X v := Sum.rec (IsCoreArithmeticEqPred1542 b χ (σ.1.1, σ.2)) (IsCoreArithmeticEqPred1542 a ψ (σ.1.2, σ.2))

theorem core_arithmetic_eq_lem_672 (hb : ∀ k, CoreArithmeticTellNs (b k) (χ k)) (ha : ∀ i, CoreArithmeticTellNs (a i) (ψ i)) :
    CoreArithmeticNs882 (poly_exists_lem_16 s b a m) (fun σ => m σ.1.1 σ.1.2) (IsCoreArithmeticPropPred90 s m χ ψ) := by
  classical
  have h := (core_arithmetic_eq_lem_18298 s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (core_arithmetic_eq_lem_23654 hb) (core_arithmetic_eq_lem_23654 ha)).core_arithmetic_prop_of_inj_lem
    (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ h => by simp only [Prod.ext_iff] at h ⊢; exact ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩)
    fun σ hσ => ite_eq_right fun h => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl h)⟩
  have hμ : ((fun σ : (κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem log_card_eq_of_matrix_lem_2 (σ : (κ × ι) × A) : (poly_exists_lem_16 s b a m).witt_subspace_eq_lem_40 (IsCoreArithmeticPropPred90 s m χ ψ σ) =
    (b σ.1.1).witt_subspace_eq_lem_40 (χ _ σ.2) + (a σ.1.2).witt_subspace_eq_lem_40 (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  rw [← core_arithmetic_eq_lem_13870 (ψ := χ), ← core_arithmetic_eq_lem_13870 (ψ := ψ)]
  exact (core_arithmetic_eq_lem_6570 _ _ _).trans (congrArg (· + _) (core_arithmetic_eq_lem_524 s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))))

theorem core_arithmetic_eq_lem_2930 {M : Type} {convexMeasureDef_462 : A → M} {p : EuclideanPlaneR2}
    (h : ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → convexMeasureDef_462 ω = convexMeasureDef_462 ω') :
    CoreArithmeticNs3734 (poly_exists_lem_16 s b a m) (IsCoreArithmeticPropPred90 s m χ ψ) p fun σ => (σ.1.2, convexMeasureDef_462 σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, val_fld_5684⟩ := h σ.1.2
  obtain ⟨h1, h2⟩ := core_arithmetic_eq_lem_2492 (hσ (.inr (some ⟨σ.1.2, l⟩)) hl)
  exact Prod.ext h1 (val_fld_5684 _ _ h2)

theorem core_arithmetic_eq_lem_9158 {M : Type} {convexMeasureDef_462 : A → M} {p : EuclideanPlaneR2}
    (h : ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → convexMeasureDef_462 ω = convexMeasureDef_462 ω') :
    CoreArithmeticNs3734 (poly_exists_lem_16 s b a m) (IsCoreArithmeticPropPred90 s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, convexMeasureDef_462 σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, val_fld_5684⟩ := h σ.1.1
  obtain ⟨h1, h2⟩ := core_arithmetic_eq_lem_2492 (hσ (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + _) hl))
  exact Prod.ext h1 (val_fld_5684 _ _ h2)
end poly_exists_lem_16

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
