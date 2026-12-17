module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs2626
open MvPolynomial

variable {σ α β : Type}

def mvpolyCoeffSumDef_22 (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

theorem coeff_sum_eq_of_finset_lem_3 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mvpolyCoeffSumDef_22 P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem le_of_mvpoly_lem_175 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_3 support_add,
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le _ _

theorem aux_lem_17249 (m : σ →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_22 (monomial m c) = c.natAbs := by
  classical
  rw [coeff_sum_eq_of_finset_lem_3 support_monomial_subset]
  simp

theorem le_of_mvpoly_lem_62 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
  have hsum : ∀ (s : Finset (σ →₀ ℕ)) (f : (σ →₀ ℕ) → MvPolynomial σ ℤ),
      mvpolyCoeffSumDef_22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_22 (f i) :=
    Finset.le_sum_of_subadditive _ (by simp [mvpolyCoeffSumDef_22]) le_of_mvpoly_lem_175
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (hsum _ _).trans ?_
  rw [mvpolyCoeffSumDef_22, mvpolyCoeffSumDef_22, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (hsum _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  simp [aux_lem_17249, Int.natAbs_mul]

theorem mvpoly_eq_lem_236 : mvpolyCoeffSumDef_22 (1 : MvPolynomial σ ℤ) = 1 := by
  simpa using aux_lem_17249 (0 : σ →₀ ℕ) 1

theorem aux_sym_6714 {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem aux_sym_413 : aux_sym_388 0 (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem aux_lem_8754 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) (hQ : aux_sym_388 b Q) :
    aux_sym_388 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1), (le_of_mvpoly_lem_62 P Q).trans <| by
    rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2⟩

theorem prod_of_mvpoly_lem_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {e : ℕ}
    (h : ∀ i ∈ s, aux_sym_388 e (f i)) : aux_sym_388 (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_413
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact aux_lem_8754 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem coeff_eq_of_mvpoly_lem_63 (R : MvPolynomial (α ⊕ β) ℤ) (m : α →₀ ℕ) (n : β →₀ ℕ) :
    ((sumAlgEquiv ℤ α β R).coeff m).coeff n = R.coeff (Finsupp.sumElim m n) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial k r =>
    obtain ⟨⟨k₁, k₂⟩, rfl⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective k
    simp only [sumAlgEquiv, monomial, AlgEquiv.trans_apply,
      Finsupp.sumFinsuppAddEquivProdFinsupp_symm_apply, AddMonoidAlgebra.lsingle_apply,
      AddMonoidAlgebra.domCongr_single, Finsupp.sumFinsuppAddEquivProdFinsupp_apply,
      Finsupp.comapDomain_inl_sumElim, Finsupp.comapDomain_inr_sumElim,
      AddMonoidAlgebra.curryAlgEquiv_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h₁ : k₁ = m
    · subst h₁
      by_cases h₂ : k₂ = n
      · simp [h₂]
      · have h : Finsupp.sumElim k₁ k₂ ≠ Finsupp.sumElim k₁ n := fun h => h₂ <| by
          ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
        simp [h, h₂]
    · have h : Finsupp.sumElim k₁ k₂ ≠ Finsupp.sumElim m n := fun h => h₁ <| by
        ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
      simp [h, h₁]
  | add p q hp hq => simp [hp, hq]

theorem finsupp_sum_eq_lem (m : α →₀ ℕ) (n : β →₀ ℕ) :
    ((Finsupp.sumElim m n).sum fun _ e => e) = (m.sum fun _ e => e) + n.sum fun _ e => e := by
  rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]

theorem coeff_of_mvpoly_lem_27 {g : ℕ} {R : MvPolynomial (α ⊕ β) ℤ} (hR : aux_sym_388 g R)
    (m : α →₀ ℕ) : aux_sym_388 g ((sumAlgEquiv ℤ α β R).coeff m) := by
  classical
  set p := (sumAlgEquiv ℤ α β R).coeff m
  have hmem : ∀ n ∈ p.support, Finsupp.sumElim m n ∈ R.support := fun n hn => by
    rw [mem_support_iff, ← coeff_eq_of_mvpoly_lem_63]; exact mem_support_iff.mp hn
  refine ⟨Finset.sup_le fun n hn => ?_, ?_⟩
  · refine le_trans ?_ ((le_totalDegree (hmem n hn)).trans hR.1)
    rw [finsupp_sum_eq_lem]; exact Nat.le_add_left _ _
  · refine le_trans ?_ hR.2
    have hinj : Set.InjOn (Finsupp.sumElim m) (p.support : Set (β →₀ ℕ)) := fun a _ b _ h => by
      ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    calc mvpolyCoeffSumDef_22 p = ∑ n ∈ p.support.image (Finsupp.sumElim m), (R.coeff n).natAbs := by
          rw [Finset.sum_image hinj]; simp [mvpolyCoeffSumDef_22, p]
      _ ≤ mvpolyCoeffSumDef_22 R := Finset.sum_le_sum_of_subset (by
          intro k hk; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk; exact hmem n hn)

theorem mvpoly_alg_hom_lem_21 {L K : Type} [CommRing L] [CommRing K] [Algebra L K] (u : α → K)
    (v : β → L) (R : MvPolynomial (α ⊕ β) ℤ) :
    aeval u (map (aeval (R := ℤ) v : MvPolynomial β ℤ →+* L) (sumAlgEquiv ℤ α β R)) =
      aeval (Sum.elim u (algebraMap L K ∘ v)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

end aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs2626
