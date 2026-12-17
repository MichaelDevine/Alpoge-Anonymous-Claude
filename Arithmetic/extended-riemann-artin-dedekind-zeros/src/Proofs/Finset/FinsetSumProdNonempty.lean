import Mathlib
import Proofs.Finset.FinsetCardSum87

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs3193

variable {A : Type*} [AddCommGroup A]

private theorem aux_nonempty_lem_56 {Q : Type*} [AddCommGroup Q] (K R : AddSubgroup A)
    (φ : K →+ Q) (hs : Function.Surjective φ) (hk : ∀ x : K, φ x = 0 ↔ (x : A) ∈ R) :
    Nonempty ((K ⧸ R.addSubgroupOf K) ≃+ Q) := by
  have h : R.addSubgroupOf K = φ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, hk]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq h).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)⟩

private theorem aux_eq_lem_707 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (h_step_47585 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = h_step_47585 (e a)) (i : ℕ) (a : A) :
    e ((σA ^ i) a) = (h_step_47585 ^ i) (e a) := by
  induction i generalizing a with
  | zero => simp only [pow_zero, AddMonoid.End.one_apply]
  | succ i ih =>
    rw [pow_succ, pow_succ]
    change e ((σA ^ i) (σA a)) = (h_step_47585 ^ i) (h_step_47585 (e a))
    rw [ih, he]

private theorem finset_sum_eq_lem_25 {C : Type*} [AddCommGroup C] (τ : AddMonoid.End C) (n : ℕ) (c : C) :
    finsetSumDef_149 τ n c = ∑ i ∈ Finset.range n, (τ ^ i) c :=
  AddMonoidHom.finsetSum_apply _ _ _

private theorem aux_eq_lem_6304 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (h_step_47585 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = h_step_47585 (e a)) (n : ℕ) (a : A) :
    e (finsetSumDef_149 σA n a) = finsetSumDef_149 h_step_47585 n (e a) := by
  rw [finset_sum_eq_lem_25, finset_sum_eq_lem_25, map_sum]
  exact Finset.sum_congr rfl fun i _ => aux_eq_lem_707 σA h_step_47585 e he i a

private theorem aux_eq_lem_9427 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (h_step_47585 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = h_step_47585 (e a)) (a : A) :
    e ((1 - σA) a) = (1 - h_step_47585) (e a) := by
  change e (a - σA a) = e a - h_step_47585 (e a)
  rw [map_sub, he]

private theorem aux_lem_29761 {B : Type*} [AddCommGroup B] (f g : AddMonoid.End A)
    (f' g' : AddMonoid.End B) (e : A ≃+ B) (hf : ∀ a, e (f a) = f' (e a))
    (hg : ∀ a, e (g a) = g' (e a)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f'.ker ⧸ g'.range.addSubgroupOf f'.ker)) := by
  have hmem : ∀ x : f.ker, e x ∈ f'.ker := fun x => by
    show f' (e x) = 0
    rw [← hf, show f x = 0 from x.2, map_zero]
  let ψ : f.ker →+ f'.ker :=
    AddMonoidHom.codRestrict ((e : A →+ B).comp f.ker.subtype) f'.ker hmem
  refine aux_nonempty_lem_56 f.ker g.range ((QuotientAddGroup.mk' _).comp ψ) ?_ ?_
  · intro q
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      have hy : e.symm y ∈ f.ker := by
        show f (e.symm y) = 0
        apply e.injective
        rw [hf, e.apply_symm_apply, map_zero]
        exact y.2
      exact ⟨⟨e.symm y, hy⟩,
        congrArg (QuotientAddGroup.mk' _) (Subtype.ext (e.apply_symm_apply (y : B)))⟩
  · intro x
    change (QuotientAddGroup.mk (ψ x) : f'.ker ⧸ g'.range.addSubgroupOf f'.ker) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    change (∃ b, g' b = e x) ↔ ∃ a, g a = (x : A)
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨e.symm b, e.injective (by rw [hg, e.apply_symm_apply, hb])⟩
    · rintro ⟨a, ha⟩
      exact ⟨e a, by rw [← hg, ha]⟩

private theorem aux_nonempty_lem_104 {B : Type*} [AddCommGroup B] (f1 g1 : AddMonoid.End A)
    (f2 g2 : AddMonoid.End B) (f g : AddMonoid.End (A × B)) (hf : ∀ x, f x = (f1 x.1, f2 x.2))
    (hg : ∀ x, g x = (g1 x.1, g2 x.2)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f1.ker ⧸ g1.range.addSubgroupOf f1.ker) × (f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) := by
  have h1 : ∀ x : f.ker, (x : A × B).1 ∈ f1.ker := fun x => by
    show f1 (x : A × B).1 = 0
    exact congrArg Prod.fst ((hf x).symm.trans (show f x = 0 from x.2))
  have h2 : ∀ x : f.ker, (x : A × B).2 ∈ f2.ker := fun x => by
    show f2 (x : A × B).2 = 0
    exact congrArg Prod.snd ((hf x).symm.trans (show f x = 0 from x.2))
  let aux_sym_11010 : f.ker →+ f1.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.fst A B).comp f.ker.subtype) f1.ker h1
  let aux_sym_7854 : f.ker →+ f2.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.snd A B).comp f.ker.subtype) f2.ker h2
  refine aux_nonempty_lem_56 f.ker g.range
    (((QuotientAddGroup.mk' _).comp aux_sym_11010).prod ((QuotientAddGroup.mk' _).comp aux_sym_7854)) ?_ ?_
  · rintro ⟨aux_sym_1323, aux_sym_1492⟩
    induction aux_sym_1323 using QuotientAddGroup.induction_on with
    | H aux_sym_2778 =>
      induction aux_sym_1492 using QuotientAddGroup.induction_on with
      | H y2 =>
        have hy : ((aux_sym_2778 : A), (y2 : B)) ∈ f.ker := by
          show f ((aux_sym_2778 : A), (y2 : B)) = 0
          rw [hf]
          exact Prod.ext (show f1 aux_sym_2778 = 0 from aux_sym_2778.2) (show f2 y2 = 0 from y2.2)
        exact ⟨⟨_, hy⟩, rfl⟩
  · intro x
    change ((QuotientAddGroup.mk (aux_sym_11010 x) : f1.ker ⧸ g1.range.addSubgroupOf f1.ker),
      (QuotientAddGroup.mk (aux_sym_7854 x) : f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) = 0 ↔ _
    rw [Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    change ((∃ a, g1 a = (x : A × B).1) ∧ ∃ b, g2 b = (x : A × B).2) ↔
      ∃ c, g c = (x : A × B)
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨(a, b), by rw [hg]; exact Prod.ext ha hb⟩
    · rintro ⟨⟨a, b⟩, h⟩
      rw [hg] at h
      exact ⟨⟨a, congrArg Prod.fst h⟩, ⟨b, congrArg Prod.snd h⟩⟩

theorem aux_nonempty_lem_54 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (h_step_47585 : AddMonoid.End B)
    (σ : AddMonoid.End (A × B)) (hσ : ∀ x, σ x = (σA x.1, h_step_47585 x.2)) (n : ℕ) :
    Nonempty (auxDef_6 σ n ≃+ auxDef_6 σA n × auxDef_6 h_step_47585 n) ∧ Nonempty (auxDef_12638 σ n ≃+ auxDef_12638 σA n × auxDef_12638 h_step_47585 n) := by
  have h1 : ∀ x, (AddMonoidHom.fst A B) (σ x) = σA ((AddMonoidHom.fst A B) x) :=
    fun x => congrArg Prod.fst (hσ x)
  have h2 : ∀ x, (AddMonoidHom.snd A B) (σ x) = h_step_47585 ((AddMonoidHom.snd A B) x) :=
    fun x => congrArg Prod.snd (hσ x)
  have hN : ∀ x, finsetSumDef_149 σ n x = (finsetSumDef_149 σA n x.1, finsetSumDef_149 h_step_47585 n x.2) := fun x =>
    Prod.ext (aux_eq_lem_6304 σ σA (AddMonoidHom.fst A B) h1 n x)
      (aux_eq_lem_6304 σ h_step_47585 (AddMonoidHom.snd A B) h2 n x)
  have hS : ∀ x, (1 - σ) x = ((1 - σA) x.1, (1 - h_step_47585) x.2) := fun x =>
    Prod.ext (aux_eq_lem_9427 σ σA (AddMonoidHom.fst A B) h1 x)
      (aux_eq_lem_9427 σ h_step_47585 (AddMonoidHom.snd A B) h2 x)
  exact ⟨aux_nonempty_lem_104 (1 - σA) (finsetSumDef_149 σA n) (1 - h_step_47585) (finsetSumDef_149 h_step_47585 n) (1 - σ) (finsetSumDef_149 σ n) hS hN,
    aux_nonempty_lem_104 (finsetSumDef_149 σA n) (1 - σA) (finsetSumDef_149 h_step_47585 n) (1 - h_step_47585) (finsetSumDef_149 σ n) (1 - σ) hN hS⟩

theorem aux_nonempty_lem_8 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (h_step_47585 : AddMonoid.End B)
    (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = h_step_47585 (e a)) :
    Nonempty (auxDef_6 σA n ≃+ auxDef_6 h_step_47585 n) ∧ Nonempty (auxDef_12638 σA n ≃+ auxDef_12638 h_step_47585 n) := by
  have hN : ∀ a, e (finsetSumDef_149 σA n a) = finsetSumDef_149 h_step_47585 n (e a) :=
    aux_eq_lem_6304 σA h_step_47585 e.toAddMonoidHom he n
  have hS : ∀ a, e ((1 - σA) a) = (1 - h_step_47585) (e a) :=
    aux_eq_lem_9427 σA h_step_47585 e.toAddMonoidHom he
  exact ⟨aux_lem_29761 (1 - σA) (finsetSumDef_149 σA n) (1 - h_step_47585) (finsetSumDef_149 h_step_47585 n) e hS hN,
    aux_lem_29761 (finsetSumDef_149 σA n) (1 - σA) (finsetSumDef_149 h_step_47585 n) (1 - h_step_47585) e hN hS⟩

end AuxNs3193

end AuxNs3766

end AuxNs288
