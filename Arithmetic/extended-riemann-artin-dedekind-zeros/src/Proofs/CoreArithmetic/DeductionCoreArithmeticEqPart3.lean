import Mathlib
import Proofs.CoreArithmetic.DeductionSum608

namespace Deduction

namespace ArtinGaloisNs1706

namespace CoreArithmeticNs1882

variable {A : Type*} [AddCommGroup A]

private theorem core_arithmetic_eq_lem_1022 {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f * g) x = f (g x) := rfl

private theorem core_arithmetic_eq_lem_13934 {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f - g) x = f x - g x := rfl

private theorem sum_mem_lem_982 {M : Type*} [AddCommGroup M] {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoid.End M) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  AddMonoidHom.finsetSum_apply f s x

private theorem coeff_eq_lem_938 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (f : Fin d → B) (i : Fin d) :
    coreArithmeticDef_1690 τ d f i = if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩) := rfl

private theorem core_arithmetic_lt_lem_626 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    ∀ (r : ℕ) (g : Fin d → B) (i : Fin d) (h : i.val + r < d),
      ((coreArithmeticDef_1690 τ d) ^ r) g i = g ⟨i.val + r, h⟩ := by
  intro r
  induction r with
  | zero =>
    intro g i h
    rw [pow_zero, AddMonoid.End.one_apply]
    rfl
  | succ r ih =>
    intro g i h
    rw [pow_succ, core_arithmetic_eq_lem_1022, ih _ i (by omega), coeff_eq_lem_938,
      dif_pos (by (try simp only [Fin.val_mk]); omega)]
    exact congrArg g (Fin.ext (by (try simp only [Fin.val_mk]); omega))

private theorem core_arithmetic_eq_lem_16758 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (f : M)
    (hf : σ f = f) : ∀ j : ℕ, (σ ^ j) f = f := by
  intro j
  induction j with
  | zero => rw [pow_zero, AddMonoid.End.one_apply]
  | succ j ih => rw [pow_succ, core_arithmetic_eq_lem_1022, hf, ih]

private theorem core_arithmetic_eq_lem_22584 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (g : Fin d → B) (i : Fin d) : ((coreArithmeticDef_1690 τ d) ^ d) g i = τ (g i) := by
  have hi := i.isLt
  rw [show (coreArithmeticDef_1690 τ d) ^ d = coreArithmeticDef_1690 τ d ^ (d - 1 - i.val) * coreArithmeticDef_1690 τ d * coreArithmeticDef_1690 τ d ^ i.val by
    rw [← pow_succ, ← pow_add]; congr 1; omega]
  rw [core_arithmetic_eq_lem_1022, core_arithmetic_eq_lem_1022, core_arithmetic_lt_lem_626 τ d _ _ i (by omega), coeff_eq_lem_938,
    dif_neg (by (try simp only [Fin.val_mk]); omega),
    core_arithmetic_lt_lem_626 τ d _ g ⟨0, by omega⟩ (by (try simp only [Fin.val_mk]); omega)]
  exact congrArg (fun x => τ (g x)) (Fin.ext (by simp))

private theorem core_arithmetic_eq_lem_4022 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (hd : 0 < d) (f : Fin d → B) (hf : coreArithmeticDef_1690 τ d f = f) :
    (∀ i, f i = f ⟨0, hd⟩) ∧ τ (f ⟨0, hd⟩) = f ⟨0, hd⟩ := by
  have hp := core_arithmetic_eq_lem_16758 (coreArithmeticDef_1690 τ d) f hf
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := core_arithmetic_lt_lem_626 τ d i.val f ⟨0, hd⟩ (by simp)
    rw [hp] at h1
    rw [h1]
    exact congrArg f (Fin.ext (by simp))
  · have h2 := core_arithmetic_eq_lem_22584 τ d f ⟨0, hd⟩
    rw [hp] at h2
    exact h2.symm

private theorem core_arithmetic_eq_lem_23538 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    ∀ (q : ℕ) (g : Fin d → B) (i : Fin d),
      (((coreArithmeticDef_1690 τ d) ^ d) ^ q) g i = (τ ^ q) (g i) := by
  intro q
  induction q with
  | zero =>
    intro g i
    rw [pow_zero, pow_zero]
    rfl
  | succ q ih =>
    intro g i
    rw [pow_succ, pow_succ, core_arithmetic_eq_lem_1022, core_arithmetic_eq_lem_1022, ih, core_arithmetic_eq_lem_22584]

private theorem core_arithmetic_eq_lem_5276 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hτ : τ ^ e = 1) : coreArithmeticDef_1690 τ d ^ (d * e) = 1 := by
  refine DFunLike.ext _ _ fun f => funext fun i => ?_
  rw [pow_mul, core_arithmetic_eq_lem_23538, hτ]
  rfl

private theorem sum_mem_lem_948 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (d : ℕ) :
    ∀ e : ℕ, sumDef_608 σ (d * e) =
      (∑ q ∈ Finset.range e, (σ ^ d) ^ q) * ∑ r ∈ Finset.range d, σ ^ r := by
  intro e
  induction e with
  | zero => simp [sumDef_608]
  | succ e ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih]
    unfold sumDef_608
    rw [show d * (e + 1) = d * e + d by ring, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add, pow_mul]

private theorem core_arithmetic_eq_lem_6106 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (n : ℕ)
    (h : σ ^ n = 1) (f : M) : σ (sumDef_608 σ n f) = sumDef_608 σ n f := by
  have h1 := mul_geom_sum σ n
  rw [h, sub_self] at h1
  have h2 : ((σ - 1) * sumDef_608 σ n) f = 0 := by
    rw [sumDef_608, h1]
    rfl
  rw [core_arithmetic_eq_lem_1022, core_arithmetic_eq_lem_13934, AddMonoid.End.one_apply, sub_eq_zero] at h2
  exact h2

private theorem sum_eq_lem_2418 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) (f : Fin d → B) :
    sumDef_608 (coreArithmeticDef_1690 τ d) (d * e) f = fun _ => sumDef_608 τ e (∑ j, f j) := by
  have hfix := (core_arithmetic_eq_lem_4022 τ d hd _ (core_arithmetic_eq_lem_6106 _ _ (core_arithmetic_eq_lem_5276 τ d e hτ) f)).1
  funext i
  rw [hfix i, sum_mem_lem_948]
  simp only [sumDef_608, core_arithmetic_eq_lem_1022, sum_mem_lem_982, Finset.sum_apply, core_arithmetic_eq_lem_23538]
  refine Finset.sum_congr rfl fun q _ => congrArg (fun x => (τ ^ q) x) ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [core_arithmetic_lt_lem_626 τ d j.val f ⟨0, hd⟩ (by simp)]
  exact congrArg f (Fin.ext (by simp))

private theorem core_arithmetic_iff_lem_166 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ σ.ker ↔ σ x = 0 := AddMonoidHom.mem_ker

private theorem core_arithmetic_iff_lem_412 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ σ.range ↔ ∃ y, σ y = x := AddMonoidHom.mem_range

private theorem core_arithmetic_iff_lem_600 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ (1 - σ).ker ↔ σ x = x := by
  rw [core_arithmetic_iff_lem_166, core_arithmetic_eq_lem_13934, AddMonoid.End.one_apply, sub_eq_zero, eq_comm]

private theorem core_arithmetic_iff_lem_396 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) (b : B) :
    (fun _ => b) ∈ (sumDef_608 (coreArithmeticDef_1690 τ d) (d * e)).range ↔ b ∈ (sumDef_608 τ e).range := by
  rw [core_arithmetic_iff_lem_412, core_arithmetic_iff_lem_412]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨∑ j, f j, ?_⟩
    have h := congrFun ((sum_eq_lem_2418 τ d e hd hτ f).symm.trans hf) ⟨0, hd⟩
    exact h
  · rintro ⟨c, hc⟩
    refine ⟨Pi.single ⟨0, hd⟩ c, ?_⟩
    rw [sum_eq_lem_2418 τ d e hd hτ]
    funext i
    simp [hc]

private noncomputable def coreArithmeticDef_122 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (hd : 0 < d) : (1 - coreArithmeticDef_1690 τ d).ker ≃+ (1 - τ).ker where
  toFun f := ⟨f.1 ⟨0, hd⟩, (core_arithmetic_iff_lem_600 τ _).2
    (core_arithmetic_eq_lem_4022 τ d hd f.1 ((core_arithmetic_iff_lem_600 _ _).1 f.2)).2⟩
  invFun b := ⟨fun _ => b.1, (core_arithmetic_iff_lem_600 _ _).2 (by
    funext i
    rw [coeff_eq_lem_938]
    split_ifs
    · rfl
    · exact (core_arithmetic_iff_lem_600 τ b.1).1 b.2)⟩
  left_inv f := Subtype.ext (funext fun i =>
    ((core_arithmetic_eq_lem_4022 τ d hd f.1 ((core_arithmetic_iff_lem_600 _ _).1 f.2)).1 i).symm)
  right_inv b := rfl
  map_add' f g := rfl

private theorem matrix_linear_prop_of_sum_lem_120 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (g : Fin (m + 1) → B) :
    ∑ j, coreArithmeticDef_1690 τ (m + 1) g j = ∑ j, g j - g 0 + τ (g 0) := by
  have h1 : ∀ i : Fin m, coreArithmeticDef_1690 τ (m + 1) g i.castSucc = g i.succ := by
    intro i
    have hi := i.isLt
    rw [coeff_eq_lem_938, dif_pos (by simp only [Fin.val_castSucc]; omega)]
    exact congrArg g (Fin.ext (by simp))
  have h2 : coreArithmeticDef_1690 τ (m + 1) g (Fin.last m) = τ (g 0) := by
    rw [coeff_eq_lem_938, dif_neg (by simp)]
    exact congrArg (fun x => τ (g x)) (Fin.ext (by simp))
  rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ => h1 i), h2, Fin.sum_univ_succ g]
  abel

private theorem sum_eq_lem_1188 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (g : Fin (m + 1) → B) :
    ∑ j, ((1 - coreArithmeticDef_1690 τ (m + 1)) g) j = (1 - τ) (g 0) := by
  simp only [core_arithmetic_eq_lem_13934, AddMonoid.End.one_apply, Pi.sub_apply, Finset.sum_sub_distrib,
    matrix_linear_prop_of_sum_lem_120]
  abel

private theorem matrix_linear_mem_lem_122 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (f : Fin (m + 1) → B) (hf : ∑ j, f j = 0) : ∃ g, (1 - coreArithmeticDef_1690 τ (m + 1)) g = f := by
  let F : ℕ → B := fun k => if h : k < m + 1 then f ⟨k, h⟩ else 0
  refine ⟨fun i => -∑ k ∈ Finset.range i.val, F k, ?_⟩
  funext i
  rw [core_arithmetic_eq_lem_13934, AddMonoid.End.one_apply, Pi.sub_apply, coeff_eq_lem_938]
  split_ifs with h
  · show -∑ k ∈ Finset.range i.val, F k - -∑ k ∈ Finset.range (i.val + 1), F k = f i
    rw [Finset.sum_range_succ]
    have hF : F i.val = f i := dif_pos i.isLt
    rw [hF]
    abel
  · have hi : i.val = m := by omega
    show -∑ k ∈ Finset.range i.val, F k - τ (-∑ k ∈ Finset.range 0, F k) = f i
    rw [Finset.sum_range_zero, neg_zero, map_zero, sub_zero]
    have hsum : ∑ k ∈ Finset.range (m + 1), F k = ∑ j, f j := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ => dif_pos j.isLt
    rw [hf, Finset.sum_range_succ] at hsum
    have h_eq_hyp_1120 : F m = f i := by
      show (if h : m < m + 1 then f ⟨m, h⟩ else 0) = f i
      rw [dif_pos (Nat.lt_succ_self m)]
      exact congrArg f (Fin.ext hi.symm)
    rw [hi, ← h_eq_hyp_1120, neg_eq_iff_add_eq_zero]
    exact hsum

private theorem sum_iff_lem_64 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (f : Fin (m + 1) → B) :
    f ∈ (1 - coreArithmeticDef_1690 τ (m + 1)).range ↔ ∑ j, f j ∈ (1 - τ).range := by
  rw [core_arithmetic_iff_lem_412, core_arithmetic_iff_lem_412]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g 0, (sum_eq_lem_1188 τ m g).symm⟩
  · rintro ⟨b, hb⟩
    have hs0 : ∑ j, (f - (1 - coreArithmeticDef_1690 τ (m + 1)) (Pi.single 0 b)) j = 0 := by
      simp only [Pi.sub_apply]
      rw [Finset.sum_sub_distrib, sum_eq_lem_1188, ← hb, Pi.single_eq_same, sub_self]
    obtain ⟨g, hg⟩ := matrix_linear_mem_lem_122 τ m _ hs0
    refine ⟨g + Pi.single 0 b, ?_⟩
    rw [map_add, hg, sub_add_cancel]

private def coreArithmeticDef_2162 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m e : ℕ)
    (hτ : τ ^ e = 1) :
    (sumDef_608 (coreArithmeticDef_1690 τ (m + 1)) ((m + 1) * e)).ker →+ (sumDef_608 τ e).ker where
  toFun f := ⟨∑ j, f.1 j, by
    have h := congrFun ((sum_eq_lem_2418 τ (m + 1) e (Nat.succ_pos m) hτ f.1).symm.trans
      (AddMonoidHom.mem_ker.1 f.2)) 0
    exact AddMonoidHom.mem_ker.2 h⟩
  map_zero' := Subtype.ext (by simp)
  map_add' f g := Subtype.ext (by simp [Finset.sum_add_distrib])

theorem core_arithmetic_eq_lem_20646 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) :
    (coreArithmeticDef_1690 τ d) ^ (d * e) = 1 ∧ Nonempty (CardStruct (coreArithmeticDef_1690 τ d) (d * e) ≃+ CardStruct τ e) ∧
      Nonempty (CoreArithmeticStruct458 (coreArithmeticDef_1690 τ d) (d * e) ≃+ CoreArithmeticStruct458 τ e) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine ⟨core_arithmetic_eq_lem_5276 τ (m + 1) e hτ, ⟨?_⟩, ⟨?_⟩⟩
  · refine QuotientAddGroup.congr
      ((sumDef_608 (coreArithmeticDef_1690 τ (m + 1)) ((m + 1) * e)).range.addSubgroupOf (1 - coreArithmeticDef_1690 τ (m + 1)).ker)
      ((sumDef_608 τ e).range.addSubgroupOf (1 - τ).ker) (coreArithmeticDef_122 τ (m + 1) hd) ?_
    rw [AddSubgroup.map_equiv_eq_comap_symm]
    ext y
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    exact core_arithmetic_iff_lem_396 τ (m + 1) e hd hτ y.1
  · let φ := (QuotientAddGroup.mk' ((1 - τ).range.addSubgroupOf (sumDef_608 τ e).ker)).comp
      (coreArithmeticDef_2162 τ m e hτ)
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hb := AddMonoidHom.mem_ker.1 b.2
      have hmem : (Pi.single 0 b.1 : Fin (m + 1) → B) ∈
          (sumDef_608 (coreArithmeticDef_1690 τ (m + 1)) ((m + 1) * e)).ker := by
        rw [core_arithmetic_iff_lem_166, sum_eq_lem_2418 τ (m + 1) e hd hτ]
        funext i
        simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true, Pi.zero_apply]
        exact hb
      refine ⟨⟨Pi.single 0 b.1, hmem⟩, ?_⟩
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
      congr 1
      exact Subtype.ext (by show ∑ j, (Pi.single 0 b.1 : Fin (m + 1) → B) j = b.1; simp)
    have det_exists_lem_30 : (1 - coreArithmeticDef_1690 τ (m + 1)).range.addSubgroupOf
        (sumDef_608 (coreArithmeticDef_1690 τ (m + 1)) ((m + 1) * e)).ker = φ.ker := by
      ext f
      rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact sum_iff_lem_64 τ m f.1
    exact (QuotientAddGroup.quotientAddEquivOfEq det_exists_lem_30).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

end CoreArithmeticNs1882

end ArtinGaloisNs1706

end Deduction
