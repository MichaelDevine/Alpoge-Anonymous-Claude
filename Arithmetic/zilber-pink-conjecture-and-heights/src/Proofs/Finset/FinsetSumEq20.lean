import Mathlib
import Proofs.Finset.FinsetCardSum87

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs3193

variable {A : Type*} [AddCommGroup A]

private theorem aux_eq_lem_757 {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f * g) x = f (g x) := rfl

private theorem aux_eq_lem_8956 {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f - g) x = f x - g x := rfl

private theorem sum_eq_of_finset_lem_82 {M : Type*} [AddCommGroup M] {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoid.End M) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  AddMonoidHom.finsetSum_apply f s x

private theorem aux_lem_30880 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (f : Fin d → B) (i : Fin d) :
    auxDef_8001 τ d f i = if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩) := rfl

private theorem aux_lt_lem_910 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    ∀ (r : ℕ) (g : Fin d → B) (i : Fin d) (h : i.val + r < d),
      ((auxDef_8001 τ d) ^ r) g i = g ⟨i.val + r, h⟩ := by
  intro r
  induction r with
  | zero =>
    intro g i h
    rw [pow_zero, AddMonoid.End.one_apply]
    rfl
  | succ r ih =>
    intro g i h
    rw [pow_succ, aux_eq_lem_757, ih _ i (by omega), aux_lem_30880,
      dif_pos (by (try simp only [Fin.val_mk]); omega)]
    exact congrArg g (Fin.ext (by (try simp only [Fin.val_mk]); omega))

private theorem aux_eq_lem_10822 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (f : M)
    (hf : σ f = f) : ∀ j : ℕ, (σ ^ j) f = f := by
  intro j
  induction j with
  | zero => rw [pow_zero, AddMonoid.End.one_apply]
  | succ j ih => rw [pow_succ, aux_eq_lem_757, hf, ih]

private theorem aux_eq_lem_14555 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (g : Fin d → B) (i : Fin d) : ((auxDef_8001 τ d) ^ d) g i = τ (g i) := by
  have hi := i.isLt
  rw [show (auxDef_8001 τ d) ^ d = auxDef_8001 τ d ^ (d - 1 - i.val) * auxDef_8001 τ d * auxDef_8001 τ d ^ i.val by
    rw [← pow_succ, ← pow_add]; congr 1; omega]
  rw [aux_eq_lem_757, aux_eq_lem_757, aux_lt_lem_910 τ d _ _ i (by omega), aux_lem_30880,
    dif_neg (by (try simp only [Fin.val_mk]); omega),
    aux_lt_lem_910 τ d _ g ⟨0, by omega⟩ (by (try simp only [Fin.val_mk]); omega)]
  exact congrArg (fun x => τ (g x)) (Fin.ext (by simp))

private theorem aux_eq_lem_2739 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (hd : 0 < d) (f : Fin d → B) (hf : auxDef_8001 τ d f = f) :
    (∀ i, f i = f ⟨0, hd⟩) ∧ τ (f ⟨0, hd⟩) = f ⟨0, hd⟩ := by
  have hp := aux_eq_lem_10822 (auxDef_8001 τ d) f hf
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := aux_lt_lem_910 τ d i.val f ⟨0, hd⟩ (by simp)
    rw [hp] at h1
    rw [h1]
    exact congrArg f (Fin.ext (by simp))
  · have h2 := aux_eq_lem_14555 τ d f ⟨0, hd⟩
    rw [hp] at h2
    exact h2.symm

private theorem aux_eq_lem_15201 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    ∀ (q : ℕ) (g : Fin d → B) (i : Fin d),
      (((auxDef_8001 τ d) ^ d) ^ q) g i = (τ ^ q) (g i) := by
  intro q
  induction q with
  | zero =>
    intro g i
    rw [pow_zero, pow_zero]
    rfl
  | succ q ih =>
    intro g i
    rw [pow_succ, pow_succ, aux_eq_lem_757, aux_eq_lem_757, ih, aux_eq_lem_14555]

private theorem aux_eq_lem_3510 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hτ : τ ^ e = 1) : auxDef_8001 τ d ^ (d * e) = 1 := by
  refine DFunLike.ext _ _ fun f => funext fun i => ?_
  rw [pow_mul, aux_eq_lem_15201, hτ]
  rfl

private theorem finset_sum_mem_lem_37 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (d : ℕ) :
    ∀ e : ℕ, finsetSumDef_149 σ (d * e) =
      (∑ q ∈ Finset.range e, (σ ^ d) ^ q) * ∑ r ∈ Finset.range d, σ ^ r := by
  intro e
  induction e with
  | zero => simp [finsetSumDef_149]
  | succ e ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih]
    unfold finsetSumDef_149
    rw [show d * (e + 1) = d * e + d by ring, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add, pow_mul]

private theorem aux_eq_lem_4015 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (n : ℕ)
    (h : σ ^ n = 1) (f : M) : σ (finsetSumDef_149 σ n f) = finsetSumDef_149 σ n f := by
  have h1 := mul_geom_sum σ n
  rw [h, sub_self] at h1
  have h2 : ((σ - 1) * finsetSumDef_149 σ n) f = 0 := by
    rw [finsetSumDef_149, h1]
    rfl
  rw [aux_eq_lem_757, aux_eq_lem_8956, AddMonoid.End.one_apply, sub_eq_zero] at h2
  exact h2

private theorem sum_eq_lem_861 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) (f : Fin d → B) :
    finsetSumDef_149 (auxDef_8001 τ d) (d * e) f = fun _ => finsetSumDef_149 τ e (∑ j, f j) := by
  have hfix := (aux_eq_lem_2739 τ d hd _ (aux_eq_lem_4015 _ _ (aux_eq_lem_3510 τ d e hτ) f)).1
  funext i
  rw [hfix i, finset_sum_mem_lem_37]
  simp only [finsetSumDef_149, aux_eq_lem_757, sum_eq_of_finset_lem_82, Finset.sum_apply, aux_eq_lem_15201]
  refine Finset.sum_congr rfl fun q _ => congrArg (fun x => (τ ^ q) x) ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aux_lt_lem_910 τ d j.val f ⟨0, hd⟩ (by simp)]
  exact congrArg f (Fin.ext (by simp))

private theorem aux_iff_lem_285 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ σ.ker ↔ σ x = 0 := AddMonoidHom.mem_ker

private theorem aux_iff_lem_770 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ σ.range ↔ ∃ y, σ y = x := AddMonoidHom.mem_range

private theorem aux_iff_lem_1171 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ (1 - σ).ker ↔ σ x = x := by
  rw [aux_iff_lem_285, aux_eq_lem_8956, AddMonoid.End.one_apply, sub_eq_zero, eq_comm]

private theorem aux_iff_lem_719 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) (b : B) :
    (fun _ => b) ∈ (finsetSumDef_149 (auxDef_8001 τ d) (d * e)).range ↔ b ∈ (finsetSumDef_149 τ e).range := by
  rw [aux_iff_lem_770, aux_iff_lem_770]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨∑ j, f j, ?_⟩
    have h := congrFun ((sum_eq_lem_861 τ d e hd hτ f).symm.trans hf) ⟨0, hd⟩
    exact h
  · rintro ⟨c, hc⟩
    refine ⟨Pi.single ⟨0, hd⟩ c, ?_⟩
    rw [sum_eq_lem_861 τ d e hd hτ]
    funext i
    simp [hc]

private noncomputable def auxDef_373 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (hd : 0 < d) : (1 - auxDef_8001 τ d).ker ≃+ (1 - τ).ker where
  toFun f := ⟨f.1 ⟨0, hd⟩, (aux_iff_lem_1171 τ _).2
    (aux_eq_lem_2739 τ d hd f.1 ((aux_iff_lem_1171 _ _).1 f.2)).2⟩
  invFun b := ⟨fun _ => b.1, (aux_iff_lem_1171 _ _).2 (by
    funext i
    rw [aux_lem_30880]
    split_ifs
    · rfl
    · exact (aux_iff_lem_1171 τ b.1).1 b.2)⟩
  left_inv f := Subtype.ext (funext fun i =>
    ((aux_eq_lem_2739 τ d hd f.1 ((aux_iff_lem_1171 _ _).1 f.2)).1 i).symm)
  right_inv b := rfl
  map_add' f g := rfl

private theorem sum_lem_243 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (g : Fin (m + 1) → B) :
    ∑ j, auxDef_8001 τ (m + 1) g j = ∑ j, g j - g 0 + τ (g 0) := by
  have h1 : ∀ i : Fin m, auxDef_8001 τ (m + 1) g i.castSucc = g i.succ := by
    intro i
    have hi := i.isLt
    rw [aux_lem_30880, dif_pos (by simp only [Fin.val_castSucc]; omega)]
    exact congrArg g (Fin.ext (by simp))
  have h2 : auxDef_8001 τ (m + 1) g (Fin.last m) = τ (g 0) := by
    rw [aux_lem_30880, dif_neg (by simp)]
    exact congrArg (fun x => τ (g x)) (Fin.ext (by simp))
  rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ => h1 i), h2, Fin.sum_univ_succ g]
  abel

private theorem sum_eq_lem_413 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (g : Fin (m + 1) → B) :
    ∑ j, ((1 - auxDef_8001 τ (m + 1)) g) j = (1 - τ) (g 0) := by
  simp only [aux_eq_lem_8956, AddMonoid.End.one_apply, Pi.sub_apply, Finset.sum_sub_distrib,
    sum_lem_243]
  abel

private theorem aux_sym_749 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (f : Fin (m + 1) → B) (hf : ∑ j, f j = 0) : ∃ g, (1 - auxDef_8001 τ (m + 1)) g = f := by
  let F : ℕ → B := fun k => if h : k < m + 1 then f ⟨k, h⟩ else 0
  refine ⟨fun i => -∑ k ∈ Finset.range i.val, F k, ?_⟩
  funext i
  rw [aux_eq_lem_8956, AddMonoid.End.one_apply, Pi.sub_apply, aux_lem_30880]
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
    have h_step_6425 : F m = f i := by
      show (if h : m < m + 1 then f ⟨m, h⟩ else 0) = f i
      rw [dif_pos (Nat.lt_succ_self m)]
      exact congrArg f (Fin.ext hi.symm)
    rw [hi, ← h_step_6425, neg_eq_iff_add_eq_zero]
    exact hsum

private theorem sum_iff_lem_19 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (f : Fin (m + 1) → B) :
    f ∈ (1 - auxDef_8001 τ (m + 1)).range ↔ ∑ j, f j ∈ (1 - τ).range := by
  rw [aux_iff_lem_770, aux_iff_lem_770]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g 0, (sum_eq_lem_413 τ m g).symm⟩
  · rintro ⟨b, hb⟩
    have hs0 : ∑ j, (f - (1 - auxDef_8001 τ (m + 1)) (Pi.single 0 b)) j = 0 := by
      simp only [Pi.sub_apply]
      rw [Finset.sum_sub_distrib, sum_eq_lem_413, ← hb, Pi.single_eq_same, sub_self]
    obtain ⟨g, hg⟩ := aux_sym_749 τ m _ hs0
    refine ⟨g + Pi.single 0 b, ?_⟩
    rw [map_add, hg, sub_add_cancel]

private def finsetSumDef_114 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m e : ℕ)
    (hτ : τ ^ e = 1) :
    (finsetSumDef_149 (auxDef_8001 τ (m + 1)) ((m + 1) * e)).ker →+ (finsetSumDef_149 τ e).ker where
  toFun f := ⟨∑ j, f.1 j, by
    have h := congrFun ((sum_eq_lem_861 τ (m + 1) e (Nat.succ_pos m) hτ f.1).symm.trans
      (AddMonoidHom.mem_ker.1 f.2)) 0
    exact AddMonoidHom.mem_ker.2 h⟩
  map_zero' := Subtype.ext (by simp)
  map_add' f g := Subtype.ext (by simp [Finset.sum_add_distrib])

theorem aux_eq_lem_13301 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) :
    (auxDef_8001 τ d) ^ (d * e) = 1 ∧ Nonempty (auxDef_6 (auxDef_8001 τ d) (d * e) ≃+ auxDef_6 τ e) ∧
      Nonempty (auxDef_12638 (auxDef_8001 τ d) (d * e) ≃+ auxDef_12638 τ e) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine ⟨aux_eq_lem_3510 τ (m + 1) e hτ, ⟨?_⟩, ⟨?_⟩⟩
  · refine QuotientAddGroup.congr
      ((finsetSumDef_149 (auxDef_8001 τ (m + 1)) ((m + 1) * e)).range.addSubgroupOf (1 - auxDef_8001 τ (m + 1)).ker)
      ((finsetSumDef_149 τ e).range.addSubgroupOf (1 - τ).ker) (auxDef_373 τ (m + 1) hd) ?_
    rw [AddSubgroup.map_equiv_eq_comap_symm]
    ext y
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    exact aux_iff_lem_719 τ (m + 1) e hd hτ y.1
  · let φ := (QuotientAddGroup.mk' ((1 - τ).range.addSubgroupOf (finsetSumDef_149 τ e).ker)).comp
      (finsetSumDef_114 τ m e hτ)
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hb := AddMonoidHom.mem_ker.1 b.2
      have hmem : (Pi.single 0 b.1 : Fin (m + 1) → B) ∈
          (finsetSumDef_149 (auxDef_8001 τ (m + 1)) ((m + 1) * e)).ker := by
        rw [aux_iff_lem_285, sum_eq_lem_861 τ (m + 1) e hd hτ]
        funext i
        simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true, Pi.zero_apply]
        exact hb
      refine ⟨⟨Pi.single 0 b.1, hmem⟩, ?_⟩
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
      congr 1
      exact Subtype.ext (by show ∑ j, (Pi.single 0 b.1 : Fin (m + 1) → B) j = b.1; simp)
    have aux_sym_5181 : (1 - auxDef_8001 τ (m + 1)).range.addSubgroupOf
        (finsetSumDef_149 (auxDef_8001 τ (m + 1)) ((m + 1) * e)).ker = φ.ker := by
      ext f
      rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact sum_iff_lem_19 τ m f.1
    exact (QuotientAddGroup.quotientAddEquivOfEq aux_sym_5181).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

end AuxNs3193

end AuxNs3766

end AuxNs288
