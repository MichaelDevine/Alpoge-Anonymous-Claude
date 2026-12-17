module

public import Proofs.Topology.TendstoNhdsFilterEq2
public import Proofs.General.AuxModule28
public import Proofs.Finset.FinsetIff

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace aux_sym_4249
set_option warn.classDefReducibility false

def aux_sym_247.aux_sym_30 (n : aux_sym_247) (j : ℕ) : auxDef_9505 := Nat.pair (Nat.pair n.1 n.2) j
def aux_sym_247.aux_decl_193 (k : ℕ) (ω : auxDef_77 auxDef_9505) (n : aux_sym_247) : ℕ :=
  ∑ j ∈ Finset.range k, (ω (n.aux_sym_30 j) : ℕ) * 2 ^ (k - 1 - j)

namespace AuxNs1997
def auxDef_10910 (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

theorem aux_eq_lem_731 (k : ℕ) (ω : auxDef_77 auxDef_9505) (n : aux_sym_247) :
    aux_sym_247.aux_decl_193 k ω n = auxDef_10910 k fun j => ω (n.aux_sym_30 j) := by
  rw [aux_sym_247.aux_decl_193, auxDef_10910, Equiv.trans_apply, finFunctionFinEquiv_apply, ← Finset.sum_range_reflect,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e₁ : k - 1 - (k - 1 - j) = j := by omega
  have e₂ : k - 1 - j = j.rev := by rw [Fin.val_rev]; omega
  rw [e₁, e₂]
  rfl

theorem aux_lt_lem_786 (k : ℕ) (ω : auxDef_77 auxDef_9505) (n : aux_sym_247) : aux_sym_247.aux_decl_193 k ω n < 2 ^ k := by
  rw [aux_eq_lem_731]; exact Fin.is_lt _
end AuxNs1997

theorem aux_sym_247.aux_lt_lem_711 (k : ℕ) (ω : auxDef_77 auxDef_9505) (n : aux_sym_247) :
    AuxClass.size n * aux_sym_247.aux_decl_193 k ω n / 2 ^ k < AuxClass.size n :=
  Nat.div_lt_of_lt_mul (by
    rw [mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_left (AuxNs1997.aux_lt_lem_786 k ω n) (Nat.pos_of_ne_zero (NeZero.ne _)))
def aux_sym_247.approx (k : ℕ) (ω : auxDef_77 auxDef_9505) : auxDef_77 aux_sym_247 := fun n => ⟨_, aux_sym_247.aux_lt_lem_711 k ω n⟩
def aux_sym_247.aux_decl_424 (k : ℕ) (I : Finset aux_sym_247) : Finset auxDef_9505 := I.biUnion fun n => (Finset.range k).image n.aux_sym_30
def aux_sym_1917.pull (k : ℕ) (x : aux_sym_1917 aux_sym_247) : aux_sym_1917 auxDef_9505 :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (aux_sym_247.approx k) (x t)

namespace AuxNs1997
open aux_sym_10343
variable {I I' : Finset aux_sym_247} {J : Finset auxDef_9505} {k k' : ℕ}

theorem aux_eq_lem_12219 {n n' : aux_sym_247} {j j' : ℕ} (h : n.aux_sym_30 j = n'.aux_sym_30 j') : n = n' ∧ j = j' := by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h₃, h₄⟩ := Nat.pair_eq_pair.1 h₁
  exact ⟨Prod.ext h₃ h₄, h₂⟩

theorem aux_iff_lem_887 {b : auxDef_9505} : b ∈ aux_sym_247.aux_decl_424 k I ↔ ∃ n ∈ I, ∃ j < k, n.aux_sym_30 j = b := by
  simp [aux_sym_247.aux_decl_424]

theorem aux_subset_lem_156 (hk : k ≤ k') (hI : I ⊆ I') : aux_sym_247.aux_decl_424 k I ⊆ aux_sym_247.aux_decl_424 k' I' := fun _ hb =>
  let ⟨n, hn, j, hj, e⟩ := aux_iff_lem_887.1 hb
  aux_iff_lem_887.2 ⟨n, hI hn, j, hj.trans_le hk, e⟩

theorem comap_le_lem_2 (aux_sym_5952 : aux_sym_247.aux_decl_424 k I ⊆ J) : aux_sym_3124 J ≤ Setoid.comap (aux_sym_247.approx k) (aux_sym_3124 I) := by
  intro ω ω' e
  refine AuxNs2836.aux_iff_lem_2007.2 fun n hn => Fin.ext ?_
  have : aux_sym_247.aux_decl_193 k ω n = aux_sym_247.aux_decl_193 k ω' n := Finset.sum_congr rfl fun j hj => by
    rw [AuxNs2836.aux_iff_lem_2007.1 e _ (aux_sym_5952 (aux_iff_lem_887.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  simp only [aux_sym_247.approx, this]

def finsetDef_295 {N : Type} [AuxClass N] [DecidableEq N] (J : Finset N) (p : auxDef_77 N → Prop) : ℝ :=
  aux_sym_297 fun a : (n : J) → Fin (AuxClass.size (n : N)) => p (aux_sym_383 J a)

theorem prod_eq_lem_101 (aux_sym_5952 : aux_sym_247.aux_decl_424 k I ⊆ J) (p : aux_sym_247 → ℕ → Prop) :
    finsetDef_295 J (fun ω => ∀ n ∈ I, p n (aux_sym_247.aux_decl_193 k ω n)) = ∏ n ∈ I, aux_sym_297 fun d : Fin (2 ^ k) => p n d := by
  have mem : ∀ (n : I) (j : Fin k), (n : aux_sym_247).aux_sym_30 j ∈ J := fun n j => aux_sym_5952 (aux_iff_lem_887.2 ⟨n, n.2, j, j.2, rfl⟩)
  let e : I × Fin k → J := fun q => ⟨_, mem q.1 q.2⟩
  have inj : Function.Injective e := fun q q' h =>
    have := aux_eq_lem_12219 (congrArg Subtype.val h)
    Prod.ext (Subtype.ext this.1) (Fin.ext this.2)
  let f : (J → Fin 2) →+ (I → Fin k → Fin 2) := ⟨⟨fun a n j => a (e (n, j)), rfl⟩, fun _ _ => rfl⟩
  have surj : Function.Surjective f := fun u =>
    ⟨Function.extend e (fun q => u q.1 q.2) 0, funext₂ fun n j => inj.extend_apply (fun q => u q.1 q.2) 0 (n, j)⟩
  rw [← Finset.prod_coe_sort I]
  simp only [fun n : I => (aux_eq_lem_11091 (auxDef_10910 k) fun d => p n d).symm]
  rw [← prod_eq_lem_3, ← aux_eq_lem_6506 f surj]
  refine aux_eq_lem_4678 fun a => ?_
  refine Subtype.forall'.trans (forall_congr' fun n => ?_)
  rw [aux_eq_lem_731]
  have : (fun j : Fin k => aux_sym_383 J a ((n : aux_sym_247).aux_sym_30 j)) = f a n := funext fun j => dite_eq_left (mem n j)
  rw [this]

theorem aux_eq_lem_15485 {q m c : ℕ} (hm : 0 < m) (hc : c < q) : aux_sym_297 (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le c).trans_lt hc
  have key : ∀ a d : ℕ, ⌈(a / q : ℝ) * m⌉₊ ≤ d ↔ a ≤ q * d / m := fun a d => by
    rw [Nat.ceil_le, Nat.le_div_iff_mul_le hm, div_mul_eq_mul_div, div_le_iff₀ hq, mul_comm q]
    norm_cast
  have le : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := Nat.ceil_mono (by gcongr; omega)
  have top : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m := (key _ _).2 (by rw [Nat.mul_div_cancel _ hm]; omega)
  rw [aux_lem_780, Fintype.card_fin, ← sub_div, ← Nat.cast_sub le, ← Nat.card_Ico]
  congr 2
  refine Finset.card_bij (fun d _ => (d : ℕ)) (fun d hd => ?_) (fun _ _ _ _ e => Fin.ext e) fun d hd => ?_
  · rw [Finset.mem_Ico, ← not_le, key, key, (Finset.mem_filter.1 hd).2]
    omega
  · have hd' := Finset.mem_Ico.1 hd
    refine ⟨⟨d, hd'.2.trans_le top⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← not_le, key, key] at hd'
    change q * d / m = c
    omega

theorem tendsto_nhds_eq_lem_6 {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => aux_sym_297 fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have pow : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have lim : ∀ a : ℕ, Tendsto (fun k : ℕ => (⌈(a / q : ℝ) * (2 ^ k : ℕ)⌉₊ : ℝ) / (2 ^ k : ℕ)) atTop
      (𝓝 (a / q)) := fun a => (tendsto_nat_ceil_mul_div_atTop (by positivity)).comp pow
  simp only [fun k => aux_eq_lem_15485 (Nat.two_pow_pos k) hc]
  convert (lim (c + 1)).sub (lim c) using 2
  push_cast
  ring

theorem tendsto_nhds_of_finset_lem_6 (I : Finset aux_sym_247) (h_step_36316 : auxDef_77 aux_sym_247) :
    Tendsto (fun k => finsetDef_295 (aux_sym_247.aux_decl_424 k I) fun ω => aux_sym_3124 I (aux_sym_247.approx k ω) h_step_36316) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (AuxClass.size (n : aux_sym_247))))) := by
  have : ∀ k, (finsetDef_295 (aux_sym_247.aux_decl_424 k I) fun ω => aux_sym_3124 I (aux_sym_247.approx k ω) h_step_36316) =
      ∏ n ∈ I, aux_sym_297 fun d : Fin (2 ^ k) => AuxClass.size n * d / 2 ^ k = h_step_36316 n := fun k => by
    rw [← prod_eq_lem_101 subset_rfl fun n d => AuxClass.size n * d / 2 ^ k = h_step_36316 n]
    exact aux_eq_lem_4678 fun a => AuxNs2836.aux_iff_lem_2007.trans (forall₂_congr fun n _ => Fin.ext_iff)
  simp only [this]
  convert tendsto_finsetProd I fun n _ => tendsto_nhds_eq_lem_6 (h_step_36316 n).2 using 2
  rw [← Finset.prod_coe_sort I]
  simp

theorem aux_eq_lem_9002 (k : ℕ) (ω : auxDef_77 auxDef_9505) (n : aux_sym_247) :
    aux_sym_247.aux_decl_193 (k + 1) ω n = 2 * aux_sym_247.aux_decl_193 k ω n + ω (n.aux_sym_30 k) := by
  rw [aux_sym_247.aux_decl_193, Finset.sum_range_succ, aux_sym_247.aux_decl_193, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have : k + 1 - 1 - j = k - 1 - j + 1 := by have := Finset.mem_range.1 hj; omega
    rw [this]
    ring
  · simp

theorem aux_le_lem_10619 (k i : ℕ) (ω : auxDef_77 auxDef_9505) (n : aux_sym_247) : aux_sym_247.aux_decl_193 k ω n * 2 ^ i ≤ aux_sym_247.aux_decl_193 (k + i) ω n ∧
    aux_sym_247.aux_decl_193 (k + i) ω n < (aux_sym_247.aux_decl_193 k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : (ω (n.aux_sym_30 (k + i)) : ℕ) < 2 := Fin.is_lt _
    rw [← add_assoc, aux_eq_lem_9002, pow_succ, ← mul_assoc, ← mul_assoc]
    omega

theorem finset_le_lem_15 {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := hf (Nat.le_succ m)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · exact (Finset.card_insert_le _ _).trans (by simp only [Nat.succ_eq_add_one] at this; omega)
    · exact ih.trans this

theorem aux_le_lem_8667 (hk : k ≤ k') {n : aux_sym_247} (aux_sym_5952 : aux_sym_247.aux_decl_424 k {n} ⊆ J) :
    finsetDef_295 J (fun ω => aux_sym_247.approx k ω n ≠ aux_sym_247.approx k' ω n) ≤ AuxClass.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  set f : ℕ → ℕ := fun d => AuxClass.size n * d / 2 ^ k with hf
  have mono : Monotone f := fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have scale : ∀ d, f d = AuxClass.size n * (d * 2 ^ i) / 2 ^ (k + i) := fun d => by
    rw [pow_add, ← mul_assoc, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos i)]
  calc finsetDef_295 J (fun ω => aux_sym_247.approx k ω n ≠ aux_sym_247.approx (k + i) ω n)
      ≤ finsetDef_295 J fun ω => ∀ n' ∈ ({n} : Finset aux_sym_247), f (aux_sym_247.aux_decl_193 k ω n') ≠ f (aux_sym_247.aux_decl_193 k ω n' + 1) := by
        refine aux_le_lem_3747 fun a ne n' hn' e => ne (Fin.ext ?_)
        obtain rfl := Finset.mem_singleton.1 hn'
        obtain ⟨h₁, h₂⟩ := aux_le_lem_10619 k i (aux_sym_383 J a) n'
        refine le_antisymm ((scale _).trans_le ?_) (le_trans ?_ ((scale _).symm.trans e.symm).le)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₁)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₂.le)
    _ = aux_sym_297 fun d : Fin (2 ^ k) => f d ≠ f (d + 1) := by
        rw [prod_eq_lem_101 aux_sym_5952 fun _ d => f d ≠ f (d + 1), Finset.prod_singleton]
    _ ≤ AuxClass.size n / 2 ^ k := by
        have := finset_le_lem_15 mono (2 ^ k)
        rw [show f (2 ^ k) = AuxClass.size n from Nat.mul_div_cancel _ (Nat.two_pow_pos k),
          Finset.card_filter, Finset.sum_range, ← Finset.card_filter] at this
        rw [aux_lem_780, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        gcongr

theorem sum_le_lem_112 (hk : k ≤ k') (aux_sym_5952 : aux_sym_247.aux_decl_424 k I ⊆ J) :
    finsetDef_295 J (fun ω => ¬ aux_sym_3124 I (aux_sym_247.approx k ω) (aux_sym_247.approx k' ω)) ≤ (∑ n ∈ I, AuxClass.size n : ℝ) / 2 ^ k := by
  rw [Finset.sum_div]
  refine le_trans (aux_le_lem_3747 fun a h => ?_) ((sum_le_lem_240 I fun n a =>
    aux_sym_247.approx k (aux_sym_383 J a) n ≠ aux_sym_247.approx k' (aux_sym_383 J a) n).trans (Finset.sum_le_sum fun n hn =>
      aux_le_lem_8667 hk ((aux_subset_lem_156 le_rfl (Finset.singleton_subset_iff.2 hn)).trans aux_sym_5952)))
  simpa [AuxNs2836.aux_iff_lem_2007] using h

end AuxNs1997
end aux_sym_4249
