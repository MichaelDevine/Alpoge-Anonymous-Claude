module
public import Proofs.Topology.TendstoNhdsFilterEq9
public import Proofs.General.AuxModule28
public import Proofs.Finset.FinsetIff3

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
  rw [aux_sym_247.aux_decl_193, Finset.sum_range fun j => (ω (n.aux_sym_30 j) : ℕ) * 2 ^ (k - 1 - j), auxDef_10910,
      Equiv.trans_apply,
    finFunctionFinEquiv_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  show _ = (ω (n.aux_sym_30 (Fin.rev (Fin.rev j) : ℕ)) : ℕ) * 2 ^ (Fin.rev j : ℕ)
  rw [Fin.rev_rev, Fin.val_rev]
  congr 2
  omega

theorem aux_lt_lem_786 (k : ℕ) (ω : auxDef_77 auxDef_9505) (n : aux_sym_247) : aux_sym_247.aux_decl_193 k ω n < 2 ^ k :=
  aux_eq_lem_731 k ω n ▸ Fin.isLt _
end AuxNs1997

theorem aux_sym_247.aux_lt_lem_711 (k : ℕ) (ω : auxDef_77 auxDef_9505) (n : aux_sym_247) :
    AuxClass.size n * aux_sym_247.aux_decl_193 k ω n / 2 ^ k < AuxClass.size n := by
  have h2 := AuxClass.two_le n
  have hd := AuxNs1997.aux_lt_lem_786 k ω n
  exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by nlinarith)

def aux_sym_247.approx (k : ℕ) (ω : auxDef_77 auxDef_9505) : auxDef_77 aux_sym_247 := fun n => ⟨_, aux_sym_247.aux_lt_lem_711 k ω n⟩
def aux_sym_247.aux_decl_424 (k : ℕ) (I : Finset aux_sym_247) : Finset auxDef_9505 := I.biUnion fun n =>
    (Finset.range k).image n.aux_sym_30
def aux_sym_1917.pull (k : ℕ) (x : aux_sym_1917 aux_sym_247) : aux_sym_1917 auxDef_9505 :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (aux_sym_247.approx k) (x t)

namespace AuxNs1997
open aux_sym_10343
variable {I I' : Finset aux_sym_247} {J : Finset auxDef_9505} {k k' : ℕ}

theorem aux_eq_lem_12219 {n n' : aux_sym_247} {j j' : ℕ} (h : n.aux_sym_30 j = n'.aux_sym_30 j') : n = n' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.1 h1
  exact ⟨Prod.ext h3 h4, h2⟩

theorem aux_iff_lem_887 {b : auxDef_9505} : b ∈ aux_sym_247.aux_decl_424 k I ↔ ∃ n ∈ I, ∃ j < k, n.aux_sym_30 j = b := by
  simp only [aux_sym_247.aux_decl_424, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]

theorem aux_subset_lem_156 (hk : k ≤ k') (hI : I ⊆ I') : aux_sym_247.aux_decl_424 k I ⊆ aux_sym_247.aux_decl_424 k' I' := by
  intro b hb
  obtain ⟨n, hn, j, hj, rfl⟩ := aux_iff_lem_887.1 hb
  exact aux_iff_lem_887.2 ⟨n, hI hn, j, hj.trans_le hk, rfl⟩

theorem comap_le_lem_2 (aux_sym_5952 : aux_sym_247.aux_decl_424 k I ⊆ J) : aux_sym_3124 J ≤
    Setoid.comap (aux_sym_247.approx k) (aux_sym_3124 I) := by
  intro ω ω' h
  rw [Setoid.comap_rel, AuxNs2836.aux_iff_lem_2007]
  intro n hn
  have hd : aux_sym_247.aux_decl_193 k ω n = aux_sym_247.aux_decl_193 k ω' n :=
    Finset.sum_congr rfl fun j hj => by
      rw [AuxNs2836.aux_iff_lem_2007.1 h _ (aux_sym_5952 (aux_iff_lem_887.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  exact Fin.ext (by simp only [aux_sym_247.approx, hd])

def finsetDef_295 {N : Type} [AuxClass N] [DecidableEq N] (J : Finset N) (p : auxDef_77 N → Prop) : ℝ :=
  aux_sym_297 fun a : (n : J) → Fin (AuxClass.size (n : N)) => p (aux_sym_383 J a)

private def aux_decl_658 (aux_sym_5952 : aux_sym_247.aux_decl_424 k I ⊆ J) : (J → Fin 2) →+ (I → Fin k → Fin 2) where
  toFun a i j := a ⟨i.1.aux_sym_30 j, aux_sym_5952 (aux_iff_lem_887.2 ⟨i.1, i.2, j, j.2, rfl⟩)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem aux_surjective_lem_45 (aux_sym_5952 : aux_sym_247.aux_decl_424 k I ⊆ J) : Function.Surjective (aux_decl_658 aux_sym_5952) := by
  intro c
  have hinj : Function.Injective fun p : I × Fin k =>
      (⟨p.1.1.aux_sym_30 p.2, aux_sym_5952 (aux_iff_lem_887.2 ⟨p.1.1, p.1.2, p.2, p.2.2, rfl⟩)⟩ : J) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨h1, h2⟩ := aux_eq_lem_12219 (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext h1) (Fin.ext h2)
  obtain ⟨a, ha⟩ := hinj.surjective_comp_right fun p => c p.1 p.2
  exact ⟨a, funext fun i => funext fun j => congrFun ha (i, j)⟩

private theorem aux_eq_lem_12477 (aux_sym_5952 : aux_sym_247.aux_decl_424 k I ⊆ J) (a : J → Fin 2) (i : I) :
    aux_sym_247.aux_decl_193 k (aux_sym_383 J a) i = auxDef_10910 k (aux_decl_658 aux_sym_5952 a i) := by
  rw [aux_eq_lem_731]
  congr 2
  funext j
  have hb : (i : aux_sym_247).aux_sym_30 j ∈ J := aux_sym_5952 (aux_iff_lem_887.2 ⟨i.1, i.2, j, j.2, rfl⟩)
  simp [aux_sym_383, aux_decl_658, hb]

private theorem aux_eq_lem_7519 (m : ℕ) (g : ℕ → Prop) [DecidablePred g] :
    #(univ.filter fun d : Fin m => g d) = #((range m).filter g) := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, filter_map, card_map]
  rfl

theorem prod_eq_lem_101 (aux_sym_5952 : aux_sym_247.aux_decl_424 k I ⊆ J) (p : aux_sym_247 → ℕ → Prop) :
    finsetDef_295 J (fun ω => ∀ n ∈ I, p n (aux_sym_247.aux_decl_193 k ω n)) = ∏ n ∈ I, aux_sym_297 fun d : Fin (2 ^ k) =>
        p n d := by
  show aux_sym_297 (fun a : J → Fin 2 => ∀ n ∈ I, p n (aux_sym_247.aux_decl_193 k (aux_sym_383 J a) n)) = _
  have key : ∀ a : J → Fin 2, (∀ n ∈ I, p n (aux_sym_247.aux_decl_193 k (aux_sym_383 J a) n)) ↔
      ∀ i : I, p i (auxDef_10910 k (aux_decl_658 aux_sym_5952 a i)) := fun a =>
    ⟨fun h i => aux_eq_lem_12477 aux_sym_5952 a i ▸ h i i.2, fun h n hn =>
        aux_eq_lem_12477 aux_sym_5952 a ⟨n, hn⟩ ▸ h ⟨n, hn⟩⟩
  rw [aux_eq_lem_4678 key]
  refine (aux_eq_lem_6506 (aux_decl_658 aux_sym_5952) (aux_surjective_lem_45 aux_sym_5952) fun c => ∀ i : I,
      p i (auxDef_10910 k (c i))).trans ?_
  refine (aux_eq_lem_11091 (Equiv.piCongrRight fun _ : I => auxDef_10910 k) fun d => ∀ i : I,
      p i (d i)).trans ?_
  exact (prod_eq_lem_3 fun (i : I) (d : Fin (2 ^ k)) => p i d).trans
    (Finset.prod_coe_sort I fun n => aux_sym_297 fun d : Fin (2 ^ k) => p n d)

private theorem aux_iff_lem_85 {q m c d : ℕ} (hm : 0 < m) (hq : 0 < q) :
    q * d / m = c ↔ ⌈(c / q : ℝ) * m⌉₊ ≤ d ∧ d < ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : (c : ℝ) * m ≤ d * q ↔ c * m ≤ q * d := by
    norm_cast
    rw [mul_comm d]
  have e2 : (d : ℝ) * q < ((c + 1 : ℕ) : ℝ) * m ↔ q * d < (c + 1) * m := by
    norm_cast
    rw [mul_comm d]
  rw [Nat.ceil_le, Nat.lt_ceil, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hq',
      lt_div_iff₀ hq', e1, e2,
    ← Nat.le_div_iff_mul_le hm, ← Nat.div_lt_iff_lt_mul hm]
  generalize q * d / m = x
  omega

theorem aux_eq_lem_15485 {q m c : ℕ} (hm : 0 < m) (hc : c < q) : aux_sym_297 (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : 0 < q := by omega
  have hB : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m :=
      Nat.ceil_le.2 <| mul_le_of_le_one_left (Nat.cast_nonneg _)
    (div_le_one_of_le₀ (by exact_mod_cast hc) (Nat.cast_nonneg _))
  have hAB : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ :=
      Nat.ceil_mono (by gcongr; exact_mod_cast c.le_succ)
  have hcard : #(univ.filter fun d : Fin m => q * (d : ℕ) / m = c) =
      ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ - ⌈(c / q : ℝ) * m⌉₊ := by
    rw [aux_eq_lem_7519 m fun d => q * d / m = c, ← Nat.card_Ico]
    congr 1
    ext d
    simp only [mem_filter, mem_range, mem_Ico, aux_iff_lem_85 hm hq]
    omega
  rw [aux_lem_780, hcard, Fintype.card_fin, Nat.cast_sub hAB, sub_div]

theorem tendsto_nhds_eq_lem_6 {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => aux_sym_297 fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have key := ((tendsto_nat_ceil_mul_div_atTop (a := ((c + 1 : ℕ) / q : ℝ))
      (by positivity)).comp h2).sub
    ((tendsto_nat_ceil_mul_div_atTop (a := (c / q : ℝ)) (by positivity)).comp h2)
  have e : ((c + 1 : ℕ) / q : ℝ) - c / q = 1 / q := by
    push_cast
    ring
  rw [e] at key
  refine key.congr fun k => ?_
  simp [aux_eq_lem_15485 (by positivity : 0 < 2 ^ k) hc]

theorem tendsto_nhds_of_finset_lem_6 (I : Finset aux_sym_247) (h_step_36316 : auxDef_77 aux_sym_247) :
    Tendsto (fun k => finsetDef_295 (aux_sym_247.aux_decl_424 k I) fun ω => aux_sym_3124 I (aux_sym_247.approx k ω) h_step_36316) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (AuxClass.size (n : aux_sym_247))))) := by
  have h : ∀ k, finsetDef_295 (aux_sym_247.aux_decl_424 k I) (fun ω => aux_sym_3124 I (aux_sym_247.approx k ω) h_step_36316) =
      ∏ n ∈ I, aux_sym_297 fun d : Fin (2 ^ k) => AuxClass.size n * (d : ℕ) / 2 ^ k = h_step_36316 n := fun k =>
    (aux_eq_lem_4678 fun a => by simp only [AuxNs2836.aux_iff_lem_2007, Fin.ext_iff, aux_sym_247.approx]).trans
      (prod_eq_lem_101 subset_rfl fun n d => AuxClass.size n * d / 2 ^ k = h_step_36316 n)
  have hc : (1 / Fintype.card ((n : I) → Fin (AuxClass.size (n : aux_sym_247))) : ℝ) =
      ∏ n ∈ I, 1 / (AuxClass.size n : ℝ) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, one_div, Finset.prod_inv_distrib]
    rw [Finset.prod_coe_sort I fun n => (AuxClass.size n : ℝ)]
  rw [hc]
  exact (tendsto_finsetProd I fun n _ => tendsto_nhds_eq_lem_6 (h_step_36316 n).isLt).congr fun k => (h k).symm

theorem aux_eq_lem_9002 (k : ℕ) (ω : auxDef_77 auxDef_9505) (n : aux_sym_247) :
    aux_sym_247.aux_decl_193 (k + 1) ω n = 2 * aux_sym_247.aux_decl_193 k ω n + ω (n.aux_sym_30 k) := by
  simp only [aux_sym_247.aux_decl_193, Finset.sum_range_succ, Finset.mul_sum, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero,
    mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show k - j = k - 1 - j + 1 by have := Finset.mem_range.1 hj; omega, pow_succ]
  ring

theorem aux_le_lem_10619 (k i : ℕ) (ω : auxDef_77 auxDef_9505) (n : aux_sym_247) : aux_sym_247.aux_decl_193 k ω n * 2 ^ i ≤
    aux_sym_247.aux_decl_193 (k + i) ω n ∧
    aux_sym_247.aux_decl_193 (k + i) ω n < (aux_sym_247.aux_decl_193 k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, aux_eq_lem_9002, pow_succ]
    have hb : (ω (n.aux_sym_30 (k + i)) : ℕ) < 2 := (ω _).isLt
    constructor <;> nlinarith [ih.1, ih.2]

theorem finset_le_lem_15 {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hm := hf (Nat.le_add_right m 1)
    split_ifs with h
    · have := lt_of_le_of_ne hm h
      exact (Finset.card_insert_le _ _).trans (by omega)
    · exact ih.trans hm

theorem aux_le_lem_8667 (hk : k ≤ k') {n : aux_sym_247} (aux_sym_5952 : aux_sym_247.aux_decl_424 k {n} ⊆ J) :
    finsetDef_295 J (fun ω => aux_sym_247.approx k ω n ≠ aux_sym_247.approx k' ω n) ≤ AuxClass.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hf : Monotone fun d => AuxClass.size n * d / 2 ^ k :=
    fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have key : ∀ ω : auxDef_77 auxDef_9505, aux_sym_247.approx k ω n ≠ aux_sym_247.approx (k + i) ω n →
      AuxClass.size n * aux_sym_247.aux_decl_193 k ω n / 2 ^ k ≠
          AuxClass.size n * (aux_sym_247.aux_decl_193 k ω n + 1) / 2 ^ k := by
    intro ω aux_sym_8036 heq
    obtain ⟨h1, h2⟩ := aux_le_lem_10619 k i ω n
    refine aux_sym_8036 (Fin.ext (le_antisymm ?_ ?_))
    all_goals
      simp only [aux_sym_247.approx]
      rw [show 2 ^ (k + i) = 2 ^ i * 2 ^ k by rw [pow_add, mul_comm], ← Nat.div_div_eq_div_mul]
    · refine Nat.div_le_div_right ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ h1
    · refine (Nat.div_le_div_right (Nat.div_le_of_le_mul ?_)).trans heq.ge
      have := Nat.mul_le_mul_left (AuxClass.size n) h2.le
      linarith
  calc finsetDef_295 J (fun ω => aux_sym_247.approx k ω n ≠ aux_sym_247.approx (k + i) ω n)
      ≤ finsetDef_295 J (fun ω => ∀ m ∈ ({n} : Finset aux_sym_247), AuxClass.size n * aux_sym_247.aux_decl_193 k ω m / 2 ^ k ≠
          AuxClass.size n * (aux_sym_247.aux_decl_193 k ω m + 1) / 2 ^ k) :=
        aux_le_lem_3747 fun a h => by simpa only [Finset.mem_singleton, forall_eq] using key _ h
    _ = aux_sym_297 fun d : Fin (2 ^ k) => AuxClass.size n * (d : ℕ) / 2 ^ k ≠
        AuxClass.size n * (d + 1) / 2 ^ k :=
        (prod_eq_lem_101 aux_sym_5952 fun _ d => AuxClass.size n * d / 2 ^ k ≠
            AuxClass.size n * (d + 1) / 2 ^ k).trans
          (Finset.prod_singleton _ _)
    _ ≤ AuxClass.size n / 2 ^ k := by
        rw [aux_lem_780, aux_eq_lem_7519 (2 ^ k) fun d => AuxClass.size n * d / 2 ^ k ≠
            AuxClass.size n * (d + 1) / 2 ^ k,
          Fintype.card_fin]
        have h := finset_le_lem_15 hf (2 ^ k)
        rw [Nat.mul_div_cancel _ (by positivity)] at h
        push_cast
        exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem sum_le_lem_112 (hk : k ≤ k') (aux_sym_5952 : aux_sym_247.aux_decl_424 k I ⊆ J) :
    finsetDef_295 J (fun ω => ¬ aux_sym_3124 I (aux_sym_247.approx k ω) (aux_sym_247.approx k' ω)) ≤
        (∑ n ∈ I, AuxClass.size n : ℝ) / 2 ^ k := by
  calc finsetDef_295 J (fun ω => ¬ aux_sym_3124 I (aux_sym_247.approx k ω) (aux_sym_247.approx k' ω))
      ≤ ∑ n ∈ I, finsetDef_295 J fun ω => aux_sym_247.approx k ω n ≠ aux_sym_247.approx k' ω n := by
        refine (aux_le_lem_3747 fun a h => ?_).trans
          (sum_le_lem_240 I fun n a => aux_sym_247.approx k (aux_sym_383 J a) n ≠ aux_sym_247.approx k' (aux_sym_383 J a) n)
        simpa [AuxNs2836.aux_iff_lem_2007] using h
    _ ≤ ∑ n ∈ I, (AuxClass.size n : ℝ) / 2 ^ k := Finset.sum_le_sum fun n hn =>
        aux_le_lem_8667 hk ((aux_subset_lem_156 le_rfl (Finset.singleton_subset_iff.2 hn)).trans aux_sym_5952)
    _ = _ := by simp [Finset.sum_div]

end AuxNs1997
end aux_sym_4249
