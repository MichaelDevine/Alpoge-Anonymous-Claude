import Mathlib
import Proofs.Galois.GaloisNumberFieldPlaceMem4
import Proofs.Galois.GaloisNumberFieldPlaceLe10
import Proofs.NumberField.NumberFieldPlaceFinsetMem
import Proofs.Galois.GaloisNumberFieldPlaceMem5
import Proofs.Galois.GaloisNumberFieldPlaceMem7
import Proofs.Galois.GaloisNumberFieldPlaceMem
import Proofs.Finset.AlgHomSubgroupFinsetEq

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem eq_of_lin_indep_subgroup_lem (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ aux_sym_5846 K M v α i → y ∈ aux_sym_5846 K M v α j →
      x * y ∈ aux_sym_5846 K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ aux_sym_5846 K M v α j →
      aux_sym_47 K M (v.adicCompletion K) σ u = u →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ aux_sym_5846 K M v α j ∧
          aux_sym_2804 K M (v.adicCompletion K) w = u) ∧
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ aux_sym_5846 K M v α j →
      aux_sym_2804 K M (v.adicCompletion K) u = 1 →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ aux_sym_5846 K M v α j ∧
          (u : (v.adicCompletion K ⊗[K] M)) * aux_sym_47 K M (v.adicCompletion K) σ w = w) := by
  classical
  have hM : ∀ (k : ℤ) (z w : (v.adicCompletion K ⊗[K] M)), z ∈ aux_sym_5846 K M v α k → w - 1 ∈ aux_sym_5846 K M v α j →
      z * w ∈ aux_sym_5846 K M v α k := by
    intro k z w hz hw
    have h1 : z * w = z + z * (w - 1) := by ring
    rw [h1]
    exact add_mem hz (aux_le_lem_3120 α (show k ≤ k + j - c by omega) (hmul k j z (w - 1) hz hw))
  obtain ⟨val, aux_sym_1515⟩ : ∃ f : Additive (auxDef_13256 K M v α j) → (v.adicCompletion K ⊗[K] M),
      ∀ x, f x = (((Additive.toMul x : auxDef_13256 K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) := ⟨_, fun _ => rfl⟩
  have hinj : Function.Injective val := by
    intro x y h
    rw [aux_sym_1515, aux_sym_1515] at h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  have aux_sym_1264 : ∀ x y, val (x + y) = val x * val y := by
    intro x y; rw [aux_sym_1515, aux_sym_1515, aux_sym_1515]; rfl
  have aux_sym_6647 : val 0 = 1 := by rw [aux_sym_1515]; rfl
  have hneg : ∀ x, val (-x) * val x = 1 := by
    intro x; rw [← aux_sym_1264, neg_add_cancel, aux_sym_6647]
  have h_step_9336 : ∀ x, val x - 1 ∈ aux_sym_5846 K M v α j := by
    intro x; rw [aux_sym_1515]; exact (aux_sym_5644 α hα c hmul j hj _).1 (Additive.toMul x).2
  have aux_sym_1068 : ∀ z : (v.adicCompletion K ⊗[K] M), z - 1 ∈ aux_sym_5846 K M v α j → ∃ x, val x = z := by
    intro z hz
    have hu : IsUnit z := by simpa using of_lin_indep_lem α hα c hmul j hj (z - 1) hz
    refine ⟨Additive.ofMul ⟨hu.unit, (aux_sym_5644 α hα c hmul j hj _).2 ?_⟩, ?_⟩
    · rw [IsUnit.unit_spec]; exact hz
    · rw [aux_sym_1515]; exact IsUnit.unit_spec hu
  choose T hT using fun x => aux_sym_1068 (aux_sym_47 K M (v.adicCompletion K) σ (val x)) (by
    rw [show aux_sym_47 K M (v.adicCompletion K) σ (val x) - 1 = aux_sym_47 K M (v.adicCompletion K) σ (val x - 1) by rw [map_sub, map_one]]
    exact aux_mem_lem_1461 α σ j _ (h_step_9336 x))
  let S : AddMonoid.End (Additive (auxDef_13256 K M v α j)) :=
    { toFun := T
      map_zero' := hinj (by rw [hT, aux_sym_6647, map_one])
      map_add' := fun x y => hinj (by rw [hT, aux_sym_1264, aux_sym_1264, hT, hT, map_mul]) }
  have hS : ∀ x, val (S x) = aux_sym_47 K M (v.adicCompletion K) σ (val x) := fun x => hT x
  have hSp : ∀ (k : ℕ) x, val ((S ^ k) x) = aux_sym_47 K M (v.adicCompletion K) (σ ^ k) (val x) := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero, aux_sym_324]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', aux_sym_10662, ← ih, ← hS]
      rfl
  have h_step_10881 : ∀ (m : ℕ) x, val ((∑ i ∈ Finset.range m, S ^ i) x) =
      ∏ i ∈ Finset.range m, aux_sym_47 K M (v.adicCompletion K) (σ ^ i) (val x) := by
    intro m
    induction m with
    | zero => intro x; rw [Finset.sum_range_zero, Finset.prod_range_zero]; exact aux_sym_6647
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, ← hSp, ← aux_sym_1264]
      rfl
  have hN : ∀ x, val (AuxNs3193.finsetSumDef_149 S (orderOf σ) x) = aux_sym_2804 K M (v.adicCompletion K) (val x) := by
    intro x
    rw [finset_prod_eq_of_alg_hom_lem_3 σ hσ, ← h_step_10881]
    rfl
  have hS1 : ∀ x, val (S x) - 1 = aux_sym_47 K M (v.adicCompletion K) σ (val x - 1) := by
    intro x; rw [hS, map_sub, map_one]
  obtain ⟨aux_sym_10491, h_step_35875⟩ : ∃ aux_sym_10491 : ℕ → AddSubgroup (Additive (auxDef_13256 K M v α j)),
      ∀ r x, x ∈ aux_sym_10491 r ↔ val x - 1 ∈ aux_sym_5846 K M v α (j + r) := by
    refine ⟨fun r =>
      { carrier := {x | val x - 1 ∈ aux_sym_5846 K M v α (j + r)}
        add_mem' := fun {a b} ha hb => by
          have ha' : val a - 1 ∈ aux_sym_5846 K M v α (j + r) := ha
          have hb' : val b - 1 ∈ aux_sym_5846 K M v α (j + r) := hb
          show val (a + b) - 1 ∈ aux_sym_5846 K M v α (j + r)
          have h1 : val (a + b) - 1 = (val a - 1) * val b + (val b - 1) := by rw [aux_sym_1264]; ring
          rw [h1]
          exact add_mem (hM _ _ _ ha' (h_step_9336 b)) hb'
        zero_mem' := by
          show val 0 - 1 ∈ aux_sym_5846 K M v α (j + r)
          rw [aux_sym_6647, sub_self]; exact zero_mem _
        neg_mem' := fun {a} ha => by
          have ha' : val a - 1 ∈ aux_sym_5846 K M v α (j + r) := ha
          show val (-a) - 1 ∈ aux_sym_5846 K M v α (j + r)
          have h1 : val (-a) - 1 = (-(val a - 1)) * val (-a) := by
            have := hneg a
            linear_combination this
          rw [h1]
          exact hM _ _ _ (neg_mem ha') (h_step_9336 (-a)) }, fun r x => Iff.rfl⟩
  have hcast : ∀ r : ℕ, j + ((r + 1 : ℕ) : ℤ) = j + r + 1 := by intro r; push_cast; ring
  have aux_sym_5406 : S ^ orderOf σ = 1 := by
    refine DFunLike.ext _ _ (fun x => hinj ?_)
    rw [hSp, pow_orderOf_eq_one, aux_sym_324]
    rfl
  have hanti : ∀ r, aux_sym_10491 (r + 1) ≤ aux_sym_10491 r := by
    intro r x hx
    rw [h_step_35875] at hx ⊢
    exact aux_le_lem_3120 α (by push_cast; omega) hx
  have htop : aux_sym_10491 0 = ⊤ := by
    refine eq_top_iff.2 (fun x _ => ?_)
    rw [h_step_35875]; simpa using h_step_9336 x
  have h_step_52730 : ∀ r x, x ∈ aux_sym_10491 r → S x ∈ aux_sym_10491 r := by
    intro r x hx
    rw [h_step_35875] at hx ⊢
    rw [hS1]; exact aux_mem_lem_1461 α σ _ _ hx
  have hsep : ∀ x, (∀ r, x ∈ aux_sym_10491 r) → x = 0 := by
    intro x hx
    apply hinj
    rw [aux_sym_6647]
    refine sub_eq_zero.1 (eq_zero_of_lin_indep_lem α hα _ (fun k => ?_))
    rcases le_or_gt k j with hk | hk
    · have := (h_step_35875 0 x).1 (hx 0)
      simp only [Nat.cast_zero, add_zero] at this
      exact aux_le_lem_3120 α hk this
    · have := (h_step_35875 (k - j).toNat x).1 (hx _)
      rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  have hcomp : ∀ y : ℕ → Additive (auxDef_13256 K M v α j), (∀ r, y r ∈ aux_sym_10491 r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ aux_sym_10491 r := by
    intro y hy
    obtain ⟨s, hs⟩ := mem_of_lin_indep_lem α hα j (fun r => val (∑ i ∈ Finset.range r, y i)) (fun r => by
      show val (∑ i ∈ Finset.range (r + 1), y i) - val (∑ i ∈ Finset.range r, y i) ∈ _
      rw [Finset.sum_range_succ, aux_sym_1264]
      have h1 : val (∑ i ∈ Finset.range r, y i) * val (y r) - val (∑ i ∈ Finset.range r, y i) =
          (val (y r) - 1) * val (∑ i ∈ Finset.range r, y i) := by ring
      rw [h1]
      exact hM _ _ _ ((h_step_35875 r _).1 (hy r)) (h_step_9336 _))
    have hs0 : s - 1 ∈ aux_sym_5846 K M v α j := by
      have := hs 0
      simpa [Finset.sum_range_zero, aux_sym_6647] using this
    obtain ⟨aux_sym_10903, hsx⟩ := aux_sym_1068 s hs0
    refine ⟨aux_sym_10903, fun r => ?_⟩
    rw [h_step_35875, sub_eq_add_neg aux_sym_10903, aux_sym_1264, hsx]
    have hq := hneg (∑ i ∈ Finset.range r, y i)
    have h1 : s * val (-∑ i ∈ Finset.range r, y i) - 1 =
        (s - val (∑ i ∈ Finset.range r, y i)) * val (-∑ i ∈ Finset.range r, y i) := by
      linear_combination hq
    rw [h1]
    exact hM _ _ _ (hs r) (h_step_9336 _)
  have h_step_50968 : ∀ y, (1 - S) y = y - S y := fun y => rfl
  have aux_sym_6713 : ∀ r x, x ∈ aux_sym_10491 r → S x - x ∈ aux_sym_10491 (r + 1) →
      ∃ y ∈ aux_sym_10491 r, x - AuxNs3193.finsetSumDef_149 S (orderOf σ) y ∈ aux_sym_10491 (r + 1) := by
    intro r x hx h_step_28580
    rw [h_step_35875] at hx h_step_28580
    rw [hcast] at h_step_28580
    have hi : (c : ℤ) < j + r := by omega
    have hq := hneg x
    have h2 : aux_sym_47 K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) ∈ aux_sym_5846 K M v α (j + r + 1) := by
      rw [sub_eq_add_neg (S x), aux_sym_1264, hS] at h_step_28580
      have h1 : aux_sym_47 K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) =
          (aux_sym_47 K M (v.adicCompletion K) σ (val x) * val (-x) - 1) * val x := by
        rw [map_sub, map_one]; linear_combination (-(aux_sym_47 K M (v.adicCompletion K) σ (val x))) * hq
      rw [h1]; exact hM _ _ _ h_step_28580 (h_step_9336 x)
    obtain ⟨b, hb, hab⟩ := sum_mem_of_lin_indep_subgroup_lem α hα σ hσ (j + r) (val x - 1) hx h2
    have hbj : b ∈ aux_sym_5846 K M v α j := aux_le_lem_3120 α (by omega) hb
    obtain ⟨y, hy⟩ := aux_sym_1068 (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [h_step_35875, hy]; simpa using hb
    · rw [h_step_35875, hcast, sub_eq_add_neg x, aux_sym_1264]
      have hq' := hneg (AuxNs3193.finsetSumDef_149 S (orderOf σ) y)
      rw [hN, hy] at hq'
      have hc := sum_mem_lem_44 α c hmul (j + r) hi b hb
      have h1 : val x * val (-AuxNs3193.finsetSumDef_149 S (orderOf σ) y) - 1 =
          ((val x - 1 - ∑ τ : Gal(M/K), aux_sym_47 K M (v.adicCompletion K) τ b) -
            (aux_sym_2804 K M (v.adicCompletion K) (1 + b) - (1 + ∑ τ : Gal(M/K), aux_sym_47 K M (v.adicCompletion K) τ b))) *
            val (-AuxNs3193.finsetSumDef_149 S (orderOf σ) y) := by
        linear_combination hq'
      rw [h1]
      exact hM _ _ _ (sub_mem hab hc) (h_step_9336 _)
  have g1 : ∀ r x, x ∈ aux_sym_10491 r → AuxNs3193.finsetSumDef_149 S (orderOf σ) x ∈ aux_sym_10491 (r + 1) →
      ∃ y ∈ aux_sym_10491 r, x - (y - S y) ∈ aux_sym_10491 (r + 1) := by
    intro r x hx h_step_21100
    rw [h_step_35875] at hx h_step_21100
    rw [hcast, hN] at h_step_21100
    have hi : (c : ℤ) < j + r := by omega
    have hc := sum_mem_lem_44 α c hmul (j + r) hi (val x - 1) hx
    rw [add_sub_cancel] at hc
    have aux_sym_6778 : ∑ τ : Gal(M/K), aux_sym_47 K M (v.adicCompletion K) τ (val x - 1) ∈ aux_sym_5846 K M v α (j + r + 1) := by
      have h1 : ∑ τ : Gal(M/K), aux_sym_47 K M (v.adicCompletion K) τ (val x - 1) = (aux_sym_2804 K M (v.adicCompletion K) (val x) - 1) -
          (aux_sym_2804 K M (v.adicCompletion K) (val x) - (1 + ∑ τ : Gal(M/K), aux_sym_47 K M (v.adicCompletion K) τ (val x - 1))) := by ring
      rw [h1]; exact sub_mem h_step_21100 hc
    obtain ⟨b, hb, hab⟩ := mem_of_lin_indep_subgroup_lem α hα σ hσ (j + r) (val x - 1) hx aux_sym_6778
    have hbj : b ∈ aux_sym_5846 K M v α j := aux_le_lem_3120 α (by omega) hb
    obtain ⟨y, hy⟩ := aux_sym_1068 (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [h_step_35875, hy]; simpa using hb
    · rw [h_step_35875, hcast, show x - (y - S y) = x + S y + -y by abel, aux_sym_1264, aux_sym_1264, hS, hy]
      have hq := hneg y
      rw [hy] at hq
      have h_step_20271 : aux_sym_47 K M (v.adicCompletion K) σ b ∈ aux_sym_5846 K M v α (j + r) := aux_mem_lem_1461 α σ _ _ hb
      have aux_sym_8200 : (val x - 1) * aux_sym_47 K M (v.adicCompletion K) σ b ∈ aux_sym_5846 K M v α (j + r + 1) :=
        aux_le_lem_3120 α (by omega) (hmul _ _ _ _ hx h_step_20271)
      have h1 : val x * aux_sym_47 K M (v.adicCompletion K) σ (1 + b) * val (-y) - 1 =
          ((val x - 1 - (b - aux_sym_47 K M (v.adicCompletion K) σ b)) + (val x - 1) * aux_sym_47 K M (v.adicCompletion K) σ b) * val (-y) := by
        rw [map_add, map_one]; linear_combination hq
      rw [h1]
      exact hM _ _ _ (add_mem hab aux_sym_8200) (h_step_9336 _)
  have hH := card_eq_of_finset_sum_lem_2 S (orderOf σ) aux_sym_5406 aux_sym_10491 hanti htop h_step_52730 hsep hcomp aux_sym_6713 g1
  have aux_sym_5242 : ∀ x, S x = x → ∃ y, AuxNs3193.finsetSumDef_149 S (orderOf σ) y = x := by
    intro x hx
    have hx' : x ∈ (1 - S).ker := by
      show (1 - S) x = 0
      rw [h_step_50968, hx, sub_self]
    have hsub : Subsingleton (AuxNs3193.auxDef_6 S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.1).1
    have h0 : ((⟨x, hx'⟩ : (1 - S).ker) :
        (1 - S).ker ⧸ (AuxNs3193.finsetSumDef_149 S (orderOf σ)).range.addSubgroupOf (1 - S).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    exact AddMonoidHom.mem_range.1 h0
  have aux_sym_6793 : ∀ x, AuxNs3193.finsetSumDef_149 S (orderOf σ) x = 0 → ∃ y, y - S y = x := by
    intro x hx
    have hx' : x ∈ (AuxNs3193.finsetSumDef_149 S (orderOf σ)).ker := by
      show AuxNs3193.finsetSumDef_149 S (orderOf σ) x = 0
      exact hx
    have hsub : Subsingleton (AuxNs3193.auxDef_12638 S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.2).1
    have h0 : ((⟨x, hx'⟩ : (AuxNs3193.finsetSumDef_149 S (orderOf σ)).ker) :
        (AuxNs3193.finsetSumDef_149 S (orderOf σ)).ker ⧸ (1 - S).range.addSubgroupOf (AuxNs3193.finsetSumDef_149 S (orderOf σ)).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 h0
    exact ⟨y, by rw [← h_step_50968]; exact hy⟩
  refine ⟨fun u hu hfix => ?_, fun u hu h_step_14260 => ?_⟩
  · obtain ⟨x, hx⟩ := aux_sym_1068 u hu
    obtain ⟨y, hy⟩ := aux_sym_5242 x (hinj (by rw [hS, hx]; exact hfix))
    refine ⟨((Additive.toMul y : auxDef_13256 K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← aux_sym_1515]; exact h_step_9336 y, ?_⟩
    rw [← aux_sym_1515, ← hN, hy, hx]
  · obtain ⟨x, hx⟩ := aux_sym_1068 u hu
    obtain ⟨y, hy⟩ := aux_sym_6793 x (hinj (by rw [hN, hx, aux_sym_6647]; exact h_step_14260))
    refine ⟨((Additive.toMul y : auxDef_13256 K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← aux_sym_1515]; exact h_step_9336 y, ?_⟩
    rw [← aux_sym_1515, ← hx, ← hS, ← aux_sym_1264, ← hy, sub_add_cancel]


end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
