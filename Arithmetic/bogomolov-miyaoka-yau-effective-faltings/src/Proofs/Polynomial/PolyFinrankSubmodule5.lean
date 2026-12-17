import Proofs.Valuation.ValuationAlgHomSubringEq2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial
open scoped NNReal Classical

section h_step_49411

variable {L K : Type} [Field L] [Field K] [Algebra L K] [AuxNs699 L K]

def auxDef_443 (n : ℕ) (y : K) : AuxNs84 L K :=
  AuxNs84.auxDef_165 fun P : aux_sym_9762 L K => -((n : ℤ) * min 0 (P.aux_sym_61 y))

theorem aux_eq_lem_4522 (hC : AuxNs2638) {y : K} (hy : y ≠ 0) (n : ℕ) (P : aux_sym_9762 L K) :
    auxDef_443 n y P = -((n : ℤ) * min 0 (P.aux_sym_61 y)) := by
  unfold auxDef_443
  refine AuxNs84.aux_eq_lem_7444 _ ((hC.fld_2726 L K y hy).subset fun Q hQ => ?_) P
  rw [Function.mem_support] at hQ
  intro h0
  apply hQ
  simp [h0]

theorem aux_iff_lem_1668 (hC : AuxNs2638) {y : K} (hy : y ≠ 0) (n : ℕ) (q : K) :
    q ∈ aux_sym_2217 L (auxDef_443 n y) ↔ ∀ P : aux_sym_9762 L K, P.aux_decl_218 ((n : ℤ) * min 0 (P.aux_sym_61 y)) q := by
  rw [hC.aux_sym_3971 L K]
  simp only [aux_eq_lem_4522 hC hy, neg_neg]

theorem aux_subset_lem_76 (hC : AuxNs2638) {y : K} (hy : y ≠ 0) :
    (aux_decl_448 L y).support ⊆ (hC.fld_2726 L K y hy).toFinset := by
  intro P hP
  rw [Finsupp.mem_support_iff, aux_sym_171 hC.fld_2726 hy] at hP
  rw [Set.Finite.mem_toFinset]
  exact hP

theorem aux_eq_lem_6657 (hC : AuxNs2638) {y : K} (hy : y ≠ 0) (n : ℕ) :
    (auxDef_443 n y : AuxNs84 L K).aux_sym_377 = n * (aux_decl_448 L y).aux_sym_5160 := by
  have hE : (auxDef_443 n y : AuxNs84 L K).support ⊆ (hC.fld_2726 L K y hy).toFinset := by
    intro P hP
    rw [Finsupp.mem_support_iff, aux_eq_lem_4522 hC hy] at hP
    rw [Set.Finite.mem_toFinset]
    intro h0
    apply hP
    simp [h0]
  unfold AuxNs84.aux_sym_377 AuxNs84.aux_sym_5160
  rw [Finsupp.sum_of_support_subset _ hE _ (fun _ _ => rfl),
    Finsupp.sum_of_support_subset _ (aux_subset_lem_76 hC hy) _ (fun _ _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [aux_eq_lem_4522 hC hy, aux_sym_171 hC.fld_2726 hy]
  rcases le_total (P.aux_sym_61 y) 0 with h | h
  · rw [min_eq_right h, max_eq_right (by omega)]
    ring
  · rw [min_eq_left h, max_eq_left (by omega)]
    ring

theorem le_of_alg_hom_lem_18 (hC : AuxNs2638) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l) :
    ∃ Q : aux_sym_9762 L K, Q.aux_sym_61 y < 0 ∧ 1 ≤ (aux_decl_448 L y).aux_sym_5160 := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  obtain ⟨Q, hQ⟩ := aux_lem_24872 hC hy
  have hQ' : Q.aux_sym_61 y < 0 := by
    have h := (not_or.1 hQ).2
    omega
  refine ⟨Q, hQ', ?_⟩
  unfold AuxNs84.aux_sym_5160
  rw [Finsupp.sum_of_support_subset _ (aux_subset_lem_76 hC hy0) _ (fun _ _ => by simp)]
  have h_step_39029 : Q ∈ (hC.fld_2726 L K y hy0).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ne_of_lt hQ'
  calc (1 : ℤ) ≤ max 0 (-(aux_decl_448 L y Q)) := by
        rw [aux_sym_171 hC.fld_2726 hy0]
        exact le_max_of_le_right (by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun P => max 0 (-(aux_decl_448 L y P))) (fun P _ => le_max_left _ _) h_step_39029

theorem mem_of_alg_hom_finset_lem_3 (hC : AuxNs2638) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l)
    (T : Finset (aux_sym_9762 L K)) (hT : ∀ P ∈ T, P.aux_decl_218 0 y) (h : aux_sym_9762 L K → K) (hh : ∀ P : aux_sym_9762 L K, P.aux_decl_218 0 (h P)) :
    ∃ f : K, ∃ m : ℕ, (∀ P ∈ T, P.aux_decl_218 1 (f - h P)) ∧
      ∀ n ≥ m, ∀ P : aux_sym_9762 L K, P.aux_decl_218 ((n : ℤ) * min 0 (P.aux_sym_61 y)) f := by
  obtain ⟨Q, hQ, -⟩ := le_of_alg_hom_lem_18 hC hy
  have h_step_49029 : Q ∉ T := fun hm => by
    rcases hT Q hm with h0 | h0
    · exact (hy 0) (by simp [h0])
    · omega
  obtain ⟨f, hf1, hf2⟩ := hC.fld_2416 L K T Q h (fun _ => 1) h_step_49029
  refine ⟨f, (-(Q.aux_sym_61 f)).toNat, hf1, fun n hn P => ?_⟩
  have aux_sym_2099 : (n : ℤ) * min 0 (P.aux_sym_61 y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  by_cases hPQ : P = Q
  · rw [hPQ]
    rcases eq_or_ne f 0 with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : min 0 (Q.aux_sym_61 y) ≤ -1 := min_le_of_right_le (by omega)
      have h2 : (n : ℤ) * min 0 (Q.aux_sym_61 y) ≤ (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (-(Q.aux_sym_61 f)).toNat ≤ n := hn
      omega
  · by_cases h_step_44540 : P ∈ T
    · have h1 : P.aux_decl_218 1 (f - h P) := hf1 P h_step_44540
      have h2 : P.aux_decl_218 0 f := by
        have e : f = (f - h P) + h P := by ring
        rw [e]
        exact hC.aux_sym_3120 L K P 0 _ _ (P.aux_lem_27824 (by norm_num) h1) (hh P)
      exact P.aux_lem_27824 aux_sym_2099 h2
    · exact P.aux_lem_27824 aux_sym_2099 (hf2 P h_step_44540 hPQ)

theorem aux_eq_lem_1885 (hC : AuxNs2638) (P : aux_sym_9762 L K) {a a' : K} (ha : P.aux_decl_218 0 a) (ha' : P.aux_decl_218 0 a') :
    P.val (a + a') = P.val a + P.val a' :=
  P.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 ha ha'

theorem aux_eq_lem_3281 (hC : AuxNs2638) (P : aux_sym_9762 L K) {a : K} (ha : P.aux_decl_218 0 a) (c : L) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (P.aux_sym_1816 hC.fld_124 c) ha,
    P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]

end h_step_49411

theorem aux_lem_8661 : auxDef_13307 := by
  intro hC L _ S y B π hy hB
  have hy0 : ∀ i, y i ≠ 0 := fun i => by simpa using hy i 0
  have hreg : ∀ γ ∈ B ∪ B.image π, γ.2.aux_decl_218 0 (y γ.1) := by
    intro γ hγ
    rcases Finset.mem_union.1 hγ with h | h
    · exact (hB γ h).1
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 h
      exact (hB β hβ).2.1
  have h_step_37757 : ∀ (β : S.aux_sym_10325) (i : S.ι), ∃ f : S.K i, ∃ m : ℕ,
      (∀ P ∈ (B ∪ B.image π).preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.aux_decl_218 1 (f - algebraMap L (S.K i) (if (⟨i, P⟩ : S.aux_sym_10325) = β then 1 else 0))) ∧
      ∀ n ≥ m, ∀ P : aux_sym_9762 L (S.K i), P.aux_decl_218 ((n : ℤ) * min 0 (P.aux_sym_61 (y i))) f := by
    intro β i
    exact mem_of_alg_hom_finset_lem_3 hC (hy i) _ (fun P hP => hreg ⟨i, P⟩ (Finset.mem_preimage.1 hP)) _
      (fun P => P.aux_sym_1816 hC.fld_124 _)
  choose f m hf1 hf2 using h_step_37757
  refine ⟨∑ β ∈ B, ∑ i, m β i + ∑ i, 2 * aux_sym_2928 L (S.K i), fun n hn => ?_⟩
  have hmn : ∀ β ∈ B, ∀ i, m β i ≤ n := fun β hβ i =>
    le_trans (le_trans (Finset.single_le_sum (f := fun j => m β j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun β => ∑ j, m β j) (fun _ _ => Nat.zero_le _) hβ))
      (le_trans (Nat.le_add_right _ _) hn)
  haveI hfin : ∀ i, FiniteDimensional L (aux_sym_2217 L (auxDef_443 n (y i))) := fun i => hC.fld_1753 L (S.K i) _
  set W : Submodule L (∀ i, S.K i) := Submodule.pi Set.univ fun i => aux_sym_2217 L (auxDef_443 n (y i)) with hW
  have h_step_52881 : ∀ q, q ∈ W ↔ ∀ β : S.aux_sym_10325, β.2.aux_decl_218 ((n : ℤ) * min 0 (β.2.aux_sym_61 (y β.1))) (q β.1) := by
    intro q
    rw [hW, Submodule.mem_pi]
    constructor
    · intro h β
      exact (aux_iff_lem_1668 hC (hy0 β.1) n (q β.1)).1 (h β.1 (Set.mem_univ _)) β.2
    · intro h i _
      exact (aux_iff_lem_1668 hC (hy0 i) n (q i)).2 fun P => h ⟨i, P⟩
  have h_step_22982 : ∀ q ∈ W, ∀ γ ∈ B ∪ B.image π, γ.2.aux_decl_218 0 (q γ.1) := by
    intro q hq γ hγ
    have h1 := (h_step_52881 q).1 hq γ
    rcases hreg γ hγ with h0 | h0
    · exact absurd h0 (hy0 _)
    · rwa [min_eq_left h0, mul_zero] at h1
  have hB1 : ∀ β ∈ B, β ∈ B ∪ B.image π := fun β h => Finset.mem_union_left _ h
  have aux_sym_4104 : ∀ β ∈ B, π β ∈ B ∪ B.image π := fun β h =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem π h)
  let e : W ≃ₗ[L] (∀ i, aux_sym_2217 L (auxDef_443 n (y i))) :=
    { toFun := fun w i => ⟨w.1 i, (Submodule.mem_pi.1 w.2) i (Set.mem_univ _)⟩
      invFun := fun u => ⟨fun i => (u i).1, Submodule.mem_pi.2 fun i _ => (u i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : FiniteDimensional L W := LinearEquiv.finiteDimensional e.symm
  let φ : W →ₗ[L] (B → L) :=
    { toFun := fun w β => β.1.2.val (w.1 β.1.1) - (π β.1).2.val (w.1 (π β.1).1)
      map_add' := by
        intro w w'
        funext β
        simp only [Submodule.coe_add, Pi.add_apply]
        rw [aux_eq_lem_1885 hC _ (h_step_22982 _ w.2 _ (hB1 _ β.2)) (h_step_22982 _ w'.2 _ (hB1 _ β.2)),
          aux_eq_lem_1885 hC _ (h_step_22982 _ w.2 _ (aux_sym_4104 _ β.2)) (h_step_22982 _ w'.2 _ (aux_sym_4104 _ β.2))]
        ring
      map_smul' := by
        intro c w
        funext β
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [aux_eq_lem_3281 hC _ (h_step_22982 _ w.2 _ (hB1 _ β.2)),
          aux_eq_lem_3281 hC _ (h_step_22982 _ w.2 _ (aux_sym_4104 _ β.2))]
        ring }
  have hφ : ∀ w β, φ w β = β.1.2.val (w.1 β.1.1) - (π β.1).2.val (w.1 (π β.1).1) := fun _ _ => rfl
  have hwB : ∀ β : B, (fun i => f β.1 i) ∈ W := fun β =>
    (h_step_52881 _).2 fun γ => hf2 β.1 γ.1 n (hmn β.1 β.2 γ.1) γ.2
  have aux_sym_1515 : ∀ (β : S.aux_sym_10325) (γ : S.aux_sym_10325), γ ∈ B ∪ B.image π →
      γ.2.val (f β γ.1) = if γ = β then 1 else 0 := by
    intro β γ hγ
    refine γ.2.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 ?_
    exact hf1 β γ.1 γ.2 (Finset.mem_preimage.2 hγ)
  have hsurj : Function.Surjective φ := by
    intro t
    refine ⟨∑ β : B, t β • ⟨fun i => f β.1 i, hwB β⟩, ?_⟩
    rw [map_sum]
    funext β'
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hφ]
    rw [Finset.sum_eq_single β']
    · rw [aux_sym_1515 β'.1 β'.1 (hB1 _ β'.2), aux_sym_1515 β'.1 (π β'.1) (aux_sym_4104 _ β'.2), if_pos rfl,
        if_neg (fun (h : π β'.1 = β'.1) => (hB β'.1 β'.2).2.2 (by rw [h]; exact β'.2))]
      ring
    · intro β _ aux_sym_8036
      rw [aux_sym_1515 β.1 β'.1 (hB1 _ β'.2), aux_sym_1515 β.1 (π β'.1) (aux_sym_4104 _ β'.2),
        if_neg (fun h => aux_sym_8036 (Subtype.ext h).symm),
        if_neg (fun (h : π β'.1 = β.1) => (hB β'.1 β'.2).2.2 (by rw [h]; exact β.2))]
      ring
    · intro h
      exact absurd (Finset.mem_univ β') h
  have h_step_14446 : ∀ i, (finrank L (aux_sym_2217 L (auxDef_443 n (y i))) : ℤ) =
      n * (aux_decl_448 L (y i)).aux_sym_5160 + 1 - aux_sym_2928 L (S.K i) := by
    intro i
    obtain ⟨_, _, hd⟩ := le_of_alg_hom_lem_18 hC (hy i)
    have hg : 2 * aux_sym_2928 L (S.K i) ≤ n :=
      le_trans (Finset.single_le_sum (f := fun j => 2 * aux_sym_2928 L (S.K j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)) (le_trans (Nat.le_add_left _ _) hn)
    have hg' : (2 * aux_sym_2928 L (S.K i) : ℤ) ≤ n := by exact_mod_cast hg
    have aux_sym_1930 : (0 : ℤ) ≤ n := by positivity
    rw [hC.fld_1690 L (S.K i) _ (by rw [aux_eq_lem_6657 hC (hy0 i)]; nlinarith), aux_eq_lem_6657 hC (hy0 i)]
  have hsum : (finrank L W : ℤ) =
      n * ∑ i, (aux_decl_448 L (y i)).aux_sym_5160 + S.n - ∑ i, (aux_sym_2928 L (S.K i) : ℤ) := by
    rw [e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
    simp only [h_step_14446]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    simp [AuxNs5357.n]
  refine ⟨(LinearMap.ker φ).map W.subtype, ?_, ?_, ?_⟩
  · exact Submodule.finiteDimensional_of_le (Submodule.map_subtype_le _ _)
  · intro q
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(h_step_52881 _).1 w.2, fun β hβ => ?_⟩
      have h := congrFun (LinearMap.mem_ker.1 hw) ⟨β, hβ⟩
      rw [hφ] at h
      exact sub_eq_zero.1 h
    · rintro ⟨h1, h2⟩
      refine ⟨⟨q, (h_step_52881 q).2 h1⟩, LinearMap.mem_ker.2 (funext fun β => ?_), rfl⟩
      rw [hφ]
      exact sub_eq_zero.2 (h2 β.1 β.2)
  · have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at hrn
    rw [Submodule.finrank_map_subtype_eq]
    have h := congrArg (Nat.cast : ℕ → ℤ) hrn
    push_cast at h ⊢
    linarith

end aux_sym_5167.AuxNs6291.AuxNs6813
