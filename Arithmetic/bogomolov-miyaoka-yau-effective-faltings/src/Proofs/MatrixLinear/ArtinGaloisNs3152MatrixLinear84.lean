import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial
open scoped NNReal Classical

section h_step_hyp_55786

variable {L K : Type} [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K]

def matrixLinearDef_84 (n : ℕ) (y : K) : SchemesCurvesNs8 L K :=
  SchemesCurvesNs8.wittCoeffWittDef fun P : Place L K => -((n : ℤ) * min 0 (P.nat_deg_exists_lem y))

theorem matrix_linear_eq_lem_3754 (hC : LinearRecurrenceNs64) {y : K} (hy : y ≠ 0) (n : ℕ) (P : Place L K) :
    matrixLinearDef_84 n y P = -((n : ℤ) * min 0 (P.nat_deg_exists_lem y)) := by
  unfold matrixLinearDef_84
  refine SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ ((hC.val_fld_6160 L K y hy).subset fun Q hQ => ?_) P
  rw [Function.mem_support] at hQ
  intro h0
  apply hQ
  simp [h0]

theorem matrix_linear_prop_lem_2016 (hC : LinearRecurrenceNs64) {y : K} (hy : y ≠ 0) (n : ℕ) (q : K) :
    q ∈ matrixDef_200 L (matrixLinearDef_84 n y) ↔ ∀ P : Place L K, P.suppSumProdDef ((n : ℤ) * min 0 (P.nat_deg_exists_lem y)) q := by
  rw [hC.val_fld_2362 L K]
  simp only [matrix_linear_eq_lem_3754 hC hy, neg_neg]

theorem supp_subset_lem_28 (hC : LinearRecurrenceNs64) {y : K} (hy : y ≠ 0) :
    (core_arithmetic_eq_lem_300 L y).support ⊆ (hC.val_fld_6160 L K y hy).toFinset := by
  intro P hP
  rw [Finsupp.mem_support_iff, supp_eq_lem hC.val_fld_6160 hy] at hP
  rw [Set.Finite.mem_toFinset]
  exact hP

theorem matrix_linear_eq_lem_5632 (hC : LinearRecurrenceNs64) {y : K} (hy : y ≠ 0) (n : ℕ) :
    (matrixLinearDef_84 n y : SchemesCurvesNs8 L K).deg_ne_lem = n * (core_arithmetic_eq_lem_300 L y).artinGaloisDef_748 := by
  have hE : (matrixLinearDef_84 n y : SchemesCurvesNs8 L K).support ⊆ (hC.val_fld_6160 L K y hy).toFinset := by
    intro P hP
    rw [Finsupp.mem_support_iff, matrix_linear_eq_lem_3754 hC hy] at hP
    rw [Set.Finite.mem_toFinset]
    intro h0
    apply hP
    simp [h0]
  unfold SchemesCurvesNs8.deg_ne_lem SchemesCurvesNs8.artinGaloisDef_748
  rw [Finsupp.sum_of_support_subset _ hE _ (fun _ _ => rfl),
    Finsupp.sum_of_support_subset _ (supp_subset_lem_28 hC hy) _ (fun _ _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [matrix_linear_eq_lem_3754 hC hy, supp_eq_lem hC.val_fld_6160 hy]
  rcases le_total (P.nat_deg_exists_lem y) 0 with h | h
  · rw [min_eq_right h, max_eq_right (by omega)]
    ring
  · rw [min_eq_left h, max_eq_left (by omega)]
    ring

theorem matrix_linear_le_lem_416 (hC : LinearRecurrenceNs64) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l) :
    ∃ Q : Place L K, Q.nat_deg_exists_lem y < 0 ∧ 1 ≤ (core_arithmetic_eq_lem_300 L y).artinGaloisDef_748 := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  obtain ⟨Q, hQ⟩ := matrix_linear_exists_lem_1142 hC hy
  have hQ' : Q.nat_deg_exists_lem y < 0 := by
    have h := (not_or.1 hQ).2
    omega
  refine ⟨Q, hQ', ?_⟩
  unfold SchemesCurvesNs8.artinGaloisDef_748
  rw [Finsupp.sum_of_support_subset _ (supp_subset_lem_28 hC hy0) _ (fun _ _ => by simp)]
  have h_eq_hyp_6798 : Q ∈ (hC.val_fld_6160 L K y hy0).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ne_of_lt hQ'
  calc (1 : ℤ) ≤ max 0 (-(core_arithmetic_eq_lem_300 L y Q)) := by
        rw [supp_eq_lem hC.val_fld_6160 hy0]
        exact le_max_of_le_right (by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun P => max 0 (-(core_arithmetic_eq_lem_300 L y P))) (fun P _ => le_max_left _ _) h_eq_hyp_6798

theorem matrix_linear_prop_lem_2236 (hC : LinearRecurrenceNs64) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l)
    (T : Finset (Place L K)) (hT : ∀ P ∈ T, P.suppSumProdDef 0 y) (h : Place L K → K) (hh : ∀ P : Place L K, P.suppSumProdDef 0 (h P)) :
    ∃ f : K, ∃ m : ℕ, (∀ P ∈ T, P.suppSumProdDef 1 (f - h P)) ∧
      ∀ n ≥ m, ∀ P : Place L K, P.suppSumProdDef ((n : ℤ) * min 0 (P.nat_deg_exists_lem y)) f := by
  obtain ⟨Q, hQ, -⟩ := matrix_linear_le_lem_416 hC hy
  have h_step_hyp_55370 : Q ∉ T := fun hm => by
    rcases hT Q hm with h0 | h0
    · exact (hy 0) (by simp [h0])
    · omega
  obtain ⟨f, hf1, hf2⟩ := hC.val_fld_5480 L K T Q h (fun _ => 1) h_step_hyp_55370
  refine ⟨f, (-(Q.nat_deg_exists_lem f)).toNat, hf1, fun n hn P => ?_⟩
  have artin_galois_exists_of_submodule_matrix_lem : (n : ℤ) * min 0 (P.nat_deg_exists_lem y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  by_cases hPQ : P = Q
  · rw [hPQ]
    rcases eq_or_ne f 0 with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : min 0 (Q.nat_deg_exists_lem y) ≤ -1 := min_le_of_right_le (by omega)
      have h2 : (n : ℤ) * min 0 (Q.nat_deg_exists_lem y) ≤ (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (-(Q.nat_deg_exists_lem f)).toNat ≤ n := hn
      omega
  · by_cases h_step_hyp_50318 : P ∈ T
    · have h1 : P.suppSumProdDef 1 (f - h P) := hf1 P h_step_hyp_50318
      have h2 : P.suppSumProdDef 0 f := by
        have e : f = (f - h P) + h P := by ring
        rw [e]
        exact hC.artinGaloisDef_482 L K P 0 _ _ (P.sum_mem_lem_1812 (by norm_num) h1) (hh P)
      exact P.sum_mem_lem_1812 artin_galois_exists_of_submodule_matrix_lem h2
    · exact P.sum_mem_lem_1812 artin_galois_exists_of_submodule_matrix_lem (hf2 P h_step_hyp_50318 hPQ)

theorem matrix_linear_eq_lem_1512 (hC : LinearRecurrenceNs64) (P : Place L K) {a a' : K} (ha : P.suppSumProdDef 0 a) (ha' : P.suppSumProdDef 0 a') :
    P.val (a + a') = P.val a + P.val a' :=
  P.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 ha ha'

theorem matrix_linear_eq_lem_2620 (hC : LinearRecurrenceNs64) (P : Place L K) {a : K} (ha : P.suppSumProdDef 0 a) (c : L) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (P.artin_galois_eq_lem_1500 hC.val_fld_270 c) ha,
    P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]

end h_step_hyp_55786

theorem matrix_linear_ne_zero_lem_260 : IsArtinGaloisEqPred2108 := by
  intro hC L _ S y B π hy hB
  have hy0 : ∀ i, y i ≠ 0 := fun i => by simpa using hy i 0
  have hreg : ∀ γ ∈ B ∪ B.image π, γ.2.suppSumProdDef 0 (y γ.1) := by
    intro γ hγ
    rcases Finset.mem_union.1 hγ with h | h
    · exact (hB γ h).1
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 h
      exact (hB β hβ).2.1
  have h_step_hyp_42758 : ∀ (β : S.CoreArithmeticNs3758) (i : S.ι), ∃ f : S.K i, ∃ m : ℕ,
      (∀ P ∈ (B ∪ B.image π).preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.suppSumProdDef 1 (f - algebraMap L (S.K i) (if (⟨i, P⟩ : S.CoreArithmeticNs3758) = β then 1 else 0))) ∧
      ∀ n ≥ m, ∀ P : Place L (S.K i), P.suppSumProdDef ((n : ℤ) * min 0 (P.nat_deg_exists_lem (y i))) f := by
    intro β i
    exact matrix_linear_prop_lem_2236 hC (hy i) _ (fun P hP => hreg ⟨i, P⟩ (Finset.mem_preimage.1 hP)) _
      (fun P => P.artin_galois_eq_lem_1500 hC.val_fld_270 _)
  choose f m hf1 hf2 using h_step_hyp_42758
  refine ⟨∑ β ∈ B, ∑ i, m β i + ∑ i, 2 * genus L (S.K i), fun n hn => ?_⟩
  have hmn : ∀ β ∈ B, ∀ i, m β i ≤ n := fun β hβ i =>
    le_trans (le_trans (Finset.single_le_sum (f := fun j => m β j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun β => ∑ j, m β j) (fun _ _ => Nat.zero_le _) hβ))
      (le_trans (Nat.le_add_right _ _) hn)
  haveI hfin : ∀ i, FiniteDimensional L (matrixDef_200 L (matrixLinearDef_84 n (y i))) := fun i => hC.val_fld_3990 L (S.K i) _
  set W : Submodule L (∀ i, S.K i) := Submodule.pi Set.univ fun i => matrixDef_200 L (matrixLinearDef_84 n (y i)) with hW
  have h_step_hyp_59764 : ∀ q, q ∈ W ↔ ∀ β : S.CoreArithmeticNs3758, β.2.suppSumProdDef ((n : ℤ) * min 0 (β.2.nat_deg_exists_lem (y β.1))) (q β.1) := by
    intro q
    rw [hW, Submodule.mem_pi]
    constructor
    · intro h β
      exact (matrix_linear_prop_lem_2016 hC (hy0 β.1) n (q β.1)).1 (h β.1 (Set.mem_univ _)) β.2
    · intro h i _
      exact (matrix_linear_prop_lem_2016 hC (hy0 i) n (q i)).2 fun P => h ⟨i, P⟩
  have h_mem_hyp_1820 : ∀ q ∈ W, ∀ γ ∈ B ∪ B.image π, γ.2.suppSumProdDef 0 (q γ.1) := by
    intro q hq γ hγ
    have h1 := (h_step_hyp_59764 q).1 hq γ
    rcases hreg γ hγ with h0 | h0
    · exact absurd h0 (hy0 _)
    · rwa [min_eq_left h0, mul_zero] at h1
  have hB1 : ∀ β ∈ B, β ∈ B ∪ B.image π := fun β h => Finset.mem_union_left _ h
  have val_fld_2436 : ∀ β ∈ B, π β ∈ B ∪ B.image π := fun β h =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem π h)
  let e : W ≃ₗ[L] (∀ i, matrixDef_200 L (matrixLinearDef_84 n (y i))) :=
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
        rw [matrix_linear_eq_lem_1512 hC _ (h_mem_hyp_1820 _ w.2 _ (hB1 _ β.2)) (h_mem_hyp_1820 _ w'.2 _ (hB1 _ β.2)),
          matrix_linear_eq_lem_1512 hC _ (h_mem_hyp_1820 _ w.2 _ (val_fld_2436 _ β.2)) (h_mem_hyp_1820 _ w'.2 _ (val_fld_2436 _ β.2))]
        ring
      map_smul' := by
        intro c w
        funext β
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [matrix_linear_eq_lem_2620 hC _ (h_mem_hyp_1820 _ w.2 _ (hB1 _ β.2)),
          matrix_linear_eq_lem_2620 hC _ (h_mem_hyp_1820 _ w.2 _ (val_fld_2436 _ β.2))]
        ring }
  have hφ : ∀ w β, φ w β = β.1.2.val (w.1 β.1.1) - (π β.1).2.val (w.1 (π β.1).1) := fun _ _ => rfl
  have hwB : ∀ β : B, (fun i => f β.1 i) ∈ W := fun β =>
    (h_step_hyp_59764 _).2 fun γ => hf2 β.1 γ.1 n (hmn β.1 β.2 γ.1) γ.2
  have zmodDef_48 : ∀ (β : S.CoreArithmeticNs3758) (γ : S.CoreArithmeticNs3758), γ ∈ B ∪ B.image π →
      γ.2.val (f β γ.1) = if γ = β then 1 else 0 := by
    intro β γ hγ
    refine γ.2.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 ?_
    exact hf1 β γ.1 γ.2 (Finset.mem_preimage.2 hγ)
  have hsurj : Function.Surjective φ := by
    intro t
    refine ⟨∑ β : B, t β • ⟨fun i => f β.1 i, hwB β⟩, ?_⟩
    rw [map_sum]
    funext β'
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hφ]
    rw [Finset.sum_eq_single β']
    · rw [zmodDef_48 β'.1 β'.1 (hB1 _ β'.2), zmodDef_48 β'.1 (π β'.1) (val_fld_2436 _ β'.2), if_pos rfl,
        if_neg (fun (h : π β'.1 = β'.1) => (hB β'.1 β'.2).2.2 (by rw [h]; exact β'.2))]
      ring
    · intro β _ coeff_ne_zero_of_val_lem
      rw [zmodDef_48 β.1 β'.1 (hB1 _ β'.2), zmodDef_48 β.1 (π β'.1) (val_fld_2436 _ β'.2),
        if_neg (fun h => coeff_ne_zero_of_val_lem (Subtype.ext h).symm),
        if_neg (fun (h : π β'.1 = β.1) => (hB β'.1 β'.2).2.2 (by rw [h]; exact β.2))]
      ring
    · intro h
      exact absurd (Finset.mem_univ β') h
  have h_finrank_le_hyp_46 : ∀ i, (finrank L (matrixDef_200 L (matrixLinearDef_84 n (y i))) : ℤ) =
      n * (core_arithmetic_eq_lem_300 L (y i)).artinGaloisDef_748 + 1 - genus L (S.K i) := by
    intro i
    obtain ⟨_, _, hd⟩ := matrix_linear_le_lem_416 hC (hy i)
    have hg : 2 * genus L (S.K i) ≤ n :=
      le_trans (Finset.single_le_sum (f := fun j => 2 * genus L (S.K j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)) (le_trans (Nat.le_add_left _ _) hn)
    have hg' : (2 * genus L (S.K i) : ℤ) ≤ n := by exact_mod_cast hg
    have core_arithmetic_le_lem_1142 : (0 : ℤ) ≤ n := by positivity
    rw [hC.val_fld_3828 L (S.K i) _ (by rw [matrix_linear_eq_lem_5632 hC (hy0 i)]; nlinarith), matrix_linear_eq_lem_5632 hC (hy0 i)]
  have hsum : (finrank L W : ℤ) =
      n * ∑ i, (core_arithmetic_eq_lem_300 L (y i)).artinGaloisDef_748 + S.n - ∑ i, (genus L (S.K i) : ℤ) := by
    rw [e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
    simp only [h_finrank_le_hyp_46]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    simp [MatrixLinearNs2202.n]
  refine ⟨(LinearMap.ker φ).map W.subtype, ?_, ?_, ?_⟩
  · exact Submodule.finiteDimensional_of_le (Submodule.map_subtype_le _ _)
  · intro q
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(h_step_hyp_59764 _).1 w.2, fun β hβ => ?_⟩
      have h := congrFun (LinearMap.mem_ker.1 hw) ⟨β, hβ⟩
      rw [hφ] at h
      exact sub_eq_zero.1 h
    · rintro ⟨h1, h2⟩
      refine ⟨⟨q, (h_step_hyp_59764 q).2 h1⟩, LinearMap.mem_ker.2 (funext fun β => ?_), rfl⟩
      rw [hφ]
      exact sub_eq_zero.2 (h2 β.1 β.2)
  · have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at hrn
    rw [Submodule.finrank_map_subtype_eq]
    have h := congrArg (Nat.cast : ℕ → ℤ) hrn
    push_cast at h ⊢
    linarith

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
