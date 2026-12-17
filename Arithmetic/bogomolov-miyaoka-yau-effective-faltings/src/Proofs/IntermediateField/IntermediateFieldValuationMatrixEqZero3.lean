import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs58

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem aux_eq_zero_lem_1101 {k K : Type} [Field k] [Field K] [Algebra k K] (x : aux_sym_9762 k K) : x.aux_sym_61 (0 : K) = 0 := by
  unfold aux_sym_9762.aux_sym_61
  rw [ite_eq_left_of_eq_true _ _ (eq_true x.R.zero_mem)]
  unfold aux_sym_9762.localRingDef_6
  have hs : {n : ℕ | ∃ h : (0 : K) ∈ x.R, (⟨0, h⟩ : x.R) ∈ (IsLocalRing.maximalIdeal x.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨x.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

theorem aux_lem_22109 (x : aux_sym_9762 Ω F) {a : F} (ha : a ∈ x.R) : x.aux_decl_218 0 a := by
  right
  unfold aux_sym_9762.aux_sym_61
  rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
  exact Nat.cast_nonneg _

omit [Algebra L Ω] in
theorem aux_mem_lem_1073 {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (β : S.aux_sym_10325) {ω : F} (hω : ω = 1 ∨ ω = -1) : ω ∈ M.AuxStruct4 β := by
  have aux_sym_6589 : ∀ i, M.v i ω ≤ 1 := fun i => by rcases hω with rfl | rfl <;> simp
  have hR : ∀ x : aux_sym_9762 Ω F, ω ∈ x.R := fun x => by
    rcases hω with rfl | rfl
    · exact x.R.one_mem
    · exact x.R.neg_mem _ x.R.one_mem
  exact ⟨fun x _ => aux_lem_22109 x (hR x), aux_sym_6589 _, aux_sym_6589 _⟩

theorem aux_eq_lem_14979 {ω : F} (hω : ω = 1 ∨ ω = -1) : ω * ω = 1 := by
  rcases hω with rfl | rfl <;> simp

theorem aux_eq_lem_2278 {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} (hM : AuxNs4937 b M) (β : S.aux_sym_10325) :
    M.v β.1 (M.par β) = 1 := by
  have hle : M.v β.1 (M.par β) ≤ 1 := (hM.par β).1.2.1
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h0 : M.red β.1 (M.par β) = 0 := (hM.aux_sym_2057 β.1 _ hle).mpr hlt
  have h1 := (hM.par β).2.1
  rw [h0, aux_eq_zero_lem_1101] at h1
  exact absurd h1 zero_ne_one

theorem aux_lem_19577 {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} (hM : AuxNs4937 b M) {β : S.aux_sym_10325}
    (hβ : β ∈ S.aux_decl_114) : M.v β.1 (M.par (S.aux_sym_2786 β)) < 1 := by
  obtain ⟨c, -, hc, hpc⟩ := (hM.par β).2.2 hβ
  have h := congrArg (M.v β.1) hpc
  rw [map_mul, aux_eq_lem_2278 hM β, one_mul, hM.ext] at h
  rw [h]
  exact hc

theorem aux_eq_lem_5464 (w : Valuation F ℝ≥0) {ω : F} (hω : ω = 1 ∨ ω = -1) : w ω = 1 := by
  rcases hω with rfl | rfl <;> simp

theorem eq_of_valuation_nnreal_lem_20 {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} (hM : AuxNs4937 b M) {β : S.aux_sym_10325}
    (hβ : β ∈ S.aux_decl_114) {ω : F} (hω : ω = 1 ∨ ω = -1) :
    M.v β.1 (M.par β + ω * M.par (S.aux_sym_2786 β)) = 1 := by
  have hlt : M.v β.1 (ω * M.par (S.aux_sym_2786 β)) < M.v β.1 (M.par β) := by
    rw [map_mul, aux_eq_lem_5464 _ hω, one_mul, aux_eq_lem_2278 hM β]
    exact aux_lem_19577 hM hβ
  rw [Valuation.map_add_eq_of_lt_left _ hlt, aux_eq_lem_2278 hM β]

theorem eq_of_valuation_nnreal_lem_23 {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} (hM : AuxNs4937 b M) {β : S.aux_sym_10325}
    (hβ : β ∈ S.aux_decl_114) {ω : F} (hω : ω = 1 ∨ ω = -1) :
    M.red β.1 (M.par β + ω * M.par (S.aux_sym_2786 β)) = M.red β.1 (M.par β) := by
  have hlt : M.v β.1 (ω * M.par (S.aux_sym_2786 β)) < 1 := by
    rw [map_mul, aux_eq_lem_5464 _ hω, one_mul]
    exact aux_lem_19577 hM hβ
  rw [hM.aux_sym_3771 β.1 _ _ (aux_eq_lem_2278 hM β).le hlt.le, (hM.aux_sym_2057 β.1 _ hlt.le).mpr hlt, add_zero]

def both {S : AuxNs5357 L} (P : Finset S.aux_sym_10325) : Finset S.aux_sym_10325 := P ∪ P.image S.aux_sym_2786

theorem aux_iff_lem_2084 {S : AuxNs5357 L} (P : Finset S.aux_sym_10325) (β : S.aux_sym_10325) : β ∈ both P ↔ β ∈ P ∨ S.aux_sym_2786 β ∈ P := by
  unfold both
  rw [Finset.mem_union, Finset.mem_image]
  refine or_congr Iff.rfl ⟨fun ⟨γ, hγ, h⟩ => ?_, fun h => ⟨S.aux_sym_2786 β, h, S.aux_sym_5386 β⟩⟩
  rw [← h, S.aux_sym_5386]
  exact hγ

theorem aux_iff_lem_1052 {S : AuxNs5357 L} (β : S.aux_sym_10325) : β ∈ S.aux_decl_114 ↔ S.aux_sym_2786 β ≠ β := by
  unfold AuxNs5357.aux_decl_114
  rw [Set.Finite.mem_toFinset]
  rfl

theorem mem_of_finset_lem_90 {S : AuxNs5357 L} {P : Finset S.aux_sym_10325} (hP : P ⊆ S.aux_decl_114) {β : S.aux_sym_10325} (h : β ∈ P ∨ S.aux_sym_2786 β ∈ P) :
    β ∈ S.aux_decl_114 := by
  rcases h with h | h
  · exact hP h
  · have h' := (aux_iff_lem_1052 _).mp (hP h)
    rw [S.aux_sym_5386] at h'
    exact (aux_iff_lem_1052 _).mpr fun e => h' e.symm

theorem iff_of_finset_lem {S : AuxNs5357 L} {P : Finset S.aux_sym_10325} {β : S.aux_sym_10325} :
    (S.aux_sym_2786 β ∈ P ∨ S.aux_sym_2786 (S.aux_sym_2786 β) ∈ P) ↔ (β ∈ P ∨ S.aux_sym_2786 β ∈ P) := by
  rw [S.aux_sym_5386, or_comm]

end AuxNs58

open _root_.aux_sym_5167.AuxNs6225.AuxNs18.AuxNs58 in
theorem aux_sym_5738 : auxDef_2147 := by
  intro k aux_sym_3262 L Ω F _ _ _ _ _ _ t hB X b S M hM P hP ω hω q hq
  have hK := k.aux_decl_222 hB hM
  have aux_sym_6589 : ∀ β, M.v β.1 (q β) = 1 := by
    intro β
    rw [hq]
    split_ifs with h
    · exact eq_of_valuation_nnreal_lem_20 hM (mem_of_finset_lem_90 hP h) hω
    · exact map_one _
  have aux_sym_8036 : ∀ β, q β ≠ 0 := fun β h0 => by
    have := aux_sym_6589 β
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have aux_sym_8119 : ∀ β, M.aux_sym_120 Ω β (q β) = if β ∈ both P then 1 else 0 := by
    intro β
    by_cases h : β ∈ P ∨ S.aux_sym_2786 β ∈ P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((aux_iff_lem_2084 P β).mpr h))]
      have h1 : M.v β.1 ((1 : Ω) • q β) = 1 := by rw [one_smul]; exact aux_sym_6589 β
      rw [hK.aux_sym_7887 β _ 1 h1, one_smul, hq, ite_eq_left_of_eq_true _ _ (eq_true h), eq_of_valuation_nnreal_lem_23 hM (mem_of_finset_lem_90 hP h) hω]
      exact (hM.par β).2.1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((aux_iff_lem_2084 P β).mp h')), hq,
        ite_eq_right_of_eq_false _ _ (eq_false h)]
      simpa using hK.aux_sym_5399 β 1 one_ne_zero
  have h_step_3624 : ∀ x : aux_sym_9762 Ω F, x.aux_sym_61 (1 : F) = 0 := fun x => by
    simpa using k.aux_sym_5632.fld_124 Ω F x 1 one_ne_zero
  refine ⟨⟨aux_sym_8036, fun β => ?_, fun i P₁ P₂ => by rw [aux_sym_6589 ⟨i, P₁⟩, aux_sym_6589 ⟨i, P₂⟩], ?_⟩, fun i => ?_⟩
  ·
    rw [hq, hq]
    by_cases h : β ∈ P ∨ S.aux_sym_2786 β ∈ P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (iff_of_finset_lem.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h), S.aux_sym_5386]
      have aux_sym_2439 : M.par β + ω * M.par (S.aux_sym_2786 β) ≠ 0 := by
        have := aux_sym_8036 β
        rwa [hq, ite_eq_left_of_eq_true _ _ (eq_true h)] at this
      have he : M.par (S.aux_sym_2786 β) + ω * M.par β = ω * (M.par β + ω * M.par (S.aux_sym_2786 β)) := by
        rw [mul_add, ← mul_assoc, aux_eq_lem_14979 hω, one_mul, add_comm]
      rw [he, mul_div_assoc, div_self aux_sym_2439, mul_one]
      exact aux_mem_lem_1073 M β hω
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (iff_of_finset_lem.mp h')), ite_eq_right_of_eq_false _ _ (eq_false h),
        div_one]
      exact aux_mem_lem_1073 M β (Or.inl rfl)
  ·
    have hfin : ∀ β, {x : aux_sym_9762 Ω F | x.aux_sym_61 (q β) ≠ 0}.Finite := fun β => by
      simpa using ((aux_sym_3262.mul L Ω F t hB X b S M hM).1 (q β) (aux_sym_8036 β)).1.fin
    refine (Set.Finite.biUnion (Finset.finite_toSet (both P)) fun β _ => hfin β).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨M.sp x, ?_, hx⟩
    by_contra h
    rw [hq, ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((aux_iff_lem_2084 P _).mpr h')), h_step_3624] at hx
    exact hx rfl
  ·
    set D := auxDef_3210 M q i with hD
    have h_step_42762 : ∀ P' : aux_sym_9762 L (S.K i), D P' = 0 ∨ (D P' = -1 ∧ (⟨i, P'⟩ : S.aux_sym_10325) ∈ both P) := by
      intro P'
      rw [hD]
      unfold auxDef_3210 AuxNs84.auxDef_165
      split_ifs with hf
      · rw [Finsupp.ofSupportFinite_coe, aux_sym_8119 ⟨i, P'⟩]
        split_ifs with hm
        · exact Or.inr ⟨rfl, hm⟩
        · exact Or.inl (by simp)
      · exact Or.inl rfl
    have aux_sym_8921 : auxDef_3817 M q i = ∑ P' ∈ D.support, D P' := rfl
    have hsum : ∑ P' ∈ D.support, D P' = ∑ P' ∈ D.support, (-1 : ℤ) := by
      refine Finset.sum_congr rfl fun P' hP' => ?_
      rcases h_step_42762 P' with h | h
      · exact absurd h (Finsupp.mem_support_iff.mp hP')
      · exact h.1
    have hcard : D.support.card ≤ S.val i := by
      unfold AuxNs5357.val
      refine Finset.card_le_card_of_injOn (fun P' => (⟨i, P'⟩ : S.aux_sym_10325)) ?_ ?_
      · intro P' hP'
        rcases h_step_42762 P' with h | h
        · exact absurd h (Finsupp.mem_support_iff.mp hP')
        · rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨mem_of_finset_lem_90 hP ((aux_iff_lem_2084 P _).mp h.2), rfl⟩
      · intro P₁ _ P₂ _ h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    rw [aux_sym_8921, hsum, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, neg_le_neg_iff]
    exact_mod_cast hcard

end aux_sym_5167.AuxNs6225.AuxNs18
