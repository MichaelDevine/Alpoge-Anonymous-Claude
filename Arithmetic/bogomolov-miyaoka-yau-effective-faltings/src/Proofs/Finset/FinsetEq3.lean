import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open scoped Classical

namespace FinsetNs3

variable {L : Type} [Field L] (S : AuxNs5357 L) (T : Set S.ι)

theorem aux_sym_2599 (β : S.aux_sym_10325) : (S.aux_sym_2786 (S.aux_sym_3399 β)).1 = (S.aux_sym_2786 β).1 := by
  unfold AuxNs5357.aux_sym_3399
  split_ifs with h
  · exact h.choose_spec.2.2
  · rfl

theorem aux_sym_2243 (β : S.aux_sym_10325) : S.aux_sym_3399 β = β ∨ S.aux_sym_3399 β ∈ S.aux_decl_114 := by
  unfold AuxNs5357.aux_sym_3399
  split_ifs with h
  · exact Or.inr h.choose_spec.1
  · exact Or.inl rfl

theorem aux_mem_lem_1248 {γ : S.aux_sym_10325} (h : (S.aux_sym_2786 γ).1 ≠ γ.1) : γ ∈ S.aux_decl_114 :=
  S.aux_iff_lem_1779.mpr fun e => h (by rw [e])

variable {S T}

theorem aux_sym_10897 (hK : auxDef_11286) (hT : S.AuxStruct234 T) {η γ : S.aux_sym_10325} (hη : η ∈ S.aux_decl_114) (hj : (S.aux_sym_2786 η).1 ∈ T)
    (hγ : γ ∈ S.aux_decl_114) (he : (S.aux_sym_2786 γ).1 = (S.aux_sym_2786 η).1) : γ = η ∨ γ = S.aux_sym_3399 η := by
  rcases (hT.small _ hj).2 with h1 | h2
  · left
    have h_step_48525 : S.val (S.aux_sym_2786 η).1 ≤ 1 := by omega
    unfold AuxNs5357.val at h_step_48525
    exact S.aux_sym_9172 (Finset.card_le_one.mp h_step_48525 _ (Finset.mem_filter.mpr ⟨S.aux_sym_1375.mpr hγ, he⟩) _
      (Finset.mem_filter.mpr ⟨S.aux_sym_1375.mpr hη, rfl⟩))
  · obtain ⟨-, -, -, hiff⟩ := (hK L S).2.2.2.1 η hη h2
    rcases (hiff (S.aux_sym_2786 γ) (S.aux_sym_1375.mpr hγ)).mp he with h | h
    · exact Or.inl (S.aux_sym_9172 h)
    · exact Or.inr (S.aux_sym_9172 h)

theorem aux_lem_17329 (hT : S.AuxStruct234 T) {i : S.ι} (hi : i ∈ T) : ∃ γ ∈ S.aux_decl_114, γ.1 = i := by
  have h : 0 < S.val i := by
    have := (hT.small i hi).2
    omega
  unfold AuxNs5357.val at h
  obtain ⟨γ, hγ⟩ := Finset.card_pos.mp h
  exact ⟨γ, (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩

theorem aux_lem_7520 (hT : S.AuxStruct234 T) {η : S.aux_sym_10325} (hη : η.1 ∉ T) (hj : (S.aux_sym_2786 η).1 ∈ T) :
    (S.aux_sym_3399 η).1 ∉ T := by
  rcases aux_sym_2243 S η with h | h
  · rw [h]; exact hη
  · intro hf
    have := hT.aux_sym_6434 (S.aux_sym_2786 (S.aux_sym_3399 η)) (S.aux_sym_1375.mpr h) (by rw [aux_sym_2599]; exact hj)
    rw [S.aux_sym_5386] at this
    exact this hf

theorem aux_lem_5806 (hT : S.AuxStruct234 T) {η : S.aux_sym_10325} (hη : η.1 ∉ T) : (S.next T η).1 ∉ T := by
  unfold AuxNs5357.next
  split_ifs with hj
  · exact aux_lem_7520 hT hη hj
  · exact hj

theorem aux_sym_4272 {η : S.aux_sym_10325} (hη : η.1 ∉ T) (hj : (S.aux_sym_2786 η).1 ∈ T) : η ∈ S.aux_decl_114 :=
  aux_mem_lem_1248 S fun e => hη (by rw [← e]; exact hj)

theorem aux_eq_lem_306 {η : S.aux_sym_10325} (hj : (S.aux_sym_2786 η).1 ∈ T) : S.next T η = S.aux_sym_3399 η := by
  unfold AuxNs5357.next; rw [if_pos hj]

theorem aux_eq_lem_1853 {η : S.aux_sym_10325} (hj : (S.aux_sym_2786 η).1 ∉ T) : S.next T η = S.aux_sym_2786 η := by
  unfold AuxNs5357.next; rw [if_neg hj]

theorem aux_eq_lem_3993 (hK : auxDef_11286) (hT : S.AuxStruct234 T) {η : S.aux_sym_10325} (hη : η.1 ∉ T) :
    S.next T (S.next T η) = η := by
  by_cases hj : (S.aux_sym_2786 η).1 ∈ T
  · have h2 : (S.aux_sym_2786 (S.aux_sym_3399 η)).1 ∈ T := by rw [aux_sym_2599]; exact hj
    rw [aux_eq_lem_306 hj, aux_eq_lem_306 h2]
    rcases aux_sym_2243 S η with h | h
    · rw [h, h]
    · rcases aux_sym_10897 hK hT h h2 (aux_sym_4272             hη hj) (aux_sym_2599 S η).symm with h' | h'
      · rw [← h', ← h']
      · exact h'.symm
  · rw [aux_eq_lem_1853 hj, aux_eq_lem_1853 (by rw [S.aux_sym_5386]; exact hη), S.aux_sym_5386]

def aux_sym_4357 {γ : S.aux_sym_10325} (h : γ.1 ∉ T) : Σ i : {i // i ∉ T}, aux_sym_9762 L (S.K i.1) := ⟨⟨γ.1, h⟩, γ.2⟩

theorem aux_sym_10854 : Function.Injective (S.aux_sym_4038 T) := by
  rintro ⟨⟨i, hi⟩, P⟩ ⟨⟨j, hj⟩, Q⟩ h
  simp only [AuxNs5357.aux_sym_4038, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  rfl

def auxDef_2200 (hT : S.AuxStruct234 T) (β : Σ i : {i // i ∉ T}, aux_sym_9762 L (S.K i.1)) : Σ i : {i // i ∉ T}, aux_sym_9762 L (S.K i.1) :=
  aux_sym_4357 (aux_lem_5806 hT (η := S.aux_sym_4038 T β) β.1.2)

def aux_sym_310 (hK : auxDef_11286) (hT : S.AuxStruct234 T) : S.AuxNs4597 T where
  aux_sym_2786 := auxDef_2200 hT
  pos := by
    obtain ⟨i⟩ := S.pos
    by_cases hi : i ∈ T
    · obtain ⟨γ, hγ, rfl⟩ := aux_lem_17329 hT hi
      exact ⟨⟨_, hT.aux_sym_6434 γ hγ hi⟩⟩
    · exact ⟨⟨i, hi⟩⟩
  aux_sym_5386 β := by
    apply aux_sym_10854
    exact aux_eq_lem_3993 hK hT (η := S.aux_sym_4038 T β) β.1.2
  fin := by
    refine (Set.Finite.preimage (f := S.aux_sym_4038 T) (Set.injOn_of_injective aux_sym_10854)
      S.aux_decl_114.finite_toSet).subset fun β hβ => ?_
    by_contra hn
    apply hβ
    have h0 : S.aux_sym_2786 (S.aux_sym_4038 T β) = S.aux_sym_4038 T β := S.aux_iff_lem_272.mp hn
    apply aux_sym_10854
    show S.next T (S.aux_sym_4038 T β) = S.aux_sym_4038 T β
    rw [aux_eq_lem_1853 (by rw [h0]; exact β.1.2), h0]
  other β h hc := by
    have aux_sym_6589 : (S.next T (S.aux_sym_4038 T β)).1 = (S.aux_sym_4038 T β).1 := congrArg Subtype.val hc
    have aux_sym_8036 : S.next T (S.aux_sym_4038 T β) ≠ S.aux_sym_4038 T β := fun e => h (aux_sym_10854 e)
    by_cases hj : (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 ∈ T
    · rw [aux_eq_lem_306 hj] at aux_sym_6589 aux_sym_8036
      exact hT.aux_sym_1207 _ (aux_sym_4272 (η := S.aux_sym_4038 T β) β.1.2 hj) hj aux_sym_8036 aux_sym_6589
    · rw [aux_eq_lem_1853 hj] at aux_sym_6589 aux_sym_8036
      exact S.other _ aux_sym_8036 aux_sym_6589
  spec _ := rfl

theorem aux_iff_lem_398 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (M : AuxStruct121 Ω F S) (i : S.ι) (x : aux_sym_9762 Ω F) :
    M.aux_sym_348 i x ↔ (M.sp x).1 = i ∨ (S.aux_sym_2786 (M.sp x)).1 = i := by
  constructor
  · rintro ⟨γ, rfl, h | h⟩
    · exact Or.inl (by rw [h])
    · right; rw [h, S.aux_sym_5386]
  · rintro (h | h)
    · exact ⟨M.sp x, h, Or.inl rfl⟩
    · exact ⟨S.aux_sym_2786 (M.sp x), h, Or.inr (S.aux_sym_5386 _).symm⟩

theorem aux_sym_110 (hK : auxDef_11286) (hT : S.AuxStruct234 T) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    (M : AuxStruct121 Ω F S) (x : aux_sym_9762 Ω F) : ∃ s : S.aux_sym_10325, s.1 ∉ T ∧ ∀ η : S.aux_sym_10325, η.1 ∉ T →
      ((s = η ∨ s = S.next T η) ↔ if (S.aux_sym_2786 η).1 ∈ T then M.aux_sym_348 (S.aux_sym_2786 η).1 x else M.Over x η) := by
  by_cases h0 : (M.sp x).1 ∈ T
  · obtain ⟨δ, hδ, aux_sym_6035⟩ := aux_lem_17329 hT h0
    have h_step_50908 : δ.1 ∈ T := by rw [aux_sym_6035]; exact h0
    refine ⟨S.aux_sym_2786 δ, hT.aux_sym_6434 δ hδ h_step_50908, fun η hη => ?_⟩
    by_cases hj : (S.aux_sym_2786 η).1 ∈ T
    · rw [if_pos hj, aux_iff_lem_398, aux_eq_lem_306 hj]
      constructor
      · rintro (h | h)
        · left; rw [← aux_sym_6035, ← h, S.aux_sym_5386]
        · left; rw [← aux_sym_6035, ← aux_sym_2599 S η, ← h, S.aux_sym_5386]
      · intro h
        have hd : (S.aux_sym_2786 (S.aux_sym_2786 δ)).1 = (S.aux_sym_2786 η).1 := by
          rw [S.aux_sym_5386, aux_sym_6035]
          rcases h with h | h
          · exact h
          · by_cases hm : M.sp x ∈ S.aux_decl_114
            · have : (S.aux_sym_2786 (M.sp x)).1 ∈ T := by rw [h]; exact hj
              exact absurd this (hT.aux_sym_6434 _ hm h0)
            · rw [S.aux_iff_lem_272.mp hm] at h; exact h
        exact aux_sym_10897 hK hT (aux_sym_4272 hη hj) hj (S.aux_sym_1375.mpr hδ) hd
    · rw [if_neg hj, aux_eq_lem_1853 hj]
      show _ ↔ (M.sp x = η ∨ M.sp x = S.aux_sym_2786 η)
      constructor
      · rintro (h | h)
        · exact absurd (by rw [← h, S.aux_sym_5386]; exact h_step_50908) hj
        · exact absurd (by rw [← S.aux_sym_9172 h]; exact h_step_50908) hη
      · rintro (h | h)
        · exact absurd (by rw [← h]; exact h0) hη
        · exact absurd (by rw [← h]; exact h0) hj
  · refine ⟨M.sp x, h0, fun η hη => ?_⟩
    by_cases hj : (S.aux_sym_2786 η).1 ∈ T
    · rw [if_pos hj, aux_iff_lem_398, aux_eq_lem_306 hj]
      constructor
      · rintro (h | h)
        · right; rw [h]
        · right; rw [h, aux_sym_2599]
      · rintro (h | h)
        · exact absurd (by rw [h]; exact hj) h0
        · exact aux_sym_10897 hK hT (aux_sym_4272 hη hj) hj (aux_sym_4272 h0 (by rw [h]; exact hj)) h
    · rw [if_neg hj, aux_eq_lem_1853 hj]
      exact Iff.rfl

end FinsetNs3

open FinsetNs3 in
theorem aux_lem_8242 : auxDef_1907 := by
  intro hK L Ω F _ _ _ _ S T hT
  refine ⟨aux_sym_310 hK hT, fun i hi => ?_, fun M => ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := aux_lem_17329 hT hi
    exact ⟨aux_sym_4357 (γ := S.aux_sym_2786 γ) (hT.aux_sym_6434 γ hγ hi), by show (S.aux_sym_2786 (S.aux_sym_2786 γ)).1 = γ.1; rw [S.aux_sym_5386]⟩
  · have h := fun x => aux_sym_110 hK hT M x
    choose s hs h_step_24146 using h
    refine ⟨fun x => aux_sym_4357 (hs x), fun p β x => ?_⟩
    show aux_sym_4357 (hs x) = β ∨ aux_sym_4357 (hs x) = auxDef_2200 hT β ↔ _
    rw [← h_step_24146 x (S.aux_sym_4038 T β) β.1.2]
    constructor
    · rintro (h | h)
      · left; exact congrArg (S.aux_sym_4038 T) h
      · right; exact congrArg (S.aux_sym_4038 T) h
    · rintro (h | h)
      · left; exact aux_sym_10854 h
      · right; exact aux_sym_10854 h

end aux_sym_5167.AuxNs6291.AuxNs2339
