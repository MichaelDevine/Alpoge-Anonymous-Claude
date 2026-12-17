import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_1999 : auxDef_5769 := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM hS μ aux_sym_3731 μ1 hμ
  have sk := T.loc.skel L S
  have en : ∀ {β}, β ∈ S.aux_sym_1207 ↔ β ∈ S.aux_decl_114 ∧ 0 < S.d β.1 := Finset.mem_filter
  have fa : ∀ β ∈ S.aux_sym_1207, S.val (S.aux_sym_2786 β).1 = 2 ∧ S.aux_sym_3399 β ∈ S.aux_sym_1207 := fun β h => (sk.2.2.2.2.1 hS β (en.1 h).1).2 h
  have fb := fun β h => sk.2.2.2.1 β (en.1 h).1 (fa β h).1
  have d0 : ∀ β ∈ S.aux_sym_1207, S.d (S.aux_sym_2786 β).1 = 0 := fun β h =>
    (hS.2 _ (S.aux_sym_1375.mpr (en.1 h).1)).mpr (by rw [S.aux_sym_5386]; exact (en.1 h).2)
  have ne : ∀ β ∈ S.aux_sym_1207, S.aux_sym_2786 β ∉ S.aux_sym_1207 := fun β h h' => by
    have := (en.1 h').2
    rw [d0 β h] at this
    exact lt_irrefl _ this
  obtain ⟨E, aux_sym_10280, E2, -, -⟩ := aux_decl_989 S.aux_sym_3399 S.aux_sym_1207 (fun β h => (fa β h).2) (fun β h => (fb β h).2.2.1)
    (fun β h => (fb β h).2.1) (fun _ => True) fun _ _ => .inl trivial
  have hE : S.finsetDef_220 E := fun β h => ⟨(en.1 (aux_sym_10280 h)).1, fun h' => ne β (aux_sym_10280 h) (aux_sym_10280 h')⟩
  have μb : b.1 μ ≠ 0 := (map_ne_zero _).mpr aux_sym_3731
  have mid : ∀ β ∈ E, M.aux_sym_7899 b.1 β μ := fun β h => ⟨μ1, fun hn => by
    have x1 := (T.loc.coord L Ω F t hB X b S M hM β).2.2.1
    have x0 : M.v (S.aux_sym_2786 β).1 (M.par β) ≠ 0 := (map_ne_zero _).mpr fun h => by simp [h] at x1
    exact not_le.mp fun h' => (hμ β hn).not_ge ((iff_of_nnreal_lem_7 x0 μb).mpr h')⟩
  obtain ⟨S₁, M₁, e, new, h₁, R, hm⟩ := T.aux_sym_6199.insert L Ω F t hB X b S M hM E (fun _ => μ) hE mid
  obtain ⟨r1, -, r2⟩ := T.aux_sym_6199.refined L Ω F S S₁ M M₁ e E new hE R
  have s1 := T.loc.skel L S₁
  let U : Set S₁.ι := e.ι '' {i | S.d i = 0}
  have aux_sym_4540 : ∀ β : S.aux_sym_10325, (e.up β).1 ∈ U ↔ S.d β.1 = 0 := fun β => by
    rw [e.fst]
    exact e.ι.injective.mem_set_image
  have aux_sym_9513 : ∀ β ∈ E, new β ∉ U := fun β h ⟨i, _, hi⟩ => (R.aux_sym_2695 β h).1 i hi
  have aux_sym_4684 : ∀ β : S.aux_sym_10325, S₁.d (e.up β).1 = S.d β.1 := fun β => by rw [e.fst, r1]
  have aux_sym_8256 : ∀ β ∈ S.aux_sym_1207, (e.up β).1 ∉ U := fun β h h' => (en.1 h).2.ne' ((aux_sym_4540 β).1 h')
  have aux_sym_5336 : ∀ β ∈ S.aux_sym_1207, β ∉ E → S₁.aux_sym_2786 (e.up β) = e.up (S.aux_sym_2786 β) := fun β h h' =>
    R.keep β h' fun h'' => ne β h (aux_sym_10280 h'')
  have aux_sym_3657 : ∀ β ∈ S.aux_sym_1207, β ∉ E → S₁.aux_sym_3399 (e.up β) = S₁.aux_sym_2786 (e.up (S.aux_sym_2786 (S.aux_sym_3399 β))) ∧
      S₁.aux_sym_3399 (S₁.aux_sym_2786 (e.up (S.aux_sym_2786 (S.aux_sym_3399 β)))) = e.up β := fun β h h' => by
    obtain ⟨f1, f2, -, aux_sym_9157⟩ := fb β h
    have tt := (aux_sym_9157 _ (S.aux_sym_1375.mpr f1)).mpr (.inr rfl)
    have aux_sym_2416 : S₁.val (S₁.aux_sym_2786 (e.up β)).1 = 2 := by rw [aux_sym_5336 β h h', e.fst, R.val, (fa β h).1]
    obtain ⟨-, -, aux_sym_8244, aux_sym_10718⟩ := s1.2.2.2.1 _ ((R.nodes β).mpr (en.1 h).1) aux_sym_2416
    have : S₁.aux_sym_3399 (e.up β) = S₁.aux_sym_2786 (e.up (S.aux_sym_2786 (S.aux_sym_3399 β))) := by
      rcases (aux_sym_10718 _ ((R.nodes _).mpr (S.aux_sym_1375.mpr f1))).mp (by rw [aux_sym_5336 β h h', e.fst, e.fst, tt]) with h2 | h2
      · exact (f2 (S.aux_sym_9172 (e.up.injective (h2.trans (aux_sym_5336 β h h'))))).elim
      · rw [h2, S₁.aux_sym_5386]
    exact ⟨this, this ▸ aux_sym_8244⟩
  have aux_sym_9634 : ∀ β ∈ S.aux_sym_1207, β ∉ E → S.aux_sym_3399 β ∈ E := fun β h h' => by
    by_contra h2
    exact h' ((E2 β h).mpr h2)
  have cs : ∀ γ ∈ S₁.aux_decl_114, γ.1 ∉ U → (∃ β ∈ S.aux_sym_1207, γ = e.up β) ∨
      ∃ β ∈ E, γ.1 = new β ∧ (γ = S₁.aux_sym_2786 (e.up β) ∨ γ = S₁.aux_sym_2786 (e.up (S.aux_sym_2786 β))) := fun γ hγ h => by
    rcases R.all γ.1 with ⟨i, hi⟩ | ⟨β, hβ, hi⟩
    · obtain ⟨β, rfl⟩ := e.aux_sym_1139 γ i hi.symm
      exact .inl ⟨β, en.2 ⟨(R.nodes β).mp hγ, (hS.1 _).1.lt_of_ne' fun h' => h ((aux_sym_4540 β).2 h')⟩, rfl⟩
    · exact .inr ⟨β, hβ, hi.symm, ((r2 β hβ).2 γ hγ).mp hi.symm⟩
  have two : ∀ i ∈ U, aux_sym_2928 L (S₁.K i) = 0 ∧ S₁.val i = 2 := by
    rintro _ ⟨i, hi, rfl⟩
    have aux_sym_6713 := (hS.1 i).2 hi
    have := sk.1 i
    rw [hi, aux_sym_6713] at this
    rw [e.aux_sym_2928, R.val]
    exact ⟨aux_sym_6713, by omega⟩
  have alt : ∀ γ ∈ S₁.aux_decl_114, γ.1 ∉ U → (S₁.d γ.1 = 0 ↔ 0 < S₁.d (S₁.next U γ).1) := fun γ hγ h => by
    rcases cs γ hγ h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, rfl | rfl⟩
    · refine iff_of_false (by rw [aux_sym_4684]; exact (en.1 hβ).2.ne') (not_lt.mpr (le_of_eq ?_))
      by_cases h' : β ∈ E
      · rw [AuxNs5357.next, if_neg (by rw [(R.cut β h').1]; exact aux_sym_9513 β h'), (R.cut β h').1, (r2 β h').1]
      · rw [AuxNs5357.next, if_pos (by rw [aux_sym_5336 β hβ h']; exact (aux_sym_4540 _).2 (d0 β hβ)), (aux_sym_3657 β hβ h').1,
          (R.cut _ (aux_sym_9634 β hβ h')).2, (r2 _ (aux_sym_9634 β hβ h')).1]
    · refine iff_of_true (by rw [hi, (r2 β hβ).1]) ?_
      rw [AuxNs5357.next, S₁.aux_sym_5386, if_neg (aux_sym_8256 β (aux_sym_10280 hβ)), aux_sym_4684]
      exact (en.1 (aux_sym_10280 hβ)).2
    · refine iff_of_true (by rw [hi, (r2 β hβ).1]) ?_
      have := (aux_sym_3657 _ (fa β (aux_sym_10280 hβ)).2 ((E2 β (aux_sym_10280 hβ)).mp hβ)).2
      rw [(fb β (aux_sym_10280 hβ)).2.2.1] at this
      rw [AuxNs5357.next, S₁.aux_sym_5386, if_pos ((aux_sym_4540 _).2 (d0 β (aux_sym_10280 hβ))), this, aux_sym_4684]
      exact (en.1 (fa β (aux_sym_10280 hβ)).2).2
  have aux_sym_1933 : S₁.auxDef_162 := fun i => by
    rcases R.all i with ⟨j, rfl⟩ | ⟨β, hβ, rfl⟩
    · rw [r1, e.aux_sym_2928]
      exact hS.1 j
    · exact ⟨(r2 β hβ).1.ge, fun _ => (R.aux_sym_2695 β hβ).2.1⟩
  have ap : S₁.AuxNs2807 U := by
    rintro γ hγ ⟨i, hi, hi'⟩
    obtain ⟨β, rfl⟩ := e.aux_sym_1139 γ i hi'.symm
    have n1 := (R.nodes β).mp hγ
    have aux_sym_9003 : S.aux_sym_2786 β ∈ S.aux_sym_1207 := en.2 ⟨S.aux_sym_1375.mpr n1, (hS.2 β n1).mp ((aux_sym_4540 β).1 ⟨i, hi, hi'⟩)⟩
    by_cases h' : S.aux_sym_2786 β ∈ E
    · have := (R.cut _ h').2
      rw [S.aux_sym_5386] at this
      rw [this]
      exact aux_sym_9513 _ h'
    · have := aux_sym_5336 _ aux_sym_9003 h'
      rw [S.aux_sym_5386] at this
      rw [← this, S₁.aux_sym_5386]
      exact aux_sym_8256 _ aux_sym_9003
  refine ⟨S₁, M₁, U, h₁, ⟨fun i h => ⟨(two i h).1, .inr (two i h).2⟩, ap, fun γ hγ h _ h' => ?_⟩,
    fun i h => (two i h).2, aux_sym_1933, alt, fun γ hγ γ' hγ' aux_sym_8036 h1 h2 h3 => ?_, fun γ hγ => ?_⟩
  · have := alt γ hγ fun h2 => ap γ hγ h2 h
    rw [AuxNs5357.next, if_pos h, h'] at this
    rcases (aux_sym_1933 γ.1).1.lt_or_eq with h3 | h3
    · exact h3.ne' (this.mpr h3)
    · exact (this.mp h3.symm).ne h3
  · rcases cs γ hγ h2 with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, h4⟩
    · exact ((en.1 hβ).2.ne' (aux_sym_4684 β ▸ h3)).elim
    · have a1 := aux_sym_8256 β (aux_sym_10280 hβ)
      have a2 := (aux_sym_4540 _).2 (d0 β (aux_sym_10280 hβ))
      rcases ((r2 β hβ).2 γ' hγ').mp (h1 ▸ hi) with h5 | h5 <;> rcases h4 with h4 | h4
      · exact (aux_sym_8036 (h4.trans h5.symm)).elim
      · rw [h4, h5, S₁.aux_sym_5386, S₁.aux_sym_5386]
        exact iff_of_true a2 a1
      · rw [h4, h5, S₁.aux_sym_5386, S₁.aux_sym_5386]
        exact iff_of_false a1 (not_not.mpr a2)
      · exact (aux_sym_8036 (h4.trans h5.symm)).elim
  · obtain ⟨n1, aux_sym_6544⟩ := Finset.mem_filter.mp hγ
    have hU : γ.1 ∉ U := by
      rintro ⟨i, hi, hi'⟩
      rw [← hi', r1, hi] at aux_sym_6544
      exact lt_irrefl _ aux_sym_6544
    rcases cs γ n1 hU with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, -⟩
    · by_cases h' : β ∈ E
      · rw [if_neg (by rw [(R.cut β h').1]; exact aux_sym_9513 β h'), AuxStruct121.aux_sym_272, (R.cut β h').1, R.par]
        have := (hm β h').1.alg_hom_eq_lem_238 aux_sym_3731 0
        rw [map_zero, sub_zero, map_zero] at this
        rw [this, max_eq_left zero_le]
      · rw [if_pos (by rw [aux_sym_5336 β hβ h']; exact (aux_sym_4540 _).2 (d0 β hβ)), AuxStruct121.aux_sym_272, aux_sym_5336 β hβ h', e.fst, e.v, R.par]
        exact hμ β (en.1 hβ).1
    · rw [hi, (r2 β hβ).1] at aux_sym_6544
      exact (lt_irrefl _ aux_sym_6544).elim

end aux_sym_5167.AuxNs6225.Loc
