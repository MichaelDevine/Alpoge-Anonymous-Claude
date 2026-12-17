import Proofs.Finset.FinsetEq3

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open scoped Classical

open FinsetNs3 in
theorem aux_lem_1929 : auxDef_13622 := by
  intro _ _ h_step_42762 h_step_48966 hDL L Ω F _ _ _ _ _ _ t hB X b S M hM T hT
  obtain ⟨D, hcov, aux_sym_2720⟩ := h_step_48966 L Ω F S T hT
  obtain ⟨sp, aux_sym_3171⟩ := aux_sym_2720 M
  obtain ⟨p, hp⟩ := h_step_42762 L Ω F t hB X b S M hM T hT
  obtain ⟨h_step_44231, h_step_46109⟩ := hDL L Ω F t hB X b S M hM T D sp p hT hcov (aux_sym_3171 p)
  have h_step_12914 := hM.toAuxStruct159
  have h_step_40288 : ∀ β : D.auxDef_223.aux_sym_10325, (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 ∈ T → (M.aux_sym_310 D sp p).par β = p (S.aux_sym_4038 T β) :=
    fun β h => if_pos h
  have h_step_29416 : ∀ β : D.auxDef_223.aux_sym_10325, (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 ∉ T → (M.aux_sym_310 D sp p).par β = M.par (S.aux_sym_4038 T β) :=
    fun β h => if_neg h
  have hfv : ∀ η : S.aux_sym_10325, η ∈ S.aux_decl_114 → (S.aux_sym_2786 η).1 ∈ T → S.aux_sym_3399 η ≠ η → ∃ c : Ω, M.v (S.aux_sym_3399 η).1 (p η) = b.1 c ∧
      c ≠ 0 ∧ b.1 c < 1 ∧ aux_sym_6360 (b.1 c) = M.aux_decl_49 η ∧ p η * p (S.aux_sym_3399 η) = algebraMap Ω F c := by
    intro η hη hj aux_sym_8036
    obtain ⟨c, hc0, hc1, hlg, hpc⟩ := (hp η hη hj).2 aux_sym_8036
    have aux_sym_875 : S.aux_sym_3399 η ∈ S.aux_decl_114 := (aux_sym_2243 S η).resolve_left aux_sym_8036
    have h_step_17731 : (S.aux_sym_2786 (S.aux_sym_3399 η)).1 ∈ T := by rw [aux_sym_2599]; exact hj
    have h1 : M.v (S.aux_sym_3399 η).1 (p (S.aux_sym_3399 η)) = 1 := ((hp _ aux_sym_875 h_step_17731).1).2.1
    refine ⟨c, ?_, hc0, hc1, hlg, hpc⟩
    have := congrArg (M.v (S.aux_sym_3399 η).1) hpc
    rw [Valuation.map_mul, h1, mul_one, h_step_12914.ext] at this
    exact this
  have h_step_12489 : ∀ β : D.auxDef_223.aux_sym_10325, (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 ∈ T →
      (β ∈ D.auxDef_223.aux_decl_114 ↔ S.aux_sym_3399 (S.aux_sym_4038 T β) ≠ S.aux_sym_4038 T β) := by
    intro β hj
    have hf : S.aux_sym_4038 T (D.aux_sym_2786 β) = S.aux_sym_3399 (S.aux_sym_4038 T β) := (D.spec β).trans (aux_eq_lem_306 hj)
    rw [D.auxDef_223.aux_iff_lem_1779]
    constructor
    · intro h e; apply h; apply aux_sym_10854; exact hf.trans e
    · intro h e; apply h; rw [← hf]; exact congrArg (S.aux_sym_4038 T) e
  have h_step_24847 : ∀ β : D.auxDef_223.aux_sym_10325, (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 ∉ T → (β ∈ D.auxDef_223.aux_decl_114 ↔ S.aux_sym_4038 T β ∈ S.aux_decl_114) := by
    intro β hj
    have hf : S.aux_sym_4038 T (D.aux_sym_2786 β) = S.aux_sym_2786 (S.aux_sym_4038 T β) := (D.spec β).trans (aux_eq_lem_1853 hj)
    rw [D.auxDef_223.aux_iff_lem_1779, S.aux_iff_lem_1779]
    constructor
    · intro h e; apply h; apply aux_sym_10854; exact hf.trans e
    · intro h e; apply h; rw [← hf]; exact congrArg (S.aux_sym_4038 T) e
  let e : (M.aux_sym_310 D sp p).AuxNs79 M :=
    { ι := ⟨Subtype.val, Subtype.val_injective⟩
      up := ⟨S.aux_sym_4038 T, aux_sym_10854⟩
      fst := fun _ => rfl
      aux_sym_1139 := by
        intro β' i h
        obtain ⟨j, P⟩ := β'
        obtain ⟨i, hi⟩ := i
        change j = i at h
        subst h
        exact ⟨⟨⟨_, hi⟩, P⟩, rfl⟩
      aux_sym_2928 := fun _ => rfl
      v := fun _ => rfl
      ord := fun _ _ => rfl }
  have h_step_16348 : AuxStruct159 b.1 (M.aux_sym_310 D sp p).toAuxStruct285 :=
    { ext := fun i c => h_step_12914.ext i.1 c
      inj := fun i j h => Subtype.ext (h_step_12914.inj (h : M.v i.1 = M.v j.1))
      aux_sym_3771 := fun i => h_step_12914.aux_sym_3771 i.1
      aux_sym_6601 := fun i => h_step_12914.aux_sym_6601 i.1
      aux_sym_4371 := fun i => h_step_12914.aux_sym_4371 i.1
      aux_sym_2057 := fun i => h_step_12914.aux_sym_2057 i.1
      fld_1338 := fun i => h_step_12914.fld_1338 i.1
      frame := fun i => h_step_12914.frame i.1 }
  have aux_sym_5649 : ∀ β : D.auxDef_223.aux_sym_10325, (M.aux_sym_310 D sp p).par β ∈ (M.aux_sym_310 D sp p).AuxStruct4 β ∧
      β.2.aux_sym_61 ((M.aux_sym_310 D sp p).red β.1 ((M.aux_sym_310 D sp p).par β)) = 1 ∧
      (β ∈ D.auxDef_223.aux_decl_114 → ∃ c, c ≠ 0 ∧ b.1 c < 1 ∧
        (M.aux_sym_310 D sp p).par β * (M.aux_sym_310 D sp p).par (D.auxDef_223.aux_sym_2786 β) = algebraMap Ω F c) := by
    intro β
    by_cases hj : (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 ∈ T
    · have hf : S.aux_sym_4038 T (D.aux_sym_2786 β) = S.aux_sym_3399 (S.aux_sym_4038 T β) := (D.spec β).trans (aux_eq_lem_306 hj)
      have hη := aux_sym_4272 (η := S.aux_sym_4038 T β) β.1.2 hj
      obtain ⟨⟨hs1, aux_sym_4074, h_step_49251⟩, -⟩ := hp _ hη hj
      have h_step_38136 : M.v (S.aux_sym_3399 (S.aux_sym_4038 T β)).1 (p (S.aux_sym_4038 T β)) ≤ 1 := by
        by_cases aux_sym_8036 : S.aux_sym_3399 (S.aux_sym_4038 T β) = S.aux_sym_4038 T β
        · rw [aux_sym_8036, aux_sym_4074]
        · obtain ⟨c, hc, -, hc1, -⟩ := hfv _ hη hj aux_sym_8036
          rw [hc]; exact hc1.le
      rw [h_step_40288 β hj]
      refine ⟨⟨fun x hx => hs1 x (((aux_sym_3171 p β x).trans (iff_of_eq (if_pos hj))).mp hx), aux_sym_4074.le, ?_⟩, h_step_49251, ?_⟩
      · change M.v (S.aux_sym_4038 T (D.aux_sym_2786 β)).1 (p (S.aux_sym_4038 T β)) ≤ 1
        rw [hf]; exact h_step_38136
      · intro hb
        obtain ⟨c, -, hc0, hc1, -, hpc⟩ := hfv _ hη hj ((h_step_12489 β hj).mp hb)
        have hj2 : (S.aux_sym_2786 (S.aux_sym_4038 T (D.aux_sym_2786 β))).1 ∈ T := by rw [hf, aux_sym_2599]; exact hj
        refine ⟨c, hc0, hc1, ?_⟩
        change p (S.aux_sym_4038 T β) * (M.aux_sym_310 D sp p).par (D.aux_sym_2786 β) = _
        rw [h_step_40288 _ hj2, hf]
        exact hpc
    · have hf : S.aux_sym_4038 T (D.aux_sym_2786 β) = S.aux_sym_2786 (S.aux_sym_4038 T β) := (D.spec β).trans (aux_eq_lem_1853 hj)
      obtain ⟨⟨hs1, aux_sym_4074, h_step_49251⟩, h_step_6837, h_step_39230⟩ := hM.par (S.aux_sym_4038 T β)
      rw [h_step_29416 β hj]
      refine ⟨⟨fun x hx => hs1 x (((aux_sym_3171 p β x).trans (iff_of_eq (if_neg hj))).mp hx), aux_sym_4074, ?_⟩, h_step_6837, ?_⟩
      · change M.v (S.aux_sym_4038 T (D.aux_sym_2786 β)).1 (M.par (S.aux_sym_4038 T β)) ≤ 1
        rw [hf]; exact h_step_49251
      · intro hb
        obtain ⟨c, hc0, hc1, hpc⟩ := h_step_39230 ((h_step_24847 β hj).mp hb)
        have hj2 : (S.aux_sym_2786 (S.aux_sym_4038 T (D.aux_sym_2786 β))).1 ∉ T := by rw [hf, S.aux_sym_5386]; exact β.1.2
        refine ⟨c, hc0, hc1, ?_⟩
        change M.par (S.aux_sym_4038 T β) * (M.aux_sym_310 D sp p).par (D.aux_sym_2786 β) = _
        rw [h_step_29416 _ hj2, hf]
        exact hpc
  refine ⟨D.auxDef_223, M.aux_sym_310 D sp p, e, ⟨h_step_16348, h_step_44231, aux_sym_5649, h_step_46109⟩, ?_, ?_, fun β => D.spec β, ?_⟩
  · intro i
    constructor
    · intro h; exact ⟨⟨i, h⟩, rfl⟩
    · rintro ⟨i', rfl⟩; exact i'.2
  · show Fintype.card {i // i ∉ T} + T.ncard = Fintype.card S.ι
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Set.ncard_add_ncard_compl T, add_comm]
    congr 1
  · intro β hb
    change aux_sym_6360 (M.v (S.aux_sym_4038 T (D.aux_sym_2786 β)).1 ((M.aux_sym_310 D sp p).par β)) =
      if (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 ∈ T then M.aux_decl_49 (S.aux_sym_4038 T β) else M.aux_sym_272 (S.aux_sym_4038 T β)
    by_cases hj : (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 ∈ T
    · have hf : S.aux_sym_4038 T (D.aux_sym_2786 β) = S.aux_sym_3399 (S.aux_sym_4038 T β) := (D.spec β).trans (aux_eq_lem_306 hj)
      have hη := aux_sym_4272 (η := S.aux_sym_4038 T β) β.1.2 hj
      obtain ⟨c, hc, -, -, hlg, -⟩ := hfv _ hη hj ((h_step_12489 β hj).mp hb)
      rw [if_pos hj, hf, h_step_40288 β hj, hc, hlg]
    · have hf : S.aux_sym_4038 T (D.aux_sym_2786 β) = S.aux_sym_2786 (S.aux_sym_4038 T β) := (D.spec β).trans (aux_eq_lem_1853 hj)
      rw [if_neg hj, hf, h_step_29416 β hj]
      rfl

end aux_sym_5167.AuxNs6291.AuxNs2339
