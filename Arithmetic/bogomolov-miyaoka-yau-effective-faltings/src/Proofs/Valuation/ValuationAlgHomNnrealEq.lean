import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem eq_of_sum_lem_31 {ι : Type} {Pl : ι → Type} (o o' : Σ i, Pl i) (ho : o'.1 = o.1) (aux_sym_8036 : o' ≠ o) (f : (Σ i, Pl i) → ℤ)
    (fin : {P | f ⟨o.1, P⟩ ≠ 0}.Finite) (sum : ∑ᶠ P, f ⟨o.1, P⟩ = 0)
    (lo : ∀ γ, γ.1 = o.1 → (if γ = o then 1 else if γ = o' then -1 else 0) ≤ f γ) :
    ∀ γ, γ.1 = o.1 → f γ = if γ = o then 1 else if γ = o' then -1 else 0 := by
  obtain ⟨i, Q⟩ := o
  obtain ⟨_, Q'⟩ := o'
  obtain rfl := ho
  rintro ⟨_, P⟩ rfl
  have hq : Q' ≠ Q := fun h => aux_sym_8036 (h ▸ rfl)
  let s := fin.toFinset ∪ {Q, Q', P}
  rw [finsum_eq_sum_of_support_subset (s := s) _ fun x hx => by simp [s, Function.mem_support.mp hx]] at sum
  refine ((Finset.sum_eq_sum_iff_of_le (s := s) fun x _ => lo ⟨_, x⟩ rfl).mp ?_ P (by simp [s])).symm
  have : ∀ x, (if x = Q then 1 else if x = Q' then -1 else 0 : ℤ) =
      (if x = Q then 1 else 0) - if x = Q' then 1 else 0 := fun x => by
    by_cases h : x = Q
    · simp [h, hq.symm]
    · simp only [h, if_false]
      split_ifs <;> rfl
  simp only [sum, Sigma.mk.injEq, heq_eq_eq, true_and, this, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [s]

theorem aux_lem_18406 : auxDef_9388 := by
  intro T hb hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS β hβ hl k t ht aux_sym_5952 h1
  have hC := T.aux_sym_6199.aux_sym_5632
  have hR := T.aux_sym_6199.fld_761.mean L Ω t₀ hB
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have K := T.aux_sym_6199.fld_2705 L Ω F b.1 S M.toAuxStruct285 (T.aux_sym_6199.fld_2937 L Ω t₀ hB b) hM.toAuxStruct159
  have aux_sym_8744 := T.aux_sym_6199.form.fld_2117 L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have aux_sym_3836 := T.loc.aux_sym_766 L Ω F t₀ hB X b S M hM
  have sk := T.loc.skel L S
  obtain ⟨n1, d1⟩ := Finset.mem_filter.mp hβ
  obtain ⟨f1, f2, -, aux_sym_9157⟩ := sk.2.2.2.1 β n1 ((sk.2.2.2.2.1 hS β n1).2 hβ).1
  have tt := (aux_sym_9157 _ (S.aux_sym_1375.mpr f1)).mpr (.inr rfl)
  have d0 : S.d (S.aux_sym_2786 β).1 = 0 := (hS.2 _ (S.aux_sym_1375.mpr n1)).mpr (by rwa [S.aux_sym_5386])
  have hO := ((hb L Ω F t₀ hB X b S M hM k).1 t).mp ht
  obtain ⟨⟨aux_sym_10825, -, G2⟩, -⟩ := T.aux_sym_10060 L Ω F t₀ hB X b S M hM
  have aux_sym_6713 : ∀ γ, M.gen X γ ≠ 0 := fun γ h => aux_sym_10825.ne γ (by simp [h])
  have aux_sym_6612 : aux_decl_441 X M k (S.aux_sym_3399 β) t ≠ 0 := fun h => by simp [h, aux_sym_9762.aux_sym_210] at h1
  have v1 := (hM.aux_iff_lem_2068 (hO (S.aux_sym_3399 β)).2.1).mpr aux_sym_6612
  have t0 : t ≠ 0 := fun h => by simp [h] at v1
  have aux_sym_8380 : ∀ γ, t * M.gen X γ ^ k ≠ 0 := fun γ => mul_ne_zero t0 (pow_ne_zero _ (aux_sym_6713 γ))
  have aux_sym_4293 : ∀ γ, 0 ≤ M.aux_sym_120 Ω γ (t * M.gen X γ ^ k) +
      if γ ∈ S.aux_decl_114 then M.aux_sym_120 Ω (S.aux_sym_2786 γ) (t * M.gen X γ ^ k) else 0 := fun γ =>
    (M.aux_le_lem_10130 hC (aux_sym_8380 γ) (hO γ).1).trans_eq (hM.aux_lem_31969 hC hR hm.group γ (aux_sym_8380 γ))
  have sg : ∀ γ ∈ S.aux_decl_114, ∀ δ, M.aux_sym_120 Ω δ (t * M.gen X (S.aux_sym_2786 γ) ^ k) = M.aux_sym_120 Ω δ (t * M.gen X γ ^ k) :=
    fun γ hγ δ => by
    have c0 : ((-1) ^ k : Ω) ≠ 0 := pow_ne_zero _ (by simp)
    rw [(T.loc.fld_450 L Ω F t₀ hB X b S M hM γ hγ).1, neg_pow, mul_left_comm, show ((-1) ^ k : F) =
      algebraMap Ω F ((-1) ^ k) by simp, K.aux_sym_7718 _ _ _ ((map_ne_zero _).mpr c0) (aux_sym_8380 γ), K.aux_sym_5399 _ _ c0, zero_add]
  obtain ⟨aux_sym_8878, -, aux_sym_2249⟩ := ((T.mul L Ω F t₀ hB X b S M hM).2 _ aux_sym_10825).1 k
  have dg := (T.deg L Ω F t₀ hB X b S M hM _ aux_sym_8878).2.1 t t0 (S.aux_sym_2786 β).1
  simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, div_inv_eq_mul] at dg
  refine eq_of_sum_lem_31 _ _ tt (fun h => f2 (S.aux_sym_9172 h)) (fun γ : S.aux_sym_10325 => M.aux_sym_120 Ω γ (t * M.gen X γ ^ k)) dg.1
    (dg.2.trans ?_) fun γ hγ => ?_
  · have := (aux_sym_2249 (S.aux_sym_2786 β).1).2.1
    rw [(G2 _).1, d0, mul_zero] at this
    simpa using this
  split_ifs with a1 a2
  · rw [a1, sg β n1]
    obtain ⟨a, ha, h, hh, e⟩ := aux_sym_5952
    have s1 := (aux_sym_3836 _ f1 _ (hO _).1 v1).1
    rw [show (S.aux_sym_3399 β).2.aux_sym_61 (M.red (S.aux_sym_3399 β).1 (t * M.gen X (S.aux_sym_3399 β) ^ k)) = 1 from h1, Int.cast_one, one_mul,
      ← zpow_natCast, (aux_sym_8744 _ k t).2.1, tt, ← (aux_sym_8744 β k t).2.1, zpow_natCast] at s1
    have x0 : M.par β ≠ 0 := fun h => by simpa [h] using (co β).2.2.1
    have aux_sym_2778 := (co (S.aux_sym_2786 β)).2.2.1
    have h_step_6593 : M.v (S.aux_sym_2786 β).1 (t * M.gen X β ^ k) ≠ 0 := (map_ne_zero _).mpr (aux_sym_8380 β)
    have s2 : M.v (S.aux_sym_2786 β).1 (M.par (S.aux_sym_2786 β) * h - t * M.gen X β ^ k) < M.v (S.aux_sym_2786 β).1 (t * M.gen X β ^ k) := by
      have : M.par (S.aux_sym_2786 β) * h - t * M.gen X β ^ k = -(M.par β * a) := by rw [e]; ring
      rw [this, Valuation.map_neg, map_mul]
      refine (mul_le_of_le_one_right' ha.2.2).trans_lt (not_le.mp fun h' => ?_)
      exact (s1.trans_lt hl).not_ge ((iff_of_nnreal_lem_7 ((map_ne_zero _).mpr x0) h_step_6593).mpr h')
    have aux_sym_7098 := Valuation.map_eq_of_sub_lt _ s2
    rw [map_mul, aux_sym_2778, one_mul] at aux_sym_7098
    have h0 : h ≠ 0 := fun h' => h_step_6593 (by rw [← aux_sym_7098, h', map_zero])
    have aux_sym_9858 : M.aux_sym_120 Ω (S.aux_sym_2786 β) (M.par (S.aux_sym_2786 β) * h) = M.aux_sym_120 Ω (S.aux_sym_2786 β) (t * M.gen X β ^ k) :=
      hM.aux_eq_lem_10180 hC hR (hm.group _) _ s2
    obtain ⟨c, hc⟩ := K.scale (S.aux_sym_2786 β).1 h h0
    rw [← aux_sym_9858, K.aux_sym_7718 _ _ _ (fun h' => by simp [h'] at aux_sym_2778) h0, K.aux_sym_7887 _ _ 1 (by rwa [one_smul]), one_smul,
      (hM.par _).2.1, K.aux_sym_7887 _ _ c hc]
    have aux_sym_4813 := (aux_sym_3836 _ (S.aux_sym_1375.mpr n1) (c • h) (fun x hx => by
      rw [Algebra.smul_def]
      simpa using x.aux_sym_1014 hC.aux_sym_7194 (x.aux_sym_1816 hC.fld_124 c) (hh.1 x (M.aux_sym_5876.mp hx))) hc).1
    rw [K.smul, aux_sym_7098] at hc
    have c0 : b.1 c ≠ 0 := left_ne_zero_of_mul_eq_one hc
    have aux_sym_2697 := congrArg aux_sym_6360 hc
    have aux_sym_6643 : M.v β.1 h ≠ 0 := (map_ne_zero _).mpr h0
    have aux_sym_6329 := (iff_of_nnreal_lem_7 one_ne_zero aux_sym_6643).mpr hh.2.1
    rw [aux_lem_10854 c0 h_step_6593, aux_sym_1385] at aux_sym_2697
    rw [S.aux_sym_5386, K.smul, aux_lem_10854 c0 aux_sym_6643, ((co β).2.2.2 n1).2] at aux_sym_4813
    rw [aux_sym_1385] at aux_sym_6329
    have aux_sym_7933 := ((co β).2.2.2 n1).1
    have : ((-1 : ℤ) : ℝ) < (S.aux_sym_2786 β).2.aux_sym_61 (M.red (S.aux_sym_2786 β).1 (c • h)) :=
      lt_of_mul_lt_mul_right (by push_cast; linarith) aux_sym_7933.le
    have := Int.cast_lt.mp this
    omega
  · have := aux_sym_4293 (S.aux_sym_3399 β)
    rw [if_pos f1, K.aux_sym_7887 _ _ 1 (by rwa [one_smul]), one_smul,
      show (S.aux_sym_3399 β).2.aux_sym_61 (M.red (S.aux_sym_3399 β).1 (t * M.gen X (S.aux_sym_3399 β) ^ k)) = 1 from h1] at this
    rw [a2, sg _ f1]
    omega
  · have := aux_sym_4293 γ
    rwa [if_neg fun h => ((aux_sym_9157 γ h).mp hγ).elim a1 a2, add_zero] at this

end aux_sym_5167.AuxNs6225.Loc
