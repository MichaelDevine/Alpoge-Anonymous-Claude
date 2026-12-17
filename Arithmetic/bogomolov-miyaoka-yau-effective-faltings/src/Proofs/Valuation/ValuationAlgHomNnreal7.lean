import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_12711 : auxDef_10074 := by
  intro T hb hI hD hT L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS β hβ hl k t ht aux_sym_5952 h1 μ hμ
  have aux_sym_9748 := hT L Ω F t₀ hB X b S M hM hS β hβ hl k t ht aux_sym_5952 h1
  have hC := T.aux_sym_6199.aux_sym_5632
  have hR := T.aux_sym_6199.fld_761.mean L Ω t₀ hB
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have K := T.aux_sym_6199.fld_2705 L Ω F b.1 S M.toAuxStruct285 (T.aux_sym_6199.fld_2937 L Ω t₀ hB b) hM.toAuxStruct159
  have aux_sym_8744 := T.aux_sym_6199.form.fld_2117 L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have go := T.loc.fld_450 L Ω F t₀ hB X b S M hM
  have sk := T.loc.skel L S
  obtain ⟨n1, d1⟩ := Finset.mem_filter.mp hβ
  obtain ⟨f1, f2, -, aux_sym_9157⟩ := sk.2.2.2.1 β n1 ((sk.2.2.2.2.1 hS β n1).2 hβ).1
  have tt := (aux_sym_9157 _ (S.aux_sym_1375.mpr f1)).mpr (.inr rfl)
  have hO := ((hb L Ω F t₀ hB X b S M hM k).1 t).mp ht
  have aux_sym_6713 : ∀ γ, M.gen X γ ≠ 0 := fun γ h => (T.aux_sym_10060 L Ω F t₀ hB X b S M hM).1.1.ne γ (by simp [h])
  have aux_sym_6612 : aux_decl_441 X M k (S.aux_sym_3399 β) t ≠ 0 := fun h => by simp [h, aux_sym_9762.aux_sym_210] at h1
  have v1 := (hM.aux_iff_lem_2068 (hO (S.aux_sym_3399 β)).2.1).mpr aux_sym_6612
  have t0 : t ≠ 0 := fun h => by simp [h] at v1
  have aux_sym_8380 : ∀ γ, t * M.gen X γ ^ k ≠ 0 := fun γ => mul_ne_zero t0 (pow_ne_zero _ (aux_sym_6713 γ))
  have x0 : ∀ γ, M.par γ ≠ 0 := fun γ h => by simpa [h] using (co γ).2.2.1
  have sg : ∀ γ ∈ S.aux_decl_114, ∀ δ, M.aux_sym_120 Ω δ (t * M.gen X (S.aux_sym_2786 γ) ^ k) = M.aux_sym_120 Ω δ (t * M.gen X γ ^ k) :=
    fun γ hγ δ => by
    have c0 : ((-1) ^ k : Ω) ≠ 0 := pow_ne_zero _ (by simp)
    rw [(go γ hγ).1, neg_pow, mul_left_comm, show ((-1) ^ k : F) =
      algebraMap Ω F ((-1) ^ k) by simp, K.aux_sym_7718 _ _ _ ((map_ne_zero _).mpr c0) (aux_sym_8380 γ), K.aux_sym_5399 _ _ c0, zero_add]
  have aux_sym_4293 : ∀ γ, (M.aux_sym_120 Ω γ (t * M.gen X γ ^ k) +
      if γ ∈ S.aux_decl_114 then M.aux_sym_120 Ω (S.aux_sym_2786 γ) (t * M.gen X γ ^ k) else 0) = 0 →
      ∀ x, M.Over x γ → x.aux_sym_61 (t * M.gen X γ ^ k) = 0 := fun γ h =>
    (M.aux_iff_lem_1819 hC (aux_sym_8380 γ) (hO γ).1).mp ((hM.aux_lem_31969 hC hR hm.group γ (aux_sym_8380 γ)).trans h)
  have h_step_48525 : (S.aux_sym_3399 β).2.aux_sym_61 (M.red (S.aux_sym_3399 β).1 (t * M.gen X (S.aux_sym_3399 β) ^ k)) = 1 := h1
  have ne : S.aux_sym_2786 (S.aux_sym_3399 β) ≠ S.aux_sym_2786 β := fun h => f2 (S.aux_sym_9172 h)
  have aux_sym_7014 := aux_sym_4293 (S.aux_sym_3399 β) (by
    rw [if_pos f1, K.aux_sym_7887 _ _ 1 (by rwa [one_smul]), one_smul, h_step_48525, ← sg _ f1, aux_sym_9748 _ tt, if_neg ne, if_pos rfl]
    rfl)
  have aux_sym_7933 := ((co _).2.2.2 f1).1
  have μb : b.1 μ ≠ 0 := fun h => by simp [hμ, h, aux_sym_3619] at aux_sym_7933
  have aux_sym_3731 : μ ≠ 0 := (map_ne_zero _).mp μb
  have μ1 : b.1 μ < 1 := (iff_of_nnreal_lem_11 μb).mp (hμ ▸ aux_sym_7933)
  have aux_sym_7015 : M.aux_sym_4658 X k (S.aux_sym_2786 β).1 t = b.1 μ := by
    have aux_sym_3836 := T.loc.aux_sym_766 L Ω F t₀ hB X b S M hM _ f1
    have a1 := (aux_sym_3836 _ (hO _).1 v1).1
    have a2 := (aux_sym_3836 _ (fun x hx => x.aux_lem_32867 hC (aux_sym_8380 _) (aux_sym_7014 x hx)) (by rw [map_inv₀, v1, inv_one])).1
    rw [hM.aux_eq_lem_11444 v1, aux_sym_9762.aux_eq_lem_15486 _ hC.aux_sym_7194 ((hM.aux_iff_lem_2068 v1.le).mp v1), h_step_48525, map_inv₀, aux_eq_lem_503] at a2
    rw [h_step_48525] at a1
    have aux_sym_6643 : M.v (S.aux_sym_2786 (S.aux_sym_3399 β)).1 (t * M.gen X (S.aux_sym_3399 β) ^ k) ≠ 0 := (map_ne_zero _).mpr (aux_sym_8380 _)
    rw [← tt, ← (aux_sym_8744 _ k t).2.1, zpow_natCast]
    push_cast at a1 a2
    exact le_antisymm ((iff_of_nnreal_lem_7 μb aux_sym_6643).mp (by linarith)) ((iff_of_nnreal_lem_7 aux_sym_6643 μb).mp (by linarith))
  have aux_sym_3308 : ∀ γ, (∀ x, M.Over x γ → x.aux_sym_61 (t * M.gen X γ ^ k) = 0) → b.1 μ ≤ M.aux_sym_4658 X k γ.1 t →
      b.1 μ ≤ M.aux_sym_4658 X k (S.aux_sym_2786 γ).1 t → ∃ u ∈ M.AuxStruct4 γ, algebraMap Ω F μ = t * M.gen X γ ^ k * u := fun γ a1 a2 a3 => by
    rw [← (aux_sym_8744 γ k t).1, zpow_natCast] at a2
    rw [← (aux_sym_8744 γ k t).2.1, zpow_natCast] at a3
    refine ⟨algebraMap Ω F μ * (t * M.gen X γ ^ k)⁻¹, ⟨fun x hx => ?_, ?_, ?_⟩, by field_simp [aux_sym_6713 γ]⟩
    · simpa only [add_zero] using x.aux_sym_1014 hC.aux_sym_7194 (x.aux_sym_1816 hC.fld_124 μ) (x.aux_lem_32867 hC (aux_sym_8380 γ) (a1 x hx))
    · rw [map_mul, map_inv₀, hM.ext]
      exact div_le_one_of_le₀ a2 zero_le
    · rw [map_mul, map_inv₀, hM.ext]
      exact div_le_one_of_le₀ a3 zero_le
  refine ⟨fun γ hγ aux_sym_8036 => ?_, ?_⟩
  · by_cases a2 : γ = S.aux_sym_2786 (S.aux_sym_3399 β)
    · refine aux_sym_3308 γ (fun x hx => ?_) (by rw [hγ, aux_sym_7015]) ?_
      · rw [a2] at hx ⊢
        rw [← aux_sym_7014 x (M.aux_sym_5876.mp hx), (go _ f1).1, neg_pow, mul_left_comm]
        rcases neg_one_pow_eq_or F k with h | h <;> simp [h, x.aux_sym_285 hC.aux_sym_7194]
      · rw [a2, S.aux_sym_5386, ← (aux_sym_8744 _ k t).1, zpow_natCast, v1]
        exact μ1.le
    · have nn : γ ∉ S.aux_decl_114 := fun h => ((aux_sym_9157 γ h).mp hγ).elim aux_sym_8036 a2
      refine aux_sym_3308 γ (aux_sym_4293 γ ?_) (by rw [hγ, aux_sym_7015]) (by rw [S.aux_iff_lem_272.mp nn, hγ, aux_sym_7015])
      rw [if_neg nn, aux_sym_9748 γ hγ, if_neg aux_sym_8036, if_neg a2, add_zero]
  · obtain ⟨a, ha, h, hh, e⟩ := aux_sym_5952
    have aux_sym_2778 := (co (S.aux_sym_2786 β)).2.2.1
    rw [← (aux_sym_8744 β k t).2.1, zpow_natCast] at aux_sym_7015
    have aux_sym_5344 : M.v (S.aux_sym_2786 β).1 (M.par β) < b.1 μ := not_le.mp fun h' =>
      (hμ ▸ hl).not_ge ((iff_of_nnreal_lem_7 ((map_ne_zero _).mpr (x0 β)) μb).mpr h')
    have aux_sym_10448 : ∀ a ∈ M.AuxStruct4 β, ∀ h, t * M.gen X β ^ k = M.par β * a + M.par (S.aux_sym_2786 β) * h →
        M.v (S.aux_sym_2786 β).1 h = b.1 μ ∧ M.aux_sym_120 Ω (S.aux_sym_2786 β) h = 0 := fun a ha h e => by
      have s2 : M.v (S.aux_sym_2786 β).1 (M.par (S.aux_sym_2786 β) * h - t * M.gen X β ^ k) < M.v (S.aux_sym_2786 β).1 (t * M.gen X β ^ k) := by
        have : M.par (S.aux_sym_2786 β) * h - t * M.gen X β ^ k = -(M.par β * a) := by rw [e]; ring
        rw [this, Valuation.map_neg, map_mul, aux_sym_7015]
        exact (mul_le_of_le_one_right' ha.2.2).trans_lt aux_sym_5344
      have aux_sym_7098 := Valuation.map_eq_of_sub_lt _ s2
      rw [map_mul, aux_sym_2778, one_mul, aux_sym_7015] at aux_sym_7098
      have aux_sym_9858 : M.aux_sym_120 Ω (S.aux_sym_2786 β) (M.par (S.aux_sym_2786 β) * h) = M.aux_sym_120 Ω (S.aux_sym_2786 β) (t * M.gen X β ^ k) :=
        hM.aux_eq_lem_10180 hC hR (hm.group _) _ s2
      rw [← sg β n1, aux_sym_9748 _ rfl, if_pos rfl, K.aux_sym_7718 _ _ _ (x0 _) fun h' => μb (by rw [← aux_sym_7098, h', map_zero]),
        K.aux_sym_7887 _ _ 1 (by rwa [one_smul]), one_smul, (hM.par _).2.1] at aux_sym_9858
      exact ⟨aux_sym_7098, by omega⟩
    obtain ⟨g, hg, a', ha', e'⟩ := hD L Ω F t₀ hB X b S M hM β n1 h hh μ (aux_sym_10448 a ha h e).1.le
    have y2 : M.par (S.aux_sym_2786 β) ∈ M.ring hC β := by
      have := (hM.par (S.aux_sym_2786 β)).1
      rwa [M.aux_lem_29337] at this
    have m1 : a + M.par (S.aux_sym_2786 β) * a' ∈ M.ring hC β := add_mem ha (mul_mem y2 ha')
    have e2 : t * M.gen X β ^ k = M.par β * (a + M.par (S.aux_sym_2786 β) * a') + M.par (S.aux_sym_2786 β) * μ • g := by
      rw [e, e']
      ring
    refine ⟨_, m1, g, hg, ?_, e2⟩
    obtain ⟨s1, s2⟩ := aux_sym_10448 _ m1 _ e2
    rw [K.smul, mul_eq_left₀ μb] at s1
    rw [K.aux_sym_7887 _ _ μ⁻¹ (by rwa [inv_smul_smul₀ aux_sym_3731]), inv_smul_smul₀ aux_sym_3731] at s2
    rw [AuxStruct285.ev, hm.eq_of_valuation_alg_hom_lem_11 (fun c hc => b.aux_eq_lem_84 hc) hg]
    exact (aux_sym_9762.aux_iff_lem_31 _ hC ((hM.aux_iff_lem_2068 s1.le).mp s1) (.inr s2.ge)).mpr s2

end aux_sym_5167.AuxNs6225.Loc
