import Mathlib
import Proofs.Scheme.SchemeMvpolyMatrixDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.GL.MvpolyComplexNs7

noncomputable section

open Filter Topology aux_sym_2662.F aux_sym_2662.GL

theorem eventually_nonempty_lem_2 {α : Type} {T : ℕ → ℝ} {S : finsetDef_114 α} (hT : aux_sym_4230 T) (hB : aux_sym_6058 T S) :
    ∀ᶠ m in aux_sym_10496, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  refine h.mono fun m hm => ?_
  have h1 : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hT.2 m]) η
  have h2 : (0 : ℝ) < ((S m).card : ℝ) := lt_of_lt_of_le h1 hm
  exact Finset.card_pos.mp (by exact_mod_cast h2)

theorem aux_lem_13712 {α : Type} {S₁ S₂ S₃ : finsetDef_114 α} (h₁ : AuxNs3941 S₁ S₂) (h₂ : AuxNs3941 S₂ S₃) :
    AuxNs3941 S₁ S₃ :=
  fun m => (h₁ m).trans (h₂ m)

theorem aux_lem_10064 {D : AuxStruct249} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S S' : AuxNs274 D.n 0} {g : AuxNs2351 D.n}
    (h : AuxNs1625 D T N S g) (hs : AuxNs3941 S' S) : AuxNs1625 D T N S' g :=
  aux_lem_25635 h hs

theorem of_finset_lem_7 {n δ : ℕ} {S S' : AuxNs274 n 0} {g : AuxNs2351 n} {J : Finset (aux_sym_10343 n)}
    (h : mvpolyComplexEventuallyDef_16 δ S g J) (hs : AuxNs3941 S' S) : mvpolyComplexEventuallyDef_16 δ S' g J :=
  h.mono fun m ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun x hx => h4 x (hs m hx)⟩

theorem of_finset_lem_221 {n δ δ' : ℕ} {S : AuxNs274 n 0} {g : AuxNs2351 n} {J : Finset (aux_sym_10343 n)}
    (h : mvpolyComplexEventuallyDef_16 δ S g J) (hd : δ ≤ δ') : mvpolyComplexEventuallyDef_16 δ' S g J :=
  h.mono fun _ ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3.trans hd, h4⟩

theorem of_finset_lem_73 {n : ℕ} {S S' : AuxNs274 n 0} {g : AuxNs2351 n} {J : Finset (aux_sym_10343 n)}
    (h : auxDef_7677 S g J) (hs : AuxNs3941 S' S) : auxDef_7677 S' g J := by
  obtain ⟨δ, hδ⟩ := h
  exact ⟨δ, of_finset_lem_7 hδ hs⟩

theorem aux_lem_6113 {n k : ℕ} {S S' : AuxNs274 n 0} {g : AuxNs2351 n} (h : finsetCardDef_87 S g k)
    (hs : AuxNs3941 S' S) : finsetCardDef_87 S' g k := by
  obtain ⟨δ, hδ, aux_sym_5952⟩ := h
  exact ⟨δ, hδ, fun J h_step_21458 => of_finset_lem_7 (aux_sym_5952 J h_step_21458) hs⟩

theorem of_mvpoly_complex_lem_23 {n : ℕ} {S S' : AuxNs274 n 0} {g : AuxNs2351 n}
    {Pm : aux_sym_10343 n → ℕ → MvPolynomial (aux_sym_10343 n) ℂ} {aux_sym_9461 : Finset (aux_sym_10343 n)} (h : mvpolyComplexEventuallyDef_7 S g Pm aux_sym_9461)
    (hs : AuxNs3941 S' S) : mvpolyComplexEventuallyDef_7 S' g Pm aux_sym_9461 :=
  fun j hj => (h j hj).mono fun m hm => ⟨hm.1, fun x hx => hm.2 x (hs m hx)⟩

theorem of_finset_lem_18 {D : AuxStruct249} {T : ℕ → ℝ} {S S' : AuxNs274 D.n 0} {g : AuxNs2351 D.n} {I : Finset (Fin D.n)}
    {aux_sym_1895 aux_sym_4684 : ℕ → Fin D.n → ℤ} (h : aux_decl_607 D T S g I aux_sym_1895 aux_sym_4684) (hs : AuxNs3941 S' S) :
    aux_decl_607 D T S' g I aux_sym_1895 aux_sym_4684 :=
  ⟨h.1, h.2.1, aux_lem_25635 h.2.2 hs⟩

theorem aux_lem_30155 {n : ℕ} {T : ℕ → ℝ} {S : AuxNs274 n 0} {g : AuxNs2351 n} (hT : aux_sym_4230 T) (hB : aux_sym_6058 T S)
    (h : auxDef_7677 S g ∅) : False := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨m, ⟨G, h_step_41509, h_step_22868, -, h_step_7652⟩, ⟨x, hx⟩⟩ := (hδ.and (eventually_nonempty_lem_2 hT hB)).exists
  have hC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp h_step_22868)
  have hz := h_step_7652 x hx
  rw [hC, MvPolynomial.eval_C] at hz
  apply h_step_41509
  rw [hC, hz, map_zero]

theorem aux_lem_9964 : aux_sym_2662.GL.auxDef_12412 := by
  intro aux_sym_8248 aux_sym_1654 pf pc h_step_34035 h_step_45276 h_step_40444 h_step_48492 n1 aux_sym_1186 aux_sym_8244 h_step_44090 h_step_31526 aux_sym_10718 h_step_9181 h_step_45034 h_step_8500 h_step_39213 h_step_40377 D T N S g k aux_sym_9461 hT hR hB hK hk
  subst hk
  classical
  obtain ⟨S1, hs1, hB1, hc1⟩ := h_step_8500 pf D T N S g aux_sym_9461.card aux_sym_9461 hT hR hB hK rfl
  have hR1 := aux_lem_10064 hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, aux_sym_8921, h_step_17180, hlc⟩
  · refine ⟨S1, hs1, hB1, ?_, Or.inl hrel⟩
    rcases Nat.eq_zero_or_pos aux_sym_9461.card with h0 | h0
    · exfalso
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact aux_lem_30155 hT hB1 hrel
    · exact h0
  obtain ⟨aux_sym_7370, Ti, aux_sym_4074, aux_sym_4104, hTi, h_step_38357⟩ := h_step_45276 pf D T N S1 g hT hR1 hB1
  have h_step_2433 := aux_lem_10064 hR1 aux_sym_4074
  have aux_sym_514 := h_step_40444 D T N aux_sym_7370 g Ti hT h_step_2433 hTi h_step_38357
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin D.n), ∀ i, i ∈ I ↔ D.a i ∈ Ti :=
    ⟨Finset.univ.filter (fun i => D.a i ∈ Ti), fun i => by simp⟩
  have hI2 : aux_sym_7508 aux_sym_7370 (fun m x => ∀ i ∈ I,
      g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) :=
    aux_lem_8854 aux_sym_514 fun m x hx i hi => (hx i).1 ((hI i).mp hi)
  obtain ⟨aux_sym_9301, aux_sym_1895, aux_sym_4684, h_step_49251, aux_sym_8842, h_step_35102⟩ := h_step_48492 pf pc h_step_34035 D T N aux_sym_7370 g I hT h_step_2433 aux_sym_4104 hI2
  have h_step_49090 := aux_lem_10064 h_step_2433 h_step_49251
  have h_step_15266 : aux_decl_607 D T aux_sym_9301 g I aux_sym_1895 aux_sym_4684 := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hI, hI, D.aux_sym_9233 i]
    · rw [Finset.disjoint_left]
      intro i h_step_50391 aux_sym_2572
      have h_step_53039 : D.a i ∈ aux_sym_8380 D := hTi ((hI i).mp h_step_50391)
      obtain ⟨m, hm, ⟨x, hx⟩⟩ := (h_step_2433.and (eventually_nonempty_lem_2 hT aux_sym_4104)).exists
      have hz := (hm x hx).1.2.2.2 i
      have hai : D.a i = i := (hz.2.2.2.2.2 aux_sym_2572).1
      have hn := (Finset.mem_filter.mp h_step_53039).2.2
      rw [hai] at hn
      exact hn aux_sym_2572
    · refine ((aux_lem_25635 aux_sym_514 h_step_49251).and h_step_35102).mono fun m hm x hx i => ⟨fun hi => ?_, fun hi => ?_⟩
      · exact ⟨((hm.1 x hx i).1 ((hI i).mp hi)).1, (hm.2 x hx i hi).1, (hm.2 x hx i hi).2⟩
      · exact (hm.1 x hx i).2 (fun h => hi ((hI i).mpr h))
  obtain ⟨aux_sym_448, h_step_6837, aux_sym_5852, h_step_35330⟩ := n1 D.n T aux_sym_9301 aux_sym_8842
  have h_step_47396 := aux_lem_10064 h_step_49090 h_step_6837
  obtain ⟨aux_sym_7618, h_step_39230, aux_sym_4132, aux_sym_3885⟩ := aux_sym_1186 pf D T N aux_sym_448 g hT h_step_47396 aux_sym_5852 h_step_35330
  have h_step_45356 := aux_lem_10064 h_step_47396 h_step_39230
  have h_step_38661 : auxDef_7164 T aux_sym_7618 := aux_lem_31047 h_step_35330 h_step_39230 aux_sym_4132
  have h_step_6953 : Loc T aux_sym_7618 = Loc T aux_sym_448 := h_step_35330 aux_sym_7618 h_step_39230 aux_sym_4132
  have h_step_43844 := of_finset_lem_18 h_step_15266 (aux_lem_13712 h_step_39230 h_step_6837)
  have h_step_51693 : AuxNs3941 aux_sym_7618 S1 := aux_lem_13712 h_step_39230 (aux_lem_13712 h_step_6837 (aux_lem_13712 h_step_49251 aux_sym_4074))
  obtain ⟨aux_sym_8303, aux_sym_2504, h_step_52984, h_step_29065, hF⟩ := aux_sym_8244 pf pc D T N aux_sym_7618 g I aux_sym_1895 aux_sym_4684 hT h_step_45356 aux_sym_4132 h_step_43844
    (fun j hj => aux_sym_3885 j (by rwa [h_step_6953] at hj)) Pm δ aux_sym_8921 (fun e => aux_lem_25635 (h_step_17180 e) h_step_51693)
  have h_step_30505 := aux_lem_10064 h_step_45356 h_step_52984
  have h_step_55900 : AuxNs3941 aux_sym_8303 S1 := aux_lem_13712 h_step_52984 h_step_51693
  have h_step_45956 : AuxNs3941 aux_sym_8303 S := aux_lem_13712 h_step_55900 hs1
  let h_step_42819 : Fin aux_sym_9461.card → aux_sym_10343 D.n := fun i => ((aux_sym_9461.equivFin.symm i : aux_sym_9461) : aux_sym_10343 D.n)
  have hJi : Function.Injective h_step_42819 := Subtype.val_injective.comp aux_sym_9461.equivFin.symm.injective
  have h_step_32882 : Finset.univ.image h_step_42819 = aux_sym_9461 := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (aux_sym_9461.equivFin.symm i).2
    · intro he
      exact ⟨aux_sym_9461.equivFin ⟨e, he⟩, by simp [h_step_42819]⟩
  have h_step_55439 : mvpolyComplexEventuallyDef_7 aux_sym_8303 g Pm (Finset.univ.image h_step_42819) := by
    rw [h_step_32882]
    exact of_mvpoly_complex_lem_23 hlc h_step_55900
  obtain ⟨h_step_24503, hInt, aux_sym_3375⟩ := h_step_44090 D T N aux_sym_8303 g (Loc T aux_sym_7618) Pm aux_sym_2504 hT hF
  obtain ⟨S', hs', hB', hex⟩ := aux_sym_8248 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ aux_sym_2504.aux_sym_2268 aux_sym_2504.aux_sym_4054 aux_sym_9461.card T hT.1 (aux_sym_2504.aux_sym_8053 aux_sym_8303) (h_step_24503 h_step_29065)
    hF.base aux_sym_2504.f hF.fld_811 hF.fld_662 aux_sym_2504.h hF.fld_2504 (aux_sym_2504.eg ∘ h_step_42819) (hF.fld_936.comp hJi)
    (hInt aux_sym_9461.card h_step_42819)
  obtain ⟨hps, h_step_21788⟩ := aux_sym_3375 S' hs' hB'
  have hpS : AuxNs3941 (aux_sym_2504.pull aux_sym_8303 S') S := aux_lem_13712 hps h_step_45956
  have hmax : ∀ v, v ∈ Loc T (aux_sym_2504.pull aux_sym_8303 S') → v ∉ Loc T aux_sym_7618 → False := by
    intro v aux_sym_6589 h_step_48820
    rw [h_step_38661 _ (aux_lem_13712 hps h_step_52984) h_step_21788] at aux_sym_6589
    exact h_step_48820 aux_sym_6589
  rcases hex with hw | ⟨aux_sym_6640, hrel⟩ | ⟨h_step_17229, aux_sym_2961, aux_sym_446⟩ | h4 | ⟨aux_sym_6640, h5⟩
  ·
    obtain ⟨v, h_step_48820, aux_sym_6589⟩ := h_step_31526 D T N aux_sym_8303 g (Loc T aux_sym_7618) Pm aux_sym_2504 hT hF S' hs' hw
    exact (hmax v aux_sym_6589 h_step_48820).elim
  ·
    refine ⟨aux_sym_2504.pull aux_sym_8303 S', hpS, h_step_21788, aux_sym_6640, Or.inl ?_⟩
    have h2 := h_step_39213 D T N aux_sym_8303 g (Loc T aux_sym_7618) Pm aux_sym_2504 hT hF aux_sym_9461.card h_step_42819 hJi S' hs' hrel
    rwa [h_step_32882] at h2
  ·
    obtain ⟨v, h_step_48820, aux_sym_6589⟩ := h_step_40377 D T N aux_sym_8303 g (Loc T aux_sym_7618) Pm aux_sym_2504 hT hF aux_sym_2961.symm h_step_17229 S' hs' aux_sym_446
    exact (hmax v aux_sym_6589 h_step_48820).elim
  ·
    exact (h_step_9181 aux_sym_10718 D T N aux_sym_8303 g (Loc T aux_sym_7618) Pm aux_sym_2504 aux_sym_9461.card h_step_42819 hT h_step_30505 hF h_step_55439 S' hs' hB' h4).elim
  ·
    obtain ⟨S'', g', hs'', h_step_54856, hR'', hC''⟩ := h_step_45034 aux_sym_1654 aux_sym_10718 pf D T N aux_sym_8303 g (Loc T aux_sym_7618) Pm aux_sym_2504 aux_sym_9461.card
      h_step_42819 δ aux_sym_6640 hJi hT h_step_30505 hF h_step_55439 hδ aux_sym_8921 S' hs' hB' h5
    exact ⟨S'', aux_lem_13712 hs'' hpS, h_step_54856, aux_sym_6640, Or.inr ⟨g', hR'', hC''⟩⟩

theorem aux_lem_21064 : aux_sym_2662.GL.auxDef_12412 := aux_lem_9964

theorem aux_lem_29848 : aux_sym_2662.GL.aux_sym_1764 := by
  intro hL D T N S g hT hR hB
  classical
  have h0 : ∀ (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n), AuxNs1625 D T N S g → aux_sym_6058 T S → finsetCardDef_87 S g 0 → False := by
    intro S g hR hB hK
    obtain ⟨_, _, _, h1, _⟩ := hL D T N S g 0 ∅ hT hR hB hK Finset.card_empty
    omega
  have key : ∀ (k : ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n), AuxNs1625 D T N S g → aux_sym_6058 T S →
      finsetCardDef_87 S g k → False := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro S g hR hB hK
      have step : ∀ 𝒥 : Finset (Finset (aux_sym_10343 D.n)), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : AuxNs274 D.n 0) (δ : ℕ), AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, mvpolyComplexEventuallyDef_16 δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, aux_lem_6888 S, hB, le_rfl, by simp⟩
        · intro J h_step_48746 _ ih2 hc
          obtain ⟨S1, h_step_52365, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨aux_sym_7370, aux_sym_4074, aux_sym_4104, -, aux_sym_6598⟩ := hL D T N S1 g (k + 1) J hT (aux_lem_10064 hR hs1) hB1
            (aux_lem_6113 hK hs1) (hc J (Finset.mem_insert_self J h_step_48746))
          rcases aux_sym_6598 with ⟨aux_sym_2499, hrel⟩ | ⟨g', hR', hC'⟩
          · refine ⟨aux_sym_7370, max h_step_52365 aux_sym_2499, aux_lem_13712 aux_sym_4074 hs1, aux_sym_4104, le_max_of_le_left hδ1, ?_⟩
            intro J' hJ'
            rcases Finset.mem_insert.mp hJ' with rfl | hJ'
            · exact of_finset_lem_221 hrel (le_max_right _ _)
            · exact of_finset_lem_221 (of_finset_lem_7 (hr1 J' hJ') aux_sym_4074) (le_max_left _ _)
          · exact (h0 aux_sym_7370 g' hR' aux_sym_4104 (aux_lem_2903 _ aux_sym_7370 g' hC')).elim
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J aux_sym_5952 => (Finset.mem_powersetCard.mp aux_sym_5952).2)
      exact ih S' g (aux_lem_10064 hR hs') hB'
        ⟨δ, hδ, fun J aux_sym_5952 => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, aux_sym_5952⟩)⟩
  exact key (4 * D.n) S g hR hB (aux_lem_32891 S g)

end

end aux_sym_2662.GL.MvpolyComplexNs7
