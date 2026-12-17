module

public import Proofs.Measure.MeasureGaloisNumberFieldLe118
public import Proofs.Measure.MeasureGaloisNumberFieldEq3
public import Proofs.Measure.MeasureGaloisNumberFieldEq51
public import Proofs.Measure.MeasureGaloisNumberField191
public import Proofs.Measure.MeasureGaloisNumberFieldEq63
public import Proofs.Measure.MeasureGaloisNumberField78
public import Proofs.NumberField.NumberFieldNnrealCard4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6805
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_243 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r₁ r₂ : ℕ) (F F' : ℕ → AuxNs2220 L) (n Q : ℕ) [NeZero Q], AuxNs1802 E m r₁ r₂ F F' → (∃ e, Q = E.P ^ e) →
      E.AuxNs421 m (r₁ + r₂) Q → E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 4) →
      aux_sym_7570 E.w E.sc m Q → aux_sym_7570 E.w E.sc m (Q * E.Υ ^ 2) → ((n + r₂ + 1 : ℕ) : ℝ) ≤ E.Z ^ κ →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : ∀ _ : ι, aux_sym_1797 → aux_sym_8728 E.w.D Q), Fintype.card ι = n →
        E.auxDef_4480 X → E.auxDef_846 F F' (fun _ => (r₁, r₂)) (fun _ => Q) X ≤
          4 * n * (r₁ + 1) * (r₂ + 1) ^ 2 * (3 * (E.Z ^ k)⁻¹) := by
  intro κ k
  obtain ⟨aux_sym_10311, hA⟩ := card_option_le_lem_6 hH κ k
  obtain ⟨aux_sym_2847, hR⟩ := card_eq_zero_lem_5 hH κ k
  obtain ⟨aux_sym_10316, hD⟩ := aux_decl_914 hH κ k
  obtain ⟨cS, hS⟩ := aux_sym_10207.AuxNs3964.swap hH κ k
  obtain ⟨aux_sym_519, hB⟩ := bound hH κ
  refine ⟨max (max aux_sym_10311 aux_sym_2847) (max (max aux_sym_10316 cS) aux_sym_519), fun E hE => ?_⟩
  have h_step_7257 : E.AuxNs149 aux_sym_10311 := aux_sym_10207.AuxNs3964.AuxNs149.mono (le_trans (le_max_left aux_sym_10311 aux_sym_2847) (le_max_left _ _)) hE
  have h_step_6700 : E.AuxNs149 aux_sym_2847 := aux_sym_10207.AuxNs3964.AuxNs149.mono (le_trans (le_max_right aux_sym_10311 aux_sym_2847) (le_max_left _ _)) hE
  have h_step_10826 : E.AuxNs149 aux_sym_10316 :=
    aux_sym_10207.AuxNs3964.AuxNs149.mono (le_trans (le_trans (le_max_left aux_sym_10316 cS) (le_max_left _ aux_sym_519)) (le_max_right _ _)) hE
  have h_step_39188 : E.AuxNs149 cS :=
    aux_sym_10207.AuxNs3964.AuxNs149.mono (le_trans (le_trans (le_max_right aux_sym_10316 cS) (le_max_left _ aux_sym_519)) (le_max_right _ _)) hE
  have h_step_21099 : E.AuxNs149 aux_sym_519 := aux_sym_10207.AuxNs3964.AuxNs149.mono (le_trans (le_max_right _ aux_sym_519) (le_max_right _ _)) hE
  intro m r₁ r₂ F F' n Q _ h_step_55044 hQ aux_sym_2352 h_step_12612 h_step_12786 h_step_43385 h_step_15058 hN ι _ _ X hcard hX
  obtain ⟨hm1, h_step_38147, hmn, h_step_19514, aux_sym_9197, aux_sym_2752, h_step_8167⟩ := id h_step_55044
  have aux_sym_6035 : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith [E.aux_sym_5516]) k)
  have h_step_4958 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ),
      Multiset.card (∑ z, ({t z} : Multiset (ℕ × ℕ))) = Fintype.card ν := by
    intro ν _ t
    classical
    have key : ∀ s : Finset ν, Multiset.card (∑ z ∈ s, ({t z} : Multiset (ℕ × ℕ))) = s.card := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s ha ih
        rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.card_insert_of_notMem ha, Multiset.card_singleton]
        ring
    rw [key, Finset.card_univ]
  have h_step_9151 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (z : ν), t z ∈ ∑ z', ({t z'} : Multiset (ℕ × ℕ)) :=
    fun ν _ t z => Multiset.mem_sum.mpr ⟨z, Finset.mem_univ _, Multiset.mem_singleton_self _⟩
  have hPl : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (M : Multiset (ℕ × ℕ)),
      (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M → aux_sym_10207.NumberFieldNnrealNs2.AuxNs1035 r₁ r₂ (n + r₂ + 1) M →
        AuxNs2209 E m r₁ r₂ t (fun _ => Q) := by
    intro ν _ t M hs hF
    refine ⟨fun z => hF.1 _ ?_, fun _ => aux_sym_2352, fun _ => h_step_43385⟩
    rw [← hs]
    exact h_step_9151 ν t z
  have h_step_53753 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (M : Multiset (ℕ × ℕ)),
      (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M → aux_sym_10207.NumberFieldNnrealNs2.AuxNs1035 r₁ r₂ (n + r₂ + 1) M →
        (Fintype.card ν : ℝ) ≤ E.Z ^ κ := by
    intro ν _ t M hs hF
    have h1 : Fintype.card ν ≤ n + r₂ + 1 := by rw [← h_step_4958 ν t, hs]; exact hF.2
    calc (Fintype.card ν : ℝ) ≤ ((n + r₂ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ E.Z ^ κ := hN
  have h_step_12237 : ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (f : ν → ℕ × ℕ) (a : ν) (b : ℕ × ℕ),
      (∑ z, ({Function.update f a b z} : Multiset (ℕ × ℕ))) + {f a} = (∑ z, ({f z} : Multiset (ℕ × ℕ))) + {b} := by
    intro ν _ _ f a b
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun z => ({Function.update f a b z} : Multiset (ℕ × ℕ))) a,
      Fintype.sum_eq_add_sum_subtype_ne (fun z => ({f z} : Multiset (ℕ × ℕ))) a]
    have hr : (∑ z : {z // z ≠ a}, ({Function.update f a b z.1} : Multiset (ℕ × ℕ))) =
        ∑ z : {z // z ≠ a}, ({f z.1} : Multiset (ℕ × ℕ)) :=
      Finset.sum_congr rfl fun z _ => by rw [Function.update_of_ne z.2]
    simp only [Function.update_self]
    rw [hr]
    abel
  let Val : Multiset (ℕ × ℕ) → Set ℝ := fun M => {v | ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν)
    (t : ν → ℕ × ℕ) (Y : ∀ _ : ν, aux_sym_1797 → aux_sym_8728 E.w.D Q), (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M ∧ E.auxDef_4480 Y ∧
      v = E.auxDef_846 F F' t (fun _ => Q) Y}
  have hNe : ∀ M, (Val M).Nonempty := by
    intro M
    refine Multiset.induction_on M ?_ ?_
    · exact ⟨_, Empty, inferInstance, inferInstance, fun z => z.elim, fun z => z.elim, by simp,
        aux_lem_30892 E _ _, rfl⟩
    · intro a M ih
      obtain ⟨v, ν, _, _, t, Y, hs, hY, -⟩ := ih
      obtain ⟨Y', hY', -⟩ := aux_lem_20466 E (fun _ => Q) Y hY
      refine ⟨_, Option ν, inferInstance, inferInstance, fun z => Option.elim z a t, Y', ?_, hY', rfl⟩
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, hs, Multiset.singleton_add]
  obtain ⟨C, hC⟩ := hB E h_step_21099 m r₁ r₂ F F' h_step_55044
  have h_step_14542 : ∀ M, aux_sym_10207.NumberFieldNnrealNs2.AuxNs1035 r₁ r₂ (n + r₂ + 1) M → BddAbove (Val M) := by
    intro M hF
    refine ⟨C, ?_⟩
    rintro v ⟨ν, _, _, t, Y, hs, hY, rfl⟩
    exact hC t (fun _ => Q) Y (h_step_53753 ν t M hs hF) (hPl ν t M hs hF) hY
  let φ : Multiset (ℕ × ℕ) → ℝ := fun M => sSup (Val M) - sSup (Val 0)
  have hcmp : ∀ A B : Multiset (ℕ × ℕ), aux_sym_10207.NumberFieldNnrealNs2.AuxNs1035 r₁ r₂ (n + r₂ + 1) B → ∀ ε : ℝ,
      (∀ v ∈ Val A, ∃ w ∈ Val B, v ≤ w + ε) → φ A ≤ φ B + ε := by
    intro A B h_step_43326 ε h
    have h' : sSup (Val A) ≤ sSup (Val B) + ε := csSup_le (hNe A) fun v aux_sym_6589 => by
      obtain ⟨w, hw, hvw⟩ := h v aux_sym_6589
      linarith [le_csSup (h_step_14542 B h_step_43326) hw]
    show sSup (Val A) - sSup (Val 0) ≤ sSup (Val B) - sSup (Val 0) + ε
    linarith
  have h_step_23011 : ∀ (t : ℕ × ℕ) (M : Multiset (ℕ × ℕ)), aux_sym_10207.NumberFieldNnrealNs2.AuxNs1035 r₁ r₂ (n + r₂ + 1) (t ::ₘ M) →
      aux_sym_10207.NumberFieldNnrealNs2.AuxNs1035 r₁ r₂ (n + r₂ + 1) M := fun t M hF =>
    ⟨fun s hs => hF.1 s (Multiset.mem_cons_of_mem hs), by have := hF.2; rw [Multiset.card_cons] at this; omega⟩
  have aux_sym_1264 : ∀ M t, aux_sym_10207.NumberFieldNnrealNs2.AuxNs1035 r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + 3 * (E.Z ^ k)⁻¹ := by
    intro M t hF
    apply hcmp M (t ::ₘ M) hF
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨Y', hY', aux_sym_9549⟩ := aux_lem_20466 E (fun _ => Q) Y hY
    have hs' : (∑ z, ({Option.elim z t tt} : Multiset (ℕ × ℕ))) = t ::ₘ M := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, hs, Multiset.singleton_add]
    refine ⟨_, ⟨Option ν, inferInstance, inferInstance, fun z => Option.elim z t tt, Y', hs', hY', rfl⟩, ?_⟩
    have h_step_16517 : (fun z => Y' (some z)) = Y := funext aux_sym_9549
    subst h_step_16517
    have h : E.auxDef_846 F F' tt (fun _ => Q) (fun z => Y' (some z)) ≤
        E.auxDef_846 F F' (fun z => Option.elim z t tt) (fun _ => Q) Y' + (E.Z ^ k)⁻¹ :=
      hA E h_step_7257 m r₁ r₂ F F' (fun z => Option.elim z t tt) (fun _ => Q) Y'
        (h_step_53753 (Option ν) _ _ hs' hF) h_step_55044 (hPl (Option ν) _ _ hs' hF) hY'
    linarith
  have h_step_1963 : ∀ M t, aux_sym_10207.NumberFieldNnrealNs2.AuxNs1035 r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) →
      φ (t ::ₘ M) ≤ φ M + 3 * (E.Z ^ k)⁻¹ := by
    intro M t hF h0
    apply hcmp (t ::ₘ M) M (h_step_23011 t M hF)
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp
      (show t ∈ ∑ z, ({tt z} : Multiset (ℕ × ℕ)) by rw [hs]; exact Multiset.mem_cons_self t M)
    rw [Multiset.mem_singleton] at hx
    have hs' : (∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ))) = M := by
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun z => ({tt z} : Multiset (ℕ × ℕ))) x
      rw [hs, ← hx, ← Multiset.singleton_add] at h2
      exact (add_left_cancel h2).symm
    refine ⟨_, ⟨{z // z ≠ x}, inferInstance, inferInstance, fun z => tt z.1, fun z => Y z.1, hs',
      aux_ne_lem_201 E (fun _ => Q) Y hY x, rfl⟩, ?_⟩
    have h : E.auxDef_846 F F' tt (fun _ => Q) Y ≤
        E.auxDef_846 F F' (fun z : {z // z ≠ x} => tt z.1) (fun _ => Q) (fun z => Y z.1) + (E.Z ^ k)⁻¹ :=
      hR E h_step_6700 m r₁ r₂ F F' tt (fun _ => Q) Y x (h_step_53753 ν tt _ hs hF) h_step_55044 (hPl ν tt _ hs hF) hY
        (by rw [← hx]; exact h0)
    linarith
  have h_step_2954 : E.Υ ≠ 0 := by
    unfold aux_sym_10207.AuxNs3964.Υ
    exact pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) E.aux_sym_10850))
  have h_step_21208 : Q * E.Υ ^ 2 ≠ 0 := mul_ne_zero (NeZero.ne Q) (pow_ne_zero _ h_step_2954)
  have hswap : ∀ M i j, aux_sym_10207.NumberFieldNnrealNs2.AuxNs1035 r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + 3 * (E.Z ^ k)⁻¹ := by
    intro M i j hF
    have ha := hF.1 _ (Multiset.mem_cons_self _ _)
    have h_step_43326 : aux_sym_10207.NumberFieldNnrealNs2.AuxNs1035 r₁ r₂ (n + r₂ + 1) ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) := by
      have aux_sym_4153 : i + 1 ≤ r₁ := ha.1
      have aux_sym_2090 : j + 1 ≤ r₂ := ha.2
      refine ⟨fun s hs => ?_, by have := hF.2; simp only [Multiset.card_cons] at this ⊢; omega⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨aux_sym_4153, by show j ≤ r₂; omega⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨by show i ≤ r₁; omega, aux_sym_2090⟩
      · exact hF.1 s (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs))
    apply hcmp _ _ h_step_43326
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp
      (show (i + 1, j + 1) ∈ ∑ z, ({tt z} : Multiset (ℕ × ℕ)) by rw [hs]; exact Multiset.mem_cons_self _ _)
    rw [Multiset.mem_singleton] at hx
    have h_step_12352 : (∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ))) = (i, j) ::ₘ M := by
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun z => ({tt z} : Multiset (ℕ × ℕ))) x
      rw [hs, ← hx, ← Multiset.singleton_add] at h2
      exact (add_left_cancel h2).symm
    obtain ⟨⟨y, hyx⟩, -, hy⟩ := Multiset.mem_sum.mp
      (show (i, j) ∈ ∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ)) by rw [h_step_12352]; exact Multiset.mem_cons_self _ _)
    rw [Multiset.mem_singleton] at hy
    have hy' : tt y = (i, j) := hy.symm
    have hxy : x ≠ y := fun h => hyx h.symm
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ν → ℕ, q₁ = Function.update (fun _ => Q) x (Q * E.Υ ^ 2) := ⟨_, rfl⟩
    have h_step_21625 : q₁ x = Q * E.Υ ^ 2 := by rw [hq₁, Function.update_self]
    have h_step_554 : ∀ z, z ≠ x → q₁ z = Q := fun z hz => by rw [hq₁, Function.update_of_ne hz]
    haveI : ∀ z, NeZero (q₁ z) := fun z => ⟨by
      by_cases h : z = x
      · rw [h, h_step_21625]; exact h_step_21208
      · rw [h_step_554 z h]; exact NeZero.ne Q⟩
    have h_step_55647 := hPl ν tt _ hs hF
    have h_step_898 : ∀ z, E.AuxNs421 m (r₁ + r₂) (q₁ z) := fun z => by
      by_cases h : z = x
      · rw [h, h_step_21625]; exact h_step_12612
      · rw [h_step_554 z h]; exact aux_sym_2352
    have h_step_12303 : ∀ z, aux_sym_7570 E.w E.sc m (q₁ z) := fun z => by
      by_cases h : z = x
      · rw [h, h_step_21625]; exact h_step_15058
      · rw [h_step_554 z h]; exact h_step_43385
    have h_step_42134 : AuxNs2209 E m r₁ r₂ tt q₁ := ⟨h_step_55647.1, h_step_898, h_step_12303⟩
    have h_step_48294 := h_step_53753 ν tt _ hs hF
    obtain ⟨Y₁, h_step_1081, h1⟩ := hD E h_step_10826 m r₁ r₂ F F' tt (fun _ => Q) q₁ Y h_step_48294 h_step_55044 h_step_55647 h_step_42134 hY
    obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ν → ℕ × ℕ, t₂ = Function.update (Function.update tt x (i + 1, j)) y (i, j + 1) :=
      ⟨_, rfl⟩
    have h2 := hS E h_step_39188 m r₁ r₂ F F' tt x y i j Q q₁ Y₁ h_step_48294 hm1 h_step_38147 hmn h_step_19514 aux_sym_9197 aux_sym_2752 h_step_8167 hxy hx.symm hy'
      h_step_55647.1 hQ aux_sym_2352 h_step_12612 h_step_12786 h_step_21625 h_step_554 h_step_12303 h_step_1081
    rw [← ht₂] at h2
    have h_step_37358 : (∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) = (i + 1, j) ::ₘ (i, j + 1) ::ₘ M := by
      have e1 := h_step_12237 ν tt x (i + 1, j)
      have e2 := h_step_12237 ν (Function.update tt x (i + 1, j)) y (i, j + 1)
      rw [Function.update_of_ne hxy.symm, hy', ← ht₂] at e2
      rw [← hx, hs] at e1
      apply add_right_cancel (b := ({(i, j)} : Multiset (ℕ × ℕ)) + {(i + 1, j + 1)})
      calc (∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) + ({(i, j)} + {(i + 1, j + 1)})
          = ((∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) + {(i, j)}) + {(i + 1, j + 1)} := (add_assoc _ _ _).symm
        _ = (∑ z, ({Function.update tt x (i + 1, j) z} : Multiset (ℕ × ℕ))) + {(i, j + 1)} + {(i + 1, j + 1)} := by
          rw [e2]
        _ = ((∑ z, ({Function.update tt x (i + 1, j) z} : Multiset (ℕ × ℕ))) + {(i + 1, j + 1)}) + {(i, j + 1)} :=
          add_right_comm _ _ _
        _ = ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) + {(i + 1, j)} + {(i, j + 1)} := by rw [e1]
        _ = (i + 1, j) ::ₘ (i, j + 1) ::ₘ M + ({(i, j)} + {(i + 1, j + 1)}) := by
          simp only [← Multiset.singleton_add]
          abel
    have h_step_36396 : AuxNs2209 E m r₁ r₂ t₂ (fun _ => Q) := hPl ν t₂ _ h_step_37358 h_step_43326
    have h_step_4643 : AuxNs2209 E m r₁ r₂ t₂ q₁ := ⟨h_step_36396.1, h_step_898, h_step_12303⟩
    obtain ⟨Y₂, h_step_2773, h3⟩ := hD E h_step_10826 m r₁ r₂ F F' t₂ q₁ (fun _ => Q) Y₁ h_step_48294 h_step_55044 h_step_4643 h_step_36396 h_step_1081
    refine ⟨_, ⟨ν, inferInstance, inferInstance, t₂, Y₂, h_step_37358, h_step_2773, rfl⟩, ?_⟩
    linarith
  have h_step_1004 : φ 0 = 0 := sub_self _
  have aux_sym_9897 := aux_sym_10207.NumberFieldNnrealNs2.le_of_multiset_lem_2 r₁ r₂ n (3 * (E.Z ^ k)⁻¹) (by positivity) φ h_step_1004 aux_sym_1264 h_step_1963 hswap
  have h_step_1239 : (∑ _z : ι, ({(r₁, r₂)} : Multiset (ℕ × ℕ))) = n • {(r₁, r₂)} := by
    rw [Finset.sum_const, Finset.card_univ, hcard]
  have hFn : aux_sym_10207.NumberFieldNnrealNs2.AuxNs1035 r₁ r₂ (n + r₂ + 1) (n • {(r₁, r₂)}) := by
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [← h_step_1239] at hs
      obtain ⟨_, -, hs⟩ := Multiset.mem_sum.mp hs
      rw [Multiset.mem_singleton] at hs
      subst hs
      exact ⟨le_rfl, le_rfl⟩
    · rw [Multiset.card_nsmul, Multiset.card_singleton]
      omega
  have hmem : E.auxDef_846 F F' (fun _ => (r₁, r₂)) (fun _ => Q) X ∈ Val (n • {(r₁, r₂)}) :=
    ⟨ι, inferInstance, inferInstance, _, X, h_step_1239, hX, rfl⟩
  have hle := le_csSup (h_step_14542 _ hFn) hmem
  have h_step_34619 : sSup (Val 0) ≤ 0 := by
    refine csSup_le (hNe 0) ?_
    rintro v ⟨ν, _, _, t, Y, hs, -, rfl⟩
    have h0 : Fintype.card ν = 0 := by rw [← h_step_4958 ν t, hs, Multiset.card_zero]
    haveI : IsEmpty ν := Fintype.card_eq_zero_iff.mp h0
    rw [aux_eq_zero_lem_208]
  have h_step_27410 : φ (n • {(r₁, r₂)}) = sSup (Val (n • {(r₁, r₂)})) - sSup (Val 0) := rfl
  linarith

end aux_sym_10207.AuxNs3964.AuxNs6805

end
