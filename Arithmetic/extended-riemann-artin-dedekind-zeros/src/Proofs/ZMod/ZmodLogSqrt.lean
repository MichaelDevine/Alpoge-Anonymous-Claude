module

public import Proofs.ZMod.ZmodNnreal10
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodDistLe61
public import Proofs.General.LogNnrealCardLe2
public import Proofs.Measure.MeasureFilterDistEq13

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233.ZmodLogNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs aux_sym_10207.aux_sym_5838.AuxNs6233

section h_step_39283

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

theorem of_log_nnreal_lem_5 (hT : aux_sym_7357.auxDef_12108 sc) {M : ℕ} [NeZero M] (h_step_26114 : Real.log M ≤ sc.T ^ (1 / 1000 : ℝ))
    {b : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc M b) : AuxNs462 J.toAuxStruct96.toAuxStruct302 sc.T 8 (aux_sym_7357.aux_decl_302 sc 1) := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_step_50869 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_23329 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T :=
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpi := aux_sym_7357.card_of_log_nnreal_lem_13 (σ := Unit) hT (by simpa using h_step_50869) (Q := fun _ => M) (fun _ => h_step_26114)
    (a := fun _ => b) (fun _ => J) (S := sc.T) (by simpa using h_step_26114.trans h_step_23329)
  intro X X' hX hX' τ h0 h1 hpr
  let f := (Equiv.funUnique Unit (ZMod M)).symm
  have hu : ∀ Z : aux_sym_1797 → ZMod M, AuxNs2909 Z → AuxNs2909 (f ∘ Z) := fun Z aux_sym_5944 => aux_sym_5944.comp (AuxNs207.aux_lem_18682 f)
  have h_step_40243 : aux_sym_297 (fun o => (f ∘ X) o ≠ (f ∘ X') o) ≤ τ := by
    have he : (fun o => (f ∘ X) o ≠ (f ∘ X') o) = fun o => X o ≠ X' o := by
      funext o; simp only [Function.comp, ne_eq, f.injective.eq_iff]
    rw [he]; exact hpr
  have h := hpi (f ∘ X) (f ∘ X') (hu X hX) (hu X' hX') τ h0 h1 h_step_40243
  have hY : ∀ Z : aux_sym_1797 → ZMod M,
      (AuxStruct302.aux_decl_151 fun _ : Unit => J.toAuxStruct96.toAuxStruct302).Y (f ∘ Z) = J.toAuxStruct96.toAuxStruct302.Y Z := by
    intro Z
    show aux_sym_4518 Finset.univ (fun α : Unit => J.toAuxStruct96.toAuxStruct302.Y fun o => (f ∘ Z) o α) = _
    rw [AuxNs2796.aux_eq_lem_3505 (Finset.mem_univ ()) (fun i _ hi => absurd (Subsingleton.elim i ()) hi)]
    congr 1
  rw [hY, hY] at h
  simpa using h

theorem aux_lem_8266 {Γ : Type} [Fintype Γ] (S : ℝ) : AuxNs462 (aux_sym_256 : AuxStruct302 w Γ) S 0 0 := by
  intro X X' _ _ τ _ _ _
  simp [aux_sym_256]

theorem of_list_lem_20 {Γ : Type} [Fintype Γ] {S Λ e : ℝ} (l : List (AuxStruct302 w Γ)) (h : ∀ y ∈ l, AuxNs462 y S Λ e) :
    AuxNs462 (l.foldr add aux_sym_256) S (l.length * Λ) (l.length * e) := by
  induction l with
  | nil => simpa using aux_lem_8266 (w := w) (Γ := Γ) S
  | cons y l ih =>
    have h' := aux_lem_25556 (h y (by simp)) (ih fun z hz => h z (by simp [hz]))
    simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
    convert h' using 1 <;> ring

theorem card_lem_6 {Γ ι : Type} [Fintype Γ] [Fintype ι] {S Λ e : ℝ} (F : ι → AuxStruct302 w Γ)
    (h : ∀ i, AuxNs462 (F i) S Λ e) : AuxNs462 (aux_decl_1011 F) S (Fintype.card ι * Λ) (Fintype.card ι * e) := by
  have := of_list_lem_20 (Finset.univ.toList.map F) (fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact h i)
  simpa [aux_decl_1011, Finset.length_toList] using this

end h_step_39283

theorem sqrt_card_of_log_lem_5 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] [Fintype h_step_43816] {e : aux_sym_6449 Pl h_step_43816 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)]
    {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a q) (h_step_26397 : e.AuxNs1035 a Q)
    (aux_sym_2090 : a ≤ 2) (hT : aux_sym_7357.auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_14738 : ∀ α, Real.log (e.aux_sym_4055 a Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (wi : ℤ)
    {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.AuxNs3805 sc (e.aux_sym_4055 a Q α) (st' α))
    (h_step_42737 : ∀ π, w.AuxNs3805 sc (Q (e.lo π)) (st' (e.lo π))) {y : AuxStruct302 w (Box (e.aux_sym_4055 a q))} {δ : ℝ}
    (h : Le (fun b c => auxDef_2243 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.auxDef_13210 a wi c π))
        ((Equiv.ofBijective _ (aux_bijective_lem_29 e h_step_26397 wi)).symm (zmodDef_292 (e.ex a wi b) (e.ex a wi c))))
      (aux_sym_7421 e h_step_26397 (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302)) y δ) :
    Le (fun b c => auxDef_2243 e 1 (auxDef_2687 e a b c) (zmodDef_292 b c))
      (aux_sym_7421 e h_step_26397 (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302)) y
      (δ + aux_sym_7357.aux_decl_302 sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  obtain ⟨y, hy0, h_step_36641, h_step_49867, h_step_50446, h_step_7756⟩ := aux_le_lem_4108 sc hT
  have aux_sym_1386 : ∀ α, q α ≤ Q α := fun α => by
    have h1 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (le_trans (one_le_pow₀ (by norm_num)) hT.1)
    have : (q α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) (hQ α)
    exact_mod_cast this
  have ha0 : 0 < a := ha.1
  have hcard : (Fintype.card σ : ℝ) = 2 * Fintype.card Pl + Fintype.card h_step_43816 := by
    have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    rw [← this]; push_cast; ring
  have hM : AuxNs462 (aux_sym_7421 e h_step_26397 (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302)) sc.T
      (Fintype.card Pl * (8 + 8) + Fintype.card h_step_43816 * 8)
      (Fintype.card Pl * (aux_sym_7357.aux_decl_302 sc 1 + aux_sym_7357.aux_decl_302 sc 1) + Fintype.card h_step_43816 * aux_sym_7357.aux_decl_302 sc 1) :=
    aux_lem_25556 (card_lem_6 _ fun π => aux_lem_25556 (aux_lem_29905 _ (of_log_nnreal_lem_5 hT (h_step_14738 _) (J' (e.up π))))
        (aux_lem_29905 _ (of_log_nnreal_lem_5 hT (h_step_49029 _) (h_step_42737 π))))
      (card_lem_6 _ fun i => aux_lem_29905 _ (of_log_nnreal_lem_5 hT (h_step_14738 _) (J' (e (Sum.inr i)))))
  have h_step_43093 : ∀ (b : Box (e.aux_sym_4055 a Q)) (c : Box (e.aux_sym_4055 a q)), (∀ π, e.auxDef_2378 a b π + e.auxDef_2378 a c π < Q (e.lo π)) →
      auxDef_2243 e 1 (auxDef_2687 e a b c) (zmodDef_292 b c) =
        auxDef_2243 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.auxDef_13210 a wi c π))
          ((Equiv.ofBijective _ (aux_bijective_lem_29 e h_step_26397 wi)).symm (zmodDef_292 (e.ex a wi b) (e.ex a wi c))) := by
    intro b c hno
    have hs := aux_eq_lem_5808 e ha h_step_26397 aux_sym_1386 wi b c hno
    rw [(Equiv.symm_apply_eq (Equiv.ofBijective _ (aux_bijective_lem_29 e h_step_26397 wi))).2 hs.symm, aux_eq_lem_7698]
    have h0 : ((fun π => (a : ℤ) * q (e.up π) * e.auxDef_13210 a wi c π) +
        fun π => -((a : ℤ) * q (e.up π) * e.auxDef_13210 a wi c π)) = 0 := by
      funext π; simp
    rw [h0, aux_eq_lem_6382]
  have h_step_21078 : ∀ π, ((Finset.univ.filter fun b : Box (e.aux_sym_4055 a Q) =>
      Q (e.lo π) < e.auxDef_2378 a b π + q (e.lo π)).card : ℝ) ≤ (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.aux_sym_4055 a Q)) := by
    intro π
    obtain ⟨M', hM'⟩ := h_step_26397.2 π
    obtain ⟨n', hn'⟩ := ha.2 π
    have hmM : e.aux_sym_4055 a Q (e.lo π) = M' := by rw [aux_sym_1770 e a Q π, hM', Nat.mul_div_cancel_left _ ha0]
    have h_step_40366 : n' ≤ M' := by
      have := aux_sym_1386 (e.lo π); rw [hM', hn'] at this; exact Nat.le_of_mul_le_mul_left this ha0
    set V := (Finset.univ.filter fun v : ZMod (e.aux_sym_4055 a Q (e.lo π)) => M' - n' ≤ v.val) with hV
    have hsub : (Finset.univ.filter fun b : Box (e.aux_sym_4055 a Q) => Q (e.lo π) < e.auxDef_2378 a b π + q (e.lo π)) ⊆
        Finset.univ.filter fun b : Box (e.aux_sym_4055 a Q) => b (e.lo π) ∈ V := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hV] at hb ⊢
      unfold aux_sym_6449.auxDef_2378 at hb
      rw [hM', hn'] at hb
      have hr : (b (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have hlt : a * M' < a * ((b (e.lo π)).val + 1 + n') := by nlinarith
      have := Nat.lt_of_mul_lt_mul_left hlt
      omega
    have h_step_23817 : ∀ v : ZMod (e.aux_sym_4055 a Q (e.lo π)),
        (Finset.univ.filter fun b : Box (e.aux_sym_4055 a Q) => b (e.lo π) = v).card * e.aux_sym_4055 a Q (e.lo π) =
          Fintype.card (Box (e.aux_sym_4055 a Q)) := by
      intro v
      have := aux_lem_12811 (Q := e.aux_sym_4055 a Q) (e.lo π) v
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ZMod.card] at this
      exact this
    have h_step_21567 : (Finset.univ.filter fun b : Box (e.aux_sym_4055 a Q) => b (e.lo π) ∈ V).card * e.aux_sym_4055 a Q (e.lo π) =
        V.card * Fintype.card (Box (e.aux_sym_4055 a Q)) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun b : Box (e.aux_sym_4055 a Q) => b (e.lo π)) (t := V)
        (s := Finset.univ.filter fun b : Box (e.aux_sym_4055 a Q) => b (e.lo π) ∈ V)
        (by intro b hb; simpa using hb), Finset.sum_mul]
      rw [Finset.sum_congr rfl (g := fun _ => Fintype.card (Box (e.aux_sym_4055 a Q))) (fun v aux_sym_6589 => by
        rw [← h_step_23817 v]
        congr 2
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact aux_sym_6589, h⟩⟩)]
      simp
    have hVc : V.card ≤ n' := by
      have := Finset.card_le_card_of_injOn (fun v : ZMod (e.aux_sym_4055 a Q (e.lo π)) => v.val) (s := V)
        (t := Finset.Ico (M' - n') M')
        (by
          intro v aux_sym_6589
          simp only [hV, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
            Finset.mem_coe] at aux_sym_6589
          simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_coe, Finset.mem_Ico]
          exact ⟨aux_sym_6589, by rw [← hmM]; exact ZMod.val_lt v⟩)
        (by intro v _ v' _ h; exact ZMod.val_injective _ h)
      simpa [Nat.card_Ico, Nat.sub_sub_self h_step_40366] using this
    have h_step_44378 : (0 : ℝ) < M' := by rw [← hmM]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_step_53901 : (0 : ℝ) < sc.T ^ 10 := by rw [← h_step_49867]; positivity
    have h_step_18382 := hQ (e.lo π)
    rw [hn', hM'] at h_step_18382
    push_cast at h_step_18382
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
    have h_step_29166 : (n' : ℝ) * sc.T ^ 10 ≤ M' := le_of_mul_le_mul_left (by linarith [h_step_18382]) ha'
    calc ((Finset.univ.filter fun b : Box (e.aux_sym_4055 a Q) => Q (e.lo π) < e.auxDef_2378 a b π + q (e.lo π)).card : ℝ)
        ≤ (Finset.univ.filter fun b : Box (e.aux_sym_4055 a Q) => b (e.lo π) ∈ V).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ = V.card * Fintype.card (Box (e.aux_sym_4055 a Q)) / M' := by
          rw [eq_div_iff h_step_44378.ne', ← hmM]; exact_mod_cast h_step_21567
      _ ≤ n' * Fintype.card (Box (e.aux_sym_4055 a Q)) / M' := by gcongr
      _ ≤ (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.aux_sym_4055 a Q)) := by
          rw [div_le_iff₀ h_step_44378]
          calc (n' : ℝ) * Fintype.card (Box (e.aux_sym_4055 a Q))
              = ((n' : ℝ) * sc.T ^ 10) * (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.aux_sym_4055 a Q)) := by
                rw [mul_assoc (n' : ℝ) (sc.T ^ 10), mul_inv_cancel₀ h_step_53901.ne', mul_one]
            _ ≤ M' * (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.aux_sym_4055 a Q)) := by gcongr
            _ = (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.aux_sym_4055 a Q)) * M' := by ring
  have hPl : (Fintype.card Pl : ℝ) ≤ y := by
    have h1 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
      rw [hcard]; linarith [(Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (Fintype.card h_step_43816) : (0 : ℝ) ≤ _)]
    linarith [hσ, h_step_50446]
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have h_step_28345 : (Fintype.card Pl : ℝ) * (sc.T ^ 10)⁻¹ ≤ (y⁻¹) ^ 88 := by
    rw [← h_step_49867, ← pow_mul, inv_pow]
    calc (Fintype.card Pl : ℝ) * (y ^ (9 * 10))⁻¹ ≤ y * (y ^ (9 * 10))⁻¹ := by gcongr
      _ = (y ^ 88)⁻¹ * y⁻¹ := by field_simp
      _ ≤ (y ^ 88)⁻¹ * 1 := by gcongr; exact inv_le_one_of_one_le₀ hy1
      _ = (y ^ 88)⁻¹ := mul_one _
  have hτ1 : (y⁻¹) ^ 88 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hy0.le) (inv_le_one_of_one_le₀ hy1)
  refine aux_lem_29511 (of_finset_card_lem_15 (act' := fun b c => auxDef_2243 e 1 (auxDef_2687 e a b c) (zmodDef_292 b c)) (τ := (y⁻¹) ^ 88)
    h (fun c => aux_bijective_lem_48 e c) (by positivity) hτ1 ?_ hM) ?_
  · calc _ ≤ ((Finset.univ.biUnion fun π : Pl => (Finset.univ.filter fun b : Box (e.aux_sym_4055 a Q) =>
            Q (e.lo π) < e.auxDef_2378 a b π + q (e.lo π)) ×ˢ (Finset.univ : Finset (Box (e.aux_sym_4055 a q)))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (by
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter,
              and_true]
            by_contra hcon
            push_neg at hcon
            apply hp
            rw [h_step_43093 p.1 p.2 fun π => by
              have h1 := hcon π
              have h2 := aux_lt_lem_692 e ha p.2 π
              omega]
            simp only [Nat.cast_mul])
      _ ≤ ∑ π : Pl, (((Finset.univ.filter fun b : Box (e.aux_sym_4055 a Q) =>
            Q (e.lo π) < e.auxDef_2378 a b π + q (e.lo π)).card : ℝ) * Fintype.card (Box (e.aux_sym_4055 a q))) := by
          have h := Finset.card_biUnion_le (s := Finset.univ) (t := fun π : Pl =>
            (Finset.univ.filter fun b : Box (e.aux_sym_4055 a Q) => Q (e.lo π) < e.auxDef_2378 a b π + q (e.lo π)) ×ˢ
              (Finset.univ : Finset (Box (e.aux_sym_4055 a q))))
          simp only [Finset.card_product, Finset.card_univ] at h
          exact_mod_cast h
      _ ≤ ∑ h_step_23829 : Pl, (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.aux_sym_4055 a Q)) * Fintype.card (Box (e.aux_sym_4055 a q)) := by
          gcongr with π
          exact h_step_21078 π
      _ = Fintype.card Pl * (sc.T ^ 10)⁻¹ *
            (Fintype.card (Box (e.aux_sym_4055 a Q)) * Fintype.card (Box (e.aux_sym_4055 a q))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (y⁻¹) ^ 88 * (Fintype.card (Box (e.aux_sym_4055 a Q)) * Fintype.card (Box (e.aux_sym_4055 a q))) := by
          gcongr
  · set m : ℝ := ((Fintype.card σ : ℕ) : ℝ) with h_step_20199
    set z : ℝ := y⁻¹ with h_step_4499
    have h_step_18726 : 0 ≤ z := inv_nonneg.2 hy0.le
    have hzy : z * y = 1 := inv_mul_cancel₀ hy0.ne'
    have aux_sym_10234 : z ≤ 1 / 51 := by rw [h_step_4499, one_div]; exact inv_anti₀ (by norm_num) h_step_36641
    have h_step_2075 : aux_sym_7357.aux_decl_302 sc 1 = z ^ 3 := by
      unfold aux_sym_7357.aux_decl_302
      rw [← h_step_49867, ← Real.rpow_natCast y 9, ← Real.rpow_mul hy0.le,
        show ((9 : ℕ) : ℝ) * -((1 / 3 : ℝ) ^ 1) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hy0.le, Real.rpow_natCast, h_step_4499, inv_pow]
    have hκ : aux_sym_406 (z ^ 88) sc.T ≤ 2 * z ^ 33 := by
      have aux_sym_4030 : (z ^ 88) ^ ((3 : ℝ) / 4) = z ^ 66 := by
        rw [← Real.rpow_natCast z 88, ← Real.rpow_mul h_step_18726,
          show ((88 : ℕ) : ℝ) * ((3 : ℝ) / 4) = ((66 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h_step_36618 : z ^ 88 * sc.T ≤ z ^ 66 := by
        rw [← h_step_49867]
        have h_step_41840 : z ^ 88 * y ^ 9 = z ^ 79 := by
          rw [show z ^ 88 = z ^ 79 * z ^ 9 by ring, mul_assoc, ← mul_pow, hzy, one_pow, mul_one]
        rw [h_step_41840]
        exact pow_le_pow_of_le_one h_step_18726 (by linarith) (by norm_num)
      unfold aux_sym_406
      rw [aux_sym_4030]
      calc Real.sqrt (3 * z ^ 66 + z ^ 88 * sc.T) ≤ Real.sqrt ((2 * z ^ 33) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [h_step_36618, pow_nonneg h_step_18726 66])
        _ = 2 * z ^ 33 := Real.sqrt_sq (by positivity)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have h_step_28654 : m ≤ y := hσ.trans h_step_50446
    have hs0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    have aux_sym_4074 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
    have hsy : Real.sqrt m ≤ y :=
      calc Real.sqrt m ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = y := Real.sqrt_sq hy0.le
    have h_step_18013 : z ^ 33 ≤ z ^ 3 / 51 := by
      have h_step_38790 : z ^ 30 ≤ z := by
        simpa using pow_le_pow_of_le_one h_step_18726 (by linarith) (by norm_num : 1 ≤ 30)
      calc z ^ 33 = z ^ 30 * z ^ 3 := by ring
        _ ≤ z * z ^ 3 := by gcongr
        _ ≤ (1 / 51) * z ^ 3 := by gcongr
        _ = z ^ 3 / 51 := by ring
    have h_step_24126 : 8 * m * aux_sym_406 (z ^ 88) sc.T ≤ m * z ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ 8 * m)
      have h2 : m * z ^ 33 ≤ m * (z ^ 3 / 51) := mul_le_mul_of_nonneg_left h_step_18013 hm0
      have h3 : 0 ≤ m * z ^ 3 := by positivity
      nlinarith [h1, h2, h3]
    have hfin : 2 * (m * z ^ 3) ≤ z * Real.sqrt m := by
      have h_step_51707 : m * z ^ 3 = Real.sqrt m ^ 2 * z ^ 3 := by rw [aux_sym_4074]
      have h1 : Real.sqrt m ^ 2 * z ^ 3 ≤ Real.sqrt m * y * z ^ 3 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsy hs0) (pow_nonneg h_step_18726 3)
        nlinarith [this]
      have h2 : Real.sqrt m * y * z ^ 3 = Real.sqrt m * z ^ 2 := by
        rw [show Real.sqrt m * y * z ^ 3 = Real.sqrt m * z ^ 2 * (z * y) by ring, hzy, mul_one]
      have h3 : 2 * (Real.sqrt m * z ^ 2) ≤ z * Real.sqrt m := by
        nlinarith [mul_nonneg (mul_nonneg hs0 h_step_18726) (by linarith : (0 : ℝ) ≤ 1 - 2 * z)]
      linarith [h_step_51707, h1, h2, h3]
    have h_step_29685 : (Fintype.card Pl : ℝ) * (aux_sym_7357.aux_decl_302 sc 1 + aux_sym_7357.aux_decl_302 sc 1) + Fintype.card h_step_43816 * aux_sym_7357.aux_decl_302 sc 1 =
        m * z ^ 3 := by rw [h_step_2075, hcard]; ring
    have h_step_20947 : ((Fintype.card Pl : ℝ) * (8 + 8) + Fintype.card h_step_43816 * 8) * aux_sym_406 (z ^ 88) sc.T =
        8 * m * aux_sym_406 (z ^ 88) sc.T := by rw [hcard]; ring
    have aux_sym_5187 : aux_sym_7357.aux_decl_302 sc 2 * Real.sqrt m = z * Real.sqrt m := by rw [h_step_7756]
    linarith [h_step_29685, h_step_20947, h_step_24126, hfin, aux_sym_5187]

end aux_sym_10207.aux_sym_5838.AuxNs6233.ZmodLogNs4
