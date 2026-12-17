module

public import Proofs.Measure.MeasureGaloisNumberField121
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasurableMeasureGalois7
public import Proofs.ZMod.ZmodFinsetCard15

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs4336
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_eq_of_finset_lem_132 (E : AuxNs3964 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (aux_sym_4518 s u).aux_sym_181 = ∑ i ∈ s, (u i).aux_sym_181 := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).aux_sym_181 = (l.map aux_sym_6440.aux_sym_181).sum := by
    intro l
    induction l with
    | nil => simpa using aux_sym_6440.aux_sym_8397
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, aux_sym_6440.aux_eq_lem_2289, ih]
  unfold aux_sym_4518
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem sum_le_of_finset_lem_121 (E : AuxNs3964 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    aux_sym_2804 (aux_sym_4518 s u) ≤ ∑ i ∈ s, aux_sym_2804 (u i) := by
  have aux_sym_903 : ∀ x y : E.w.W.M.F, aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
    intro x y
    have h := aux_eq_lem_15214 x y
    have hi := (abs_le.mp (aux_le_lem_2748 x y)).2
    nlinarith [aux_sym_6881 (x ⊞₂ y), aux_sym_6881 x, aux_sym_6881 y]
  have key : ∀ l : List E.w.W.M.F, aux_sym_2804 (l.foldr (· ⊞₂ ·) 0) ≤ (l.map aux_sym_2804).sum := by
    intro l
    induction l with
    | nil => simp [aux_eq_zero_lem_2150]
    | cons x l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (aux_sym_903 _ _).trans (by linarith)
  unfold aux_sym_4518
  refine (key _).trans (le_of_eq ?_)
  rw [List.map_map]
  exact Finset.sum_map_toList s _

theorem aux_eq_zero_lem_1814 (E : AuxNs3964 L) {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} {X : aux_sym_1797 → aux_sym_8728 E.w.D q}
    (h1 : 1 ≤ m) (hn : m ≤ E.sc.n) (ha : aux_sym_4209.aux_sym_7508 E.g m a) (hq : aux_sym_7570 E.w E.sc m q) (hX : AuxNs2909 X) :
    (E.ℛ.aux_sym_3555 a q X).aux_sym_181 = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem log_le_lem_755 (E : AuxNs3964 L) {m r q : ℕ} (h : E.AuxNs421 m r q) (hq : 1 ≤ q) :
    Real.log q ≤ (E.Z ^ 5 + 1) * E.Z := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_25930 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.aux_sym_10850
  have h_step_8033 : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.aux_sym_7328 := by exact_mod_cast E.fld_2823
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.aux_sym_5647, E.aux_sym_8422]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.fld_2681.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.aux_sym_4968
  have h_step_20738 : q ≤ E.top := by
    rcases h.2.2 with h' | h'
    · have h_step_29573 : 1 ≤ E.Υ := Nat.one_le_pow _ _ (by have := E.aux_sym_10850; show 0 < (E.p.1.P : ℕ); omega)
      calc q = q * 1 := (mul_one _).symm
        _ ≤ q * E.Υ := Nat.mul_le_mul_left _ h_step_29573
        _ ≤ E.top := h'
    · exact h'.le
  have h_step_14299 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (q : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have h0 : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast h_step_20738
    simpa [AuxNs3964.top, AuxNs3964.P] using h0
  have h2 := Real.log_le_log h_step_14299 h1
  rw [Real.log_pow] at h2
  have h3 : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_step_21020 : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have h_step_26212 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.Z :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := h2
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul h3 h_step_26212 h_step_21020 (by positivity)

theorem aux_sym_16 (hH : AuxNs305.expNnrealDef_4 L) : ∃ κ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    F.B.aux_sym_181 = 0 ∧ aux_sym_2804 F.B ≤ E.Z ^ κ ∧ (u₀ F).aux_sym_181 = 0 ∧ aux_sym_2804 (u₀ F) ≤ E.Z ^ κ ∧
      (aux_sym_6227 F).aux_sym_181 = 0 ∧ aux_sym_2804 (aux_sym_6227 F) ≤ E.Z ^ κ := by
  obtain ⟨c₁, hc₁⟩ := aux_le_lem_8427 (L := L)
  obtain ⟨c₂, hc₂⟩ := card_le_lem_311 (L := L) 1
  refine ⟨8, c₁ + c₂, fun E hE F => ?_⟩
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have hm1 : 1 ≤ F.m' := F.fld_1701.trans F.aux_sym_2600
  have h_step_25315 : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.fld_2145
  have hfr : AuxNs2909 (aux_sym_352 (fun ω (i : Fin F.S.r) => F.X.X' i ω)
      (fun ω => ((fun i : Fin (F.S.r + 1 - F.S.r) => F.X.X (F.S.r + i) ω), F.X.U ω))) :=
    aux_sym_141.AuxNs5544.Frame.aux_lem_18355 F.X F.S.r le_rfl
  obtain ⟨hXs, -, hi⟩ := aux_sym_3104.1 hfr
  have hX' : ∀ j : Fin F.S.r, AuxNs2909 (F.X.X' j) := fun j => (aux_iff_lem_1763.1 hXs).1 j
  have h_step_54353 : AuxNs2909 (F.X.X 0) := by
    have h0 := aux_sym_141.AuxNs5544.Frame.aux_lem_18355 F.X 0 (Nat.zero_le _)
    exact (aux_iff_lem_1763.1 (aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_10511 h0))).1 ⟨0, by omega⟩
  have h_step_38057 : ∀ j : Fin F.S.r, AuxNs2909 (aux_sym_9732 F j) := by
    intro j
    have hij : aux_sym_4249.aux_sym_1256.Indep (F.X.X' j) (fun ω => F.X.U ω) :=
      hi.mono (fun x y h => congrFun h j) (fun x y h => congrArg Prod.snd h)
    exact (aux_sym_4249.aux_sym_1256.Indep.aux_sym_4519 (hX' j) hij
      fun u => Equiv.subRight (aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (u j))).1
  have hadm : ∀ j : Fin F.S.r, aux_sym_7570 E.w E.sc F.m' (F.S.N j) := fun j =>
    F.adm j (by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact aux_eq_zero_lem_1814 E F.aux_sym_10919.1 F.aux_sym_10919.2.1 F.aux_sym_10919.2.2.2.1 F.aux_sym_10919.2.2.2.2 h_step_54353
  · have h : aux_sym_2804 F.B ^ 2 ≤ E.Z ^ 2 :=
      hc₁ E (hE.mono (by omega)) F.m (F.S.N 0) (E.aux_sym_8338 F.v) (F.X.X 0) F.aux_sym_10919 h_step_54353
    have hle : aux_sym_2804 F.B ≤ E.Z := (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by linarith) (by norm_num)).1 h
    exact hle.trans (le_self_pow₀ aux_sym_1266 (by norm_num))
  · show (aux_sym_4518 Finset.univ fun j : Fin F.S.r => E.ℛ.aux_sym_3555 (F.e j) (F.S.N j) (F.X.X' j)).aux_sym_181 = 0
    rw [sum_eq_of_finset_lem_132 E]
    exact Finset.sum_eq_zero fun j _ =>
      aux_eq_zero_lem_1814 E hm1 F.fld_2649 (AuxNs2764.AuxNs1879.aux_lem_20776 F j) (hadm j) (hX' j)
  · have hcard : (Fintype.card (Fin F.S.r) : ℝ) ≤ E.Z ^ 1 := by
      rw [Fintype.card_fin, pow_one]; exact h_step_25315
    have h := hc₂ E (hE.mono (by omega)) F.m' (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j)
      (fun j => F.X.X' j) hcard
      (fun j => ⟨hm1, F.fld_2649, F.fld_2145, AuxNs2764.AuxNs1879.aux_lem_20776 F j, hadm j⟩) hX'
    exact h.trans (pow_le_pow_right₀ aux_sym_1266 (by norm_num))
  · show ((E.A)⁻¹ • finsetDef_253 F).aux_sym_181 = 0
    rw [aux_sym_6440.aux_sym_1080]
    have h0 : (finsetDef_253 F).aux_sym_181 = 0 := by
      unfold finsetDef_253
      rw [sum_eq_of_finset_lem_132 E]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hm : (aux_sym_9505 E.w.W (aux_sym_9732 F j)).aux_sym_181 = 0 := (E.w.W.aux_eq_zero_lem_665 (aux_lem_15041 (h_step_38057 j).1)).1
      rw [aux_sym_6440.aux_sym_1080, hm, mul_zero]
    rw [h0, mul_zero]
  · show aux_sym_2804 ((E.A)⁻¹ • finsetDef_253 F) ≤ E.Z ^ 8
    rw [aux_eq_lem_14871]
    have h_step_4118 : 0 < E.g.β * E.Z := mul_pos E.g.fld_2271 (by linarith)
    have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ h_step_4118.le
    have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
      have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
        one_add_mul_le_pow (by norm_num) _
      have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.aux_sym_10850
      have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
        pow_le_pow_left₀ (by norm_num) hP _
      have h3 := E.pow_le
      norm_num at h1
      linarith
    have h_step_1224 : E.Z ^ 5 + 1 ≤ E.Z ^ 6 := by
      have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ aux_sym_1266
      have h7 : 100 * E.Z ^ 5 ≤ E.Z * E.Z ^ 5 := mul_le_mul_of_nonneg_right aux_sym_5944 (by positivity)
      have e : E.Z ^ 6 = E.Z * E.Z ^ 5 := by ring
      rw [e]; linarith
    have hF : ∀ j : Fin F.S.r, aux_sym_2804 (aux_sym_9505 E.w.W (aux_sym_9732 F j)) ≤ E.Z ^ 4 := by
      intro j
      have h1 := log_card_eq_lem_20 E (aux_sym_9732 F j) (h_step_38057 j)
      have hN1 : 1 ≤ F.S.N j := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have hj : (j : ℕ) ≤ F.r := by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega
      have aux_sym_5417 := log_le_lem_755 E (F.side j hj) hN1
      have hc : (Fintype.card (aux_sym_8728 E.w.D (F.S.N j)) : ℝ) = (F.S.N j : ℝ) ^ Fintype.card E.w.D := by
        simp [aux_sym_8728, Fintype.card_pi, ZMod.card]
      have h_step_17229 : 0 ≤ Real.log (F.S.N j : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
      have h2 : aux_sym_2804 (aux_sym_9505 E.w.W (aux_sym_9732 F j)) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
        rw [h1, hc, Real.log_pow]
        calc ((Fintype.card E.w.D : ℕ) : ℝ) * Real.log (F.S.N j) ≤ E.Z * ((E.Z ^ 5 + 1) * E.Z) :=
              mul_le_mul hd aux_sym_5417 h_step_17229 (by linarith)
          _ ≤ E.Z * (E.Z ^ 6 * E.Z) := by gcongr
          _ = (E.Z ^ 4) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by positivity) (by norm_num)).1 h2
    have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := fun j => by
      rw [Real.coe_toNNReal']; exact max_le (F.fld_1136 j) h_step_4118.le
    have hT : aux_sym_2804 (finsetDef_253 F) ≤ F.S.r * (E.g.β * E.Z * E.Z ^ 4) := by
      unfold finsetDef_253
      refine (sum_le_of_finset_lem_121 E _ _).trans ?_
      calc ∑ j : Fin F.S.r, aux_sym_2804 ((F.σ j).toNNReal • aux_sym_9505 E.w.W (aux_sym_9732 F j)) ≤
            ∑ _j : Fin F.S.r, E.g.β * E.Z * E.Z ^ 4 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [aux_eq_lem_14871]
            exact mul_le_mul (hσ j) (hF j) (aux_sym_6881 _) h_step_4118.le
        _ = F.S.r * (E.g.β * E.Z * E.Z ^ 4) := by simp
    rw [NNReal.coe_inv, hA]
    calc (E.g.β * E.Z)⁻¹ * aux_sym_2804 (finsetDef_253 F) ≤ (E.g.β * E.Z)⁻¹ * (F.S.r * (E.g.β * E.Z * E.Z ^ 4)) :=
          mul_le_mul_of_nonneg_left hT (inv_nonneg.2 h_step_4118.le)
      _ = F.S.r * E.Z ^ 4 * ((E.g.β * E.Z)⁻¹ * (E.g.β * E.Z)) := by ring
      _ = F.S.r * E.Z ^ 4 := by rw [inv_mul_cancel₀ h_step_4118.ne', mul_one]
      _ ≤ E.Z * E.Z ^ 4 := mul_le_mul_of_nonneg_right h_step_25315 (by positivity)
      _ = E.Z ^ 5 := by ring
      _ ≤ E.Z ^ 8 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs4336

end
