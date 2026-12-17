module
public import Proofs.Measure.MeasurePrimeContinuousEq2
public import Proofs.Measure.MeasureMatrixRingHom5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033
open aux_sym_4249.aux_sym_1256.aux_sym_1069

section AuxNs4561
variable {N : ℕ} {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {Y : aux_sym_1797 → Γ} {aux_sym_9454 : aux_sym_1797 → Fin N → Γ}

omit [AddCommGroup Γ] in
theorem aux_lem_30413 {T : aux_sym_1797 → Fin N → Γ} (hT : AuxNs2909 T) (k : Fin N) :
    Indep (fun ω => T ω k) (fun ω (j : {j : Fin N // j ≠ k}) => T ω j) :=
  ((aux_sym_3104 (E := fun ω => T ω k) (E' := fun ω (j : {j : Fin N // j ≠ k}) => T ω j)).1
    (aux_lem_17925 hT (Equiv.piSplitAt k fun _ => Γ))).2.2

theorem aux_lem_5935 (hYW : AuxNs2909 (aux_sym_352 Y aux_sym_9454)) :
    AuxNs2909 (fun ω j => Y ω + aux_sym_9454 ω j) ∧ Indep (fun ω j => Y ω + aux_sym_9454 ω j) Y := by
  obtain ⟨-, hW, hi⟩ := aux_sym_3104.1 hYW
  exact Indep.aux_sym_4519 hW hi.symm fun y => Equiv.addLeft fun _ => y

theorem aux_lem_25268 (hYW : AuxNs2909 (aux_sym_352 Y aux_sym_9454)) (k : Fin N) :
    AuxNs2909 (fun ω => Y ω + aux_sym_9454 ω k) ∧ Indep (fun ω => Y ω + aux_sym_9454 ω k) aux_sym_9454 := by
  obtain ⟨hY, -, hi⟩ := aux_sym_3104.1 hYW
  exact Indep.aux_sym_4519 hY hi fun w => Equiv.addRight (w k)

end AuxNs4561

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (η : aux_sym_3096 p W.M) (s : OnePoint (aux_sym_7932 p))

theorem dist_le_of_nnreal_lem_66 {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : aux_sym_1797 → Γ'} {Y : aux_sym_1797 → Γ}
    {aux_sym_9454 : aux_sym_1797 → Fin N → Γ} (hYW : AuxNs2909 (aux_sym_352 Y aux_sym_9454)) (h_step_26368 : Indep L (aux_sym_352 Y aux_sym_9454)) {z : W.M.F} (hz : AuxNs3846 z)
    (h_step_45742 : aux_sym_34 L z) {e : (aux_sym_1797 → Γ) → W.M.F} (he : AuxStruct273 e) (c : ℝ≥0) (σ : Fin N → auxDef_4947)
    (h_step_29290 : ∀ j, aux_decl_574 (σ j) L = L) (h_step_53145 : ∀ j, aux_decl_574 (σ j) Y = fun ω => Y ω + aux_sym_9454 ω j)
    (h_step_4438 : ∀ j s', σ j • η.aux_sym_347 s' = η.aux_sym_347 s') :
    AuxNs4528.aux_sym_281 s (z ⊞₂ e Y) η - c * aux_sym_6129 (aux_sym_9505 W Y) (e Y) - aux_sym_2804 (e Y) * dist η (AuxNs4528.aux_sym_2745 _ (c • aux_sym_9505 W aux_sym_9454)) / √(N : ℝ) ≤
      AuxNs4528.aux_sym_281 s z η := by
  classical
  obtain ⟨hY, hW, h_step_21219⟩ := aux_sym_3104.1 hYW
  have h_step_16090 : Loc Y := hY.1
  have h_step_3214 : Loc aux_sym_9454 := hW.1
  have hT : AuxNs2909 (fun ω j => Y ω + aux_sym_9454 ω j) := (aux_lem_5935 hYW).1
  have h_step_42092 : ∀ k : Fin N, Indep (fun ω => Y ω + aux_sym_9454 ω k) Y := fun k =>
    (aux_lem_5935 hYW).2.mono (fun ω ω' h => congrFun h k) (aux_lem_22342 Y)
  have h_step_42800 : ∀ k : Fin N, Indep (fun ω => Y ω + aux_sym_9454 ω k) aux_sym_9454 := fun k => (aux_lem_25268 hYW k).2
  have hU : ∀ k (h : k < N), Indep (fun ω => Y ω + aux_sym_9454 ω ⟨k, h⟩)
      (fun ω (j : {j : Fin N // (j : ℕ) < k}) => Y ω + aux_sym_9454 ω j.1) := fun k h =>
    (aux_lem_30413 hT ⟨k, h⟩).mono (aux_lem_22342 _) fun ω ω' h' => funext fun j =>
      congrFun h' ⟨j.1, fun hj => by have hj2 := j.2; rw [hj] at hj2; exact lt_irrefl _ hj2⟩
  have h_step_54076 : ∀ k : Fin N, auxDef_10189 (fun ω => Y ω + aux_sym_9454 ω k) (aux_sym_352 Y aux_sym_9454) := fun k ω ω' h => by
    have h1 : Y ω = Y ω' := congrArg Prod.fst h
    have h2 : aux_sym_9454 ω = aux_sym_9454 ω' := congrArg Prod.snd h
    show Y ω + aux_sym_9454 ω k = Y ω' + aux_sym_9454 ω' k
    rw [h1, h2]
  have h_step_44511 : ∀ k, σ k • e Y = e (fun ω => Y ω + aux_sym_9454 ω k) := fun k => by
    rw [he.eqv (σ k) Y hY, h_step_53145 k]
  have h_step_11434 : ∀ k, AuxNs3846 (σ k • e Y) := fun k => by
    rw [h_step_44511 k]; exact he.aux_sym_3123 _ (aux_lem_25268 hYW k).1
  have h_step_37039 : ∀ k, aux_sym_34 (fun ω => Y ω + aux_sym_9454 ω k) (σ k • e Y) := fun k => by
    have h := (he.eqv.aux_sym_35 hY).smul (σ k)
    rwa [h_step_53145 k] at h
  have h_step_34446 : ∀ k, aux_sym_2804 (σ k • e Y) = aux_sym_2804 (e Y) := fun k => by
    have h := aux_sym_5245 (σ k) (e Y) (e Y)
    rw [aux_sym_10020.aux_sym_2604, aux_sym_10020.aux_sym_2604] at h
    exact (pow_left_inj₀ (aux_sym_10020.aux_sym_6881 _) (aux_sym_10020.aux_sym_6881 _) two_ne_zero).1 h
  have h_step_5406 : ∀ k, aux_sym_6129 (aux_sym_9505 W (aux_sym_352 Y aux_sym_9454)) (σ k • e Y) = aux_sym_6129 (aux_sym_9505 W Y) (e Y) := fun k => by
    have hc : aux_sym_9505 W (aux_sym_352 Y aux_sym_9454) = aux_sym_9505 W (aux_sym_352 (fun ω => Y ω + aux_sym_9454 ω k) aux_sym_9454) := by
      refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
      · have h1 : Y ω + aux_sym_9454 ω k = Y ω' + aux_sym_9454 ω' k := congrArg Prod.fst h
        have h2 : aux_sym_9454 ω = aux_sym_9454 ω' := congrArg Prod.snd h
        rw [h2] at h1
        exact Prod.ext (add_right_cancel h1) h2
      · have h1 : Y ω = Y ω' := congrArg Prod.fst h
        have h2 : aux_sym_9454 ω = aux_sym_9454 ω' := congrArg Prod.snd h
        exact Prod.ext (show Y ω + aux_sym_9454 ω k = Y ω' + aux_sym_9454 ω' k by rw [h1, h2]) h2
    rw [hc, aux_sym_10020.aux_sym_876, (aux_eq_zero_lem_205 (W := W) (h_step_42800 k) (h_step_37039 k)).1, ← h_step_53145 k, ← aux_sym_7913 (σ k) h_step_16090, aux_sym_5245,
      aux_sym_10020.aux_sym_876]
  have h_step_35212 : ∀ (a : ℝ≥0) {y : W.M.F}, AuxNs3846 y → AuxNs3846 (a • y) := fun a y hy q hq => by
    rw [aux_sym_10020.aux_sym_1725]; exact mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg (hy q hq)
  have h_step_25897 : AuxNs3846 (0 : W.M.F) := fun q _ => by rw [aux_sym_10020.aux_eq_zero_lem_1076]
  have h_step_50912 : ∀ {Δ : Type} (Z : aux_sym_1797 → Δ), aux_sym_34 Z (0 : W.M.F) := fun Z g _ => aux_sym_9332 g
  obtain ⟨e', aux_sym_7719⟩ : ∃ f : ℕ → W.M.F, ∀ k (h : k < N), f k = σ ⟨k, h⟩ • e Y :=
    ⟨fun k => if h : k < N then σ ⟨k, h⟩ • e Y else 0, fun k h => by simp [h]⟩
  have key : ∀ k, k ≤ N →
      aux_sym_34 (aux_sym_352 Y aux_sym_9454) (aux_sym_10020.aux_sym_5842 e' k) ∧
      aux_sym_34 (fun ω (j : {j : Fin N // (j : ℕ) < k}) => Y ω + aux_sym_9454 ω j.1) (aux_sym_10020.aux_sym_5842 e' k) ∧
      aux_sym_2804 (aux_sym_10020.aux_sym_5842 e' k) ^ 2 = k * aux_sym_2804 (e Y) ^ 2 ∧
      aux_sym_6129 (aux_sym_9505 W (aux_sym_352 Y aux_sym_9454)) (aux_sym_10020.aux_sym_5842 e' k) = k * aux_sym_6129 (aux_sym_9505 W Y) (e Y) ∧
      aux_sym_10020.aux_sym_5842 (fun i => z ⊞₂ e' i) k = (k : ℝ≥0) • z ⊞₂ aux_sym_10020.aux_sym_5842 e' k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [aux_sym_10020.aux_sym_5842, Nat.cast_zero, zero_mul, aux_sym_10020.aux_eq_zero_lem_2150, aux_sym_10020.aux_eq_zero_lem_235, aux_sym_10020.nnreal_eq_zero_lem_2,
        aux_sym_10020.aux_sym_4274]
      exact ⟨h_step_50912 _, h_step_50912 _, by norm_num, trivial, trivial⟩
    | succ k ih =>
      intro hk
      have h : k < N := hk
      obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537⟩ := ih h.le
      have h_step_44514 : e' k = σ ⟨k, h⟩ • e Y := aux_sym_7719 k h
      have h_step_18278 : aux_sym_34 (aux_sym_352 Y aux_sym_9454) (e' k) := h_step_44514 ▸ (h_step_37039 _).mono (h_step_54076 _)
      show aux_sym_34 (aux_sym_352 Y aux_sym_9454) (aux_sym_10020.aux_sym_5842 e' k ⊞₂ e' k) ∧
        aux_sym_34 (fun ω (j : {j : Fin N // (j : ℕ) < k + 1}) => Y ω + aux_sym_9454 ω j.1) (aux_sym_10020.aux_sym_5842 e' k ⊞₂ e' k) ∧
        aux_sym_2804 (aux_sym_10020.aux_sym_5842 e' k ⊞₂ e' k) ^ 2 = ((k + 1 : ℕ) : ℝ) * aux_sym_2804 (e Y) ^ 2 ∧
        aux_sym_6129 (aux_sym_9505 W (aux_sym_352 Y aux_sym_9454)) (aux_sym_10020.aux_sym_5842 e' k ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ) * aux_sym_6129 (aux_sym_9505 W Y) (e Y) ∧
        aux_sym_10020.aux_sym_5842 (fun i => z ⊞₂ e' i) k ⊞₂ (z ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ≥0) • z ⊞₂ (aux_sym_10020.aux_sym_5842 e' k ⊞₂ e' k)
      refine ⟨(aux_lem_5172 _).1.box _ aux_sym_7635 _ h_step_18278, ?_, ?_, ?_, ?_⟩
      · refine (aux_lem_5172 _).1.box _ (aux_sym_4725.mono fun ω ω' h' => funext fun j => ?_) _ ?_
        · exact congrFun h' ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        · rw [h_step_44514]
          exact (h_step_37039 _).mono fun ω ω' h' => congrFun h' ⟨⟨k, h⟩, Nat.lt_succ_self k⟩
      · have h0 : aux_sym_6129 (aux_sym_10020.aux_sym_5842 e' k) (e' k) = 0 := by
          rw [aux_sym_10020.aux_sym_876, h_step_44514]
          exact aux_eq_zero_lem_338 (hU k h) (h_step_11434 _) (h_step_37039 _) aux_sym_4725
        rw [aux_sym_10020.aux_eq_lem_15214, aux_sym_5959, h0, h_step_44514, h_step_34446]
        push_cast; ring
      · rw [aux_eq_lem_5648 (W := W) hYW aux_sym_7635 h_step_18278, aux_sym_6145, h_step_44514, h_step_5406]
        push_cast; ring
      · have hb := aux_sym_10020.aux_sym_2792 (k : ℝ≥0) 1 z
        rw [one_smul] at hb
        have hN2 : AuxNs3846 ((k : ℝ≥0) • z ⊞₂ z) := by rw [hb]; exact h_step_35212 _ hz
        have hp := (dist_eq_lem_155 h_step_26368 (h_step_35212 k hz) hz hN2 ((aux_lem_5172 L).1.smul _ _ h_step_45742) h_step_45742 aux_sym_7635 h_step_18278).2.2
        rw [aux_sym_8537, hp, hb]
        push_cast; rfl
  obtain ⟨h_step_24276, -, hSn, h_step_50624, hbx⟩ := key N le_rfl
  have aux_sym_6804 : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have aux_sym_3331 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hm : auxDef_12919 (fun k => z ⊞₂ e' k) (N - 1) = z ⊞₂ (N : ℝ≥0)⁻¹ • aux_sym_10020.aux_sym_5842 e' N := by
    rw [aux_sym_10020.nnreal_eq_lem_61, show ((N - 1 : ℕ) : ℝ≥0) + 1 = N by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hN],
      Nat.sub_add_cancel hN, hbx, aux_sym_10020.aux_sym_7451, smul_smul, inv_mul_cancel₀ aux_sym_6804, one_smul]
  have hcon : AuxNs4528.aux_sym_281 s (z ⊞₂ e Y) η ≤ AuxNs4528.aux_sym_281 s (z ⊞₂ (N : ℝ≥0)⁻¹ • aux_sym_10020.aux_sym_5842 e' N) η := by
    rw [← hm]
    have hK : AuxNs2188 {w : W.M.F | AuxNs4528.aux_sym_281 s (z ⊞₂ e Y) η ≤ AuxNs4528.aux_sym_281 s w η} := by
      intro a ha b hb t ht
      have ha' : AuxNs4528.aux_sym_281 s (z ⊞₂ e Y) η ≤ AuxNs4528.aux_sym_281 s a η := ha
      have hb' : AuxNs4528.aux_sym_281 s (z ⊞₂ e Y) η ≤ AuxNs4528.aux_sym_281 s b η := hb
      show AuxNs4528.aux_sym_281 s (z ⊞₂ e Y) η ≤ AuxNs4528.aux_sym_281 s (aux_sym_3431 a b t) η
      refine le_trans ?_ (AuxNs4528.aux_lem_17396 η s a b t ht)
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ha'), mul_nonneg ht.1 (sub_nonneg.2 hb')]
    refine aux_mem_lem_418 hK (N - 1) fun i hi => ?_
    have hi' : i < N := by omega
    show AuxNs4528.aux_sym_281 s (z ⊞₂ e Y) η ≤ AuxNs4528.aux_sym_281 s (z ⊞₂ e' i) η
    have hx : z ⊞₂ e' i = σ ⟨i, hi'⟩ • (z ⊞₂ e Y) := by rw [aux_sym_5795, h_step_45742 _ (h_step_29290 _), aux_sym_7719 i hi']
    rw [hx, aux_eq_lem_8056 η s (h_step_4438 _)]
  have h_step_22069 : aux_sym_34 (aux_sym_352 Y aux_sym_9454) ((N : ℝ≥0)⁻¹ • aux_sym_10020.aux_sym_5842 e' N) := (aux_lem_5172 _).1.smul _ _ h_step_24276
  have h_step_5656 : aux_sym_34 (aux_sym_352 Y aux_sym_9454) (aux_sym_9505 W aux_sym_9454) := (aux_sym_9660 h_step_3214).mono (aux_sym_2975 Y aux_sym_9454)
  have hdist : dist (z ⊞₂ (N : ℝ≥0)⁻¹ • aux_sym_10020.aux_sym_5842 e' N) z = aux_sym_2804 (e Y) / √(N : ℝ) := by
    have h1 := (dist_eq_lem_62 h_step_26368 hz h_step_45742 h_step_22069 (h_step_50912 _)).1
    rw [aux_sym_10020.aux_sym_4274] at h1
    rw [h1]
    show aux_sym_2804 ((N : ℝ≥0)⁻¹ • aux_sym_10020.aux_sym_5842 e' N) = _
    have hs : aux_sym_2804 (aux_sym_10020.aux_sym_5842 e' N) = √(N : ℝ) * aux_sym_2804 (e Y) := by
      rw [← Real.sqrt_sq (aux_sym_10020.aux_sym_6881 (aux_sym_10020.aux_sym_5842 e' N)), hSn, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (aux_sym_10020.aux_sym_6881 _)]
    have h_step_12771 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hr0 : √(N : ℝ) ≠ 0 := fun h0 => aux_sym_3331 (by rw [← h_step_12771, h0, zero_mul])
    rw [aux_sym_10020.aux_eq_lem_14871, hs, NNReal.coe_inv, NNReal.coe_natCast]
    generalize √(N : ℝ) = r at h_step_12771 hr0 ⊢
    rw [← h_step_12771]
    field_simp
  have h_step_30850 : aux_sym_6129 z (aux_sym_9505 W aux_sym_9454) = 0 := aux_eq_zero_lem_338 h_step_26368 hz h_step_45742 h_step_5656
  have h_step_21831 : aux_sym_6129 (z ⊞₂ (N : ℝ≥0)⁻¹ • aux_sym_10020.aux_sym_5842 e' N) (aux_sym_9505 W aux_sym_9454) = aux_sym_6129 ((N : ℝ≥0)⁻¹ • aux_sym_10020.aux_sym_5842 e' N) (aux_sym_9505 W aux_sym_9454) := by
    have hp := (dist_eq_lem_155 h_step_26368 hz h_step_25897 (by rwa [aux_sym_10020.aux_sym_4274]) h_step_45742 (h_step_50912 _) h_step_22069 h_step_5656).2.1
    rwa [aux_sym_10020.aux_sym_3680, aux_sym_10020.aux_eq_zero_lem_235, zero_add] at hp
  have h_step_27786 : 0 ≤ aux_sym_6129 (aux_sym_9505 W Y) (aux_sym_10020.aux_sym_5842 e' N) := by
    refine le_trans (le_of_eq ?_) (aux_sym_10020.finset_sum_le_lem_19 (aux_sym_9505 W Y) e' N)
    refine (Finset.sum_eq_zero fun i hi => ?_).symm
    have hi' := Finset.mem_range.1 hi
    rw [aux_sym_7719 i hi', aux_sym_10020.aux_sym_876]
    exact aux_eq_zero_lem_338 (h_step_42092 _) (h_step_11434 _) (h_step_37039 _) (aux_sym_9660 h_step_16090)
  have h_step_47938 : aux_sym_6129 ((N : ℝ≥0)⁻¹ • aux_sym_10020.aux_sym_5842 e' N) (aux_sym_9505 W aux_sym_9454) ≤ aux_sym_6129 (aux_sym_9505 W Y) (e Y) := by
    have hb := aux_sym_10020.aux_lem_27896 ((N : ℝ≥0)⁻¹ • aux_sym_10020.aux_sym_5842 e' N) (aux_sym_9505 W Y) (aux_sym_9505 W aux_sym_9454)
    rw [← (aux_sym_9780 (W := W) h_step_21219).1, aux_sym_10020.aux_sym_876 _ (aux_sym_9505 W (aux_sym_352 Y aux_sym_9454)), aux_sym_10020.aux_sym_876 _ (aux_sym_9505 W Y),
      aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.eq_of_nnreal_lem_359, h_step_50624, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_cancel_left₀ aux_sym_3331] at hb
    have : 0 ≤ (N : ℝ)⁻¹ * aux_sym_6129 (aux_sym_9505 W Y) (aux_sym_10020.aux_sym_5842 e' N) := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) h_step_27786
    linarith
  have hq := AuxNs4528.dist_le_lem_66 η (AuxNs4528.aux_sym_2745 _ (c • aux_sym_9505 W aux_sym_9454)) s (z ⊞₂ (N : ℝ≥0)⁻¹ • aux_sym_10020.aux_sym_5842 e' N) z
  rw [AuxNs4528.aux_eq_lem_1582, AuxNs4528.aux_eq_lem_1582, aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.eq_of_nnreal_lem_359, h_step_21831, h_step_30850, hdist] at hq
  have hc : (c : ℝ) * aux_sym_6129 ((N : ℝ≥0)⁻¹ • aux_sym_10020.aux_sym_5842 e' N) (aux_sym_9505 W aux_sym_9454) ≤ c * aux_sym_6129 (aux_sym_9505 W Y) (e Y) :=
    mul_le_mul_of_nonneg_left h_step_47938 c.coe_nonneg
  have hr : aux_sym_2804 (e Y) / √(N : ℝ) * dist η (AuxNs4528.aux_sym_2745 _ (c • aux_sym_9505 W aux_sym_9454)) =
      aux_sym_2804 (e Y) * dist η (AuxNs4528.aux_sym_2745 _ (c • aux_sym_9505 W aux_sym_9454)) / √(N : ℝ) := by ring
  linarith

end aux_sym_9833.Cone
