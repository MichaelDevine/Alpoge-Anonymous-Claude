module

public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.Measure.MeasureZmodNnrealLe9
public import Proofs.Measure.MeasureZmodDist40
public import Proofs.Metric.ZmodDistLogEq2
public import Proofs.Measure.MeasureDistLogLe9
public import Proofs.Metric.DistNnrealEq8
public import Proofs.Measure.MeasureIntegralFilterMem
public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Measure.MeasureFilterDist32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs15

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs207

private theorem aux_le_lem_10102 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem aux_le_lem_9602 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun ω => A ω ∨ B ω) ≤ aux_sym_297 A + aux_sym_297 B := by
  unfold aux_sym_297
  exact measureReal_union_le _ _

private theorem aux_lem_30377 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : aux_sym_1797 → ∀ α, ZMod (q α)} (aux_sym_5944 : AuxNs2909 Z) (α : τ) : AuxNs2909 fun o => Z o α := by
  have hb : AuxNs234 (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    aux_lem_30302 _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact aux_sym_5944.comp hb

private theorem card_le_of_zmod_finset_lem_6 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : aux_sym_10343.aux_sym_297 P ≤ (s.card : ℝ) / n := by
  classical
  unfold aux_sym_10343.aux_sym_297
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

private theorem aux_le_lem_6904 {T M : ℝ} (hT : 100 ≤ T) (hM : T ≤ M) :
    aux_sym_406 (2 * (3 * (M ^ 4)⁻¹)) T ≤ M⁻¹ / 2 := by
  have aux_sym_7333 : 0 < M := by linarith
  unfold aux_sym_406
  have r : (2 * (3 * (M ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (M ^ 3)⁻¹ := by
    rw [show 2 * (3 * (M ^ 4)⁻¹) = 6 * (M ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((M ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (M ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast M 4, ← Real.rpow_mul aux_sym_7333.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have aux_sym_7858 : 2 * (3 * (M ^ 4)⁻¹) * T ≤ 6 * (M ^ 3)⁻¹ := by
    have h1 : 2 * (3 * (M ^ 4)⁻¹) * T = 6 * (M ^ 3)⁻¹ * (T / M) := by field_simp; ring
    have h2 : T / M ≤ 1 := by rw [div_le_one aux_sym_7333]; exact hM
    rw [h1]
    have h3 : 0 ≤ 6 * (M ^ 3)⁻¹ := by positivity
    nlinarith
  have aux_sym_755 : (M⁻¹ / 2) ^ 2 = (M ^ 3)⁻¹ * (M / 4) := by field_simp; ring
  rw [aux_sym_755]
  have h3 : 0 < (M ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ M / 4 by linarith) h3.le
  nlinarith

private theorem aux_eq_lem_10017 {σ : Type} [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Unit Empty σ) {Q : σ → ℕ}
    (u : ℤ) (X : Box Q) : e.aux_sym_4519 u X (e.lo ()) = X (e.lo ()) := by
  have aux_sym_8119 : e.symm (e.lo ()) = Sum.inl ((), 1) := e.symm_apply_apply _
  simp [aux_sym_6449.aux_sym_4519, aux_sym_6449.zmodDef_7, aux_sym_8119]

private theorem aux_le_lem_3038 {σ : Type} [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K : ℝ} (hK : 0 < K) (hu : (|u| : ℝ) ≤ H)
    (hQ : H * K * Q (e.lo ()) ≤ Q (e.up ())) {B : aux_sym_1797 → Box Q} (hB : AuxNs2909 B) :
    aux_sym_297 (fun o => ((e.aux_sym_4519 u (B o) (e.up ())).val : ℤ) ≠
      ((B o (e.up ())).val : ℤ) + u * ((B o (e.lo ())).val : ℤ)) ≤ K⁻¹ := by
  classical
  have h_step_21911 : AuxNs2909 fun o => B o (e.up ()) := aux_lem_30377 hB _
  have h_step_22354 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : ((u.natAbs : ℕ) : ℝ) ≤ H := by rw [Nat.cast_natAbs]; exact_mod_cast hu
  have hfin : ((u.natAbs * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) ≤ K⁻¹ := by
    push_cast
    have h_step_7688 : (u.natAbs : ℝ) * Q (e.lo ()) * K ≤ Q (e.up ()) := by
      calc (u.natAbs : ℝ) * Q (e.lo ()) * K ≤ H * Q (e.lo ()) * K := by gcongr
        _ = H * K * Q (e.lo ()) := by ring
        _ ≤ Q (e.up ()) := hQ
    rw [div_le_iff₀ h_step_22354]
    have := mul_le_mul_of_nonneg_right h_step_7688 (inv_nonneg.mpr hK.le)
    rw [mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at this
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have key : ∀ Z : Box Q, ¬ (Q (e.up ()) ≤ (Z (e.up ())).val + m * Q (e.lo ())) →
        ((e.aux_sym_4519 (m : ℤ) Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by
      intro Z aux_sym_5944
      rw [not_le] at aux_sym_5944
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have h_step_54988 : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up ())).val + m * (Z (e.lo ())).val < Q (e.up ()) := by linarith
      rw [e.zmod_eq_lem_116]
      have hc : Z (e.up ()) + ((((m : ℤ) * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val + m * (Z (e.lo ())).val : ℕ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    calc _ ≤ aux_sym_297 (fun o => Q (e.up ()) ≤ (B o (e.up ())).val + m * Q (e.lo ())) :=
          aux_le_lem_10102 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = aux_sym_10343.aux_sym_297 (fun y : ZMod (Q (e.up ())) => Q (e.up ()) ≤ y.val + m * Q (e.lo ())) :=
          aux_sym_1069.aux_eq_lem_2616 h_step_21911 (fun y => Q (e.up ()) ≤ y.val + m * Q (e.lo ()))
      _ ≤ ((Finset.Ico (Q (e.up ()) - m * Q (e.lo ())) (Q (e.up ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          card_le_of_zmod_finset_lem_6 _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ ((Int.natAbs (m : ℤ) * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) := by
          rw [Nat.card_Ico, Int.natAbs_natCast]
          gcongr
          exact tsub_tsub_le
      _ ≤ K⁻¹ := hfin
  · obtain ⟨m, hm'⟩ : ∃ m : ℕ, u = -(m : ℤ) := ⟨u.natAbs, by omega⟩
    have key : ∀ Z : Box Q, ¬ ((Z (e.up ())).val < m * Q (e.lo ())) →
        ((e.aux_sym_4519 u Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) := by
      intro Z aux_sym_5944
      rw [not_lt] at aux_sym_5944
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have h_step_54988 : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have aux_sym_4921 : (Z (e.up ())).val < Q (e.up ()) := ZMod.val_lt _
      rw [e.zmod_eq_lem_116]
      have hc : Z (e.up ()) + (((u * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      have hlo : (0 : ℤ) ≤ ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) := by
        rw [hm']
        have : ((m * (Z (e.lo ())).val : ℕ) : ℤ) ≤ ((Z (e.up ())).val : ℤ) := by exact_mod_cast h_step_54988.trans aux_sym_5944
        push_cast at this
        linarith
      have hhi : ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) < (Q (e.up ()) : ℤ) := by
        rw [hm']
        have : (0 : ℤ) ≤ (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by positivity
        have h2 : ((Z (e.up ())).val : ℤ) < (Q (e.up ()) : ℤ) := by exact_mod_cast aux_sym_4921
        linarith
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]
    have h_step_53620 : Int.natAbs u = m := by rw [hm']; simp
    calc _ ≤ aux_sym_297 (fun o => (B o (e.up ())).val < m * Q (e.lo ())) :=
          aux_le_lem_10102 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = aux_sym_10343.aux_sym_297 (fun y : ZMod (Q (e.up ())) => y.val < m * Q (e.lo ())) :=
          aux_sym_1069.aux_eq_lem_2616 h_step_21911 (fun y => y.val < m * Q (e.lo ()))
      _ ≤ ((Finset.range (m * Q (e.lo ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          card_le_of_zmod_finset_lem_6 _ (fun y hy => Finset.mem_range.mpr hy)
      _ ≤ ((Int.natAbs u * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) := by
          rw [Finset.card_range, h_step_53620]
      _ ≤ K⁻¹ := hfin

open Classical in
theorem aux_le_lem_4032 (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} (e : aux_sym_6449 Unit Empty σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {u : ℤ} {H : ℝ},
    1 ≤ H → (|u| : ℝ) ≤ H → H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) → sc.e ≤ (sc.T ^ c)⁻¹ →
    ∀ B : aux_sym_1797 → Box Q, AuxNs2909 B →
      (∀ R₁ D₁ : ℝ, 2 * sc.G + 1 ≤ R₁ → 10 ^ 6 * ((c₁ : ℝ) + 3) * sc.G ^ 2 ≤ D₁ →
        w.aux_sym_49 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y B) R₁ D₁ (sc.T ^ c₁)⁻¹) ∧
      sc.ω.AuxNs6603 (sc.T ^ c₁)⁻¹ (fun P =>
        ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs1163 sc.τ E (fun α => aux_sym_1850 fun o => B o α) →
          dist (w.A.auxDef_6224 P ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y B))
              (w.aux_decl_194 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
                E (e.lo ()) ω) ⊞₂ w.aux_decl_194 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤ (sc.T ^ c₁)⁻¹ ∧
            |(w.aux_decl_194 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
                E (e.lo ()) ω) ⊞₂ w.aux_decl_194 P sc.n (st (e.lo ())) (E (e.lo ()))).aux_sym_181| ≤ (sc.T ^ c₁)⁻¹) := by
  refine ⟨4 * (c₁ + 2), ?_⟩
  intro c hc σ _ _ w sc e Q _ st J u H hH hu aux_sym_3898 he B hB
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have h_step_13020 : sc.T ≤ sc.G := sc.aux_sym_10381; have he0 := sc.aux_sym_1729
  set t : ℝ := (sc.T ^ c₁)⁻¹ with ht
  have aux_sym_9449 : 0 < t := by positivity
  set M : ℝ := sc.T ^ (c₁ + 2) with h_step_20107
  have hM1 : sc.T ≤ M := by rw [h_step_20107]; exact le_self_pow₀ aux_sym_9572 (by omega)
  have aux_sym_7333 : 0 < M := by linarith
  have h_step_13241 : M ^ 4 ≤ sc.T ^ c := by
    rw [h_step_20107, ← pow_mul]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_3134 : 0 < sc.T ^ c := by positivity
  have h_step_29685 : sc.e ≤ (M ^ 4)⁻¹ := he.trans (inv_anti₀ (by positivity) h_step_13241)
  have h_step_35330 : (M ^ 4)⁻¹ ≤ M⁻¹ / 100 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h3 : 100 ≤ M ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) (hT.trans hM1) 3]
    have : M⁻¹ / 100 * M ^ 4 = M ^ 3 / 100 := by field_simp
    rw [this, le_div_iff₀ (by norm_num)]; linarith
  have h_step_13727 : M⁻¹ ≤ t / 10000 := by
    have h2 : M = sc.T ^ c₁ * sc.T ^ 2 := by rw [h_step_20107, pow_add]
    have h3 : 10000 ≤ sc.T ^ 2 := by nlinarith
    rw [h2, mul_inv, ht]
    have h4 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using h3
    nlinarith [(by positivity : 0 ≤ (sc.T ^ c₁)⁻¹)]
  have h_step_32748 : 0 < M⁻¹ := by positivity
  have h_step_1097 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le aux_sym_9572
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one aux_sym_4786]; linarith [sc.aux_sym_2272, (div_le_one aux_sym_4786).mpr (show (1:ℝ) ≤ sc.T from aux_sym_9572)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.fld_2523]
  set h_step_13854 : aux_sym_1797 → ZMod (Q (e.up ())) := fun o => e.aux_sym_4519 u (B o) (e.up ()) with h_step_19671
  set aux_sym_1614 : aux_sym_1797 → ZMod (Q (e.lo ())) := fun o => B o (e.lo ()) with h_step_43841
  have hSU : AuxNs2909 fun o => e.aux_sym_4519 u (B o) := AuxNs207.aux_lem_24513 (e.aux_lem_9120 u) _ hB
  have h_step_45997 : AuxNs2909 h_step_13854 := aux_lem_30377 hSU (e.up ())
  have h_step_9377 : AuxNs2909 aux_sym_1614 := aux_lem_30377 hB (e.lo ())
  have hY : (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y B = (J (e.up ())).Y h_step_13854 ⊞₂ (J (e.lo ())).Y aux_sym_1614 := by
    have h : (fun o => e.aux_sym_4519 u (B o) (e.lo ())) = aux_sym_1614 := funext fun o => aux_eq_lem_10017 e u (B o)
    rw [← h]
    exact AuxNs4733.aux_eq_lem_11703 e _ _
  obtain ⟨yx, hyx, hdx⟩ := (J (e.up ())).approx h_step_13854 h_step_45997
  obtain ⟨aux_sym_6666, h_step_17688, hdy⟩ := (J (e.lo ())).approx aux_sym_1614 h_step_9377
  set S : ℝ := sc.G * M with h_step_38171
  have aux_sym_4939 : 1 ≤ sc.G := by linarith
  have h_step_39906 : sc.G ≤ S := by rw [h_step_38171]; nlinarith
  have h_step_4953 : 100 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have h_step_5010 : sc.e * M ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (h_step_29685.trans (h_step_35330.trans (by linarith)) : sc.e ≤ M⁻¹) aux_sym_7333.le
      rwa [inv_mul_cancel₀ aux_sym_7333.ne'] at this
    have h1 : S ≤ sc.G / sc.e := by
      rw [le_div_iff₀ he0, h_step_38171]; nlinarith
    have h_step_23409 : 1 ≤ sc.G / sc.e := h_step_39906.trans (h1.trans le_rfl) |>.trans' aux_sym_4939
    have h2 : S ^ 10 ≤ (sc.G / sc.e) ^ 10 := pow_le_pow_left₀ hS0.le h1 10
    have h3 : (sc.G / sc.e) ^ 10 ≤ (sc.G / sc.e) ^ 20 := pow_le_pow_right₀ h_step_23409 (by norm_num)
    linarith [sc.fld_1990]
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hδ : 1 / S ≤ M⁻¹ / 100 := by
    rw [div_le_iff₀ hS0, h_step_38171]
    have : M⁻¹ * M = 1 := inv_mul_cancel₀ aux_sym_7333.ne'
    nlinarith
  obtain ⟨z, h_step_27280, hz, h_step_50292⟩ := dist_log_le_lem_26 w.aux_sym_8186 sc.ω h_step_4953 le_rfl hδ1 h_step_39906 h_step_39906 h_step_39906 h_step_39906 hΛ hyx h_step_17688
  have h_step_24935 : dist z ((J (e.up ())).Y h_step_13854 ⊞₂ (J (e.lo ())).Y aux_sym_1614) ≤ sc.e + sc.e + 1 / S := by
    calc dist z ((J (e.up ())).Y h_step_13854 ⊞₂ (J (e.lo ())).Y aux_sym_1614) ≤
          dist z (yx ⊞₂ aux_sym_6666) + dist (yx ⊞₂ aux_sym_6666) ((J (e.up ())).Y h_step_13854 ⊞₂ (J (e.lo ())).Y aux_sym_1614) := dist_triangle _ _ _
      _ ≤ 1 / S + (dist yx ((J (e.up ())).Y h_step_13854) + dist aux_sym_6666 ((J (e.lo ())).Y aux_sym_1614)) :=
          add_le_add hz (dist_lem_19 _ _ _ _)
      _ ≤ sc.e + sc.e + 1 / S := by linarith
  refine ⟨fun R₁ D₁ hR₁ h_step_41229 => ?_, ?_⟩
  · rw [hY]
    refine ⟨z, h_step_27280.mono ?_ ?_, ?_⟩
    · linarith
    · have h_step_46111 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h_step_8625 : Real.log sc.T ≤ sc.G := (Real.log_le_sub_one_of_pos aux_sym_4786).trans (by linarith)
      have h_step_39578 : Real.log S ≤ ((c₁ : ℝ) + 3) * sc.G := by
        rw [h_step_38171, Real.log_mul (by linarith) aux_sym_7333.ne', h_step_20107, Real.log_pow]
        push_cast
        have h1 : ((c₁ : ℝ) + 2) * Real.log sc.T ≤ ((c₁ : ℝ) + 2) * sc.G :=
          mul_le_mul_of_nonneg_left h_step_8625 (by positivity)
        linarith
      have h_step_17229 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hc3 : (0 : ℝ) ≤ (c₁ : ℝ) + 3 := by positivity
      have aux_sym_5336 : 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S ≤ 10 ^ 4 * (3 * sc.G) * (((c₁ : ℝ) + 3) * sc.G) := by
        apply mul_le_mul _ h_step_39578 h_step_17229 (by positivity)
        linarith
      have aux_sym_5555 : sc.G + sc.G ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 := by
        have h1 : sc.G ≤ sc.G ^ 2 := by nlinarith
        have h2 : 3 * sc.G ^ 2 ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [hc3, (Nat.cast_nonneg c₁ : (0 : ℝ) ≤ c₁)]) (by positivity)
        linarith
      have aux_sym_3657 : 10 ^ 4 * (3 * sc.G) * (((c₁ : ℝ) + 3) * sc.G) = 3 * 10 ^ 4 * (((c₁ : ℝ) + 3) * sc.G ^ 2) := by ring
      have aux_sym_9236 : 10 ^ 6 * ((c₁ : ℝ) + 3) * sc.G ^ 2 = 10 ^ 6 * (((c₁ : ℝ) + 3) * sc.G ^ 2) := by ring
      have aux_sym_4183 : 0 ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 := by positivity
      linarith
    · linarith
  ·
    set τ' : ℝ := 3 * (M ^ 4)⁻¹ with h_step_6619
    have hττ' : sc.τ ≤ τ' := by
      rw [h_step_6619]
      have : 0 ≤ (M ^ 4)⁻¹ := by positivity
      linarith
    have h_step_24833 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hτ2 : 2 * τ' ≤ 1 := by rw [h_step_6619]; linarith
    have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
    have h_step_43370 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
      pow_le_pow_left₀ (hP0 P hP).le (sc.aux_sym_7862 P hP).2 _
    have hq : ∀ (Q : ℕ) [NeZero Q], 10 * sc.Y ^ sc.n ≤ sc.τ * Q →
        ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q ≤ sc.τ := by
      intro Q _ hQ P hP
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q))]
      linarith [h_step_43370 P hP, pow_nonneg (hP0 P hP).le sc.n]
    have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
      intro P hP
      have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.aux_sym_7862 P hP).2
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans sc.log_fld_46
    obtain ⟨h_step_50632, h_step_8379⟩ := AuxNs1686.AuxStruct96.aux_sym_1710 w (J (e.up ())).toAuxStruct96 (J (e.up ())).aux_sym_3831 (J (e.up ())).le_one
      hττ' hτ2 (hq _ (J (e.up ())).hat) hh
    obtain ⟨aux_sym_2813, h_step_3082⟩ := AuxNs1686.AuxStruct96.aux_sym_1710 w (J (e.lo ())).toAuxStruct96 (J (e.lo ())).aux_sym_3831 (J (e.lo ())).le_one
      hττ' hτ2 (hq _ (J (e.lo ())).hat) hh
    have h_step_3933 := h_step_50632.names h_step_13854 h_step_45997
    have h_step_13391 := aux_sym_2813.names aux_sym_1614 h_step_9377
    rw [h_step_8379] at h_step_3933
    rw [h_step_3082] at h_step_13391
    have hk := aux_le_lem_6904 hT hM1
    have aux_sym_3246 := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω h_step_3933 h_step_13391) h_step_50292
    refine AuxNs26.AuxNs6603.mono sc.ω aux_sym_3246 (by linarith) ?_
    rintro P - ⟨⟨hx, hy⟩, aux_sym_10234, -⟩ E ⟨h_step_50981, h_step_25703⟩
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    set aux_sym_8670 : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n) := fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
      E (e.lo ()) ω with h_step_47895
    have aux_sym_8036 : e.up () ≠ e.lo () := fun h => by simpa using e.injective h
    have h_step_39392 : AuxNs2909 aux_sym_8670 := by
      let f : (σ → ZMod ((P : ℕ) ^ sc.n)) →+ ZMod ((P : ℕ) ^ sc.n) :=
        { toFun := fun X => X (e.up ()) + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * X (e.lo ())
          map_zero' := by simp
          map_add' := fun X X' => by simp only [Pi.add_apply]; ring }
      have hf : AuxNs234 f := aux_lem_30302 f (fun y => ⟨Function.update 0 (e.up ()) y, by simp [f, Function.update_of_ne aux_sym_8036.symm]⟩)
      exact h_step_50981.comp hf
    have h_step_2504 : AuxNs2909 (E (e.lo ())) := aux_lem_30377 h_step_50981 (e.lo ())
    have h_step_44471 : aux_sym_297 (fun o => aux_sym_8670 o ≠ aux_sym_4713 _ (aux_sym_1850 h_step_13854) o) ≤ τ' := by
      calc aux_sym_297 (fun o => aux_sym_8670 o ≠ aux_sym_4713 _ (aux_sym_1850 h_step_13854) o) ≤
            aux_sym_297 (fun o => (E (e.up ()) o ≠ aux_sym_4713 _ (aux_sym_1850 fun o => B o (e.up ())) o ∨
              E (e.lo ()) o ≠ aux_sym_4713 _ (aux_sym_1850 fun o => B o (e.lo ())) o) ∨
              ((e.aux_sym_4519 u (B o) (e.up ())).val : ℤ) ≠
                ((B o (e.up ())).val : ℤ) + u * ((B o (e.lo ())).val : ℤ)) := by
            refine aux_le_lem_10102 fun o h => ?_
            by_contra hn
            simp only [not_or, not_not] at hn
            obtain ⟨⟨h1, h2⟩, h3⟩ := hn
            apply h
            simp only [h_step_47895, h_step_19671, aux_sym_4713, aux_sym_1850] at h1 h2 ⊢
            rw [h1, h2, h3]
            push_cast
            ring
        _ ≤ (sc.τ + sc.τ) + (sc.T ^ c)⁻¹ :=
            (aux_le_lem_9602 _ _).trans (add_le_add ((aux_le_lem_9602 _ _).trans (add_le_add (h_step_25703 _) (h_step_25703 _)))
              (aux_le_lem_3038 e h_step_3134 hu aux_sym_3898 hB))
        _ ≤ τ' := by
            have : (sc.T ^ c)⁻¹ ≤ (M ^ 4)⁻¹ := inv_anti₀ (by positivity) h_step_13241
            rw [h_step_6619]; linarith
    have hxE := hx aux_sym_8670 ⟨h_step_39392, h_step_44471⟩
    have aux_sym_8175 := hy (E (e.lo ())) ⟨h_step_2504, (h_step_25703 (e.lo ())).trans hττ'⟩
    have d1 : dist (w.A.auxDef_6224 P ((J (e.up ())).Y h_step_13854 ⊞₂ (J (e.lo ())).Y aux_sym_1614)) (w.A.auxDef_6224 P z) ≤
        sc.e + sc.e + 1 / S := by
      refine (w.dist_le_lem_162 P _ _).trans ?_
      rw [dist_comm]; exact h_step_24935
    have d3 : dist (w.A.auxDef_6224 P yx ⊞₂ w.A.auxDef_6224 P aux_sym_6666)
        (w.A.auxDef_6224 P ((J (e.up ())).Y h_step_13854) ⊞₂ w.A.auxDef_6224 P ((J (e.lo ())).Y aux_sym_1614)) ≤ sc.e + sc.e :=
      (dist_lem_19 _ _ _ _).trans (add_le_add ((w.dist_le_lem_162 P _ _).trans hdx) ((w.dist_le_lem_162 P _ _).trans hdy))
    have aux_sym_5663 : dist (w.A.auxDef_6224 P ((J (e.up ())).Y h_step_13854) ⊞₂ w.A.auxDef_6224 P ((J (e.lo ())).Y aux_sym_1614))
        (w.aux_decl_194 P sc.n (st (e.up ())) aux_sym_8670 ⊞₂ w.aux_decl_194 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤
        (sc.e + 4 * aux_sym_406 (2 * τ') sc.T) + (sc.e + 4 * aux_sym_406 (2 * τ') sc.T) :=
      (dist_lem_19 _ _ _ _).trans (add_le_add hxE aux_sym_8175)
    have d := dist_triangle4 (w.A.auxDef_6224 P ((J (e.up ())).Y h_step_13854 ⊞₂ (J (e.lo ())).Y aux_sym_1614)) (w.A.auxDef_6224 P z)
      (w.A.auxDef_6224 P yx ⊞₂ w.A.auxDef_6224 P aux_sym_6666) (w.aux_decl_194 P sc.n (st (e.up ())) aux_sym_8670 ⊞₂ w.aux_decl_194 P sc.n (st (e.lo ())) (E (e.lo ())))
    have h_step_1805 := dist_triangle (w.A.auxDef_6224 P yx ⊞₂ w.A.auxDef_6224 P aux_sym_6666)
      (w.A.auxDef_6224 P ((J (e.up ())).Y h_step_13854) ⊞₂ w.A.auxDef_6224 P ((J (e.lo ())).Y aux_sym_1614))
      (w.aux_decl_194 P sc.n (st (e.up ())) aux_sym_8670 ⊞₂ w.aux_decl_194 P sc.n (st (e.lo ())) (E (e.lo ())))
    have h_step_36527 : aux_sym_406 (2 * τ') sc.T ≤ M⁻¹ / 2 := by rw [h_step_6619]; exact hk
    have hdist : dist (w.A.auxDef_6224 P ((J (e.up ())).Y h_step_13854 ⊞₂ (J (e.lo ())).Y aux_sym_1614))
        (w.aux_decl_194 P sc.n (st (e.up ())) aux_sym_8670 ⊞₂ w.aux_decl_194 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤ t := by
      linarith
    rw [hY]
    refine ⟨hdist, ?_⟩
    have h_step_7890 : aux_sym_127 ((w.A.res P).M.Sub Unit) = 1 := aux_sym_4249.aux_sym_1256.AuxNs57.aux_sym_1852 (w.A.res P)
    have hm := aux_sym_4249.aux_sym_6440.dist_le_lem_339 h_step_7890 (w.A.auxDef_6224 P ((J (e.up ())).Y h_step_13854 ⊞₂ (J (e.lo ())).Y aux_sym_1614))
      (w.aux_decl_194 P sc.n (st (e.up ())) aux_sym_8670 ⊞₂ w.aux_decl_194 P sc.n (st (e.lo ())) (E (e.lo ())))
    rw [(aux_eq_lem_3563 P _).1, aux_sym_4249.aux_sym_6440.aux_eq_lem_2289, (J (e.up ())).mean h_step_13854 h_step_45997, (J (e.lo ())).mean aux_sym_1614 h_step_9377, add_zero,
      zero_sub, abs_neg] at hm
    exact hm.trans hdist

end aux_sym_10207.AuxNs124.MeasureZmodNs15
