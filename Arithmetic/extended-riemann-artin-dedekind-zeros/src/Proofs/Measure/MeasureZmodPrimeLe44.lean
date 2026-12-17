module

public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.Measure.MeasureZmodNnrealLe9
public import Proofs.Measure.MeasurableMeasurePrime6
public import Proofs.Metric.ZmodDistLogEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs2782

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

theorem aux_le_lem_6904 {T M : ℝ} (hT : 100 ≤ T) (hM : T ≤ M) :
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

private theorem aux_le_lem_3038 {σ : Type} [Fintype σ] [DecidableEq σ] {Pl h_step_43816 : Type} (e : aux_sym_6449 Pl h_step_43816 σ) (π : Pl) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K : ℝ} (hK : 0 < K) (hu : (|u| : ℝ) ≤ H)
    (hQ : H * K * Q (e.lo π) ≤ Q (e.up π)) {B : aux_sym_1797 → Box Q} (hB : AuxNs2909 B) :
    aux_sym_297 (fun o => ((e.aux_sym_4519 u (B o) (e.up π)).val : ℤ) ≠
      ((B o (e.up π)).val : ℤ) + u * ((B o (e.lo π)).val : ℤ)) ≤ K⁻¹ := by
  classical
  have h_step_21911 : AuxNs2909 fun o => B o (e.up π) := aux_lem_30377 hB _
  have h_step_22354 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : ((u.natAbs : ℕ) : ℝ) ≤ H := by rw [Nat.cast_natAbs]; exact_mod_cast hu
  have hfin : ((u.natAbs * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) ≤ K⁻¹ := by
    push_cast
    have h_step_7688 : (u.natAbs : ℝ) * Q (e.lo π) * K ≤ Q (e.up π) := by
      calc (u.natAbs : ℝ) * Q (e.lo π) * K ≤ H * Q (e.lo π) * K := by gcongr
        _ = H * K * Q (e.lo π) := by ring
        _ ≤ Q (e.up π) := hQ
    rw [div_le_iff₀ h_step_22354]
    have := mul_le_mul_of_nonneg_right h_step_7688 (inv_nonneg.mpr hK.le)
    rw [mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at this
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have key : ∀ Z : Box Q, ¬ (Q (e.up π) ≤ (Z (e.up π)).val + m * Q (e.lo π)) →
        ((e.aux_sym_4519 (m : ℤ) Z (e.up π)).val : ℤ) = ((Z (e.up π)).val : ℤ) + (m : ℤ) * ((Z (e.lo π)).val : ℤ) := by
      intro Z aux_sym_5944
      rw [not_le] at aux_sym_5944
      have hxl : (Z (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
      have h_step_54988 : m * (Z (e.lo π)).val ≤ m * Q (e.lo π) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up π)).val + m * (Z (e.lo π)).val < Q (e.up π) := by linarith
      rw [e.zmod_eq_lem_116]
      have hc : Z (e.up π) + ((((m : ℤ) * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) =
          (((((Z (e.up π)).val + m * (Z (e.lo π)).val : ℕ) : ℤ)) : ZMod (Q (e.up π))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    calc _ ≤ aux_sym_297 (fun o => Q (e.up π) ≤ (B o (e.up π)).val + m * Q (e.lo π)) :=
          aux_le_lem_10102 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = aux_sym_10343.aux_sym_297 (fun y : ZMod (Q (e.up π)) => Q (e.up π) ≤ y.val + m * Q (e.lo π)) :=
          aux_sym_1069.aux_eq_lem_2616 h_step_21911 (fun y => Q (e.up π) ≤ y.val + m * Q (e.lo π))
      _ ≤ ((Finset.Ico (Q (e.up π) - m * Q (e.lo π)) (Q (e.up π))).card : ℝ) / (Q (e.up π) : ℕ) :=
          card_le_of_zmod_finset_lem_6 _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ ((Int.natAbs (m : ℤ) * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) := by
          rw [Nat.card_Ico, Int.natAbs_natCast]
          gcongr
          exact tsub_tsub_le
      _ ≤ K⁻¹ := hfin
  · obtain ⟨m, hm'⟩ : ∃ m : ℕ, u = -(m : ℤ) := ⟨u.natAbs, by omega⟩
    have key : ∀ Z : Box Q, ¬ ((Z (e.up π)).val < m * Q (e.lo π)) →
        ((e.aux_sym_4519 u Z (e.up π)).val : ℤ) = ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) := by
      intro Z aux_sym_5944
      rw [not_lt] at aux_sym_5944
      have hxl : (Z (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
      have h_step_54988 : m * (Z (e.lo π)).val ≤ m * Q (e.lo π) := Nat.mul_le_mul_left _ hxl.le
      have aux_sym_4921 : (Z (e.up π)).val < Q (e.up π) := ZMod.val_lt _
      rw [e.zmod_eq_lem_116]
      have hc : Z (e.up π) + (((u * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) =
          (((((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) := by
        push_cast; simp
      have hlo : (0 : ℤ) ≤ ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) := by
        rw [hm']
        have : ((m * (Z (e.lo π)).val : ℕ) : ℤ) ≤ ((Z (e.up π)).val : ℤ) := by exact_mod_cast h_step_54988.trans aux_sym_5944
        push_cast at this
        linarith
      have hhi : ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) < (Q (e.up π) : ℤ) := by
        rw [hm']
        have : (0 : ℤ) ≤ (m : ℤ) * ((Z (e.lo π)).val : ℤ) := by positivity
        have h2 : ((Z (e.up π)).val : ℤ) < (Q (e.up π) : ℤ) := by exact_mod_cast aux_sym_4921
        linarith
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]
    have h_step_53620 : Int.natAbs u = m := by rw [hm']; simp
    calc _ ≤ aux_sym_297 (fun o => (B o (e.up π)).val < m * Q (e.lo π)) :=
          aux_le_lem_10102 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = aux_sym_10343.aux_sym_297 (fun y : ZMod (Q (e.up π)) => y.val < m * Q (e.lo π)) :=
          aux_sym_1069.aux_eq_lem_2616 h_step_21911 (fun y => y.val < m * Q (e.lo π))
      _ ≤ ((Finset.range (m * Q (e.lo π))).card : ℝ) / (Q (e.up π) : ℕ) :=
          card_le_of_zmod_finset_lem_6 _ (fun y hy => Finset.mem_range.mpr hy)
      _ ≤ ((Int.natAbs u * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) := by
          rw [Finset.card_range, h_step_53620]
      _ ≤ K⁻¹ := hfin

theorem of_zmod_lem_37 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : aux_sym_1797 → ∀ α, ZMod (q α)} (aux_sym_5944 : AuxNs2909 Z) (α : τ) : AuxNs2909 fun o => Z o α :=
  aux_lem_30377 aux_sym_5944 α

variable {Pl h_step_43816 σ : Type}

theorem aux_lem_13764 [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (u : ℤ) {B : aux_sym_1797 → Box Q} (hB : AuxNs2909 B) (α : σ) : AuxNs2909 fun o => e.aux_sym_4519 u (B o) α :=
  aux_lem_30377 (AuxNs207.aux_lem_24513 (e.aux_lem_9120 u) B hB) α

theorem aux_lem_27214 (e : aux_sym_6449 Pl h_step_43816 σ) (π : Pl) : ¬ e.auxDef_12998 (e.lo π) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem aux_lem_20190 (e : aux_sym_6449 Pl h_step_43816 σ) (j : h_step_43816) : ¬ e.auxDef_12998 (e (.inr j)) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem zmod_eq_lem_220 {m : ℕ} [NeZero m] (e : aux_sym_6449 Pl h_step_43816 σ) (u : ℤ) (X : σ → ZMod m) (π : Pl) :
    e.aux_sym_4519 (q := fun _ => m) u X (e.up π) = X (e.up π) + (u : ZMod m) * X (e.lo π) := by
  rw [e.zmod_eq_lem_116]
  push_cast
  simp

theorem of_zmod_lem_191 [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (hu : (|u| : ℝ) ≤ H)
    (hQ : ∀ π, H * K * Q (e.lo π) ≤ Q (e.up π)) {B : aux_sym_1797 → Box Q} (hB : AuxNs2909 B) {E : σ → aux_sym_1797 → ZMod m}
    (hE : AuxNs1163 τ E (fun α => aux_sym_1850 fun o => B o α)) :
    AuxNs2909 (fun o α => e.aux_sym_4519 (q := fun _ => m) u (fun β => E β o) α) ∧
      ∀ α, aux_sym_297 (fun o => e.aux_sym_4519 (q := fun _ => m) u (fun β => E β o) α ≠
        aux_sym_4713 m (aux_sym_1850 fun o => e.aux_sym_4519 u (B o) α) o) ≤ 2 * τ + K⁻¹ := by
  classical
  refine ⟨AuxNs207.aux_lem_24513 (e.aux_lem_9120 (q := fun _ => m) u) (fun o β => E β o) hE.1,
    fun α => ?_⟩
  have hK' : 0 ≤ K⁻¹ := inv_nonneg.2 hK.le
  by_cases aux_sym_10764 : e.auxDef_12998 α
  · obtain ⟨π, rfl⟩ := aux_sym_10764
    calc _ ≤ aux_sym_297 (fun o => (E (e.up π) o ≠ aux_sym_4713 m (aux_sym_1850 fun o => B o (e.up π)) o ∨
              E (e.lo π) o ≠ aux_sym_4713 m (aux_sym_1850 fun o => B o (e.lo π)) o) ∨
              ((e.aux_sym_4519 u (B o) (e.up π)).val : ℤ) ≠
                ((B o (e.up π)).val : ℤ) + u * ((B o (e.lo π)).val : ℤ)) := by
          refine aux_le_lem_10102 fun o h => ?_
          by_contra hn
          simp only [not_or, not_not] at hn
          obtain ⟨⟨h1, h2⟩, h3⟩ := hn
          apply h
          rw [zmod_eq_lem_220]
          simp only [aux_sym_4713, aux_sym_1850] at h1 h2 ⊢
          rw [h1, h2, h3]
          push_cast
          ring
      _ ≤ (τ + τ) + K⁻¹ :=
          (aux_le_lem_9602 _ _).trans (add_le_add ((aux_le_lem_9602 _ _).trans (add_le_add (hE.2 _) (hE.2 _)))
            (aux_le_lem_3038 e π hK hu (hQ π) hB))
      _ = 2 * τ + K⁻¹ := by ring
  · have h1 : ∀ o, e.aux_sym_4519 (q := fun _ => m) u (fun β => E β o) α = E α o := fun o =>
      e.aux_eq_lem_869 u _ α aux_sym_10764
    have h2 : (fun o => e.aux_sym_4519 u (B o) α) = fun o => B o α :=
      funext fun o => e.aux_eq_lem_869 u _ α aux_sym_10764
    simp only [h1, h2]
    linarith [hE.2 α]

theorem dist_le_lem_145 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

section Flat

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {𝒦 : Set W.M.F}

theorem finset_eq_lem_98 (h : AuxNs938 𝒦) {A C : Type} [Fintype A] [Fintype C] (g : A ⊕ C → W.M.F)
    (hg : ∀ x, g x ∈ 𝒦) :
    aux_sym_4518 Finset.univ g = aux_sym_4518 Finset.univ (fun a => g (Sum.inl a)) ⊞₂ aux_sym_4518 Finset.univ (fun c => g (Sum.inr c)) := by
  classical
  have hU : (Finset.univ : Finset (A ⊕ C)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have hd : Disjoint (Finset.univ.map (Function.Embedding.inl : A ↪ A ⊕ C))
      (Finset.univ.map (Function.Embedding.inr : C ↪ A ⊕ C)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hx'
    exact Sum.inr_ne_inl hc
  rw [hU, aux_sym_9833.Cone.AuxNs2022.eq_of_finset_lem_103 h hd (fun x _ => hg x),
    aux_sym_4366.eq_of_finset_lem_98 h _ (fun x _ => hg _), aux_sym_4366.eq_of_finset_lem_98 h _ (fun x _ => hg _)]
  rfl

theorem finset_eq_lem_105 (h : AuxNs938 𝒦) (u : Fin 2 → W.M.F) (hu : ∀ i, u i ∈ 𝒦) :
    aux_sym_4518 Finset.univ u = u 0 ⊞₂ u 1 := by
  have hU : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  rw [hU, aux_sym_9833.Cone.AuxNs2022.eq_of_finset_lem_113 h (by decide) (fun i _ => hu i)]
  congr 1
  unfold aux_sym_4518
  simp

theorem finset_lem_69 (h : AuxNs938 𝒦) {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ]
    (e : aux_sym_6449 Pl h_step_43816 σ) (f : σ → W.M.F) (hf : ∀ α, f α ∈ 𝒦) :
    aux_sym_4518 Finset.univ f =
      aux_sym_4518 Finset.univ (Sum.elim (fun π => f (e.up π) ⊞₂ f (e.lo π)) (fun i => f (e (Sum.inr i)))) := by
  classical
  have h1 : aux_sym_4518 Finset.univ f = aux_sym_4518 Finset.univ (fun x => f (e x)) := by
    rw [← Finset.map_univ_equiv e, aux_sym_4366.eq_of_finset_lem_98 h e.toEmbedding (fun i _ => hf _)]
    rfl
  have hmem : ∀ x, Sum.elim (fun π => f (e.up π) ⊞₂ f (e.lo π)) (fun i => f (e (Sum.inr i))) x ∈ 𝒦 := by
    intro x
    cases x with
    | inl π => exact h.box _ (hf _) _ (hf _)
    | inr i => exact hf _
  rw [h1, finset_eq_lem_98 h _ (fun x => hf _), finset_eq_lem_98 h _ hmem]
  congr 1
  rw [← Finset.univ_product_univ, aux_sym_9833.Cone.AuxNs2022.eq_of_finset_lem_400 h _ _ (fun q => hf _)]
  refine aux_sym_4366.aux_eq_lem_11186 fun π _ => ?_
  rw [finset_eq_lem_105 h _ (fun i => hf _)]
  rfl

end Flat

end aux_sym_10207.AuxNs124.AuxNs2782
