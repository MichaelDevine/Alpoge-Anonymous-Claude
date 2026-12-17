module
public import Proofs.MvPolynomial.MvpolyPolyRingHom46
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly104
public import Proofs.Derivation.DerivationMvpolyRingHomEq11
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs2500

namespace AuxNs2500

theorem aeval_ne_zero_lem_27 {β K : Type} [Field K] [CharZero K] {y : β → K} (hy : AlgebraicIndependent ℚ y)
    {f : MvPolynomial β ℤ} (hf : f ≠ 0) : aeval y f ≠ 0 := by
  intro h
  have h' : aeval y (MvPolynomial.map (algebraMap ℤ ℚ) f) = 0 := by rw [aeval_map_algebraMap]; exact h
  exact hf (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    ((hy.eq_zero_of_aeval_eq_zero _ h').trans (map_zero _).symm))

theorem aux_sym_6781 {β K : Type} [Field K] [CharZero K] {y : β → K} {a : K} {n : ℕ}
    (hy : AlgebraicIndependent ℚ y) (h : aux_sym_9536 n y a) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_step_8519, -, hz⟩ := h
  have hnot : ¬ AlgebraicIndependent ℚ (fun o : Option β => o.elim a y) := fun hi =>
    aeval_ne_zero_lem_27 hi h_step_8519 hz
  rw [hy.option_iff_transcendental, Transcendental, not_not] at hnot
  exact IntermediateField.isAlgebraic_adjoin_iff.2 hnot

theorem aux_lem_30607 {β h_step_18861 E Ω : Type} [Field E] [CharZero E] [Field Ω] [CharZero Ω] [Algebra E Ω] (W : h_step_18861 → Ω)
    (p : h_step_18861 → E) (e : β → h_step_18861) (y : β → Ω) (q : β → E) (hy : ∀ b, y b = W (e b)) (hq : ∀ b, q b = p (e b))
    (hind : AlgebraicIndependent ℚ y) {a : Ω} {n N : ℕ} (hnN : n ≤ N)
    (aux_sym_6778 : ∀ h : MvPolynomial h_step_18861 ℤ, aux_sym_388 N h → aeval W h ≠ 0 → aeval p h ≠ 0) (ha : aux_sym_9536 n y a) :
    ∃ P : Polynomial (MvPolynomial β E), P.eval₂ (aeval y).toRingHom a = 0 ∧ aeval q P.leadingCoeff ≠ 0 := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := ha
  set aux_sym_5771 := optionEquivLeft ℤ β H
  refine ⟨aux_sym_5771.map (MvPolynomial.map (Int.castRingHom E)), (aeval_eval_of_mvpoly_lem_8 H a y).trans h_step_21811, ?_⟩
  have hinj : Function.Injective (MvPolynomial.map (Int.castRingHom E) : MvPolynomial β ℤ →+* MvPolynomial β E) :=
    MvPolynomial.map_injective _ (Int.cast_injective)
  rw [Polynomial.leadingCoeff_map_of_injective hinj, ← algebraMap_int_eq, aeval_map_algebraMap]
  have h_step_14708 : aux_sym_5771.leadingCoeff ≠ 0 := fun h =>
    h_step_8519 ((optionEquivLeft ℤ β).injective ((Polynomial.leadingCoeff_eq_zero.1 h).trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_45595, -⟩ := aux_lem_31905 β h_step_18861 n N 0 0
  have hb : aux_sym_388 n aux_sym_5771.leadingCoeff := (h_step_45595 H h_step_53716).2 _
  have h_step_20824 : aux_sym_388 N aux_sym_5771.leadingCoeff := (aux_lem_31905 β h_step_18861 n N aux_sym_5771.leadingCoeff 0).1 hnN hb
  obtain ⟨-, -, -, -, -, -, -, -, -, h_step_55918, -⟩ := aux_lem_31905 β h_step_18861 N N aux_sym_5771.leadingCoeff aux_sym_5771.leadingCoeff
  have h_step_10076 : W ∘ e = y := funext fun b => (hy b).symm
  have hpe : p ∘ e = q := funext fun b => (hq b).symm
  have h1 := aux_sym_6778 (rename e aux_sym_5771.leadingCoeff) (h_step_55918 h_step_20824 e) (by
    rw [aeval_rename, h_step_10076]; exact aeval_ne_zero_lem_27 hind h_step_14708)
  rwa [aeval_rename, hpe] at h1

theorem aux_lem_24229 {α β K : Type} [CommRing K] {y₁ : α → K} {y₂ : β → K} {a : K} {n : ℕ}
    (h : aux_sym_9536 n y₁ a) : aux_sym_9536 n (Sum.elim y₁ y₂) a := by
  obtain ⟨H, h_step_8519, hb, hz⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, h_step_55918, -⟩ := aux_lem_31905 (Option α) (Option (α ⊕ β)) n n H H
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => h_step_8519 (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), h_step_55918 hb _, ?_⟩
  have e : (fun o : Option (α ⊕ β) => o.elim a (Sum.elim y₁ y₂)) ∘ Option.map Sum.inl =
      fun o : Option α => o.elim a y₁ := by
    funext o; cases o <;> rfl
  rw [aeval_rename, e]
  exact hz

theorem mvpoly_aeval_of_derivation_lem {β L : Type} [Field L] [CharZero L] [Fintype β] [DecidableEq β] (D : Derivation ℚ L L)
    (P : MvPolynomial (Option β) ℤ) (a : L) (y : β → L) (b : β) (hD : ∀ s, D (y s) = if s = b then 1 else 0)
    (hP : aeval (fun o : Option β => o.elim a y) P = 0)
    (h0 : aeval (fun o : Option β => o.elim a y) (pderiv none P) ≠ 0) :
    D a = -aeval (fun o : Option β => o.elim a y) (pderiv (some b) P) /
      aeval (fun o : Option β => o.elim a y) (pderiv none P) := by
  have h := IntermediateFieldDerivationNs38.aeval_lem (D.restrictScalars ℤ) (fun o : Option β => o.elim a y) P
  rw [hP, map_zero, Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some, Derivation.restrictScalars_apply, hD, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [eq_div_iff h0]
  linear_combination (-1 : L) * h

end AuxNs2500

theorem aux_lem_918 : AuxNs2500 := by
  intro G G' hG h_step_14103 hL g γ ι E _ _ _ _ _ _ _ c x hcard
  classical
  obtain ⟨⟨-, -, h_step_29959, -, h_step_20468, -, h_step_49297, -⟩, -⟩ := h_step_14103
  obtain ⟨hlt, -, -, aux_sym_6565, -⟩ := aux_lem_6251 G hG
  obtain ⟨m₀, Ω, _, _, _, W', T', hgm, h_step_40784, aux_sym_2720, h_step_44532, aux_sym_2965, aux_sym_6778⟩ :=
    hL g (γ ⊕ ι) E (Sum.elim c x) (by rw [Fintype.card_sum]; omega)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have h_step_36677 : ∀ k ≤ 48, G^[k] (G (m₀ + 1)) ≤ G^[50] m₀ := by
    intro k hk
    have e1 : G^[k] (G (m₀ + 1)) = G^[k + 1] (m₀ + 1) := (Function.iterate_succ_apply G k (m₀ + 1)).symm
    have e2 : G^[k + 1] (G m₀) = G^[k + 2] m₀ := (Function.iterate_succ_apply G (k + 1) m₀).symm
    rw [e1]
    calc G^[k + 1] (m₀ + 1) ≤ G^[k + 1] (G m₀) := aux_sym_6565 _ _ _ _ le_rfl (hlt m₀)
      _ = G^[k + 2] m₀ := e2
      _ ≤ G^[50] m₀ := aux_sym_6565 _ _ _ _ (by omega) le_rfl
  have h_step_15236 : g ≤ G (m₀ + 1) := le_trans hgm (le_trans (Nat.le_succ m₀) (hlt (m₀ + 1)).le)
  obtain ⟨N, hN⟩ : ∃ N, G^[50] m₀ = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, G (m₀ + 1) = m := ⟨_, rfl⟩
  rw [hN] at h_step_40784 aux_sym_6778 h_step_36677
  rw [hm] at h_step_36677 h_step_15236
  have hmN : ∀ k ≤ 48, G^[k] m ≤ N := h_step_36677
  have hmm : ∀ k, m ≤ G^[k] m := fun k => aux_sym_6565 0 k m m (Nat.zero_le k) le_rfl
  have h_step_6614 : ∀ b, 2 * b ≤ G b := fun b => le_trans
    (le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega : 0 < b + 2) (by omega : 2 ≤ b + 2))) (hG.2 b)
  have h_step_26218 : 2 * G m ≤ N := le_trans (h_step_6614 (G m)) (hmN 2 (by omega))
  obtain ⟨U, T, h_step_41411, h_step_36452, h_step_23710⟩ := aux_lem_44 (fun j => W' (.inl j)) (fun i => W' (.inr i))
  set v' : U ⊕ T → Ω := Sum.elim (fun u : U => W' (.inl u)) fun t : T => W' (.inr t) with hv'
  let e : U ⊕ T → γ ⊕ ι := Sum.elim (fun u => .inl u) fun t => .inr t
  have h_step_45439 : ∀ s, v' s = W' (e s) := by rintro (s | s) <;> rfl
  have h_step_20144 : AlgebraicIndependent E v' := h_step_41411.extendScalars E
  have hvU : AlgebraicIndependent ℚ (fun u : U => W' (.inl u)) := h_step_41411.comp Sum.inl Sum.inl_injective
  have h_step_45540 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have h_step_55692 : T.card ≤ Fintype.card ι := Finset.card_le_univ T
  have h_step_32854 : T'.card ≤ Fintype.card γ + Fintype.card ι := by
    have := Finset.card_le_univ T'; rwa [Fintype.card_sum] at this
  let B : AuxNs1828 := { K := Ω, τ := T', y := fun t => W' t, indep := h_step_44532.1.restrictScalars (algebraMap ℚ E).injective }
  have h_step_42917 : ∀ j, aux_sym_9536 m (fun u : U => W' (.inl u)) (W' (.inl j)) := by
    intro j
    rw [← hm]
    refine h_step_29959 B (m₀ + 1) (Option U) (fun o => o.elim (W' (.inl j)) fun u : U => W' (.inl u)) ⟨?_, ?_, ?_⟩ ?_
    · show Fintype.card T' ≤ m₀ + 1
      rw [Fintype.card_coe]; omega
    · rw [Fintype.card_option, Fintype.card_coe]; omega
    · rintro (_ | u) <;> exact aux_sym_10705 (Nat.le_succ _) (aux_sym_2965 _)
    · rw [hvU.option_iff_transcendental, Transcendental, not_not]; exact h_step_36452 j
  have h_step_17880 : ∀ i, aux_sym_9536 m v' (W' i) := by
    rintro (j | i)
    · exact aux_lem_24229 (h_step_42917 j)
    · rw [← hm]
      refine h_step_29959 B (m₀ + 1) (Option (U ⊕ T)) (fun o => o.elim (W' (.inr i)) v') ⟨?_, ?_, ?_⟩ ?_
      · show Fintype.card T' ≤ m₀ + 1
        rw [Fintype.card_coe]; omega
      · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]; omega
      · rintro (_ | s)
        · exact aux_sym_10705 (Nat.le_succ _) (aux_sym_2965 _)
        · show aux_sym_9536 (m₀ + 1) (fun t : T' => W' t) (v' s)
          rw [h_step_45439]; exact aux_sym_10705 (Nat.le_succ _) (aux_sym_2965 _)
      · rw [h_step_41411.option_iff_transcendental, Transcendental, not_not]; exact h_step_23710 i
  have hinl : ∀ j, ∃ P : Polynomial (MvPolynomial U E),
      P.eval₂ (aeval fun u : U => W' (.inl u)).toRingHom (W' (.inl j)) = 0 ∧
        aeval (fun u : U => c u) P.leadingCoeff ≠ 0 := fun j =>
    aux_lem_30607 W' (Sum.elim c x) (fun u : U => .inl u) _ _ (fun _ => rfl) (fun _ => rfl) hvU (hmN 0 (by omega))
      aux_sym_6778 (h_step_42917 j)
  have hinr : ∀ i, ∃ P : Polynomial (MvPolynomial (U ⊕ T) E),
      P.eval₂ (aeval v').toRingHom (W' (.inr i)) = 0 ∧
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) P.leadingCoeff ≠ 0 := fun i =>
    aux_lem_30607 W' (Sum.elim c x) e v' _ h_step_45439 (by rintro (s | s) <;> rfl) h_step_41411 (hmN 0 (by omega)) aux_sym_6778 (h_step_17880 (.inr i))
  obtain ⟨K₀, _, _, h_step_30717, h_step_44702, hadj, h_step_22269, h_step_45923⟩ := intermediate_field_alg_hom_eq_of_mvpoly_lem W' c x U T h_step_20144 aux_sym_2720 hinl hinr
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap E K₀).injective
  set w : γ ⊕ ι → K₀ := Sum.elim (fun j => algebraMap E K₀ (c j)) h_step_30717 with hw
  let F := gen W'
  let W : γ ⊕ ι → F := fun i => ⟨W' i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have h_step_42474 : ∀ f : MvPolynomial (γ ⊕ ι) ℤ, algebraMap F Ω (aeval W f) = aeval W' f := fun f =>
    (aeval_eq_of_mvpoly_ring_hom_lem_9 (algebraMap F Ω) W f).symm
  have h_step_30850 : ∀ f : MvPolynomial (γ ⊕ ι) ℤ, aeval W f ≠ 0 → aeval W' f ≠ 0 := fun f hf h0 =>
    hf ((algebraMap F Ω).injective ((h_step_42474 f).trans (h0.trans (map_zero _).symm)))
  have hgen : gen W = ⊤ := by
    have aux_sym_5060 : (gen W).map F.val = F := by
      show (IntermediateField.adjoin ℚ (Set.range W)).map F.val = IntermediateField.adjoin ℚ (Set.range W')
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← IntermediateField.comap_map F.val (gen W), aux_sym_5060]
    exact eq_top_iff.2 fun y _ => y.2
  set v : U ⊕ T → F := Sum.elim (fun j : U => W (.inl j)) fun t : T => W (.inr t) with h_step_46596
  have h_step_51869 : algebraMap F Ω ∘ v = v' := by funext s; rcases s with s | s <;> rfl
  have aux_sym_6589 : AlgebraicIndependent ℚ v :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ F Ω) (by
      have hc : ⇑(IsScalarTower.toAlgHom ℚ F Ω) ∘ v = v' := by
        funext s; rcases s with s | s <;> rfl
      rw [hc]; exact h_step_41411)
  have h_step_36132 : AlgebraicIndependent ℚ (fun u : U => W (.inl u)) := aux_sym_6589.comp Sum.inl Sum.inl_injective
  have hsize : ∀ i, aux_sym_9536 m v (W i) := fun i =>
    of_ring_hom_lem_156 (algebraMap F Ω) (algebraMap F Ω).injective (by rw [h_step_51869]; exact h_step_17880 i)
  have h_step_43771 : ∀ j, aux_sym_9536 m (fun u : U => W (.inl u)) (W (.inl j)) := fun j =>
    of_ring_hom_lem_156 (algebraMap F Ω) (algebraMap F Ω).injective (h_step_42917 j)
  choose D hD using fun t : T => IntermediateFieldDerivationNs38.derivation_eq_lem (E := ℚ) (C := F) (K := F) aux_sym_6589
    (Sum.elim (fun _ : U => (0 : F)) fun t' : T => if t = t' then 1 else 0)
  choose D₀ h_step_19176 using fun t : T => IntermediateFieldDerivationNs38.derivation_eq_lem (E := E) (C := K₀) (K := K₀) h_step_22269.1
    (fun t' : T => if t = t' then (1 : K₀) else 0)
  have h_step_53834 : ∀ t j, D t (W (.inl j)) = 0 := by
    intro t j
    refine IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 (D t) (S := Set.range fun u : U => W (.inl u)) ?_
      (aux_sym_6781 h_step_36132 (h_step_43771 j))
    rintro _ ⟨u, rfl⟩
    exact hD t (.inl u)
  have hspec : AuxNs3351 W w := by
    intro f hf
    have h1 : aeval W' (MvPolynomial.map (algebraMap ℤ E) f) = 0 := by
      rw [aeval_map_algebraMap, ← h_step_42474, hf, map_zero]
    have h2 := h_step_44702 _ h1
    rwa [aeval_map_algebraMap] at h2
  obtain ⟨z, h_step_50983, h_step_11302⟩ := aux_lem_593 W w hspec
  have hnz : ∀ h : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_388 N h → aeval W h ≠ 0 → aeval w h ≠ 0 := fun h hb hW hw0 =>
    aux_sym_6778 h hb (h_step_30850 h hW) (aeval_eq_zero_of_mvpoly_alg_hom_lem_7 c h_step_30717 x h_step_45923 h hw0)
  have h_step_52143 : ∀ i, W i ∈ z.A ∧ z.val (W i) = w i := by
    intro i
    have := h_step_50983 (X i) 1 (by simp)
    simpa using this
  have hquot : ∀ (a : F) (p q : MvPolynomial (γ ⊕ ι) ℤ), aux_sym_388 N p → aux_sym_388 N q → aeval W q ≠ 0 →
      aeval W q * a = aeval W p → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := by
    intro a p q hp hq aux_sym_2439 hqa
    have ha : a = aeval W p / aeval W q := by rw [eq_div_iff aux_sym_2439, mul_comm]; exact hqa
    obtain ⟨hmem, aux_sym_1515⟩ := h_step_50983 p q (hnz q hq aux_sym_2439)
    refine ⟨by rw [ha]; exact hmem, fun ha0 => ?_⟩
    have hp0 : aeval W p ≠ 0 := fun h0 => ha0 (by rw [ha, h0, zero_div])
    rw [ha, aux_sym_1515]
    exact div_ne_zero (hnz p hp hp0) (hnz q hq aux_sym_2439)
  let B' : AuxNs1828 := { K := F, τ := U ⊕ T, y := v, indep := aux_sym_6589 }
  have h_step_20824 : ∀ k ≤ 48, ∀ h : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_388 (G^[k] m) h → aux_sym_388 N h := fun k hk h hb =>
    (aux_lem_31905 _ Unit _ _ h h).1 (hmN k hk) hb
  have h_step_6623 : ∀ t i, D t (W i) ∈ z.A ∧ z.val (D t (W i)) = D₀ t (w i) := by
    intro t i
    obtain ⟨P, hPb, hP, h0⟩ := h_step_49297 B' m (W i) (hsize i)
    let aux_sym_1143 : Option (U ⊕ T) → γ ⊕ ι := fun o => o.elim i e
    have h_step_55918 : ∀ {L : Type} [CommRing L] (Z : γ ⊕ ι → L) (Q : MvPolynomial (Option (U ⊕ T)) ℤ),
        aeval Z (rename aux_sym_1143 Q) = aeval (fun o : Option (U ⊕ T) => o.elim (Z i) fun s => Z (e s)) Q := by
      intro L _ Z Q
      have hc : Z ∘ aux_sym_1143 = fun o : Option (U ⊕ T) => o.elim (Z i) fun s => Z (e s) := by
        funext o; cases o <;> rfl
      rw [aeval_rename, hc]
    have hyv : (fun o : Option (U ⊕ T) => o.elim (W i) v) = fun o => o.elim (W i) fun s => W (e s) := by
      funext o; rcases o with _ | s | s <;> rfl
    have hP' : aeval (fun o : Option (U ⊕ T) => o.elim (W i) fun s => W (e s)) P = 0 := by rw [← hyv]; exact hP
    have h_step_51736 : aeval (fun o : Option (U ⊕ T) => o.elim (W i) fun s => W (e s)) (pderiv none P) ≠ 0 := by
      rw [← hyv]; exact h0
    have hb2 : ∀ o, aux_sym_388 N (rename aux_sym_1143 (pderiv o P)) := by
      intro o
      obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := aux_lem_31905 (Option (U ⊕ T)) (γ ⊕ ι) (G m) (G m) P P
      obtain ⟨hmono, -, -, -, -, -, -, -, -, h_step_5036, -⟩ :=
        aux_lem_31905 (Option (U ⊕ T)) (γ ⊕ ι) N N (pderiv o P) (pderiv o P)
      exact h_step_5036 ((aux_lem_31905 (Option (U ⊕ T)) Unit (2 * G m) N (pderiv o P) 0).1 h_step_26218 (hpd hPb o)) aux_sym_1143
    have h_step_23481 := mvpoly_aeval_of_derivation_lem (D t) P (W i) (fun s => W (e s)) (.inr t) (by
      rintro (u | t')
      · show D t (v (.inl u)) = _
        rw [hD t (.inl u)]
        simp
      · refine (hD t (.inr t')).trans ?_
        exact if_congr ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩ rfl rfl) hP' h_step_51736
    have hB0 : aeval W (rename aux_sym_1143 (pderiv none P)) ≠ 0 := by rw [h_step_55918]; exact h_step_51736
    have h_step_5674 : D t (W i) = aeval W (-rename aux_sym_1143 (pderiv (some (.inr t)) P)) / aeval W (rename aux_sym_1143 (pderiv none P)) := by
      rw [h_step_23481, map_neg, h_step_55918, h_step_55918]
    obtain ⟨hmem, aux_sym_1515⟩ := h_step_50983 _ _ (hnz _ (hb2 none) hB0)
    refine ⟨by rw [h_step_5674]; exact hmem, ?_⟩
    have hP0 : aeval (fun o : Option (U ⊕ T) => o.elim (w i) fun s => w (e s)) P = 0 := by
      rw [← h_step_55918]; exact hspec _ (by rw [h_step_55918]; exact hP')
    have h_step_44196 : aeval (fun o : Option (U ⊕ T) => o.elim (w i) fun s => w (e s)) (pderiv none P) ≠ 0 := by
      rw [← h_step_55918]; exact hnz _ (hb2 none) hB0
    have hK0 := mvpoly_aeval_of_derivation_lem ((D₀ t).restrictScalars ℚ) P (w i) (fun s => w (e s)) (.inr t) (by
      rintro (u | t')
      · show D₀ t (algebraMap E K₀ (c u)) = _
        rw [Derivation.map_algebraMap]
        simp
      · refine (h_step_19176 t t').trans ?_
        exact if_congr ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩ rfl rfl) hP0 h_step_44196
    rw [h_step_5674, aux_sym_1515]
    rw [Derivation.restrictScalars_apply] at hK0
    rw [hK0, map_neg, h_step_55918, h_step_55918]
  refine ⟨m, F, K₀, inferInstance, inferInstance, inferInstance, inferInstance, W, U, T, h_step_30717, D, D₀, z, ?_⟩
  refine ⟨h_step_15236, ?_, hgen, aux_sym_6589, hsize, fun t => ⟨h_step_53834 t, fun t' => hD t (.inr t')⟩, ?_, ?_, hadj, h_step_22269, h_step_45923,
    fun j => (h_step_52143 (.inl j)).2, fun l => (h_step_52143 (.inr l)).2, fun t a ha => h_step_11302 (D t) ((D₀ t).restrictScalars ℚ)
      (fun i => h_step_6623 t i) a ha, ?_⟩
  · calc G^[30] m ≤ N := hmN 30 (by omega)
      _ ≤ G' g := h_step_40784
  · intro f hf
    have h1 : aeval W' (MvPolynomial.map (algebraMap ℤ E) f) = 0 := by
      rw [aeval_map_algebraMap, ← h_step_42474, hf, map_zero]
    have h2 := aux_sym_2720 _ h1
    rwa [aeval_map_algebraMap] at h2
  · intro h hb hW
    exact aux_sym_6778 h (h_step_20824 30 (by omega) h hb) (h_step_30850 h hW)
  · intro a ha
    obtain ⟨p, q, hp, hq, aux_sym_2439, hqa⟩ := h_step_20468 B' (G^[25] m) (γ ⊕ ι) W a
      ⟨by show Fintype.card (U ⊕ T) ≤ _; rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
          exact le_trans (by omega) (le_trans h_step_15236 (hmm 25)),
        by rw [Fintype.card_sum]; exact le_trans (by omega) (le_trans h_step_15236 (hmm 25)),
        fun l => aux_sym_10705 (hmm 25) (hsize l)⟩ ha (by rw [hgen]; exact IntermediateField.mem_top)
    have h_step_18782 : G (G^[25] m) = G^[26] m := (Function.iterate_succ_apply' G 25 m).symm
    rw [h_step_18782] at hp hq
    exact hquot a p q (h_step_20824 26 (by omega) p hp) (h_step_20824 26 (by omega) q hq) aux_sym_2439 hqa

end AuxNs3019.AuxNs3294
