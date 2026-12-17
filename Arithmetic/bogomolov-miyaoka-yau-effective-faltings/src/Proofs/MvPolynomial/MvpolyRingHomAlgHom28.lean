module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom20
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetNeZero
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLe4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3869
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_lem_20419 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {v : σ → A}
    (h : aux_sym_6190 e v) : aux_sym_6190 e fun i => f (v i) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, hb, (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 f.toIntAlgHom v H).trans (by rw [hz, map_zero])⟩

private theorem aux_lem_22119 {τ F : Type} [CommRing F] {m : ℕ} {y : τ → F} {x : F}
    (h : aux_sym_6190 m fun _ : Unit => x) : aux_sym_9536 m y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (fun _ : Unit => (none : Option τ)) := fun _ _ _ => rfl
  refine ⟨rename (fun _ : Unit => (none : Option τ)) H,
    fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

private theorem alg_hom_aeval_eq_of_mvpoly_lem_18 {σ A B : Type} [CommRing A] [CommRing B] [Algebra A B] (v : σ → A)
    (p : MvPolynomial σ ℤ) : aeval (fun i => algebraMap A B (v i)) p = algebraMap A B (aeval v p) :=
  AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (algebraMap A B).toIntAlgHom v p

private theorem aeval_of_mvpoly_lem_41 {n κ E A : Type} [CommRing E] [CommRing A] [Algebra E A] (c : κ → E)
    (y : n ⊕ Unit → A) (F : MvPolynomial (n ⊕ κ) ℤ) :
    aeval y (aeval (Sum.elim (fun l => X (Sum.inl l)) fun i => C (c i) : n ⊕ κ → MvPolynomial (n ⊕ Unit) E) F) =
      aeval (Sum.elim (fun l => y (Sum.inl l)) fun i => algebraMap E A (c i)) F := by
  refine (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (aeval y : MvPolynomial (n ⊕ Unit) E →ₐ[E] A).toRingHom.toIntAlgHom
    _ F).symm.trans ?_
  refine congrArg (fun f => (aeval f : MvPolynomial (n ⊕ κ) ℤ →ₐ[ℤ] A) F) ?_
  funext j
  rcases j with l | i <;> simp

theorem aeval_ne_zero_of_mvpoly_alg_hom_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) (h_step_15831 : AuxNs3687 G) (S : AuxNs1802) {g m : ℕ}
    (hgm : g ≤ m) (hr : S.r + 1 ≤ m) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.AuxStruct13 K₀} {h_step_41578 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    {T₀ : Finset (Fin (S.r + 1))} (aux_sym_5944 : S.AuxNs3565 g Z h_step_41578 ζ T₀) {κ : Type} (c : κ → S.E)
    (hc : ∀ i, aux_sym_6190 m fun _ : Unit => c i)
    (F : MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ) (hF : aux_sym_388 m F)
    (hF0 : aeval (Sum.elim ζ fun i => algebraMap S.E K₀ (c i)) F ≠ 0) :
    ∃ (q : S.G.AuxStruct13 S.E) (x : Fin (S.r + 1) → S.E), S.ω.auxDef_5983 h_step_41578 x ∧ q.AuxNs346 x ∧
      (∀ l, aux_sym_6190 (G^[6] m) fun _ : Unit => x l) ∧ aeval (Sum.elim x c) F ≠ 0 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  have h_step_40784 : ∀ b, b ≤ G b := AuxNs6488.aux_le_lem_4312 hG
  set v₀ : Fin (S.r + 1) ⊕ κ → K₀ := Sum.elim ζ fun i => algebraMap S.E K₀ (c i) with hv₀
  set inv₀ : K₀ := (aeval v₀ F)⁻¹ with h_step_21704
  let v : Fin (S.r + 1) ⊕ Unit → K₀ := Sum.elim ζ fun _ => inv₀
  let t : T₀ → AlgebraicClosure K₀ := fun s => algebraMap K₀ (AlgebraicClosure K₀) (ζ s)
  let w : Fin (S.r + 1) ⊕ Unit → AlgebraicClosure K₀ := fun j => algebraMap K₀ (AlgebraicClosure K₀) (v j)
  obtain ⟨hind, h_step_38448, hsize⟩ :=
    AuxNs1488.alg_hom_iff_of_finset_lem S (Ω := AlgebraicClosure K₀) aux_sym_5944.2.2.1 aux_sym_5944.2.2.2
  let E : AuxNs1828 := AuxNs1828.mk (AlgebraicClosure K₀) (Empty ⊕ T₀)
    (AuxNs1488.algHomFinsetDef_17 S (Ω := AlgebraicClosure K₀) ζ T₀) hind
  have hinv : aux_sym_9536 (G m) (AuxNs1488.algHomFinsetDef_17 S (Ω := AlgebraicClosure K₀) ζ T₀)
      (algebraMap K₀ (AlgebraicClosure K₀) inv₀) := by
    refine (hT.1.2.1 E m (Fin (S.r + 1) ⊕ κ)).1 (fun j => algebraMap K₀ (AlgebraicClosure K₀) (v₀ j)) _
      (fun j => ?_) ⟨1, F, aux_sym_413 m, hF, ?_, ?_⟩
    · rcases j with l | i
      · exact (hsize l).mono hgm
      · change aux_sym_9536 m _ (algebraMap K₀ (AlgebraicClosure K₀) (algebraMap S.E K₀ (c i)))
        rw [← IsScalarTower.algebraMap_apply]
        exact aux_lem_22119 (aux_lem_20419 (algebraMap S.E (AlgebraicClosure K₀)) (hc i))
    · rw [alg_hom_aeval_eq_of_mvpoly_lem_18]
      exact (map_ne_zero _).2 hF0
    · rw [alg_hom_aeval_eq_of_mvpoly_lem_18, map_one, ← map_mul, h_step_21704, mul_inv_cancel₀ hF0, map_one]
  have hw : ∀ j, aux_sym_9536 (G m) (AuxNs1488.algHomFinsetDef_17 S (Ω := AlgebraicClosure K₀) ζ T₀) (w j) := by
    rintro (l | ⟨⟩)
    · exact (hsize l).mono (hgm.trans (h_step_40784 m))
    · exact hinv
  have hcard : Fintype.card Empty + Fintype.card T₀ + Fintype.card (Fin (S.r + 1) ⊕ Unit) ≤ G m := by
    have h1 : T₀.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T₀
    have h2 : 2 * m + 2 ≤ G m := le_trans (by nlinarith)
      ((Nat.pow_le_pow_right (by omega : 0 < m + 2) (by omega : 2 ≤ m + 2)).trans (hG.2 m))
    simp only [Fintype.card_empty, Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  obtain ⟨a, ha0, h_step_13811, ha⟩ := h_step_15831 (G m) (AlgebraicClosure K₀) S.E Empty T₀ (Fin (S.r + 1) ⊕ Unit)
    (fun i => i.elim) t w hcard hind h_step_38448 hw
  obtain ⟨cg, hcg, h_step_29170⟩ := AuxNs1802.eval_ne_zero_of_mvpoly_lem_9 ha0 h_step_13811
  obtain ⟨w', h_step_8428, aux_sym_2720⟩ := ha (G (G m)) cg (hG.1 (h_step_40784 m)) hcg h_step_29170
  have hspec : ∀ q : MvPolynomial (Fin (S.r + 1) ⊕ Unit) S.E, aeval v q = 0 → aeval w' q = 0 := fun q hq => by
    have h := aux_sym_2720 (rename Sum.inr q) (by
      rw [aeval_rename]
      exact (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (IsScalarTower.toAlgHom S.E K₀ (AlgebraicClosure K₀)) v q).trans
        (by rw [hq, map_zero]))
    rw [aeval_rename] at h
    exact h
  obtain ⟨hΛ, h_step_16860, hρ⟩ := aux_sym_5944.1
  have hxo : w' (Sum.inl h_step_41578) = 1 := by
    have h := hspec (X (Sum.inl h_step_41578) - 1) (by simp [v, h_step_16860])
    rw [map_sub, aeval_X, map_one] at h
    exact sub_eq_zero.1 h
  have h_step_55536 : ∀ i, aeval (fun l => w' (Sum.inl l)) (S.ρ i) = 0 := fun i => by
    have h := hspec (rename Sum.inl (map (algebraMap S.k S.E) (S.ρ i))) (by
      rw [aeval_rename, aeval_map_algebraMap]
      exact hρ i)
    rw [aeval_rename, aeval_map_algebraMap] at h
    exact h
  obtain ⟨q, hq⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous h_step_55536
    ⟨h_step_41578, hΛ, show w' (Sum.inl h_step_41578) ≠ 0 by rw [hxo]; exact one_ne_zero⟩
  refine ⟨q, fun l => w' (Sum.inl l), ⟨hΛ, hxo, h_step_55536⟩, hq, fun l => ?_, ?_⟩
  · have h3 : G^[3] m ≤ G^[6] m := Function.monotone_iterate_of_id_le h_step_40784 (by norm_num) m
    exact (AuxNs1488.aux_lem_29299 (h_step_8428 (Sum.inl l))).mono h3
  ·
    let P : MvPolynomial (Fin (S.r + 1) ⊕ Unit) S.E :=
      aeval (Sum.elim (fun l => X (Sum.inl l)) fun i => C (c i)) F
    have h := hspec (P * X (Sum.inr ()) - 1) (by
      rw [map_sub, map_mul, aeval_X, map_one, aeval_of_mvpoly_lem_41]
      exact sub_eq_zero.2 (mul_inv_cancel₀ hF0))
    rw [map_sub, map_mul, aeval_X, map_one, aeval_of_mvpoly_lem_41, sub_eq_zero] at h
    intro h0
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [show (Sum.elim (fun l => w' (Sum.inl l)) fun i => c i) = Sum.elim (fun l => w' (Sum.inl l)) c from rfl,
      h0, zero_mul] at h
    exact zero_ne_one h

end AuxNs3019.AuxNs3294.AuxNs3869
