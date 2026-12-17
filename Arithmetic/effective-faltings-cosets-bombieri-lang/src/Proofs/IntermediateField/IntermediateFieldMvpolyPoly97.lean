module
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs6488

private theorem alg_hom_lem_136 {E L τ : Type} [CommRing E] [CommRing L] [Algebra E L] {m : ℕ} {e : E}
    (h : aux_sym_6190 m fun _ : Unit => e) (y : τ → L) : aux_sym_9536 m y (algebraMap E L e) := by
  obtain ⟨μ, hμ, hb, hz⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, fun h => hμ ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap E L e) y) ∘ fun _ : Unit => (none : Option τ)) =
        algebraMap E L ∘ fun _ => e := rfl
    rw [this, aeval_algebraMap_apply, hz, map_zero]

theorem aux_lem_26023 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) (hRS : polyCardCoeffDef G) {S : AuxNs1802} {g : ℕ} {θ : S.k}
    (hS : S.AuxNs3915 g θ) {Ω C : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra C Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.AuxNs5504 g θ P o ξ C) {s : S.G.AuxStruct13 S.E} {aux_sym_7479 : Fin (S.r + 1) → S.E}
    (hs : s.AuxNs346 aux_sym_7479) (aux_sym_3988 : ∀ l, aux_sym_6190 (G^[4] g) fun _ : Unit => aux_sym_7479 l) {h_step_41578 : Fin (S.r + 1)}
    {x : Fin (S.r + 1) → Ω} (hx : (P - S.const Ω s).AuxNs346 x) (hxo : x h_step_41578 = 1)
    (R : Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) (hR : AuxNs4315 (G^[2] g) R)
    (h_step_12408 : aeval x R.leadingCoeff ≠ 0) {z : Ω} (hz : R.eval₂ (aeval x).toRingHom z = 0)
    (hzC : IsAlgebraic (gen fun i => algebraMap C Ω (Γ.u i)) z) :
    aux_sym_9536 (G^[19] g) (fun i => algebraMap C Ω (Γ.u i)) z := by
  classical
  have aux_sym_8683 : AuxNs32.aux_sym_309 G := hT.1.2.1
  set u' : Fin Γ.a → Ω := fun i => algebraMap C Ω (Γ.u i)
  set v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim u' fun t : Γ.T => ξ t with hv'
  have aux_sym_6589 : AlgebraicIndependent ℚ v := Γ.basis.1
  have hcard := Γ.card
  have hTcard : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
  have hmono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij => hG.aux_sym_3857 hij le_rfl
  have hg : ∀ i, g ≤ G^[i] g := fun i => hG.aux_sym_582 i g
  have h_step_2048 := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hs
  obtain ⟨-, w, -, hw, hws⟩ := S.aux_exists_lem_488 aux_sym_8683 (hg 4) hS aux_sym_6589 Γ.aux_sym_10975 h_step_2048
    (fun l => (Γ.size l).mono (hg 4)) fun l => by
      simpa using alg_hom_lem_136 (L := Ω) (aux_sym_3988 l) v
  obtain ⟨c, hc, hxw⟩ := hw.aux_lem_11091 hx
  have hw0 : w h_step_41578 ≠ 0 := by
    intro h0
    have := congrFun hxw h_step_41578
    simp [h0, hxo] at this
  have hxl : ∀ l, x l = w l / w h_step_41578 := by
    intro l
    have h1 := congrFun hxw l
    have h2 := congrFun hxw h_step_41578
    simp only [Pi.smul_apply, smul_eq_mul, hxo] at h1 h2
    rw [h1, eq_div_iff hw0]
    linear_combination (-(w l)) * h2
  have h_step_44127 : 1 ≤ G^[5] g := (by omega : 1 ≤ g).trans (hg 5)
  have hxs : ∀ l, aux_sym_9536 (G^[6] g) v (x l) := by
    intro l
    have := AuxNs1802.aux_lem_29283 aux_sym_8683 aux_sym_6589 w hws (a := X l) (b := X h_step_41578) ((mvpoly_lem_226 l).mono h_step_44127)
      ((mvpoly_lem_226 h_step_41578).mono h_step_44127) (by simpa using hw0)
    rw [hxl l, show G^[6] g = G (G^[5] g) from Function.iterate_succ_apply' G 5 g]
    simpa using this
  have hcoeff : ∀ k, aux_sym_9536 (G^[7] g) v (aeval x (R.coeff k)) := by
    intro k
    have := AuxNs1802.aux_lem_29283 aux_sym_8683 aux_sym_6589 x hxs ((hR.2 k).mono (hmono 2 6 (by norm_num))) (aux_sym_413 _)
      (by simp)
    rw [show G^[7] g = G (G^[6] g) from Function.iterate_succ_apply' G 6 g]
    simpa using this
  let E : AuxNs1828 := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := aux_sym_6589 }
  have h_step_50144 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[7] g := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have := hg 7
    omega
  have h_step_28969 : R.map (aeval x).toRingHom ≠ 0 := by
    intro h0
    apply h_step_12408
    have := congrArg (fun p => Polynomial.coeff p R.natDegree) h0
    simpa [Polynomial.coeff_map] using this
  have hzs : aux_sym_9536 (G^[8] g) v z := by
    have := hRS E (G^[7] g) (R.map (aeval x).toRingHom) z h_step_50144 h_step_28969
      ((Polynomial.natDegree_map_le).trans (hR.1.trans (hmono 2 7 (by norm_num))))
      (fun i => by simpa [Polynomial.coeff_map] using hcoeff i) (by rw [Polynomial.eval_map]; exact hz)
    rwa [show G^[8] g = G (G^[7] g) from Function.iterate_succ_apply' G 7 g]
  have hui : ∀ i, aux_sym_9536 (G^[8] g) v (u' i) := by
    intro i
    refine ⟨X none - X (some (Sum.inl i)), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp [hv']⟩
    have h2 : 2 ≤ G^[8] g := by
      rw [Function.iterate_succ_apply']
      exact ((by omega : 2 ≤ G^[7] g + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 _)
    exact ((mvpoly_lem_226 _).aux_sym_60 (mvpoly_lem_226 _)).mono h2
  have h_step_32633 := hT.1.2.2.1 E (G^[8] g) (Option (Fin Γ.a)) (fun o => o.elim z u')
    ⟨(h_step_50144.trans (hmono 7 8 (by norm_num))), by
      rw [Fintype.card_option, Fintype.card_fin]
      have := hg 8
      omega, fun o => by
      rcases o with _ | i
      · exact hzs
      · exact hui i⟩
    (fun hind => (AlgebraicIndependent.option_iff.1 hind).2
      (IntermediateField.isAlgebraic_adjoin_iff.1 hzC))
  exact aux_sym_6190.mono ((show G (G^[8] g) = G^[9] g from (Function.iterate_succ_apply' G 8 g).symm) ▸
    hmono 9 19 (by norm_num)) h_step_32633

end AuxNs6488

end AuxNs3019.AuxNs3294
