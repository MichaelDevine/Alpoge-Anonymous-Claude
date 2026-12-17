module
public import Proofs.Derivation.DerivationMvpolyMatrixEq45

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

private def auxDef_11102 {ι T F : Type} [Field F] (x : ι → F) (w : ι → MvPowerSeries T F) (i : ι) :
    subalgebraDef_28 x w :=
  ⟨w i, aux_lem_30403 i⟩

private theorem aeval_eq_of_mvpoly_lem_149 {ι T F : Type} [Field F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (P : MvPolynomial ι F) :
    ((aeval (auxDef_11102 x w) P : subalgebraDef_28 x w) : MvPowerSeries T F) = aeval w P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => simp [h, auxDef_11102]

private theorem mvpoly_sum_eq_of_derivation_lem_2 {σ R B : Type} [Fintype σ] [CommRing R] [CommRing B]
    [Algebra R B] (φ : MvPolynomial σ R →ₐ[R] B) (d : Derivation R B B) (P : MvPolynomial σ R) :
    d (φ P) = ∑ l, φ (MvPolynomial.pderiv l P) * d (φ (X l)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n h =>
    have hX : ∑ l, φ p * φ (MvPolynomial.pderiv l (X n)) * d (φ (X l)) = φ p * d (φ (X n)) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro l _ hl
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hl)]
      · simp
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib,
      hX]
    rw [h, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_eq_of_derivation_alg_hom_lem_2 {ι F L : Type} [Fintype ι] [Field F] [Field L]
    [Algebra F L] {T : Finset ι} {aux_sym_6104 : ι → MvPolynomial ι ℤ} {x : ι → F}
    (hx : aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T aux_sym_6104 x) {w : ι → MvPowerSeries T F}
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0)
    (ψ : subalgebraDef_28 x w →ₐ[F] L) (D : Derivation F L L) (f : subalgebraDef_28 x w) :
    D (ψ f) = ∑ t : T, D (ψ ⟨w t, aux_lem_30403 (t : ι)⟩) *
      ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
        (aux_iff_lem_1189.mp f.2).aux_decl_121 hx hw0 h_step_41654 hw t⟩ := by
  classical
  let b : ι → subalgebraDef_28 x w := auxDef_11102 x w
  have hb : ∀ P : MvPolynomial ι F,
      ((aeval b P : subalgebraDef_28 x w) : MvPowerSeries T F) = aeval w P :=
    aeval_eq_of_mvpoly_lem_149
  let pd : T → subalgebraDef_28 x w → subalgebraDef_28 x w := fun t g =>
    ⟨MvPowerSeries.pderiv t (g : MvPowerSeries T F),
      (aux_iff_lem_1189.mp g.2).aux_decl_121 hx hw0 h_step_41654 hw t⟩
  have hpd : ∀ t g, ((pd t g : subalgebraDef_28 x w) : MvPowerSeries T F) =
      MvPowerSeries.pderiv t (g : MvPowerSeries T F) := fun _ _ => rfl
  let δ : subalgebraDef_28 x w → L := fun g => ∑ t : T, D (ψ (b t)) * ψ (pd t g)
  change D (ψ f) = δ f
  have h_step_54847 : ∀ P : MvPolynomial ι F,
      D (ψ (aeval b P)) = ∑ l, ψ (aeval b (MvPolynomial.pderiv l P)) * D (ψ (b l)) := by
    intro P
    simpa using mvpoly_sum_eq_of_derivation_lem_2 (ψ.comp (aeval b)) D P
  have h_step_10196 : ∀ t (P : MvPolynomial ι F),
      pd t (aeval b P) = ∑ l, aeval b (MvPolynomial.pderiv l P) * pd t (b l) := by
    intro t P
    apply Subtype.ext
    rw [hpd, hb, mvpoly_sum_eq_of_derivation_lem_2 (aeval w) (MvPowerSeries.pderiv t) P]
    push_cast [hb, hpd]
    simp [b, auxDef_11102]
  let h_step_34369 : ι → MvPolynomial ι F := fun i => MvPolynomial.map (algebraMap ℤ F) (aux_sym_6104 i)
  have hρ : ∀ i ∉ T, aeval b (h_step_34369 i) = 0 := by
    intro i hi
    apply Subtype.ext
    rw [hb, ZeroMemClass.coe_zero]
    exact (MvPolynomial.aeval_map_algebraMap F w (aux_sym_6104 i)).trans (hw i hi)
  have aux_sym_398 : ∀ q : MvPolynomial ι ℤ,
      eval x (MvPolynomial.map (algebraMap ℤ F) q) = aeval x q := by
    intro q
    rw [eval_map, aeval_def]
  have hc : ∀ P : MvPolynomial ι F, MvPowerSeries.constantCoeff (aeval w P) = eval x P := by
    intro P
    simpa using
      eval_eq_of_mvpoly_aeval_lem (x := x) hw0 (f := aeval w P) (G := P) (H := 1)
        (by simp)
  have aux_sym_8036 : ∀ g : subalgebraDef_28 x w,
      MvPowerSeries.constantCoeff (g : MvPowerSeries T F) ≠ 0 → ψ g ≠ 0 := by
    intro g hg h0
    have hi : AuxNs1037 x w (g : MvPowerSeries T F)⁻¹ := AuxNs1037.aux_decl_130 hw0 g.2 hg
    have h1 : g * ⟨_, hi⟩ = 1 := Subtype.ext (MvPowerSeries.mul_inv_cancel _ hg)
    have h2 := congrArg ψ h1
    rw [map_mul, h0, zero_mul, map_one] at h2
    exact zero_ne_one h2
  have h_step_46227 : ∀ t, pd t 0 = 0 := fun t => Subtype.ext (by simp [hpd])
  have h_step_52541 : ∀ t s : T, pd t (b s) = if s = t then 1 else 0 := by
    intro t s
    apply Subtype.ext
    rw [hpd]
    simp only [b, auxDef_11102]
    rw [h_step_41654 s, map_add, Derivation.map_algebraMap, zero_add]
    split_ifs with h
    · subst h
      simp [MvPowerSeries.pderiv_X_self]
    · simp [MvPowerSeries.pderiv_X_of_ne h]
  have h_step_26017 : (Matrix.of fun i l : ι => if i ∈ T then (if i = l then (1 : F) else 0) else
      eval x (MvPolynomial.pderiv l (h_step_34369 i))).det ≠ 0 := by
    intro h
    obtain ⟨v, aux_sym_6589, h_step_54861⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply aux_sym_6589
    refine hx.2 v (fun l hl => ?_) (fun i hi => ?_)
    · simpa [Matrix.mulVec, dotProduct, hl] using congrFun h_step_54861 l
    · have := congrFun h_step_54861 i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply, h_step_34369,
        MvPolynomial.pderiv_map, aux_sym_398] at this
      rw [← this]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h_step_50898 : ∀ l, D (ψ (b l)) = δ (b l) := by
    let v : ι → L := fun l => D (ψ (b l)) - δ (b l)
    suffices aux_sym_6589 : v = 0 from fun l => sub_eq_zero.mp (congrFun aux_sym_6589 l)
    let M : Matrix ι ι (subalgebraDef_28 x w) := Matrix.of fun i l =>
      if i ∈ T then (if i = l then 1 else 0) else aeval b (MvPolynomial.pderiv l (h_step_34369 i))
    have hM : MvPowerSeries.constantCoeff ((M.det : subalgebraDef_28 x w) : MvPowerSeries T F)
        ≠ 0 := by
      have e := RingHom.map_det
        (MvPowerSeries.constantCoeff.comp (subalgebraDef_28 x w).val.toRingHom) M
      rw [RingHom.comp_apply] at e
      convert h_step_26017 using 2
      rw [show ((M.det : subalgebraDef_28 x w) : MvPowerSeries T F) =
        (subalgebraDef_28 x w).val.toRingHom M.det from rfl, e]
      congr 1
      ext i l
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, RingHom.comp_apply]
      split_ifs
      · simp
      · simp
      · exact (congrArg MvPowerSeries.constantCoeff (hb _)).trans (hc _)
    have aux_sym_6395 : (M.map ψ).det ≠ 0 := by
      rw [show M.map ψ = (ψ : subalgebraDef_28 x w →+* L).mapMatrix M from rfl,
        ← RingHom.map_det]
      exact aux_sym_8036 _ hM
    by_contra aux_sym_6589
    apply aux_sym_6395
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, aux_sym_6589, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, M, Pi.zero_apply]
    by_cases hi : i ∈ T
    · simp only [hi, ite_true, apply_ite ψ, map_one, map_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
      simp only [v, δ, sub_eq_zero]
      obtain ⟨s, rfl⟩ : ∃ s : T, (s : ι) = i := ⟨⟨i, hi⟩, rfl⟩
      rw [Finset.sum_eq_single s]
      · simp [h_step_52541]
      · intro t _ ht
        simp [h_step_52541, Ne.symm ht]
      · simp
    · simp only [hi, ite_false]
      have e1 : ∑ l, ψ (aeval b (MvPolynomial.pderiv l (h_step_34369 i))) * D (ψ (b l)) = 0 := by
        rw [← h_step_54847, hρ i hi, map_zero, map_zero]
      have e2 : ∀ t, ∑ l, ψ (aeval b (MvPolynomial.pderiv l (h_step_34369 i))) * ψ (pd t (b l)) = 0 := by
        intro t
        have := congrArg ψ (h_step_10196 t (h_step_34369 i))
        rw [hρ i hi, h_step_46227, map_zero, map_sum] at this
        simpa [map_mul] using this.symm
      calc ∑ l, ψ (aeval b (MvPolynomial.pderiv l (h_step_34369 i))) * v l
          = ∑ l, ψ (aeval b (MvPolynomial.pderiv l (h_step_34369 i))) * D (ψ (b l)) -
              ∑ t : T, D (ψ (b t)) *
                ∑ l, ψ (aeval b (MvPolynomial.pderiv l (h_step_34369 i))) * ψ (pd t (b l)) := by
            simp only [v, δ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by simp [e1, e2]
  have h_step_47069 : ∀ P : MvPolynomial ι F, D (ψ (aeval b P)) = δ (aeval b P) := by
    intro P
    rw [h_step_54847]
    change _ = ∑ t : T, D (ψ (b t)) * ψ (pd t (aeval b P))
    simp only [h_step_10196, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h_step_50898 l]
    simp only [δ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h_step_41102 : ∀ g h : subalgebraDef_28 x w, δ (g * h) = ψ g * δ h + ψ h * δ g := by
    intro g h
    have h_step_31868 : ∀ t, pd t (g * h) = g * pd t h + h * pd t g := fun t => Subtype.ext (by
      simp only [hpd, Subalgebra.coe_add, Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul])
    simp only [δ, h_step_31868, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨G, H, hH, h_step_35380⟩ := aux_iff_lem_1189.mp f.2
  have hS : f * aeval b H = aeval b G :=
    Subtype.ext (by rw [Subalgebra.coe_mul, hb, hb]; exact h_step_35380)
  have h1 := congrArg (fun g => D (ψ g)) hS
  have h2 := congrArg δ hS
  simp only [map_mul, Derivation.leibniz, smul_eq_mul, h_step_47069] at h1
  rw [h_step_41102, ← h_step_47069] at h2
  have key : ψ (aeval b H) * D (ψ f) = ψ (aeval b H) * δ f := by
    linear_combination h1 - h2 + ψ f * h_step_47069 H
  exact mul_left_cancel₀ (aux_sym_8036 _ (by rw [hb, hc]; exact hH)) key

end AuxNs3019.AuxNs4389
