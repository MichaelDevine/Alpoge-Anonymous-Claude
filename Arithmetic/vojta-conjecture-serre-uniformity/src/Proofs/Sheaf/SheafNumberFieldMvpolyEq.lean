module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry NumberField MvPolynomial AuxNs4306

private lemma aeval_lem_22 {σ R S : Type} [Fintype σ] [CommSemiring R]
    [CommSemiring S] [Algebra R S] {H : MvPolynomial σ R} {e : ℕ} (hH : H.IsHomogeneous e)
    (r : S) (x : σ → S) :
    aeval (fun i => r * x i) H = r ^ e * aeval x H := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    have := hH (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']

private lemma alg_hom_lem_119 {k : Type} [Field k] (V : AuxNs4306 k) (x : V.X)
    (s : Γ(V.X, ⊤)) :
    algebraMap (V.X.presheaf.stalk x) V.K ((V.X.presheaf.germ ⊤ x trivial).hom s) =
      (V.X.presheaf.germ ⊤ (genericPoint V.X) trivial).hom s := by
  rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply]
  exact congrArg (fun f => CommRingCat.Hom.hom f s)
    (TopCat.Presheaf.germ_stalkSpecializes V.X.presheaf (U := ⊤) trivial _)

theorem aux_lem_14817 : auxDef_10188 := by
  intro aux_sym_4336 k _ _ V D F _ _ _ P y hP aux_sym_1515
  obtain ⟨w, a, hw, aux_sym_6589, ⟨i₀, hi₀⟩, hy⟩ := aux_sym_1515
  obtain ⟨b, hb⟩ := V.fld_1630 P.pt
  obtain ⟨G, e, hG, h_step_21301, h_step_32086⟩ := aux_sym_4336 k V D P.pt hP
  obtain ⟨c, hc, aux_sym_4071⟩ := h_step_32086 b hb
  refine ⟨G, e, hG, h_step_21301, ?_⟩
  set H := G.map (algebraMap (𝓞 k) k)
  have hH : H.IsHomogeneous e := hG.map _
  have hinj : Function.Injective (algebraMap (V.X.presheaf.stalk P.pt) V.K) :=
    IsFractionRing.injective _ _
  have hv' : ∀ i, V.coord i = algebraMap _ V.K (a i) * w := fun i => by
    simpa [smul_eq_mul] using aux_sym_6589 i
  have h_step_6154 : algebraMap _ V.K (a b) ≠ 0 := fun h => V.aux_sym_10820 b (by rw [hv' b, h, zero_mul])
  have h_step_28292 : ∀ i, V.coord i / V.coord b =
      (algebraMap _ V.K (a b))⁻¹ * algebraMap _ V.K (a i) := fun i => by
    rw [hv', hv', mul_div_mul_right _ _ hw, div_eq_inv_mul]
  have hunit : IsUnit (a b) := by
    obtain ⟨r, hr⟩ := (V.aux_sym_5640 b P.pt).1 hb i₀
    have : a i₀ = r * a b := hinj (by
      rw [map_mul, hr, h_step_28292, mul_right_comm, inv_mul_cancel₀ h_step_6154, one_mul])
    exact isUnit_of_mul_isUnit_right (this ▸ hi₀)
  let φ : k →+* V.X.presheaf.stalk P.pt := (V.X.presheaf.germ ⊤ P.pt trivial).hom.comp V.const
  have h_step_15997 : (algebraMap _ V.K).comp φ = algebraMap k V.K := by
    ext t
    rw [RingHom.comp_apply, V.algebraMap_eq]
    exact alg_hom_lem_119 V P.pt (V.const t)
  have h_step_22058 : eval₂ φ a H = c * a b ^ e := hinj (by
    rw [eval₂_comp_left, h_step_15997, ← aeval_def, map_mul, map_pow, aux_sym_4071]
    simp_rw [h_step_28292]
    rw [aeval_lem_22 hH, mul_right_comm, ← mul_pow, inv_mul_cancel₀ h_step_6154,
      one_pow, one_mul]
    rfl)
  let ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom
  have h_step_11597 : ρ.comp φ = algebraMap k F := RingHom.ext fun t => P.fld_394 t
  have h_step_42386 : aeval y H = ρ (eval₂ φ a H) := by
    rw [eval₂_comp_left, h_step_11597, aeval_def]
    congr 1
    funext i
    exact hy i
  rw [h_step_42386, h_step_22058, map_mul, map_pow]
  exact mul_ne_zero (hc.map ρ).ne_zero (pow_ne_zero _ (hunit.map ρ).ne_zero)

end aux_sym_5167.V.aux_sym_956
