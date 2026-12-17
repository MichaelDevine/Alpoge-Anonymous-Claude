import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.Topology.RingHomComplexContinuousNeZero
import Proofs.MvPolynomial.MvpolyPolyMatrixEq15
import Proofs.MvPolynomial.MvpolyPolySubmoduleLe
import Proofs.Matrix.MatrixDetLinearMapNeZero
import Proofs.Matrix.MatrixFinrankLinearMap
import Proofs.MvPolynomial.MvpolyMatrixRingHom20
set_option autoImplicit false

open MvPolynomial AuxNs2092.K AuxNs4304 AuxNs4304.AuxNs401 aux_sym_3085.P.MvpolyPolyNs17 in
theorem aux_sym_3085.P.aux_sym_6748 : aux_sym_3085.auxDef_5827 := by
  intro g e W c ε θ aux_sym_5355 T _ x τ ρ P y aux_sym_3129 H
  have sg := aux_sym_5355.sg
  have ev : Even 4 := ⟨2, rfl⟩
  obtain ⟨Λ, -, aux_sym_4982⟩ := aux_sym_2950.T.ring_hom_complex_iff_lem_7 sg
  obtain ⟨π, hπ⟩ := sg.aux_lem_29120
  have aux_sym_2167 : ∀ v, aux_sym_296 4 W (((4 : ℕ) : ℝ) • v) = aux_sym_317 4 W v := fun v => _root_.funext (aux_eq_lem_13289 sg _)
  have aux_sym_7789 : ∀ v, aux_sym_317 4 W v ≠ 0 := fun v => aux_sym_2167 v ▸ aux_ne_zero_lem_1156 sg ev four_ne_zero _
  have aux_sym_6612 : ∀ v, ∃ s : ℂ, s ≠ 0 ∧ aux_sym_317 4 W v = s • aux_sym_7047 4 W (π v) := fun v =>
    ⟨_, left_ne_zero_of_smul ((sg.aux_eq_lem_3278 4 v).symm.trans_ne (aux_sym_7789 v)), (sg.aux_eq_lem_3278 4 v).trans (by rw [hπ])⟩
  have r1 : ∀ z, ∃ (a : _) (s : ℂ), s ≠ 0 ∧ aux_sym_296 4 W a = s • aux_sym_7047 4 W z := fun z => by
    obtain ⟨v, rfl⟩ := π.surjective z
    obtain ⟨s, a, b⟩ := aux_sym_6612 v
    exact ⟨_, s, a, (aux_sym_2167 v).trans b⟩
  have r2 : ∀ a, ∃ (z : _) (s : ℂ), s ≠ 0 ∧ aux_sym_296 4 W a = s • aux_sym_7047 4 W z := fun a => by
    obtain ⟨s, p, q⟩ := aux_sym_6612 (((4 : ℕ) : ℝ)⁻¹ • a)
    rw [← aux_sym_2167, smul_inv_smul₀ (Nat.cast_ne_zero.2 four_ne_zero)] at q
    exact ⟨_, s, p, q⟩
  have cp : mvpolyComplexEvalDef_22 (aux_sym_296 4 W) := aux_lem_1606 sg ev id
  obtain ⟨F, aux_sym_5336, aux_sym_5555⟩ := aux_sym_7649 aux_sym_4982.diff aux_sym_4982.ne aux_sym_4982.aux_sym_8220 r1 r2
  obtain ⟨f, free⟩ := aux_lem_15347 F cp aux_sym_5336 fun a => det_ne_zero_of_matrix_lem_3 (aux_sym_5555 a)
  have dep : ∀ L : (aux_sym_6119 (Fin g) 4 → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ, ∃ Q : MvPolynomial (Option (Option (Fin g))) ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (auxDef_1742 g 4) ∧ ∀ a, eval (L (aux_sym_296 4 W a)) Q = 0 := fun L => by
    obtain ⟨R, h1, h2⟩ := mvpoly_lin_indep_exists_lem (κ := Option (Fin g)) (((g + 1) * 4 ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at h1
    have s : ∀ k, AuxNs6166 4 W 1 fun a => L (aux_sym_296 4 W a) k := fun k => by
      obtain ⟨S, a, b⟩ := aux_sym_378 L k
      simp only [b]
      exact AuxNs6166.eval (w := 1) (aux_lem_24613 sg ev) a
    exact mvpoly_complex_ne_zero_of_lin_indep_lem_2 (fun a => L (aux_sym_296 4 W a)) h1 h2 fun i =>
      aux_sym_4293 g (AuxNs6166.aux_lem_451 sg ev four_ne_zero (by positivity) (fun u => AuxNs6166.eval (w := 1) s (h1 u)) i)
  have n0 : e ∘ y ≠ 0 := fun z => aux_sym_3129 (_root_.funext fun i => (map_eq_zero e).1 (congrFun z i))
  obtain ⟨z, a, ha⟩ := aux_sym_4982.aux_decl_184 n0 fun R d hR aux_sym_7754 => by_contra fun n => by
    obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := mvpoly_complex_ne_zero_of_linear_map_lem_2 (p := aux_sym_296 4 W) 0 (aux_decl_50 fun H => cp Bool H) free dep (y := e ∘ y) hR (fun a => by
      obtain ⟨z, s, -, q⟩ := r2 a
      have u : eval (aux_sym_7047 4 W z) R = 0 := aux_sym_7754 z
      rw [q, aux_sym_5617 hR, u, mul_zero]) n
    obtain ⟨r, hr⟩ := complex_sum_lem_15 _ Q aux_sym_1323
    refine aux_sym_4257 ?_
    rw [hr, aux_sym_3085.P.MvpolyPolyNs17.aux_sym_4751]
    refine aux_sym_6495 e r (fun t => aux_sym_3085.aux_sym_176 _ (x t)) (aux_sym_3085.aux_sym_176 _ y) H fun t => ?_
    obtain ⟨v, aux_sym_6589⟩ := QuotientAddGroup.mk_surjective (ρ t)
    obtain ⟨s, hs⟩ := P.val t v aux_sym_6589.symm
    have u := aux_sym_1492 (((4 : ℕ) : ℝ) • v)
    rw [aux_sym_2167, hs, aux_sym_5617 aux_sym_1323] at u
    have w := (mul_eq_zero.1 u).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul (hs.symm.trans_ne (aux_sym_7789 v))))
    rw [hr, aux_sym_3085.P.MvpolyPolyNs17.aux_sym_4751] at w
    exact w
  obtain ⟨v, rfl⟩ := π.surjective z
  obtain ⟨s, s0, hs⟩ := aux_sym_6612 v
  have a0 : a ≠ 0 := left_ne_zero_of_smul (ha.symm.trans_ne n0)
  have q : aux_sym_317 4 W v = (s / a) • (e ∘ y) := by rw [ha, smul_smul, div_mul_cancel₀ _ a0, hs]
  obtain ⟨t, ht⟩ := P.all v _ y q
  obtain ⟨b, hb⟩ := P.val t v ht
  exact ⟨t, aux_sym_3085.P.RingHomComplexNs.aux_decl_209 e (div_ne_zero s0 a0) (left_ne_zero_of_smul (hb.symm.trans_ne (aux_sym_7789 v))) (congrFun (q.symm.trans hb))⟩
