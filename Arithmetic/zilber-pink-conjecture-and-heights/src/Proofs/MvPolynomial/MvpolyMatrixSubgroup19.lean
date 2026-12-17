import Proofs.Scheme.SchemeMvpolyMatrix5
import Proofs.MvPolynomial.MvpolyMatrixDet216

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165.AuxNs3579
open Matrix MvPolynomial aux_sym_6671.AuxStruct23
open aux_sym_6671.aux_sym_10665 (aux_sym_364)

theorem aux_sym_2804 : aux_decl_621 := fun lv ho nu D M κ _ θ 𝒯 _ _ bs Λ w ⟨le, aux_sym_4494⟩ => by
  classical
  obtain ⟨k, aux_sym_5270, aux_sym_4002⟩ := bs.full
  have K := (nu D).2 (D.aux_sym_5807 M) fun _ v => aux_mem_lem_1826 lv (aux_decl_416 lv v)
  have := Fintype.ofFinite (D.aux_sym_5807 M ⧸ Λ.subgroupOf (D.aux_sym_5807 M))
  refine ⟨w * Fintype.card (D.aux_sym_5807 M ⧸ Λ.subgroupOf (D.aux_sym_5807 M)), fun ι _ u h => ?_⟩
  let sl := fun i (γ : D.aux_sym_5807 M) => AuxNs383.aux_sym_4958.aux_sym_4826 (fun γ : D.aux_sym_5807 M => aux_sym_47 γ.1) (fun γ => D.aux_sym_9256 (aux_sym_364 D γ.1)) w (u i) γ
  have s1 : ∀ i γ δ, ∀ y ∈ D.X, sl i γ (aux_sym_47 δ.1 y) = D.aux_sym_9256 (aux_sym_364 D δ.1) y ^ w * sl i (γ * δ) y := fun i γ δ y v => by
    simp only [sl, AuxNs383.aux_sym_4958.aux_sym_4826]
    rw [(K.mul γ δ y v).1, (K.mul γ δ y v).2, mul_pow, ← mul_div_assoc, mul_comm (D.aux_sym_9256 _ y ^ _),
      mul_div_mul_right _ _ (pow_ne_zero _ (K.aux_sym_9316 δ v))]
  have s0 : ∀ i (s : D.aux_sym_5807 M), s.1 ∈ Λ → ∀ y ∈ D.X, sl i s y = u i y := fun i s t y v =>
    (div_eq_iff (pow_ne_zero _ (K.aux_sym_9316 s v))).2 (((h i).2 s.1 t y v).trans (mul_comm _ _))
  have s2 : ∀ i (γ : D.aux_sym_5807 M), ∀ y ∈ D.X, sl i (γ : _ ⧸ Λ.subgroupOf (D.aux_sym_5807 M)).out⁻¹ y = sl i γ⁻¹ y := fun i γ y v => by
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.aux_sym_5807 M)) γ
    refine mul_left_cancel₀ (pow_ne_zero w (K.aux_sym_9316 γ⁻¹ v)) ?_
    rw [e, _root_.mul_inv_rev, ← s1 _ _ _ y v, s0 _ _ (Λ.inv_mem s.2) _ (K.mem _ y v), ← s0 _ 1 Λ.one_mem _ (K.mem _ y v),
      s1 _ _ _ y v, one_mul]
  have aux_sym_7098 : ∀ i γ, sl i γ ∈ aux_sym_5355 D := fun i γ => by
    obtain ⟨C, n, n0, hC⟩ := K.dec
    have := mul_mem (aux_mem_lem_359 ho (aux_decl_416 lv γ.2) (h i).1) (pow_mem (aux_mem_lem_2278 (k := 1) nu (aux_lem_14905 ((ho D).1 _) fun y v => K.aux_sym_9316 γ v)
      (aux_iff_lem_1129.2 ⟨max 1 C, fun y v => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem γ y v)
        rw [pow_one, ← K.aux_sym_3790 γ y v, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.aux_sym_9316 γ v))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem γ y v)))⟩)) w)
    rwa [inv_pow] at this
  let R : MvPolynomial ι (aux_sym_5355 D) := ∏ q : _ ⧸ Λ.subgroupOf (D.aux_sym_5807 M), (∑ i, X i * C ⟨_, aux_sym_7098 i q.out⁻¹⟩) ^ k
  let ev := fun y => (Pi.evalRingHom (fun _ => ℂ) y).comp (aux_sym_5355 D).subtype
  have r : ∀ y, map (ev y) R = ∏ q : _ ⧸ Λ.subgroupOf (D.aux_sym_5807 M), (∑ i, X i * C (sl i q.out⁻¹ y)) ^ k := fun y => by
    simp only [R, map_prod, map_pow, map_sum, map_mul, map_X, map_C]; rfl
  choose Q aux_sym_1323 aux_sym_1492 using fun m => (aux_sym_4002 (w * Fintype.card (D.aux_sym_5807 M ⧸ Λ.subgroupOf (D.aux_sym_5807 M))) (R.coeff m).1).1 ⟨(R.coeff m).2, fun δ t y v => by
    refine (coeff_map (ev _) R m).symm.trans (Eq.trans (congrArg (fun p : MvPolynomial ι ℂ => p.coeff m) ?_) ((coeff_C_mul ..).trans (congrArg _ (coeff_map (ev y) R m))))
    rw [r, r, mul_left_comm, pow_mul, pow_mul, map_pow, map_pow, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Fintype.prod_equiv (MulAction.toPerm (⟨δ, t⟩⁻¹ : D.aux_sym_5807 M)) _ _ fun q => ?_
    rw [← mul_pow, Finset.mul_sum, MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out]
    refine congrArg (· ^ k) (Finset.sum_congr rfl fun i _ => ?_)
    rw [s2 _ _ y v, smul_eq_mul, _root_.mul_inv_rev, inv_inv, s1 _ _ ⟨δ, t⟩ y v, map_mul, mul_left_comm]
    rfl⟩
  have c : ∀ m, (∑ m ∈ R.support, monomial m (Q m)).coeff m = if m ∈ R.support then Q m else 0 := fun m => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine ⟨∑ m ∈ R.support, monomial m (Q m), fun m => ?_, fun a y v => ?_⟩
  · rw [c]; split_ifs; exacts [aux_sym_1323 m, isHomogeneous_zero ..]
  rw [show map (eval (θ y)) _ = map (ev y) R from MvPolynomial.ext _ _ fun m => by
    rw [coeff_map, coeff_map, c]
    split_ifs with o
    exacts [(aux_sym_1492 m y v).symm, by rw [notMem_support_iff.1 o, map_zero, map_zero]], r]
  simp only [map_prod, map_pow, map_sum, map_mul, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff aux_sym_5270.ne']
  have z : ∀ γ : D.aux_sym_5807 M, ∑ i, a i * sl i γ y = 0 ↔ ∑ i, a i * u i (aux_sym_47 γ.1 y) = 0 := fun γ => by
    simp only [sl, AuxNs383.aux_sym_4958.aux_sym_4826, ← mul_div_assoc, ← Finset.sum_div, div_eq_zero_iff, pow_ne_zero w (K.aux_sym_9316 γ v), or_false]
  exact ⟨fun ⟨q, e⟩ => ⟨_, q.out⁻¹.2, (z _).1 e⟩, fun ⟨γ, t, e⟩ => ⟨(⟨γ, t⟩⁻¹ : D.aux_sym_5807 M), by
    simp only [s2 _ _ y v, inv_inv]; exact (z ⟨γ, t⟩).2 e⟩⟩

end aux_sym_6671.AuxNs165.AuxNs3579
