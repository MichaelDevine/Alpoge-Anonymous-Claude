import Proofs.Matrix.MatrixDetRingHom46
import Proofs.Padic.PadicPolyMatrixEq10
import Proofs.Polynomial.PolyRingHomComplex2
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.MvPolynomial.MvpolySubmoduleComplexLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718.AuxStruct4
open aux_sym_4729 aux_sym_4729.AuxNs924 aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.B Polynomial IsLocalRing

theorem ring_hom_prime_le_lem_2 (R : ℕ) (a : ℂ) (b : aux_sym_6058 R) (h : aux_sym_1701 R a) : ∃ c ≤ A 9 R, ∀ (p : ℕ) [Fact p.Prime] (e : Loc p)
    (ι : ℚ_[p] →+* ℂ), c < p → (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V := by
  have t : 2 ≤ R := le_trans (by norm_num) b
  have r' : ∀ j, 2 ≤ aux_sym_9569^[j] R := fun j => t.trans (aux_sym_2349 j R)
  have it : ∀ m k, aux_sym_9569^[m] (aux_sym_9569^[k] R) = aux_sym_9569^[m + k] R := fun m k => (Function.iterate_add_apply _ _ _ _).symm
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = R.factorial := ⟨_, rfl⟩
  have d0 : d ≠ 0 := by rw [hd]; exact_mod_cast (Nat.factorial_pos R).ne'
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d • a := ⟨_, rfl⟩
  have h_step_23773 : θ = (R.factorial : ℂ) * a := by rw [hθ, zsmul_eq_mul, hd, Int.cast_natCast]
  have i : IsIntegral ℤ θ := h_step_23773 ▸ (aux_sym_4729.K.AuxNs6209.aux_sym_1298 R a h).2.2.2.2.1
  have h1 : aux_sym_1701 (aux_sym_9569^[5] R) θ := by
    have := aux_lem_24486 (aux_lem_17504 (K := ℂ) (c := (R.factorial : ℤ)) (R := aux_sym_9569^[1] R) (by simpa using aux_lem_14268 R)
      (one_le_two.trans (r' 1))) (aux_sym_4729.AuxNs924.aux_sym_8505 h (aux_sym_2349 1 R)) (r' 1)
    rw [it, Int.cast_natCast, ← h_step_23773] at this
    exact this
  have f1 : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  have bi : ∀ (V : ValuationSubring ℂ) (p : ℕ), p.Prime → aux_sym_9569^[13] R < p → V.valuation (p : ℂ) < 1 →
      (aeval θ (derivative (minpoly ℤ θ)))⁻¹ ∈ V := by
    intro V p hp c aux_sym_6589
    classical
    have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative m ((mem_roots m.ne_zero).2
      ((eval_map_algebraMap _ _).trans (minpoly.aeval ℤ θ))), ← Multiset.prod_map_inv]
    refine multiset_prod_mem _ fun x u => ?_
    obtain ⟨t', v', rfl⟩ := Multiset.mem_map.1 u
    have h2 : aux_sym_1701 (aux_sym_9569^[5] R) t' := h1.imp fun P q => ⟨q.1, q.2.1, q.2.2.1, aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.isIntegrallyClosed_dvd i q.2.2.2)
      ((eval_map_algebraMap _ _).symm.trans ((mem_roots m.ne_zero).1 (Multiset.mem_of_mem_erase v')))⟩
    have h3 := aux_lem_16060 (aux_sym_4729.AuxNs924.aux_sym_8505 h1 (aux_sym_2349 4 _)) (aux_lem_24486 (aux_lem_17504 (K := ℂ) (c := -1) (by simpa using one_le_two.trans (r' 5))
      (one_le_two.trans (r' 5))) h2 (r' 5)) ((r' 5).trans (aux_sym_2349 4 _))
    rw [it, it, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h3
    exact (aux_sym_4729.K.AuxNs6209.aux_sym_1298 _ _ (aux_sym_4729.K.AuxNs6209.aux_lem_4805 h3)).2.2.2.2.2.1 p hp c V aux_sym_6589
  refine ⟨aux_sym_9569^[13] R, (aux_le_lem_5047 b).trans (aux_lem_29977 (by norm_num) R), fun p _ e ι l n s => ?_⟩
  have hp : p.Prime := Fact.out
  have fl : R.factorial < p := ((aux_lem_14268 R).trans (aux_sym_2349 12 (aux_sym_9569 R))).trans_lt l
  have dl : d.natAbs < p := by rw [hd, Int.natAbs_natCast]; exact fl
  have aux_sym_2167 : e.w.V.valuation (p : ℂ) < 1 := (aux_lem_2012 e (p : ℂ)).1 (by rw [← map_natCast ι p, n]; exact Padic.norm_p_lt_one)
  have bV := bi e.w.V p hp l aux_sym_2167
  clear bi
  have aux_sym_1305 := minpoly.aeval ℤ θ
  generalize minpoly ℤ θ = f at aux_sym_1305 f1 bV
  have aux_sym_1850 : ∀ x : ℂ, IsIntegral ℤ x → ∃ y : e.w.V, (y : ℂ) = x := fun x h => IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := e.w.V))
  obtain ⟨θ, rfl⟩ := aux_sym_1850 θ i
  let j : ℤ_[p] →+* e.w.V := (ι.comp PadicInt.Coe.ringHom).codRestrict _ fun z => (e.aux_sym_3482 _).2 ((n _).trans_le z.2)
  have r : ∀ z, residue _ (j z) = 0 ↔ ‖z‖ < 1 := fun z => by
    rw [residue_eq_zero_iff, e.w.V.valuation_lt_one_iff, ← aux_lem_2012]; exact iff_of_eq (congrArg (· < 1) (n z))
  have ev : ∀ g : ℤ[X], ((aeval θ g : e.w.V) : ℂ) = aeval (θ : ℂ) g := fun g => (aeval_algHom_apply e.w.V.subtype.toIntAlgHom θ g).symm
  have aux_sym_6713 : aeval θ f = 0 := Subtype.ext ((ev f).trans aux_sym_1305)
  have g1 : IsUnit (aeval θ (derivative f)) :=
    IsUnit.of_mul_eq_one ⟨_, bV⟩ (Subtype.ext (by rw [MulMemClass.coe_mul, ev, OneMemClass.coe_one]; exact mul_inv_cancel₀ f1))
  haveI : CharP (ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast ((residue _).comp j)]; exact (r p).2 Padic.norm_p_lt_one)
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (show residue _ θ ^ p = _ by
    obtain ⟨_, t⟩ := aux_eq_lem_10707 e θ 1
    rw [pow_one p] at t
    exact t.symm.trans (congrArg _ (Subtype.ext (show e.v.σ _ = _ by rw [hθ, map_zsmul, s])))))
  have k : ∀ g : ℤ[X], residue _ (j (aeval (m : ℤ_[p]) g)) = residue _ (aeval θ g) := fun g =>
    (aeval_algHom_apply ((residue _).comp j).toIntAlgHom _ g).symm.trans ((congrArg (aeval · g) ((map_intCast _ m).trans hm)).trans
      (aeval_algHom_apply (residue _).toIntAlgHom θ g))
  have u : ‖aeval (m : ℤ_[p]) (derivative f)‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt fun c =>
    (g1.map (residue _)).ne_zero ((k _).symm.trans ((r _).2 c))
  obtain ⟨z, aux_sym_7014, aux_sym_619, -⟩ := hensels_lemma (F := f) (a := (m : ℤ_[p])) (by
    rw [u, one_pow]; exact (r _).1 (by rw [k, aux_sym_6713, map_zero]))
  obtain rfl : θ = j z := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f.map (algebraMap ℤ _)) ((eval_map_algebraMap _ _).trans aux_sym_6713)
    ((eval_map_algebraMap _ _).trans ((aeval_algHom_apply j.toIntAlgHom z f).trans (by rw [aux_sym_7014, map_zero]))) (fun c =>
      (c.map (residue _)).ne_zero (by
        have := (r _).2 (aux_sym_619.trans_eq u)
        rw [map_sub, map_sub, map_intCast, map_intCast, hm, sub_eq_zero] at this
        rw [map_sub, this, sub_self])) (by rwa [derivative_map, eval_map_algebraMap])
  have x : ι (z / d) = a := by
    rw [map_div₀, map_intCast, div_eq_iff (Int.cast_ne_zero.2 d0), mul_comm, ← zsmul_eq_mul]; exact hθ
  exact ⟨_, x, (e.aux_sym_3482 _).2 (by rw [← x, n, norm_div, norm_eq_lem_97 d0 dl, div_one]; exact z.2)⟩

theorem aux_lem_7560 : auxDef_6351 := fun R a b h => ring_hom_prime_le_lem_2 R a b h

end aux_sym_4729.AuxNs5718.AuxStruct4
