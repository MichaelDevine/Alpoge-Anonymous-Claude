import Proofs.Polynomial.PolyMatrixSubmoduleEq8

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_10729
open Matrix aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.LT.A.K aux_sym_6671.aux_sym_2639.R aux_sym_6671.aux_sym_6929 Polynomial
open Algebra (adjoin)
open aux_sym_10278 (aux_sym_9701)
open aux_sym_2639.AuxNs3977 (aux_sym_207)
variable {D : AuxStruct54} {x : aux_sym_3583 D.n ℝ} {η : aux_sym_5046 D.n ℚ} {V : aux_sym_5898 D.n}

theorem complex_eq_lem_382 {n : ℕ} (N : ℕ) (A : aux_sym_5046 n ℚ) : aux_sym_9701 ((N : ℚ) • A) = (N : ℂ) • aux_sym_9701 A := Matrix.ext fun _ _ => by simp [aux_sym_9701]
theorem aux_sym_3447 (hx : x ∈ D.X) (h : aux_sym_10576 D.L η) (c : Commute (aux_sym_4062 η) (ad D.L ℝ x)) (u : η.det ≠ 0) : aux_sym_235 (aux_sym_9701 η) ∧ ∀ N : ℕ,
    IsIntegral ℤ ((N : ℚ) • η) → ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ D.n ∧ aeval ((N : ℚ) • η) f = 0 ∧
      (f.map (algebraMap ℤ ℂ)).Separable ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ N := by
  obtain ⟨d, s⟩ : aux_sym_235 (aux_sym_9701 η) ∧ ∀ μ ∈ spectrum ℂ (aux_sym_9701 η), ‖μ‖ = 1 := aux_sym_2639.AuxNs3977.complex_eq_lem_86 η ▸ aux_sym_369 (aux_lem_13689 (aux_sym_10142 hx)) (by
    have := congrArg aux_sym_4062 (h.aux_sym_9261 (mul_nonsing_inv η u.isUnit))
    rw [aux_eq_lem_15563, aux_eq_lem_15563, show aux_sym_4062 (aux_sym_9261 D.L ℚ) = aux_sym_9261 D.L ℝ from Matrix.ext fun _ _ => Rat.cast_intCast _] at this
    rw [aux_sym_9137, mul_neg, neg_mul, mul_assoc, mul_assoc, aux_sym_2332, ← ((Commute.one_right _).add_right ((c.pow_right 2).smul_right (2 : ℝ))).eq,
      ← mul_assoc, ← mul_assoc]
    exact congrArg (fun M => -(M * _)) this)
  refine ⟨d, fun N i => ((poly_alg_hom_eq_zero_lem_8 (complex_eq_lem_382 N η ▸ d.aux_decl_157 (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _))).2 i).imp
    fun f a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, fun z t => ?_⟩⟩
  obtain ⟨w, aux_sym_6643, p, χ, q⟩ := complex_ne_zero_lem_88 ((Commute.refl (aux_sym_9701 η)).smul_left (N : ℂ)) (complex_eq_lem_382 N η ▸ a.2.2.2.2 z t)
  rw [smul_mulVec, q, smul_smul] at p
  rw [← smul_left_injective ℂ aux_sym_6643 p, norm_mul, s χ (aux_iff_lem_723.2 ⟨w, aux_sym_6643, q⟩), mul_one, Complex.norm_natCast]

theorem aux_sym_3817 (aux_sym_6077 : submoduleComplexFinsetDef_5) : complexDef_482 := by
  classical
  intro D
  obtain ⟨-, E, e1, e2, aux_sym_7858, aux_sym_755⟩ := aux_sym_6077 D
  choose y aux_sym_3129 hy using fun p : E × Fin D.n × Fin D.n =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 ((aux_sym_755 _ p.1.2).1 p.2.1 p.2.2)).exists_integral_multiple
  obtain ⟨c, hc⟩ := aux_sym_207.le (f := fun T => (∏ p, y p).natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n))
    (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply aux_sym_207.add | apply aux_sym_207.mul | apply aux_sym_207.pow)
  replace hc : ∀ T, (∏ p, y p).natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n) ≤ (T + 2) ^ c := fun T => by
    exact_mod_cast hc T T (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)
  refine ⟨c, fun x hx η N N' q h k cm ⟨p, u, A, _, a, _⟩ p' i => ?_⟩
  obtain ⟨dg, z⟩ := aux_sym_3447 hx h k u
  obtain ⟨f, f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991⟩ := z N' i
  obtain ⟨d, d0, d1, d2⟩ := aux_sym_6495 f1 f2 aux_sym_9157 aux_sym_3991
  refine ⟨(poly_alg_hom_eq_zero_lem_8 dg).1, (∏ p, y p).natAbs * (N ^ D.n * d), mul_pos (Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => aux_sym_3129 p))
    (mul_pos (pow_pos (Nat.pos_of_mul_pos_right p) _) d0), le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left
      le_self_add _) (d1.trans (by have := Nat.le_add_left N' N; gcongr)))) (hc (N + N')), fun v o π m id a' b' => ?_⟩
  rw [← mul_one π, ← e2, Finset.mul_sum, Finset.smul_sum, Matrix.sum_apply]
  refine aux_le_lem_93 _ zero_le_one fun ε r => ?_
  obtain ⟨ψ, g⟩ : ∃ ψ : ℂ → ℂ, ∀ μ w, aux_sym_9701 η *ᵥ w = μ • w → π *ᵥ ε *ᵥ w = ψ μ • ε *ᵥ w := by
    clear id
    induction m using Algebra.adjoin_induction with
    | mem X m =>
      obtain rfl | m := m
      · exact ⟨fun μ => μ, fun μ w t => by
          rw [aux_sym_7829 (show Commute (aux_sym_9701 η) ε from (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft ℂ (aux_sym_9701 η))
            (LinearMap.mulRight ℂ (aux_sym_9701 η)))).2 (Set.image_subset_iff.2 fun ω k => (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans
              ((congrArg aux_sym_9701 (cm ω k)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))) (aux_sym_7858.le (Submodule.subset_span r))), t, mulVec_smul]⟩
      · obtain ⟨s, t : _ = X * ε⟩ := Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap
          (LinearMap.mulRight ℂ ε))).2 (fun ε' r' => show ε' * ε ∈ Submodule.span ℂ {ε} by
            obtain rfl | k := eq_or_ne ε' ε
            · exact ((e1 _).1 r).1.symm ▸ Submodule.mem_span_singleton_self _
            · exact ((aux_sym_755 _ r').2 ε r k).symm ▸ zero_mem _) (aux_sym_7858.ge (Submodule.subset_span m)))
        exact ⟨fun _ => s, fun μ w _ => by rw [mulVec_mulVec, ← t, smul_mulVec]⟩
    | algebraMap s => exact ⟨fun _ => s, fun μ w _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨ψ + χ, fun μ w t => by
        rw [add_mulVec, a μ w t, b μ w t, Pi.add_apply, add_smul]⟩
    | mul X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨χ * ψ, fun μ w t => by
        rw [← mulVec_mulVec, b μ w t, mulVec_smul, a μ w t, Pi.mul_apply, mul_smul]⟩
  obtain ⟨M, -, l⟩ := aux_lem_24774 ((N' : ℂ) • aux_sym_9701 η) fun μ => (if ψ (μ / N') = 1 then 1 else 0 : ℤ)
  rw [show π * ε = ε * M from dg.ext fun μ w t => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, l (N' * μ) w (by rw [smul_mulVec, t, smul_smul]), mulVec_smul]
    simp only [mul_div_cancel_left₀ μ (Nat.cast_ne_zero.2 p'.ne')]
    split_ifs with s
    · rw [g μ w t, s, Int.cast_one]
    · rw [Int.cast_zero, zero_smul]
      refine (smul_eq_zero.1 (?_ : (ψ μ - 1) • π *ᵥ ε *ᵥ w = 0)).resolve_left (sub_ne_zero.2 s)
      rw [sub_smul, one_smul, ← mulVec_smul, ← g μ w t, mulVec_mulVec _ π π, id, sub_self], Nat.cast_mul, ← smul_mul_smul_comm,
    Nat.cast_mul, Nat.cast_pow]
  refine aux_decl_389 (fun i j => ?_) (complex_of_poly_ideal_lem (dg.aux_decl_157 (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _)) f1 f2 aux_sym_9157 (by
    rw [← complex_eq_lem_382]
    exact (aeval_algHom_apply (Rat.castHom ℂ).mapMatrix.toIntAlgHom ((N' : ℚ) • η) f).trans
      ((congrArg _ aux_sym_2616).trans (map_zero _))) d2 (fun i j => ?_) l) a' b'
  · obtain ⟨t, s⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem y (Finset.mem_univ (⟨ε, r⟩, i, j)))
    rw [Matrix.smul_apply, ← Int.cast_natCast, s, Int.cast_smul_eq_zsmul, mul_comm, mul_smul]
    exact aux_sym_3266 ((hy (⟨ε, r⟩, i, j)).zsmul t)
  · have e : (q : ℂ) * ((N : ℂ) • (N' : ℂ) • aux_sym_9701 η) i j = ((N' * A i j : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ a i j)
      simp only [aux_sym_7836.aux_sym_3395, map_apply, Matrix.smul_apply, smul_eq_mul, aux_sym_9701] at this ⊢
      push_cast at this ⊢
      linear_combination -(N' : ℂ) * this
    have := aux_sym_2279 (v := v) (N' * A i j)
    rwa [← e, map_mul, o, one_mul] at this

end aux_sym_6671.aux_sym_3065.aux_sym_10729
