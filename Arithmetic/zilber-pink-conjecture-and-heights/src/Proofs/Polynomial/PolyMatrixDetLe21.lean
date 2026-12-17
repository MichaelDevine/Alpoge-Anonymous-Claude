import Proofs.Complex.DetComplexLe
import Proofs.Polynomial.PolyMatrixDetEq67
import Proofs.Polynomial.PolyMatrixDetEq57
import Proofs.Polynomial.PolyMatrixLinearMapMem
import Proofs.Padic.PadicPolyMatrixNeZero2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_10729
open Matrix aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.LT.A.K aux_sym_6671.aux_sym_2639.R aux_sym_6671.aux_sym_6929 Polynomial
open Algebra (adjoin)
open aux_sym_10278 (aux_sym_9701)
open aux_sym_2639.AuxNs3977 (aux_sym_207)
theorem le_of_det_lem_11 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_6077 : submoduleComplexFinsetDef_5) (D : AuxStruct54) (hn : D.n ≤ aux_sym_6930) (hk : (aux_sym_9261 D.L ℤ).det.natAbs ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 9 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_10694 D c := by
  classical
  obtain ⟨-, E, e1, e2, aux_sym_7858, aux_sym_755⟩ := aux_sym_6077 D
  have hc : ∀ T, (aux_sym_9261 D.L ℤ).det.natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n) ≤ (T + 2) ^ ((aux_sym_9261 D.L ℤ).det.natAbs + (D.n + 2 * D.n * D.n)) := fun T => by
    rw [pow_add, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith) _) _))
  refine ⟨(aux_sym_9261 D.L ℤ).det.natAbs + (D.n + 2 * D.n * D.n), by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun x hx η N N' q h k cm ⟨p, u, A, _, a, _⟩ p' i => ?_⟩
  obtain ⟨dg, z⟩ := aux_sym_3447 hx h k u
  obtain ⟨f, f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991⟩ := z N' i
  obtain ⟨d, d0, d1, d2⟩ := aux_sym_6495 f1 f2 aux_sym_9157 aux_sym_3991
  refine ⟨(poly_alg_hom_eq_zero_lem_8 dg).1, (aux_sym_9261 D.L ℤ).det.natAbs * (N ^ D.n * d), mul_pos (aux_sym_4729.AuxNs4961.det_lt_lem_2 D)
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
  · exact aux_sym_3266 (aux_sym_4729.AuxNs4961.det_lem_12 ((e1 ε).1 r) i j)
  · have e : (q : ℂ) * ((N : ℂ) • (N' : ℂ) • aux_sym_9701 η) i j = ((N' * A i j : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ a i j)
      simp only [aux_sym_7836.aux_sym_3395, map_apply, Matrix.smul_apply, smul_eq_mul, aux_sym_9701] at this ⊢
      push_cast at this ⊢
      linear_combination -(N' : ℂ) * this
    have := aux_sym_2279 (v := v) (N' * A i j)
    rwa [← e, map_mul, o, one_mul] at this
end aux_sym_6671.aux_sym_3065.aux_sym_10729
namespace aux_sym_6671.aux_sym_3065.aux_sym_10729
open Matrix aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.LT.A.K aux_sym_6671.aux_sym_2639.R aux_sym_6671.aux_sym_6929
open Algebra (adjoin commute_of_mem_adjoin_self)
open aux_sym_2639 (aux_sym_6650 aux_sym_251)
theorem aux_lem_24215 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_5655 : F.AuxNs5713) (D : AuxStruct54) (hn : D.n ≤ aux_sym_6930) (hk : (aux_sym_9261 D.L ℤ).det.natAbs ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 9 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_2381 D c := by
  refine ⟨(D.n.factorial * (D.n * (D.n * D.n) + 1) ^ D.n).factorial * (aux_sym_9261 D.L ℤ).det.natAbs, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, mul_pos (Nat.factorial_pos _)
    (Int.natAbs_pos.2 fun z => det_ne_zero_lem_7 (R := ℚ) D.mem ((Int.cast_det (aux_sym_9261 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))),
    fun U y a v d N P aux_sym_1530 aux_sym_1372 aux_sym_5923 id p => ?_⟩
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := aux_lem_5220 aux_sym_5655 D U y a aux_sym_1530 aux_sym_1372 aux_sym_5923
  have σ := aux_lem_3347 aux_sym_1530.1 ((aux_sym_5655 D _ y).2 aux_sym_1530).2.1.ge
  obtain ⟨e, aux_sym_9551 : aux_sym_1158 D.L e _⟩ := proj (M := aux_sym_13 (aux_sym_251 D U)) fun w => σ.aux_sym_3183
  obtain ⟨T, t1, t2⟩ := aux_decl_511 D.mem (aux_lem_7463 aux_sym_5923.2.1)
  obtain ⟨R⟩ := aux_lem_25891 _ D.L ℂ T ⟨_, D.mem⟩ (fun s m => (t1 s m).2) t2
  have k := aux_lem_19481 R σ aux_sym_9551 (fun b h => sup_le_sup inf_le_left aux_lem_12789.le (aux_sym_619 b fun s m => h s ⟨m.1, t2 (aux_iff_lem_794.2 fun t q =>
    Set.mem_of_eq_of_mem (aux_sym_7014 t (t1 t q).1 s m) T.zero_mem)⟩)) fun t m π q => id π (Algebra.adjoin_le
      (Set.singleton_subset_iff.2 (aux_sym_5923.2.2 t m.1 (t1 t m.2).1)) q)
  have q : ∀ a b, aux_decl_12 D.L (aux_sym_5937 _ a) (aux_sym_5937 _ b) = (a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b : ℚ) := fun a b => by simp [aux_sym_5937, aux_sym_9261, mulVec, dotProduct]
  have : P.map (Int.cast : ℤ → ℂ) = (N : ℂ) • e := Matrix.ext fun i j => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single j 1)
    have := σ.aux_sym_3183 (sub_mem (Submodule.smul_mem _ (N : ℂ) (aux_sym_9551.le (aux_sym_5937 _ (aux_sym_7755 (Pi.single j 1))))) (aux_lem_15541 p1))
      ((aux_lem_4604 (S := LinearMap.ker (aux_sym_5781 D.L _))).2 fun x m => show aux_decl_12 D.L _ _ = 0 by
        rw [← aux_sym_9551.aux_sym_208.1 (aux_lem_15541 p1), ← mulVec_smul, ← mulVec_sub, aux_sym_9551.2.1, aux_sym_9551.aux_sym_208.1 (aux_lem_15541 m), Nat.cast_smul_eq_nsmul, ← map_nsmul,
          ← map_sub, q, ← Nat.cast_smul_eq_nsmul ℚ, p2 x m, Rat.cast_zero])
    simpa [aux_sym_5937, aux_sym_7755, mulVec, dotProduct, Pi.single_apply] using congrFun (sub_eq_zero.1 this).symm i
  rw [this, smul_comm]
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_of_le_one_right (v.ν.nonneg _) (k i j))
end aux_sym_6671.aux_sym_3065.aux_sym_10729
namespace aux_sym_6671.aux_sym_3065.AuxNs1277
open Matrix Polynomial aux_sym_6671.L
open aux_sym_7836 (aux_sym_3395 aux_sym_10647)
open aux_sym_10278 (aux_sym_9701)
open aux_sym_6929 (Val aux_sym_8736)
theorem aux_le_lem_8457 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (D : AuxStruct54) (sz : aux_sym_4729.AuxNs4961.aux_sym_1601 D aux_sym_6930) (R : ∃ C ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_1026 D C) : ∃ c ≤ aux_sym_4729.A 12 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_8190 D c := by
  obtain ⟨C, _, R⟩ := R
  obtain ⟨_, hK⟩ := sz
  obtain ⟨K, _, hK⟩ : ∃ K ≤ aux_sym_6930, ∀ i j k, (D.L.c i j k).natAbs ≤ K := ⟨_, le_rfl, hK⟩
  generalize hm : (D.n + 1) * (D.n + 1) = m
  generalize aux_sym_5944 : 2 * (D.n ^ 7 * K * C + 1) = Z
  refine ⟨(Z + 4 * m) * m, by subst hm aux_sym_5944; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun 𝔱 x δ N o ce h aux_sym_9054 fx => ?_⟩
  obtain ⟨d₁, b₁, aux_sym_4684⟩ := den o h aux_sym_9054 fx
  obtain ⟨γ, hγ, r⟩ := R x o.1
  have aux_sym_1524 := ((aux_lem_8125 D 3).1 γ).1 hγ |>.1
  have aux_sym_10648 := (aux_sym_122.aux_sym_79 aux_lem_8125 aux_lem_25332 aux_sym_1524 (aux_lem_4423 o)).1
  obtain ⟨v, pj, bv⟩ := r _ _ aux_sym_10648 (aux_sym_122.aux_lem_17073 aux_sym_1524 aux_sym_4684)
  have aux_sym_1303 : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => aux_iff_lem_1823.1 (ce.ge q) a p
  have gi : ∀ y, aux_sym_5088 γ⁻¹ *ᵥ aux_sym_5088 γ *ᵥ y = y := fun y => by rw [mulVec_mulVec]; exact (congrArg (· *ᵥ y) (aux_eq_lem_10532 γ).2).trans (one_mulVec y)
  have tm : ∀ w, aux_sym_7755 (γ⁻¹.1 *ᵥ v *ᵥ w) ∈ 𝔱 := fun w => by
    obtain ⟨y, p, e⟩ := (pj.2 w).1
    rw [aux_sym_122.aux_eq_lem_11509, ← e]
    exact (congrArg (· ∈ 𝔱) (gi y)).mpr p
  have I : ∀ s : Finset (Fin D.n), ∃ w : aux_sym_3583 D.n ℤ, (∀ i, |((v *ᵥ w) i : ℝ)| ≤ s.card * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ))) ∧ ∀ j ∈ s,
      ad D.L ℚ (aux_sym_7755 (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1)) ∈ Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 (γ⁻¹.1 *ᵥ v *ᵥ w))} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s aux_sym_9867 ih =>
      obtain ⟨w, aux_sym_2567, aux_sym_7481⟩ := ih
      obtain ⟨k, aux_sym_6869, aux_sym_1197⟩ := aux_sym_168 (sub_eq_zero.1 (by rw [← aux_eq_lem_5927, aux_sym_1303 _ (tm w) _ (tm (Pi.single j 1)), aux_eq_zero_lem_1359])) (aux_sym_9323 o ce (tm w))
        (aux_sym_9323 o ce (tm (Pi.single j 1)))
      refine ⟨w + (k : ℤ) • Pi.single j 1, fun i => ?_, ?_⟩
      · rw [mulVec_add, mulVec_smul, Finset.card_insert_of_notMem aux_sym_9867, mulVec_single_one, Pi.add_apply, Int.cast_add, Nat.cast_succ,
          add_one_mul]
        refine (abs_add_le _ _).trans (add_le_add (aux_sym_2567 i) ?_)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast aux_sym_6869) (bv i j) (abs_nonneg _) (by positivity)
      · rw [show aux_sym_7755 (γ⁻¹.1 *ᵥ v *ᵥ (w + (k : ℤ) • Pi.single j 1)) = aux_sym_7755 (γ⁻¹.1 *ᵥ v *ᵥ w) + (k : ℚ) • aux_sym_7755 (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1) by
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]; ext i; simp only [aux_sym_7755, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl,
          aux_sym_5935, aux_sym_8511]
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨aux_sym_1197, fun i p => Algebra.adjoin_singleton_le ?_ (aux_sym_7481 i p)⟩
        exact (add_mem_cancel_right (Subalgebra.smul_mem _ aux_sym_1197 (k : ℚ))).1 (Algebra.self_mem_adjoin_singleton ℚ _)
  obtain ⟨w, aux_sym_2567, aux_sym_7481⟩ := I Finset.univ
  have ta := tm w
  have ga : γ.1 *ᵥ γ⁻¹.1 *ᵥ v *ᵥ w = v *ᵥ w := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  generalize γ⁻¹.1 *ᵥ v *ᵥ w = a at ta ga aux_sym_7481
  have al : ∀ b ∈ 𝔱, ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 a)} := fun b p => gi b ▸ aux_sym_2902.aux_sym_463.aux_sym_5684 pj aux_sym_10648
    (W := (Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 a)}).toSubmodule.comap (aux_sym_5248 D.L ℚ ∘ₗ (aux_sym_5088 γ⁻¹).mulVecLin))
    (fun j => by have := aux_sym_7481 j (Finset.mem_univ j); rwa [aux_sym_122.aux_eq_lem_11509] at this) ⟨b, p, rfl⟩
  have zc : algHomDef_177 (ad D.L ℤ a) = ad D.L ℚ (aux_sym_7755 a) := by
    ext i j; change ((ad D.L ℤ a i j : ℤ) : ℚ) = _; simp [ad, aux_sym_7755, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨g, G, e⟩ := aeval_eq_zero_of_complex_norm_lem (R := D.n ^ 7 * K * (C * d₁ ^ 2) + 1) (zc ▸ (Matrix.isIntegral _).map algHomDef_177) (aux_sym_9323 o ce ta) fun z u ne e => by
    rw [show aux_sym_9701 (ad D.L ℚ (aux_sym_7755 a)) = ad D.L ℂ fun i => a i by ext i j; simp [aux_sym_9701, ad, aux_sym_7755, Matrix.sum_apply]] at e
    have e' : aux_sym_7426 ℂ γ *ᵥ _ = aux_sym_7426 ℂ γ *ᵥ _ := congrArg (aux_sym_7426 ℂ γ *ᵥ ·) e
    rw [mulVec_mulVec, aux_eq_lem_13218 aux_sym_1524, ← mulVec_mulVec, mulVec_smul, show aux_sym_7426 ℂ γ *ᵥ (fun i => (a i : ℂ)) = fun i => ((v *ᵥ w) i : ℂ) by
      rw [← ga]; ext i; simp [mulVec, dotProduct]] at e'
    refine (aux_le_lem_6607 (Y := D.n * (D.n * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ)) * K)) (by positivity) (fun i j => ?_) (fun z => ne ?_) e').trans ?_
    · rw [ad, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (D.n * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ)) * K : ℝ) fun k _ => ?_).trans_eq
        (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.norm_intCast, Complex.norm_intCast]
      refine mul_le_mul (by simpa using aux_sym_2567 k) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hK k i j
    · rw [← one_mulVec u, ← (aux_eq_lem_10532 γ).2, ← mulVec_mulVec, z, mulVec_zero]
    · push_cast; linarith
  obtain ⟨k, F, s, e'⟩ := G.aux_sym_196 0 (by rw [Int.cast_zero, norm_zero]; positivity)
  obtain ⟨d, d0, d1, u, u', e1⟩ := F.aux_sym_8326 (Nat.succ_pos _)
  have B : 2 * (D.n ^ 7 * K * (C * d₁ ^ 2) + 1) ≤ (N + 2) ^ (Z + 4 * m) := by
    have a1 : d₁ ^ 2 ≤ (N + 2) ^ (4 * m) := (Nat.pow_le_pow_left (b₁.trans (Nat.pow_le_pow_left
      (show 2 * N ≤ (N + 2) ^ 2 by nlinarith) _)) 2).trans_eq (by rw [hm, ← pow_mul, ← pow_mul]; congr 1; omega)
    have a2 : Z ≤ (N + 2) ^ Z := (Nat.lt_pow_self (by omega)).le
    have a3 := Nat.mul_le_mul_left (D.n ^ 7 * K) (Nat.mul_le_mul_right (d₁ ^ 2) (le_refl C))
    have aux_sym_6438 := Nat.pow_pos (n := 2) aux_sym_4684.1
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul a2 a1)
    rw [← aux_sym_5944]; nlinarith
  refine ⟨a, _, d, fun b => ⟨⟨aux_sym_1303 _ ta b, fun z => ce.le (aux_iff_lem_1823.2 fun y p => ?_)⟩, al b⟩, ⟨F.aux_sym_1403, F.dg, by simp, ?_, fun z p => ?_⟩,
    d0, d1.trans ?_, Ideal.mem_span_pair.2 ⟨u, u', e1⟩⟩
  · obtain ⟨q, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ _).le (al y p)
    have e : aeval (ad D.L ℚ (aux_sym_7755 a)) q = ad D.L ℚ y := e
    have a1 := ev ((aux_sym_1303 _ ta y p).trans (zero_smul ℚ y).symm) q
    have a2 := ev (z.trans (zero_smul ℚ b).symm) q
    rw [e] at a1 a2
    obtain h0 | rfl := smul_eq_zero.1 (a1.symm.trans (aux_sym_6513 y))
    · rw [a2, h0, zero_smul]
    · rw [aux_eq_zero_lem_1359, zero_mulVec]
  · refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ((aeval_algHom_apply algHomDef_177 _ _).symm.trans (Eq.trans ?_ (map_zero algHomDef_177).symm))
    rw [zc, e', map_mul, e, zero_mul]
  · refine (F.aux_sym_638 z (aeval_eq_zero_of_mem_rootSet p)).trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ two_pos).trans (B.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by rw [← hm]; positivity))))))
  · rw [hm, pow_mul]; exact Nat.pow_le_pow_left B m
end aux_sym_6671.aux_sym_3065.AuxNs1277
namespace aux_sym_6671.aux_sym_3065
open Matrix
open Polynomial aux_sym_2639.AuxNs3977 aux_sym_6671.L
open aux_sym_7836 (aux_sym_3395 aux_sym_10647)
theorem aux_le_lem_5032 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (D : AuxStruct54) (hn : D.n ≤ aux_sym_6930) (h_step_25378 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_10054 (1 + D.n + D.n) c) : ∃ c ≤ aux_sym_4729.A 12 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_6844 D c := by
  obtain ⟨c, _, h_step_25378⟩ := h_step_25378
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, aux_sym_5187⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨c + e1 + e2 * D.n, by subst aux_sym_5187 he1; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun 𝔱 x B a f d aux_sym_1012 hT => ?_⟩
  set ι := Int.castRingHom ℂ
  set h_step_47922 := ad D.L ℤ a
  set aux_sym_8442 := h_step_47922.map ι
  have aux_sym_1323 : ad D.L ℚ (aux_sym_7755 a) = aux_sym_3395 h_step_47922 := (aux_sym_2962.AuxNs5446.aux_eq_lem_10227 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (aux_sym_7755 a)).map (Rat.cast : ℚ → ℂ) = aux_sym_8442 := aux_sym_1323 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := aux_sym_1012.1
  have H : aux_sym_2902.aux_sym_8701 D x (aux_sym_7755 a) := by
    show ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 a) = 0) ?_ ?_ ?_ ?_ aux_sym_1012.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [aux_eq_lem_10312, aux_eq_lem_11692, eq_of_matrix_lem_481, show ad D.L ℚ (aux_sym_7755 a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [aux_sym_8218]
    · rw [aux_eq_zero_lem_1359, zero_mulVec]
    · intro y z _ _ hy hz; rw [aux_sym_5935, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [aux_sym_8511, smul_mulVec, hy, smul_zero]
  have aux_sym_7337 := @ex D x hx (aux_sym_7755 a) H aux_sym_8442 hA
  have ex' : ∀ aux_sym_1090 M2 : aux_sym_5046 D.n ℂ, (∀ μ ∈ aux_sym_5458 aux_sym_8442, ∀ v, aux_sym_8442 *ᵥ v = μ • v → aux_sym_1090 *ᵥ v = M2 *ᵥ v) → aux_sym_1090 = M2 :=
    fun aux_sym_1090 M2 hh => aux_sym_7337 fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, aux_sym_7098⟩ := aux_sym_251 h_step_47922
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → aux_sym_8442 *ᵥ v = μ • v → ‖μ‖ ≤ B := fun μ v z e => by
    have t := aux_lem_13016 e (f.map ι)
    rw [← of_ring_hom_lem_48, hT.aux_sym_5331.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.aux_sym_5331.2.2.2.2 μ (mem_rootSet.2 ⟨hT.aux_sym_5331.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have h_step_43592 : ∀ μ ∈ aux_sym_5458 aux_sym_8442, ‖μ‖ ≤ B := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨P, q, m, z₀, u⟩ := h_step_25378 (aux_sym_5458 aux_sym_8442) B s1 s2 fun μ hμ => ⟨(aux_sym_7098 μ hμ).1, h_step_43592 μ hμ, (aux_sym_7098 μ hμ).2⟩
  obtain ⟨h_step_28935, hPc, hqs, hm0, hz₀, aux_sym_2439, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ aux_sym_5458 aux_sym_8442, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [complex_eval_of_poly_lem, Int.cast_natCast, ← u.zero (.inl rfl), sub_eq_zero]
    exact ⟨fun t => u.inj hμ (.inl rfl) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, h_step_22640, h_step_24407, h_step_32240, h_step_46986⟩ := complex_norm_ne_zero_of_poly_lem_3 h_step_47922 (aux_sym_5458 aux_sym_8442) s1 ex' _ hy0
  obtain ⟨C1, h_step_19797⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := h_step_19797 ▸ eval_le_of_poly_coeff_lem hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => h_step_19797 ▸ eval_le_of_poly_coeff_lem (hPc k).1 (hPc k).2 hz₀
  have h_step_33282 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans h_step_28935) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨aux_sym_5701, h_step_36785⟩ : ∃ aux_sym_5701 : ℕ, aux_sym_5701 = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have h_step_15403 : 0 < C1 := by rw [h_step_19797]; positivity
  have h_step_18076 : 0 < aux_sym_5701 := by rw [h_step_36785]; positivity
  have h_step_54782 : ρ.natAbs ≤ aux_sym_5701 ^ D.n := by
    have t := h_step_46986 aux_sym_5701 (by exact_mod_cast h_step_18076) fun μ hμ => (complex_norm_le_of_poly_lem h_step_33282 hyc (h_step_43592 μ hμ)).trans_eq (by rw [h_step_36785]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (aux_sym_5701 : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero aux_sym_2439 hqz) h_step_22640), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have aux_sym_6691 : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have aux_sym_9197 : C1 ≤ (B + 2) ^ e1 := by
      rw [h_step_19797, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (aux_le_lem_2846 _ _) le_rfl) (Nat.pow_le_pow_left (aux_le_lem_2846 _ _) _)
    have h_step_14542 : aux_sym_5701 ≤ (B + 2) ^ e2 := by
      calc aux_sym_5701 = (c + 1) * (2 * C1) * (B + 1) ^ c := h_step_36785
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (aux_le_lem_2846 _ _) (Nat.mul_le_mul (by rw [pow_one]; exact aux_sym_6691) aux_sym_9197)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [aux_sym_5187, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans aux_sym_9197)) (h_step_54782.trans (Nat.pow_le_pow_left h_step_14542 _))
      _ = _ := by rw [pow_add, pow_add, pow_mul]
  · intro l _ N hl hN h_step_13391
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have h_step_55770 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have h_step_20305 : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have h_step_30785 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have h_step_18021 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 h_step_13391)
    have fN : (N : ZMod l) ≠ 0 := fun h => h_step_18021 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have h_step_14006 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ h_step_20305
    have h_step_10853 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => h_step_14006 (by rw [h, map_zero])
    obtain ⟨aux_sym_2730, h_step_3248⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have h_step_22354 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * aux_sym_2730) := by linear_combination h_step_3248
    have hu0 : (1 + N * w * aux_sym_2730 : ℤ) ≠ 0 := fun h => h_step_10853 (by rw [h_step_22354, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aeval_eval_eq_of_poly_lem]; exact Int.cast_ne_zero.2 h_step_10853
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have aux_sym_5270 : aeval (0 : ℂ) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(aux_sym_9077 P q _ 0).1, u.zero (.inl rfl), ← (aux_sym_9077 P q _ 0).2, inv_mul_cancel₀ n']
    obtain ⟨Is, inv, fix⟩ := aux_sym_369 hx H hA aux_sym_5270 fun μ m ν m' aux_sym_7560 => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' aux_sym_7560)
      rw [eval_mul, eval_mul, ← (aux_sym_9077 P q _ 0).2] at this
      rw [(aux_sym_9077 P q _ _).1, (aux_sym_9077 P q _ _).1, (aux_sym_9077 P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    set s := aeval (ad D.L ℚ (aux_sym_7755 a)) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have aux_sym_5952 : ∀ (A' : aux_sym_5046 D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, aux_sym_8442 *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ aux_sym_5458 aux_sym_8442, -μ ∈ aux_sym_5458 aux_sym_8442 → sg μ ∈ aux_sym_5458 aux_sym_8442) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg h_step_44587 h_step_21217 i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (aux_sym_7337 (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : aux_sym_5046 D.n ℤ)).map ι) fun μ m m' v k => (aux_sym_5930 P 0 (h_step_44587 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.aux_sym_3864 _ (h_step_21217 μ m m')).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have aux_sym_10825 := aux_sym_5952 h_step_47922 id (fun μ v k => k) fun μ m _ => m
    have G2 := aux_sym_5952 (-h_step_47922) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, h_step_6656⟩ := aeval_eval_exists_of_poly_lem _ _ aux_sym_10825 N w q _ h_step_22354 hu0 aux_sym_2439
    obtain ⟨H2, h_step_43708⟩ := aeval_eval_exists_of_poly_lem _ _ G2 N w q _ h_step_22354 hu0 aux_sym_2439
    have hs : s = ((1 + N * w * aux_sym_2730 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • aux_sym_3395 H1) := by
      rw [← h_step_6656, ← aeval_eval_eq_of_poly_lem, ← aux_sym_7609, ← aux_sym_1323]
    have hs' : aeval (-ad D.L ℚ (aux_sym_7755 a)) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * aux_sym_2730 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • aux_sym_3395 H2) := by
      rw [← h_step_43708, ← aeval_eval_eq_of_poly_lem, ← aux_sym_7609, aux_sym_1323, aux_sym_3395, aux_sym_3395, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (h_step_47922.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (aux_sym_7755 a)) _ = _
      rw [aux_sym_1323]; exact aux_sym_7609 P q _ h_step_47922
    generalize hu : (1 + N * w * aux_sym_2730 : ℤ) = u at hs hs' h_step_22354 hu0
    obtain ⟨ε, aux_sym_3785, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have h_step_19954 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, aux_sym_3785, Int.cast_mul]
    have aux_sym_1952 : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (aux_sym_7755 a)) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - aux_sym_2730 • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => h_step_14006 ?_)
        rw [h_step_22354, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) aux_sym_2730)
          rwa [show u - ↑N * w * aux_sym_2730 = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [aux_sym_3395, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_step_19954]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [aux_sym_3395, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_step_19954]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [aux_sym_3395, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, h_step_19954]
      have hu' : (u : ℚ) = 1 + N * w * aux_sym_2730 := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro aux_sym_1878 _
      set aux_sym_8455 := aeval h_step_47922 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set aux_sym_2361 := aeval h_step_47922 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set aux_sym_3623 : aux_sym_5046 D.n ℚ := 1 - (ρ : ℚ)⁻¹ • aux_sym_3395 (V * aux_sym_8455)
      have h_step_25401 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 h_step_22640
      have h_step_38187 : ∀ A X : aux_sym_5046 D.n ℤ, aux_sym_3395 A * aux_sym_3395 X = aux_sym_3395 (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have h_step_14678 : aux_sym_3395 h_step_47922 * aux_sym_3623 = 0 := by
        have e : aux_sym_3623 = (ρ : ℚ)⁻¹ • aux_sym_3395 (ρ • 1 - V * aux_sym_8455) := Matrix.ext fun i j => by
          simp only [aux_sym_3623, aux_sym_3395, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, h_step_38187, h_step_32240]
        ext i j; simp [aux_sym_3395]
      have hcol : ∀ j, ad D.L ℚ (aux_sym_7755 a) *ᵥ (fun k => aux_sym_3623 k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun h_step_14678 i) j
        rw [aux_sym_1323]; simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hsP : s * aux_sym_3623 = aux_sym_3623 := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hmem : (E.aux_sym_274 aux_sym_3623 : aux_sym_5046 D.n ℚ_[l]) *ᵥ aux_sym_1878 ∈ aux_sym_1211 l 𝔱 := by
        have e : (E.aux_sym_274 aux_sym_3623 : aux_sym_5046 D.n ℚ_[l]) *ᵥ aux_sym_1878 = ∑ j, aux_sym_1878 j • aux_sym_2639.aux_sym_9275 (fun k => aux_sym_3623 k j) := funext fun i => by
          simp [mulVec, dotProduct, E.aux_sym_274, aux_sym_2639.aux_sym_9275, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have h_step_15310 : aux_sym_3395 aux_sym_2361 = (aeval (h_step_47922.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have h_step_44587 := of_ring_hom_lem_48 (evalRingHom (q.eval 0 * N * w)) (h_step_47922.map C) P
        rw [show (h_step_47922.map C).map (evalRingHom (q.eval 0 * N * w)) = h_step_47922 from Matrix.ext fun i j => by simp] at h_step_44587
        ext i j
        simp only [aux_sym_2361, map_sub, aeval_C, ← h_step_44587, Algebra.algebraMap_eq_smul_one, aux_sym_3395, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aeval_eval_eq_of_poly_lem, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have h_step_36126 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s - 1) = aux_sym_3395 aux_sym_2361 := by
        rw [h_step_15310, hs0, aeval_eval_eq_of_poly_lem, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 h_step_10853), one_smul]
      have hS := eq_of_prime_lem_40 (l := l) h_step_36126
      rw [eq_of_prime_lem_83] at hS
      have h_step_8840 : ((ρ : ℤ) : ℚ) • (1 - aux_sym_3623) = aux_sym_3395 (V * aux_sym_8455) := by
        simp only [aux_sym_3623, sub_sub_cancel, smul_smul, mul_inv_cancel₀ h_step_25401, one_smul]
      have hP := eq_of_prime_lem_40 (l := l) h_step_8840
      rw [eq_of_prime_lem_83] at hP
      have hK : V * aux_sym_2361 * (V * aux_sym_8455) = (ρ • 1 + V * (aux_sym_2361 - aux_sym_8455)) * (V * aux_sym_8455) := by
        calc V * aux_sym_2361 * (V * aux_sym_8455) = V * aux_sym_8455 * (V * aux_sym_8455) + V * (aux_sym_2361 - aux_sym_8455) * (V * aux_sym_8455) := by noncomm_ring
          _ = _ := by rw [h_step_24407, add_mul, smul_mul, one_mul]
      have h_step_24546 : aux_sym_2361.map φ = aux_sym_8455.map φ := by
        simp only [aux_sym_2361, aux_sym_8455]
        rw [of_ring_hom_lem_48, of_ring_hom_lem_48, ring_hom_eval_eq_of_poly_lem, ring_hom_eval_eq_of_poly_lem, hφt]
      have h_step_38958 : φ.mapMatrix (ρ • 1 + V * (aux_sym_2361 - aux_sym_8455)) = φ ρ • (1 : aux_sym_5046 D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ aux_sym_2361, RingHom.mapMatrix_apply φ aux_sym_8455, h_step_24546, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have aux_sym_6395 : ¬ (l : ℤ) ∣ (ρ • 1 + V * (aux_sym_2361 - aux_sym_8455)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, h_step_38958, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ h_step_30785 e
      have hSP : (E.aux_sym_274 s : aux_sym_5046 D.n ℚ_[l]) * E.aux_sym_274 aux_sym_3623 = E.aux_sym_274 aux_sym_3623 :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.aux_sym_274 aux_sym_3623 *ᵥ aux_sym_1878, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact norm_le_of_det_prime_lem _ _ _ V aux_sym_2361 (V * aux_sym_8455) _ ρ h_step_10853 h_step_22640 hS hP hK aux_sym_6395 hSP aux_sym_1878
end aux_sym_6671.aux_sym_3065
