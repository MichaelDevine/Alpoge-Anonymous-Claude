import Proofs.NumberField.NumberFieldMatrixDet9
import Proofs.NumberField.NumberFieldMatrixFinrankExists4
import Proofs.NumberField.NumberFieldMvpolyFinrankLe24
import Proofs.Scheme.SchemeNumberFieldMvpolyEqZero
import Proofs.Scheme.SchemeNumberFieldMatrix6

namespace AuxNs4304

open AuxNs2092.K AuxNs1944 AuxNs372 aux_sym_2950.T aux_sym_1701 aux_sym_4240 aux_sym_4240.aux_sym_7528 AuxNs5712 Matrix Module CategoryTheory

variable {K : AuxStruct297} [NumberField K] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : V (Fin g) →+ AuxStruct232 A e}

theorem number_field_finrank_le_lem_35 (t : aux_sym_1065 A Ω j) (principal : ∀ l, j (aux_sym_5846 l) = 0) (N₀ : N ≠ 0) (h_step_21241 : 8 ∣ N) :
    ∃ (L : AuxStruct297) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ ((4 * N ^ 2) ^ (2 * g)).factorial * finrank ℚ K * 16 ∧
      ∀ (τ : RingAut ℂ) a, (∀ x : L, τ (e x) = e x) → schemeRingHomDef_27 (τ : ℂ →+* ℂ) ≫ (j a).aux_decl_92 = (j a).aux_decl_92 → ∀ b c,
        τ (aux_sym_7047 N Ω (aux_sym_5201 Ω a) c / aux_sym_7047 N Ω (aux_sym_5201 Ω a) b) = aux_sym_7047 N Ω (aux_sym_5201 Ω a) c / aux_sym_7047 N Ω (aux_sym_5201 Ω a) b := by
  have n₀ : 4 * N ^ 2 ≠ 0 := by positivity
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 A n₀
  obtain ⟨M, _, le, deg, fix⟩ := number_field_finrank_iff_of_finset_lem (DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 A)) fin
    (t.dim ▸ (aux_sym_1701.aux_sym_199 _ A _ n₀).2.le) (aux_sym_2639.finset_eq_lem_165 fin)
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  have root : e (ε (1 / 8)) = ex (1 / 8) := by simpa using hε (1 / 8)
  obtain ⟨L, _, le', mem, aux_sym_10888, -⟩ := number_field_finrank_le_lem_18 (K := M) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by
      rw [map_pow, root, map_one, ← zpow_natCast, ← eq_of_complex_lem_414]
      exact (congrArg ex (by norm_num)).trans (aux_eq_lem_6007 1)))
  refine ⟨L, ‹_›, le.trans le', aux_sym_10888.trans (Nat.mul_le_mul_right _ deg), fun τ a hτ q b c => ?_⟩
  have hσ (z) (m : z ∈ K) : τ (e z) = e z := hτ ⟨z, le' (le m)⟩
  obtain ⟨γ, hγ⟩ := eq_of_ring_hom_complex_lem_51 e hσ
  obtain ⟨d, hd⟩ := (eq_of_number_field_lem_28 (hσ := hσ) t principal N₀ h_step_21241 (root ▸ hτ ⟨_, mem⟩) fun Q o => by
    obtain ⟨Q, rfl⟩ := eq_of_ring_hom_alg_hom_lem_50 (aux_lem_16877 aux_sym_1701.aux_sym_199) rfl n₀ o
    exact ((aux_sym_4831.eq_of_ring_hom_lem_227 rfl _ _ (ring_hom_alg_hom_eq_lem_28 hσ) Q).trans (aux_sym_4831.eq_of_ring_hom_lem_227 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
      (congrArg _ (show γ • Q = Q from (fix γ).1 (fun z m => e.injective ((hγ z).symm.trans (hτ ⟨z, le' m⟩))) Q
        (injective_of_ring_hom_lem_3 A e rfl (((aux_sym_3628.map A e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))).2 a a
    (AuxNs372.aux_sym_3628.ext q)
  have d₀ : d ≠ 0 := fun o => (aux_lem_1779 t.sg (even_iff_two_dvd.2 (.trans (by decide) h_step_21241)) N₀).2
    (aux_sym_5201 Ω a) (funext fun c => by simpa [o] using congrFun hd c)
  rw [map_div₀, congrFun hd, congrFun hd]
  exact mul_div_mul_left _ _ d₀

theorem AuxNs337.aux_sym_645 {d c D : ℕ} (hc : AuxNs337 g N D c fun _ => True) (N₀ : N ≠ 0) (h_step_21241 : 8 ∣ N)
    (hD : ((4 * N ^ 2) ^ (2 * g)).factorial * d * 16 = D) : numberFieldMatrixDetDef_10 g N d (c + D) := by
  intro K _ A σ U t u Ω T P a hK dim x s T₀ ker ha dense
  obtain ⟨e, rfl⟩ : ∃ e : aux_sym_4014 →+* ℂ, e.comp (algebraMap K aux_sym_4014) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K aux_sym_4014 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : aux_sym_4014 →ₐ[K] ℂ).comp_algebraMap⟩
  replace x : RingHomComplexDerivStruct (X := aux_sym_3836 A) t u := ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨R, hR⟩ := s.aux_lem_29120
  let j : V (Fin g) →+ AuxStruct232 (aux_sym_3836 A) e := (u.comp T.mulVecLin.toAddMonoidHom).comp R.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (T *ᵥ aux_sym_5201 Ω a) := by rw [← hR]; rfl
  have principal (l) : j (aux_sym_5846 l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, complex_eq_of_matrix_lem_102 Ω (Sum.elim l.1 l.2)⟩)
  obtain ⟨L, _, le, deg, fix⟩ := number_field_finrank_le_lem_35 (A := aux_sym_3836 A) (j := j) ⟨dim, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← complex_eq_of_matrix_lem_102, ← hR] at q
    exact aux_iff_lem_303.2 ⟨_, R.injective q⟩, 1, one_ne_zero, fun l q => (aux_iff_lem_303.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, T, x, T₀, hj⟩ principal N₀ h_step_21241
  replace deg : finrank ℚ L ≤ D := deg.trans (hD ▸ by gcongr)
  have E := aux_lem_1779 s (even_iff_two_dvd.2 (.trans (by decide) h_step_21241)) N₀
  have mor (n : ℕ) : (j (n • a)).aux_decl_92 = schemeRingHomDef_27 (e.comp (algebraMap K aux_sym_4014)) ≫ (n • P).aux_decl_92 := by
    rw [map_nsmul, hj]
    exact congrArg SchemeGaloisNs.aux_sym_3628.aux_decl_92 ((congrArg (n • ·) ha).trans (map_nsmul _ n P).symm)
  have value (b) : ∃ κ : ℂ, κ ≠ 0 ∧ aux_sym_296 N Ω (N • b) = κ • aux_sym_7047 N Ω (aux_sym_5201 Ω b) := ⟨_, aux_sym_6445.aux_ne_zero_lem_866 _, by
    rw [← s.aux_eq_lem_3278, ← Nat.cast_smul_eq_nsmul ℝ]
    exact funext fun c => aux_eq_lem_13289 s _ c⟩
  have rep (n : ℕ) : ∃ y, AuxNs352 (e.comp (algebraMap L aux_sym_4014)) y (aux_sym_296 N Ω (n • N • a)) := by
    obtain ⟨κ, aux_sym_6518, q⟩ := value (n • a)
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (E.2 (aux_sym_5201 Ω (n • a)))
    choose _ y hy using fun c => AuxNs2092.K.aux_mem_lem_2754 1 (e.comp (algebraMap L aux_sym_4014)).fieldRange fun τ hτ =>
      fix τ (n • a) (fun x => hτ _ ⟨x, rfl⟩) (by
        rw [mor, ← Category.assoc, AuxNs335.aux_eq_lem_7905, ring_hom_alg_hom_eq_lem_28 fun z m => hτ _ ⟨⟨z, le m⟩, rfl⟩]) b c
    refine ⟨y, _, mul_ne_zero aux_sym_6518 hb, (congrArg _ (smul_comm ..)).trans (q.trans (funext fun c => ?_))⟩
    rw [Pi.smul_apply, Pi.smul_apply, Function.comp_apply, hy, one_pow, pow_one, smul_eq_mul, smul_eq_mul, mul_assoc,
      mul_div_cancel₀ _ hb]
  choose y hy using rep
  let W := (T.toLinearEquiv' (T.invertibleOfIsUnitDet T₀.isUnit)).toContinuousLinearEquiv
  let o : AuxNs6058 g N L := ⟨Ω, N • a, _, y, s, hy, fun Q n hQ zero b => by
    obtain ⟨κ, -, q⟩ := value ((N : ℝ)⁻¹ • b)
    rw [← aux_eq_lem_1453 N₀ b, q, eval_eq_lem_43 hQ, ← W.symm_apply_apply (aux_sym_5201 Ω _)]
    refine mul_eq_zero_of_right _ (eval_eq_zero_of_number_field_mvpoly_lem_2 (A := aux_sym_3836 A) (P := fun n : ℕ => (n • P :)) x
      (e.comp (algebraMap L aux_sym_4014)) (E.1.comp W.symm.differentiable) (fun z => E.2 _) (fun τ z p q => ?_) dense
      (z := fun n => W (aux_sym_5201 Ω (n • a))) (fun n => (congrArg aux_sym_3628.aux_decl_92 (hj _)).symm.trans (mor n)) hQ (fun n => ?_) _)
    · obtain ⟨z, rfl⟩ := W.surjective z
      obtain ⟨z, rfl⟩ := hR ▸ R.surjective z
      rw [Function.comp_apply, W.symm_apply_apply]
      exact fix τ z p (hj z ▸ q)
    · obtain ⟨κ, aux_sym_6518, q⟩ := value (n • a)
      have := zero n
      rw [smul_comm, q, eval_eq_lem_43 hQ] at this
      rw [Function.comp_apply, W.symm_apply_apply]
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ aux_sym_6518)⟩
  exact ⟨L, ‹_›, o, le_add_left deg, rfl, rfl, o.exists_of_number_field_lem_4 N₀ (.trans (by decide) h_step_21241), fun η k =>
    (hc L o η deg trivial k).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_self_add) k.aux_sym_189)⟩

theorem aux_lem_13513 : auxDef_4008 := fun aux_sym_3533 g N _ g₀ hN h_step_21241 =>
  ((aux_lem_8286 g N _ g₀ hN (.trans (by decide) h_step_21241)).1 aux_sym_3533).elim fun _ hc =>
    ⟨_, hc.aux_sym_645 (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hN).ne' h_step_21241 rfl⟩

end AuxNs4304
