import Proofs.MvPolynomial.MvpolyMatrixFinrankEq4

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.T
open aux_sym_10004.K
open AuxNs (aux_sym_7787)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (auxDef_270 K N)}

variable [NumberField K] {σ : K →+* aux_sym_7787} {U V : ℝ}
theorem aux_le_lem_1044 {f : aux_sym_328 K N e} (e1 : 1 ≤ e) (h : f.AuxNs8 X Y) (g : AuxStruct27 (2 * (aux_sym_10004.X.aux_sym_9404 N e + e)) X) (a : AuxNs1402 U X)
    (b : AuxNs1402 U Y) {z : auxDef_270 aux_sym_7787 N} (z0 : z ≠ 0) : e * aux_decl_70 z ≤ aux_decl_70 ((f.map σ).aux_sym_47 z) + aux_sym_2745 N (aux_sym_10004.X.aux_sym_9404 N e + e) * (U + 1) := by
  obtain ⟨L, _, _, j, s, z, rfl, rfl⟩ := number_field_ring_hom_eq_lem_2 σ z
  rw [show (f.map (j.comp s)).aux_sym_47 (j ∘ z) = j ∘ (f.map s).aux_sym_47 z from funext fun i =>
    (congrArg _ (map_map s j _).symm).trans (eval_eq_of_mvpoly_lem_5 _ _ _), aux_sym_10004.X.finrank_eq_of_number_field_ring_hom_lem_3, aux_sym_10004.X.finrank_eq_of_number_field_ring_hom_lem_3]
  exact le_of_mvpoly_ideal_lem_8 (fun i => by
      obtain ⟨A, -, w⟩ := aux_sym_10004.X.aux_sym_7111 (f.map s) e1 (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (h.map s) ((aux_lem_20866 s).2 g) (a.map s) (b.map s)
    fun w => z0 (by rw [w]; exact funext fun _ => map_zero j)
theorem eval_ne_zero_lem_23 (C : aux_sym_5591 σ m) {X : Set (auxDef_270 K 1)} (aux_sym_10007 : AuxStruct27 (2 * m) X) (a : AuxNs1402 V X) (g : GL (Fin 3) aux_sym_7787) (aux_sym_7338 : 0 ≤ U)
    (b : ∀ t ∈ X, aux_decl_70 (g.1 *ᵥ C.aux_sym_283 (σ ∘ t)) ≤ U) : ∃ (c : aux_sym_6119 m → aux_sym_7787) (r : aux_sym_7787), r ≠ 0 ∧
      (∀ t, (fun i => eval t (aux_sym_8190 c i)) = r • g.1 *ᵥ C.aux_sym_283 t) ∧
      aux_decl_70 c ≤ 3 * (m + 1) ^ 2 * (U + m * V) + (3 * (m + 1) ^ 2) ^ 2 := by
  obtain ⟨L, _, _, j, s, G, rfl, hG⟩ := number_field_ring_hom_eq_lem_2 σ fun p : _ × _ => g.1 p.1 p.2
  choose c hc using fun i => sum_eq_lem_565 (IsHomogeneous.sum Finset.univ _ _ fun l _ => ((C.hom.1 l).map s).C_mul (G (i, l)))
  have e : ∀ t i, eval t (aux_sym_8190 (j ∘ Function.uncurry c) i) = (g.1 *ᵥ C.aux_sym_283 t) i := fun t i => by
    rw [← eq_of_ring_hom_lem_231, show aux_sym_8190 (Function.uncurry c) i = _ from hc i]
    simp only [map_sum, map_mul, map_C, eval_C, eval₂_map, show ∀ p, j (G p) = _ from congrFun hG, eval_map]
    rfl
  have ev : ∀ (c : aux_sym_6119 m → L) (t : auxDef_270 K 1) i, eval (j.comp s ∘ t) (aux_sym_8190 (j ∘ c) i) =
      j (∑ μ, c (i, μ) * eval (s ∘ t) (aux_sym_6281 L 1 m μ)) := fun c t i => by
    rw [← eq_of_ring_hom_lem_231]; exact (eval_eq_of_mvpoly_lem_5 j _ (s ∘ t)).trans (by simp [aux_sym_8190, smul_eval])
  have ne : ∀ t, t ≠ 0 → g.1 *ᵥ C.aux_sym_283 t ≠ 0 := fun t h => aux_sym_328.aux_eq_lem_12787 g _ ▸ (aux_sym_328.aux_sym_378 g).aux_ne_zero_lem_1096 fun z =>
    h (C.aux_sym_5360 t (congrFun z))
  obtain ⟨v, v1, v2, v3⟩ := small (fun p : X × Fin 3 × Fin 3 => aux_decl_24 (fun i => ∑ μ, c i μ * eval (s ∘ p.1.1) (aux_sym_6281 L 1 m μ))
    (fun μ => eval (s ∘ p.1.1) (aux_sym_6281 L 1 m μ)) p.2.1 p.2.2) (J := U + m * V) (by have := a.aux_sym_189 aux_sym_10007; positivity)
    (fun p => (aux_le_lem_8713 _ _ _ _).trans (add_le_add ((aux_sym_10004.X.finrank_eq_of_number_field_ring_hom_lem_3 j _).symm.trans_le ((congrArg aux_decl_70 (funext fun i =>
      (ev (Function.uncurry c) _ i).symm.trans (e _ i))).trans_le (b _ p.1.2))) ((eval_le_lem_20 _ (a.map s _ ⟨_, p.1.2, rfl⟩).1).trans
      (mul_le_mul_of_nonneg_left (a.map s _ ⟨_, p.1.2, rfl⟩).2 m.cast_nonneg))))
    (LinearMap.pi fun i => Fintype.linearCombination L (aux_sym_6281 L 1 m) ∘ₗ LinearMap.funLeft L L (Prod.mk i))
    ⟨Function.uncurry c, fun z => ne 1 one_ne_zero (funext fun i => by
      rw [← e, ← eq_of_ring_hom_lem_231, show aux_sym_8190 (Function.uncurry c) i = 0 from congrFun z i, map_zero, map_zero]; rfl),
      fun p => (aux_eq_lem_6689 _ _ _ _ _).trans (sub_eq_zero.2 (mul_comm _ _))⟩
  have u := fun i => ((aux_sym_328.aux_sym_378 g⁻¹).hom i).aeval _ (aux_lem_9085 (j ∘ v))
  rw [mul_one] at u
  have w : ∀ t i, eval t (bind₁ (aux_sym_8190 (j ∘ v)) ((aux_sym_328.aux_sym_378 g⁻¹).F i)) = (g⁻¹.1 *ᵥ fun i => eval t (aux_sym_8190 (j ∘ v) i)) i :=
    fun t i => (eval_eq_lem_132 _ _ _).trans (congrFun (aux_sym_328.aux_eq_lem_12787 _ _) i)
  obtain ⟨r, hr⟩ := mvpoly_eq_of_ring_hom_lem_11 C u fun i l => sub_eq_zero.1 (aux_iff_lem_112.1 ((aux_lem_20866 (j.comp s)).2 aux_sym_10007) _ _
    ((((C.hom.1 i).map _).mul (u l)).sub (((C.hom.1 l).map _).mul (u i))) (two_mul m).ge (by
      rintro _ ⟨t, x, rfl⟩
      obtain ⟨n, hn⟩ := Function.ne_iff.1 (aux_sym_328.aux_eq_lem_12787 g _ ▸ (aux_sym_328.aux_sym_378 g).aux_ne_zero_lem_1096 (aux_sym_7459 C (a t x).1))
      have : (fun i => eval (j.comp s ∘ t) (aux_sym_8190 (j ∘ v) i)) = (eval (j.comp s ∘ t) (aux_sym_8190 (j ∘ v) n) /
          (g.1 *ᵥ C.aux_sym_283 (j.comp s ∘ t)) n) • g.1 *ᵥ C.aux_sym_283 (j.comp s ∘ t) := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn, ← e, ← e, ev, ev, ev, ev, ← map_mul, ← map_mul]
        exact congrArg j ((mul_comm _ _).trans ((sub_eq_zero.1 ((aux_eq_lem_6689 _ _ _ _ _).symm.trans (v2 (⟨t, x⟩, n, i)))).trans
          (mul_comm _ _)))
      simp only [map_sub, map_mul, aeval_eq_bind₁, w, this, mulVec_smul, mulVec_mulVec, g.inv_mul, one_mulVec, eval_map,
        Pi.smul_apply, smul_eq_mul, aux_sym_5591.aux_sym_283]
      ring))
  have k : ∀ t, (fun i => eval t (aux_sym_8190 (j ∘ v) i)) = r • g.1 *ᵥ C.aux_sym_283 t := fun t => by
    rw [← mulVec_smul, show r • C.aux_sym_283 t = _ from funext fun i => ((w t i).symm.trans ((congrArg _ (hr i)).trans (by
      rw [map_mul, eval_C, eval_map]; rfl))).symm, mulVec_mulVec, g.mul_inv, one_mulVec]
  refine ⟨j ∘ v, r, fun z => v1 (funext fun i => map_injective j j.injective ((eq_of_ring_hom_lem_231 j v i).trans
    (MvPolynomial.funext fun t => by simpa [z] using congrFun (k t) i))), k, (aux_sym_10004.X.finrank_eq_of_number_field_ring_hom_lem_3 j v).trans_le ?_⟩
  simpa [aux_sym_2211] using v3
omit [NumberField K] in
theorem aux_lem_19271 {m' : ℕ} (C : aux_sym_5591 σ m) (C' : aux_sym_5591 σ m') (h : Associated (map σ C.q) (map σ C'.q)) : C.q ∣ C'.q := by
  obtain ⟨u, h⟩ := h
  obtain ⟨r, -, e⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  obtain ⟨μ, n⟩ := ne_zero_iff.1 C.prime.ne_zero
  refine ⟨MvPolynomial.C (C'.q.coeff μ / C.q.coeff μ), map_injective σ σ.injective ?_⟩
  rw [map_mul, map_C, map_div₀, ← coeff_map, ← coeff_map, ← h, e, mul_comm _ (MvPolynomial.C r), coeff_C_mul,
    mul_div_cancel_right₀ _ n, mul_comm]
theorem aux_eq_lem_3334 {δ b D n J : ℕ} {f : AuxNs1847 K δ} (C : MvpolyRingHomEvalStruct f σ b D n J) {j : ℕ} (h : j < J) (t : auxDef_270 aux_sym_7787 1) :
    ∃ c : aux_sym_7787, (C.C (j + 1)).aux_sym_283 (((C.φ j).map σ).aux_sym_47 t) = c • f.up σ ((C.C j).aux_sym_283 t) :=
  let ⟨c, e⟩ := (C.step j h).2.2.2
  ⟨σ c, funext fun i => by
    have := congrArg (eval₂Hom σ t) (e i)
    simp only [map_mul, eval₂Hom_bind₁, eval₂Hom_C, coe_eval₂Hom] at this
    exact Eq.trans (congrArg (eval₂ σ · _) (funext fun l => eval_map _ _ _)) this⟩

end aux_sym_10004.T
