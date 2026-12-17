import Proofs.Polynomial.PolySubmoduleLinearMapEq6
import Proofs.MvPolynomial.MvpolyMatrixDet202
import Proofs.Matrix.MatrixDetTraceEq3
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.aux_sym_5531
open Matrix aux_sym_6671.L
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K]
section
variable (u : (aux_sym_9261 L K).det ≠ 0)
include u
theorem rep (φ : aux_sym_3583 n K →ₗ[K] K) : ∃ y, ∀ x, x ⬝ᵥ aux_sym_9261 L K *ᵥ y = φ x := ⟨(aux_sym_9261 L K)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [mulVec_mulVec, mul_nonsing_inv _ u.isUnit, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem aux_sym_115 {y : aux_sym_3583 n K} (h : ∀ x, x ⬝ᵥ aux_sym_9261 L K *ᵥ y = 0) : y = 0 :=
  eq_zero_of_mulVec_eq_zero u (funext fun i => by simpa using h (Pi.single i 1))
theorem aux_lem_24962 {y : aux_sym_3583 n K} (h : ad L K y = 0) : y = 0 := aux_sym_115 u fun x => by rw [trace_eq_lem_82, h, mul_zero, trace_zero]
theorem aux_decl_300 {δ : aux_sym_5046 n K} (d : ∀ x, ad L K (δ *ᵥ x) = δ * ad L K x - ad L K x * δ) : ∃ y, δ = ad L K y := by
  obtain ⟨y, e⟩ := rep u (traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ aux_sym_5248 L K)
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u.isUnit).mul_left_cancel (aux_lem_10768 fun a b => ?_)⟩
  have : _ = (ad L K (ad L K b *ᵥ a) * δ).trace := e (ad L K b *ᵥ a)
  rw [trace_eq_lem_82, aux_eq_lem_5927] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, trace_eq_lem_82, trace_eq_lem_82, d, aux_eq_lem_5927]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L K a) _ (ad L K b)] at this ⊢
  exact this.symm
theorem aux_eq_lem_15592 {e : aux_sym_3583 n K} (h : IsNilpotent (ad L K e)) : ∃ z, (ad L K e * ad L K e) *ᵥ z = e := by
  by_contra f
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad L K e * ad L K e).mulVecLin) f inferInstance
  obtain ⟨y, hy⟩ := rep u φ
  have z : ad L K e *ᵥ ad L K e *ᵥ y = 0 := aux_sym_115 u fun x => by
    have : φ ((ad L K e * ad L K e) *ᵥ x) = 0 := (Submodule.eq_bot_iff _).1 q _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rwa [← hy, ← mulVec_mulVec, aux_eq_lem_8861, aux_eq_lem_8861, neg_neg] at this
  refine p ?_
  rw [← hy, trace_eq_lem_82, trace_mul_comm]
  exact (isNilpotent_trace_of_isNilpotent (aux_lem_32594 K (Y := ad L K (ad L K e *ᵥ y)) h (by rw [aux_eq_lem_5927, add_sub_cancel])
    (sub_eq_zero.1 (by rw [← aux_eq_lem_5927, z, aux_eq_zero_lem_1359])))).eq_zero
end
theorem aux_decl_73 (u : (aux_sym_9261 L K).det ≠ 0) {e : aux_sym_3583 n K} (h : IsNilpotent (ad L K e)) {s : aux_sym_5046 n K} (hs : aux_sym_10576 L s)
    (aux_sym_9323 : Module.End.IsSemisimple (toLin' s)) (aux_sym_3644 : s *ᵥ e = e) : ∃ h f, s *ᵥ f = f ∧ ad L K e *ᵥ f = h ∧ ad L K h *ᵥ e = (2 : K) • e ∧
      ad L K h *ᵥ f = -((2 : K) • f) := by
  have c : ∀ v, s *ᵥ ad L K e *ᵥ v = ad L K e *ᵥ s *ᵥ v := fun v => by rw [hs.aux_sym_1028, aux_sym_3644]
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ : ∃ z, ad L K e *ᵥ ad L K e *ᵥ z = -((2 : K) • e) ∧ s *ᵥ z = z := by
    obtain ⟨z, hz⟩ := aux_eq_lem_15592 u h
    have m : ∀ v, toLin' (ad L K e * ad L K e) v = ad L K e *ᵥ ad L K e *ᵥ v := fun v => by rw [toLin'_apply, mulVec_mulVec]
    obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := submodule_eq_zero_of_linear_map_lem aux_sym_9323 (toLin' (ad L K e * ad L K e)) fun v f => by
      rw [m] at f ⊢; rw [toLin'_apply, ← c, ← c, f, mulVec_zero]
    obtain ⟨w, a, b⟩ := aux_sym_4257 (-((2 : K) • z))
    rw [m, map_neg, map_smul, toLin'_apply, hz] at b
    exact ⟨w, b, sub_eq_zero.1 (aux_sym_1492 _ (sub_mem (aux_sym_1323 w a) a) (by
      rw [map_sub, m, m, ← c, ← c, b, mulVec_neg, mulVec_smul, aux_sym_3644, sub_self]))⟩
  obtain ⟨t, ht⟩ : ∃ t, ad L K e *ᵥ z = t := ⟨_, rfl⟩
  have st : s *ᵥ t = t := by rw [← ht, c, aux_sym_619]
  have r1 : ad L K e * ad L K z = ad L K z * ad L K e + ad L K t := by rw [← ht, aux_eq_lem_5927, add_sub_cancel]
  rw [ht] at aux_sym_7014
  have r2 : ad L K e * ad L K t = ad L K t * ad L K e - (2 : K) • ad L K e := by
    rw [← aux_sym_8511, sub_eq_add_neg, ← aux_eq_lem_14178, ← aux_sym_7014, aux_eq_lem_5927, add_sub_cancel]
  have aux_sym_1252 : ∀ v, ad L K e *ᵥ (ad L K t *ᵥ v + (2 : K) • v) = ad L K t *ᵥ ad L K e *ᵥ v := fun v => by
    rw [mulVec_add, mulVec_mulVec, r2, sub_mulVec, smul_mulVec, mulVec_smul, sub_add_cancel, mulVec_mulVec]
  have inj : ∀ v, ad L K e *ᵥ v = 0 → ad L K t *ᵥ v + (2 : K) • v = 0 → v = 0 := fun v a b => by
    have : ∀ i : ℕ, ∃ w, ad L K e ^ i *ᵥ w = v := fun i => by
      induction i with
      | zero => exact ⟨v, by simp⟩
      | succ i ih =>
        obtain ⟨w, hw⟩ := ih
        have := congrArg (· *ᵥ w) (aux_eq_lem_3277 r1 r2 i)
        have a' : ad L K e ^ (i + 1) *ᵥ w = 0 := by rw [pow_succ', ← mulVec_mulVec, hw, a]
        simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, a', hw, mulVec_zero, eq_neg_of_add_eq_zero_left b] at this
        have p : (i + 1 : K) ≠ 0 := by exact_mod_cast i.succ_ne_zero
        have p' : (i + 2 : K) ≠ 0 := by exact_mod_cast (i + 1).succ_ne_zero
        refine ⟨(-((i + 1) * (i + 2) : K)⁻¹) • ad L K z *ᵥ w, ?_⟩
        rw [mulVec_smul, this]
        match_scalars; field_simp; ring
    obtain ⟨k, hk⟩ := h
    obtain ⟨w, hw⟩ := this k
    rw [← hw, hk, zero_mulVec]
  obtain ⟨⟨y, aux_sym_2778⟩, y2⟩ := (LinearMap.injective_iff_surjective (f := ((ad L K t).mulVecLin + (2 : K) • LinearMap.id).restrict
    (p := LinearMap.ker (ad L K e).mulVecLin) (q := LinearMap.ker (ad L K e).mulVecLin) fun v a =>
      show ad L K e *ᵥ (ad L K t *ᵥ v + (2 : K) • v) = 0 by rw [aux_sym_1252, show ad L K e *ᵥ v = 0 from a, mulVec_zero])).1
    ((injective_iff_map_eq_zero _).2 fun v a => Subtype.ext (inj v.1 v.2 (congrArg Subtype.val a)))
    ⟨ad L K t *ᵥ z + (2 : K) • z, show ad L K e *ᵥ _ = 0 by rw [aux_sym_1252, ht, aux_sym_6513]⟩
  have aux_sym_2778 : ad L K e *ᵥ y = 0 := aux_sym_2778
  have y2 : ad L K t *ᵥ y + (2 : K) • y = ad L K t *ᵥ z + (2 : K) • z := congrArg Subtype.val y2
  have f1 : ad L K e *ᵥ (z - y) = t := by rw [mulVec_sub, aux_sym_2778, ht, sub_zero]
  have f2 : ad L K t *ᵥ (z - y) = -((2 : K) • (z - y)) := by rw [mulVec_sub]; linear_combination (norm := module) -y2
  refine ⟨t, z - y, sub_eq_zero.1 (inj _ ?_ ?_), f1, by rw [aux_eq_lem_10312, aux_sym_7014, neg_neg], f2⟩
  · rw [mulVec_sub, ← c, f1, st, sub_self]
  · have := hs.aux_sym_1028 t (z - y)
    rw [st, f2, mulVec_neg, mulVec_smul] at this
    rw [mulVec_sub, ← this, f2]; module
abbrev aux_sym_1473 (n : ℕ) (K : Type) [Field K] := aux_sym_3583 n K →ₗ[K] aux_sym_5046 n K
def aux_sym_3102 : aux_sym_5046 n K →ₗ[K] Module.End K (aux_sym_1473 n K) := LinearMap.mk₂ K (fun A β => LinearMap.mulLeft K A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) (fun _ _ _ => LinearMap.ext fun _ => smul_mul_assoc _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def aux_sym_6506 : aux_sym_5046 n K →ₗ[K] Module.End K (aux_sym_1473 n K) := LinearMap.mk₂ K (fun A β => LinearMap.mulRight K A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) (fun _ _ _ => LinearMap.ext fun _ => mul_smul_comm _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def aux_sym_8069 : aux_sym_5046 n K →ₗ[K] Module.End K (aux_sym_1473 n K) := LinearMap.mk₂ K (fun A β => β ∘ₗ toLin' A)
  (fun _ _ _ => by rw [map_add, LinearMap.comp_add]) (fun _ _ _ => by rw [map_smul, LinearMap.comp_smul])
  (fun _ _ _ => rfl) fun _ _ _ => rfl
theorem aux_eq_lem_13556 (A : aux_sym_5046 n K) (β x) : aux_sym_3102 A β x = A * β x := rfl
theorem aux_eq_lem_5436 (A : aux_sym_5046 n K) (β x) : aux_sym_6506 A β x = β x * A := rfl
theorem aux_eq_lem_1398 (A : aux_sym_5046 n K) (β x) : aux_sym_8069 A β x = β (A *ᵥ x) := congrArg β (toLin'_apply A x)
theorem aux_eq_lem_5151 {a b : Module.End K (aux_sym_1473 n K)} (h : ∀ β x, a β x = b β x) : a = b := LinearMap.ext fun β => LinearMap.ext (h β)
theorem aux_sym_3518 : aux_sym_1634 (aux_sym_3102 (n := n) (K := K)) := ⟨aux_eq_lem_5151 fun _ _ => by rw [aux_eq_lem_13556, one_mul]; rfl, fun _ => aux_eq_lem_5151 fun _ _ => by
  simp only [Module.End.mul_apply, aux_eq_lem_13556, mul_assoc]⟩
theorem aux_sym_10144 : aux_sym_1634 (aux_sym_6506 (n := n) (K := K)) := ⟨aux_eq_lem_5151 fun _ _ => by rw [aux_eq_lem_5436, mul_one]; rfl, fun c => aux_eq_lem_5151 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, aux_eq_lem_5436, mul_assoc]⟩
theorem aux_sym_4410 : aux_sym_1634 (aux_sym_8069 (n := n) (K := K)) := ⟨aux_eq_lem_5151 fun _ _ => by rw [aux_eq_lem_1398, one_mulVec]; rfl, fun c => aux_eq_lem_5151 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, aux_eq_lem_1398, mulVec_mulVec]⟩
theorem aux_lem_27534 (a b : aux_sym_5046 n K) : Commute (aux_sym_3102 a) (aux_sym_8069 b) :=
  show aux_sym_3102 a * aux_sym_8069 b = aux_sym_8069 b * aux_sym_3102 a from aux_eq_lem_5151 fun _ _ => by simp only [Module.End.mul_apply, aux_eq_lem_13556, aux_eq_lem_1398]
theorem aux_lem_24795 (a b : aux_sym_5046 n K) : Commute (aux_sym_3102 a) (aux_sym_6506 b) :=
  show aux_sym_3102 a * aux_sym_6506 b = aux_sym_6506 b * aux_sym_3102 a from aux_eq_lem_5151 fun _ _ => by simp only [Module.End.mul_apply, aux_eq_lem_13556, aux_eq_lem_5436, mul_assoc]
theorem aux_sym_6461 (a b : aux_sym_5046 n K) : Commute (aux_sym_8069 a) (aux_sym_6506 b) :=
  show aux_sym_8069 a * aux_sym_6506 b = aux_sym_6506 b * aux_sym_8069 a from aux_eq_lem_5151 fun _ _ => by simp only [Module.End.mul_apply, aux_eq_lem_5436, aux_eq_lem_1398]
theorem aux_sym_8328 {g : aux_sym_5046 n K} (hg : Lie.AuxNs120 L g) : ∃ s N : aux_sym_5046 n K, Lie.AuxNs120 L s ∧ Module.End.IsSemisimple (toLin' s) ∧
    s ∈ Algebra.adjoin K {g} ∧ IsNilpotent N ∧ g = s * IsNilpotent.exp N ∧ Commute s N ∧
      ∀ x, ad L K (N *ᵥ x) = N * ad L K x - ad L K x * N := by
  obtain ⟨m, m1, s, s1, aux_sym_1112, s2, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' g)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m1 s1
  have k : ∀ a ∈ (Polynomial.aeval (R := K) (toLinAlgEquiv' g)).range, ∃ b ∈ Algebra.adjoin K {g}, toLinAlgEquiv' b = a := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, Polynomial.aeval_mem_adjoin_singleton K g, (Polynomial.aeval_algHom_apply _ g p).symm⟩
  obtain ⟨m, aux_sym_9946, rfl⟩ := k m m1
  obtain ⟨s, aux_sym_7098, rfl⟩ := k s s1
  rw [← map_add, EmbeddingLike.apply_eq_iff_eq] at e
  obtain ⟨j, hj⟩ := aux_sym_1112
  rw [← map_pow, EmbeddingLike.map_eq_zero_iff] at hj
  have c0 := Algebra.commute_of_mem_adjoin_self aux_sym_9946
  have c1 := Algebra.commute_of_mem_adjoin_singleton_of_commute aux_sym_7098 c0.symm
  have us : IsUnit s := by
    convert IsNilpotent.isUnit_add_left_of_commute (IsNilpotent.neg ⟨j, hj⟩) hg.1 c0.symm.neg_left using 1
    rw [e]; abel
  obtain ⟨s, rfl⟩ := us
  obtain ⟨N, n1, aux_sym_6544, aux_sym_1186⟩ := exp_eq_zero_lem_5 j (s⁻¹.1 * m) (by rw [c1.units_inv_right.symm.mul_pow, pow_succ m, hj, zero_mul, mul_zero])
  have e1 : g = s * IsNilpotent.exp N := by rw [aux_sym_6544, mul_add, mul_one, Units.mul_inv_cancel_left, e, add_comm]
  have c2 := aux_sym_1186 s ((Commute.refl s.1).units_inv_right.mul_right c1.symm)
  obtain ⟨p, q⟩ := aux_decl_453 (aux_sym_3518 (n := n) (K := K)) aux_sym_4410 aux_sym_10144
    aux_lem_27534
    aux_lem_24795
    aux_sym_6461 s.inv_mul s.mul_inv c2 n1 s2.minpoly_squarefree
    (toLinAlgEquiv'.injective (by rw [← Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])) (β := aux_sym_5248 L K)
    (LinearMap.ext fun x => by rw [← e1, Module.End.mul_apply, aux_eq_lem_13556, aux_eq_lem_1398, aux_eq_lem_5436]; exact hg.2 x)
  refine ⟨s, N, ⟨s.isUnit, fun x => ?_⟩, s2, aux_sym_7098, n1, e1, c2, fun x => eq_sub_of_add_eq ?_⟩
  · have := LinearMap.congr_fun p x
    rwa [Module.End.mul_apply, aux_eq_lem_13556, aux_eq_lem_1398, aux_eq_lem_5436] at this
  · have := (LinearMap.congr_fun q x).symm
    rwa [LinearMap.add_apply, LinearMap.add_apply, aux_eq_lem_13556, aux_eq_lem_1398, aux_eq_lem_5436] at this

theorem aux_lem_10177 : auxDef_5027 := fun n L K _ _ u g hg => by
  have e : ∀ (S : Type) [CommRing S], (aux_sym_9261 L S).det = ((aux_sym_9261 L ℤ).det : ℤ) := fun S _ => (Int.cast_det (aux_sym_9261 L ℤ)).symm
  have u : (aux_sym_9261 L K).det ≠ 0 := by rw [e] at u ⊢; exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 u)
  obtain ⟨s, N, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩ := aux_sym_8328 hg
  obtain ⟨y, rfl⟩ := aux_decl_300 u a7
  have aux_sym_4960 : s *ᵥ y = y := sub_eq_zero.1 (aux_lem_24962 u (by rw [aux_sym_6328, sub_eq_zero]; exact a1.1.mul_right_cancel ((a1.2 y).symm.trans aux_sym_1912)))
  obtain ⟨h, f, r⟩ := aux_decl_73 u aux_sym_6438 a1.2 a2 aux_sym_4960
  exact ⟨s, y, h, f, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_4960, r⟩

end aux_sym_6671.aux_sym_5566.aux_sym_5531
