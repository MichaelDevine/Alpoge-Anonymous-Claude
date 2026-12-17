import Proofs.MvPolynomial.MvpolyPolyMatrixMem8
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.AuxNs3190
open Matrix aux_sym_6671.L aux_sym_10 IsLocalRing Polynomial
open aux_sym_7836 (AuxNs4060)
open aux_sym_4504 (aux_sym_2464)
variable {n l : ℕ} {H : AuxNs4060 n l} {Λ : AuxStruct24 l} {ν : Fin l → ℤ} {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : aux_sym_2464 p ε K F)
variable (H) in
def aux_sym_4684 (m : ℕ → Fin l → ℤ) (a : Fin n) : F[X] := ∏ i ∈ Finset.range ε, (X - C (aux_sym_5578 E i).1) ^ (1 + H.wt a ⬝ᵥ m i).toNat
theorem aux_sym_911 (P : E.W[X]) : P.eval₂ (aux_sym_10936 E) E.v ∈ E.O.toSubring := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem ((E.int _).2 (P.coeff i).2) (pow_mem (aux_sym_1959 E.aux_sym_7164.2.1).mem i)
variable {k ϱ h_step_25787 : aux_sym_5046 n F} {w : auxDef_3015 l} {m : ℕ → Fin l → ℤ} (e : ϱ * h_step_25787 = 1) (hw : aux_sym_87 H w (h_step_25787 * ϱ.map E.τ))
  (γ : aux_sym_2617 H E.W.toSubring) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (hk : k ∈ G H Λ E.O.toSubring) (h_step_2350 : ϱ = H.aux_sym_9569 ν E.v * k)
  (m1 : ∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) (aux_sym_1112 : m ε = m 0) (aux_sym_9946 : ∀ i a, |H.wt a ⬝ᵥ m i| ≤ 1)
  (aux_sym_3185 : ∀ a, H.wt a ∈ Λ → H.wt a ⬝ᵥ ∑ i ∈ Finset.range ε, m i = 0) (hp : 2 * ε < p)
include e hw γ hν hk h_step_2350 m1 aux_sym_1112 aux_sym_9946 aux_sym_3185 hp
theorem aux_lem_22009 : ϱ.map C * diagonal (aux_sym_4684 H E m) * h_step_25787.map C ∈ aux_sym_8909 (mapRingHom (aux_sym_10936 E)).range := by
  have aux_sym_9805 : ∀ i a, H.wt a ⬝ᵥ m i = -1 ∨ H.wt a ⬝ᵥ m i = 0 ∨ H.wt a ⬝ᵥ m i = 1 := fun i a => by
    have := abs_le.1 (aux_sym_9946 i a)
    omega
  have cs : ∀ c ∈ (aux_sym_10936 E).range, ∀ y, aux_sym_4629 e y ∈ aux_sym_8909 (aux_sym_10936 E).range → aux_sym_4629 e (c • y) ∈ aux_sym_8909 (aux_sym_10936 E).range := fun c a y b => by
    convert aux_lem_706 a b using 1
    show ϱ * _ * h_step_25787 = c • (ϱ * _ * h_step_25787)
    rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
  have N := aux_sym_6741 ((aux_sym_8909 (aux_sym_10936 E).range).comap (aux_sym_4629 e))
    (fun (s : Fin ε × Fin 2) a => if s.2.1 < (1 + H.wt a ⬝ᵥ m s.1).toNat then (aux_sym_5578 E s.1).1 else 0) (fun j => by
      convert (add_mem (cs _ (aux_mem_lem_826 E (a := ∑ i ∈ Finset.range ε, (aux_sym_5578 E i).1 ^ (j + 1)) (r := 0) (by
        simp only [map_sum, map_pow, aux_eq_lem_12767]
        exact h_step_24908 (fun i => (aux_sym_5578 E i).1 ^ (j + 1)) (by rw [aux_eq_lem_3825])) (by
          rw [zpow_zero, Units.val_one, mul_one]
          exact sum_mem fun i _ => pow_mem (mul_mem (pow_mem (aux_mem_lem_612 E) i).1 (aux_sym_1959 E.aux_sym_7164.2.1).mem) _) (aux_sym_390 E)) 1
        (map_one (aux_sym_4629 e) ▸ one_mem _)) (aux_sym_1837 E e hw γ hν hk h_step_2350 m1 aux_sym_1112 j) : _ + _ ∈ (aux_sym_8909 (aux_sym_10936 E).range).comap (aux_sym_4629 e)) using 1
      funext a
      simp only [Finset.sum_apply, Pi.pow_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_range, Pi.add_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rcases aux_sym_9805 i a with h | h | h <;> simp [h]) fun N aux_sym_3759 aux_sym_10678 y h => by
    obtain ⟨c, hc⟩ := (aux_sym_1175 E (N := N) (Nat.coprime_of_lt_prime aux_sym_3759.ne' (by
      simp only [Fintype.card_prod, Fintype.card_fin] at aux_sym_10678; omega) E.aux_sym_7164.2.2.2.2.1).symm).exists_left_inv
    have := cs _ ⟨c, rfl⟩ _ h
    rwa [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul F, smul_smul, ← map_natCast (aux_sym_10936 E), ← map_mul,
      show (c * N : E.W) = 1 from hc, map_one, one_smul] at this
  obtain ⟨δ, d1, d2⟩ : ∃ δ : Fin n → ℕ, (∀ a, (δ a : ℤ) = ε - H.wt a ⬝ᵥ ∑ i ∈ Finset.range ε, m i) ∧ ∀ a j,
      (∏ s : Fin ε × Fin 2, (X - C fun a => if s.2.1 < (1 + H.wt a ⬝ᵥ m s.1).toNat then (aux_sym_5578 E s.1).1 else 0)).coeff (j + δ a) a =
        (aux_sym_4684 H E m a).coeff j := by
    refine ⟨fun a => ∑ i ∈ Finset.range ε, (1 - H.wt a ⬝ᵥ m i).toNat, fun a => ?_, fun a j => ?_⟩
    · rw [Nat.cast_sum, dotProduct_sum, Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (aux_sym_9946 i a)).2)]
      simp
    refine (coeff_map (Pi.evalRingHom (fun _ => F) a) _).symm.trans (Eq.trans (congrArg (coeff · _) ?_) (coeff_X_pow_mul _ _ _))
    rw [aux_sym_4684, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Polynomial.map_prod, Fintype.prod_prod_type,
      Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => by rcases aux_sym_9805 i a with h | h | h <;> simp [h, sq, mul_comm]
  refine aux_iff_lem_981.2 fun a b => (lifts_iff_coeff_lifts _).2 fun j => ?_
  convert aux_iff_lem_981.1 (N (j + δ a)) a b using 1
  show _ ↔ (ϱ * _ * h_step_25787) a b ∈ Set.range (aux_sym_10936 E)
  rw [Matrix.mul_apply, Matrix.mul_apply, finset_sum_coeff]
  refine iff_of_eq (congrArg (· ∈ _) (Finset.sum_congr rfl fun c _ => ?_))
  rw [mul_diagonal, mul_diagonal, map_apply, map_apply, coeff_mul_C, coeff_C_mul]
  obtain z | z := eq_or_ne (ϱ a c) 0
  · simp only [z, zero_mul]
  rw [← d2, show δ a = δ c from Int.natCast_inj.1 (by
    rw [d1, d1, sub_right_inj, ← sub_eq_zero, ← sub_dotProduct]
    exact (aux_iff_lem_1787.1 (by_contra fun f => z (aux_mem_lem_1235 (h_step_2350 ▸ mul_mem (aux_sym_10.aux_lem_7219 (subring_mem_lem_12 _ _))
      (aux_sym_5971 le_top (aux_mem_lem_1132 hk fun i a => aux_iff_lem_1787.2 ⟨a, aux_sym_3185 i a⟩))) a c f))).2)]
theorem aux_sym_5 : ∃ t ∈ G H Λ (⊤ : Subring K), t.map E.ι = ϱ * aux_sym_2003 H (aux_decl_268 E m) * h_step_25787 ∧ ∃ k₀ ∈ G H Λ E.W.toSubring,
    t * k₀ * H.aux_sym_9569 (-m 0) E.ϖ ∈ G H Λ E.W.toSubring ∧ ∃ y ∈ G H Λ E.O.toSubring, aux_sym_8690 E.O.toSubring E.v y (k₀.map E.ι) ∧
      h_step_25787 * y ∈ AuxStruct242 H F (aux_sym_10149 (m 0)) := by
  have h_step_31654 := (aux_sym_10862 E γ).d.toAuxStruct77
  have h_step_10282 : aux_sym_2617 H E.W := γ
  have two := (h_step_10282.map C).d.two
  have r1 : ϱ ∈ G H Λ ⊤ := h_step_2350 ▸ mul_mem (aux_sym_10.aux_lem_7219 (subring_mem_lem_12 _ _)) (aux_sym_5971 le_top hk)
  have r2 : h_step_25787 ∈ G H Λ ⊤ := (aux_lem_3476 h_step_31654 r1).elim fun _ h => left_inv_eq_right_inv (mul_eq_one_comm.1 h.2) e ▸ h.1
  obtain ⟨t, ht⟩ := aux_sym_9054 E (aux_eq_lem_9410 E e hw (f := fun v => (aux_sym_78 (aux_decl_268 E m) v).1) fun v => by
    rw [finset_prod_eq_lem_6, finset_prod_eq_lem_6, ← shift (fun i => (-aux_sym_5578 E i) ^ (w v ⬝ᵥ m i)) (by rw [aux_sym_1112, aux_eq_lem_3825])]
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, Units.val_neg, map_neg, aux_eq_lem_12767, m1])
  replace ht : t.map E.ι = ϱ * aux_sym_2003 H (aux_decl_268 E m) * h_step_25787 := ht
  have t1 := aux_lem_18527 (aux_sym_8570 E γ) E.ι (ht ▸ mul_mem (mul_mem r1 (aux_sym_10.aux_lem_7219 (aux_sym_10577 _))) r2)
  obtain ⟨y, aux_sym_2778, y2⟩ : ∃ y ∈ U H E.O.toSubring Λ, h_step_25787 * y ∈ AuxStruct242 H F (aux_sym_10149 (m 0)) := by
    obtain ⟨ρ, a, b, -⟩ := γ.d.aux_sym_8325.refine (m 0)
    obtain ⟨u, u1, s, s1, k, aux_sym_5336, rfl⟩ := (aux_sym_5207 E γ).d.aux_sym_5282 (fun i c _ => a i c) r2
    obtain ⟨k', aux_sym_5555, aux_sym_3657⟩ := aux_lem_3476 h_step_31654 aux_sym_5336
    obtain ⟨y, aux_sym_2778, s', s2, rfl⟩ := aux_eq_lem_4857 aux_sym_5555
    obtain ⟨s'', aux_sym_7098, aux_sym_9858⟩ := aux_sym_10.aux_lem_10361 s2
    refine ⟨y, aux_sym_2778, ?_⟩
    rw [← mul_one y, ← aux_sym_9858, ← mul_assoc y, mul_assoc, ← mul_assoc k, aux_sym_3657, one_mul]
    exact (mul_mem (mul_mem (h_step_31654.aux_le_lem_4187 (fun i _ c => b i c.2) u1) (aux_sym_5015 _ s1)) (aux_sym_5015 _ aux_sym_7098)).2
  obtain ⟨κ, aux_sym_5336, rfl⟩ := aux_sym_2393 (M := (U H ⊤ Λ).map ((eval₂RingHom (aux_sym_10936 E) E.v.1).mapMatrix : aux_sym_5046 n E.W[X] →+* aux_sym_5046 n F))
    (fun i a b c d => by
      obtain ⟨P, rfl⟩ := ((E.iso c).2.2 d).2.2
      exact ⟨_, aux_sym_10.aux_mem_lem_1901 a b trivial, aux_sym_1708 _ two i P⟩) aux_sym_2778
  have aux_sym_5270 := mem_of_ring_hom_subring_lem (E.W.subtype.comp (evalRingHom 0)) two (A' := E.W.toSubring) (fun a _ => (eval 0 a).2) (aux_le_lem_6528 aux_sym_5336)
  refine ⟨t, t1, ht, _, aux_sym_5270, γ.d.int (mul_mem (mul_mem t1 (aux_sym_5971 le_top aux_sym_5270)) (aux_sym_10.aux_lem_7219 (subring_mem_lem_12 _ _))) fun a b => ?_, _, aux_le_lem_6528 aux_sym_2778,
    aux_iff_lem_981.2 fun a b => ?_, y2⟩
  swap
  · convert aux_sym_911 E (κ a b).divX using 1
    have := congrArg (eval₂ (aux_sym_10936 E) E.v.1) (X_mul_divX_add (κ a b))
    rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, coeff_zero_eq_eval_zero] at this
    exact (Units.inv_mul_eq_iff_eq_mul _).2 (eq_sub_of_add_eq this).symm
  have ev : ∀ (c : F) (M : aux_sym_5046 n F), (M.map C).map (evalRingHom c) = M := fun c M => Matrix.ext fun _ _ => eval_C
  have aux_sym_3308 := aux_sym_6643 ((aux_sym_10862 E γ).map C).d.toAuxStruct77 (mul_mem (mem_of_ring_hom_subring_lem C h_step_31654.two (fun _ _ => trivial) r2)
    (aux_le_lem_6528 (mem_of_ring_hom_lem_22 (mapRingHom (aux_sym_10936 E)) two aux_sym_5336))) (aux_sym_9946 0) (v := E.v.1) fun i j f => dvd_iff_isRoot.2 (by
      refine Eq.trans ?_ (y2 i j fun z => f.not_ge (by rw [← sub_nonneg, ← sub_dotProduct]; exact z))
      refine (aux_sym_6188 (Matrix.map_mul (f := evalRingHom E.v.1)) i j).trans (aux_sym_6188 (congrArg₂ _ (ev _ _) ?_) i j)
      exact Matrix.ext fun _ _ => eval_map _ _)
  obtain ⟨P, hP⟩ := aux_iff_lem_981.1 (mul_mem (aux_lem_22009 E e hw γ hν hk h_step_2350 m1 aux_sym_1112 aux_sym_9946 aux_sym_3185 hp)
    (aux_iff_lem_981 (M := κ.map (mapRingHom (aux_sym_10936 E))).2 fun i j => ⟨_, rfl⟩)) a b
  obtain ⟨c, hc⟩ := eval_of_poly_lem_9 E (P := P) (j := (1 + H.wt b ⬝ᵥ m 0).toNat) (by
    rw [show P.map _ = _ from hP, mul_assoc, Matrix.mul_apply]
    refine Finset.dvd_sum fun c _ => ?_
    rw [mul_diagonal, mul_assoc]
    refine Dvd.dvd.mul_left (dvd_trans ?_ (mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 E.aux_sym_7164.2.2.2.2.2)) (aux_sym_3308 c b))) _
    rw [aux_eq_lem_1346, ← pow_add]
    exact pow_dvd_pow _ (by omega))
  have p0 : ∏ i ∈ Finset.range ε, -(aux_sym_5578 E i).1 = -p := by
    simpa [eval_prod, E.aux_sym_7164.2.2.2.2.2.ne'] using congrArg (eval 0) (aux_sym_4235 E).symm
  have f : E.ι (P.eval 0).1 = -p * E.ι ((t * κ.map (E.W.subtype.comp (evalRingHom 0))) a b) := by
    refine (eval_zero_map (aux_sym_10936 E) P).symm.trans ((congrArg (eval 0) hP).trans (aux_sym_6188 (g := Matrix.map _ (evalRingHom 0))
      (g' := -(p : F) • Matrix.map _ E.ι) ?_ a b))
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ev, ev, ht, diagonal_map (map_zero _), aux_sym_2003,
      ← smul_mul_assoc, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    refine congrArg₂ (fun d M => ϱ * diagonal d * h_step_25787 * M) (funext fun i => ?_) (Matrix.ext fun _ _ => eval_zero_map _ _)
    rw [Pi.smul_apply, ← p0, finset_prod_eq_lem_6, aux_sym_4684, map_prod, Units.coe_prod, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, coe_evalRingHom, eval_sub, eval_X, eval_C, zero_sub, ← zpow_natCast,
      Int.toNat_of_nonneg (by have := abs_le.1 (aux_sym_9946 j i); omega), Units.val_zpow_eq_zpow_val, Units.val_neg,
      zpow_one_add₀ (neg_ne_zero.2 (aux_sym_5578 E j).ne_zero)]
  rw [← map_natCast E.ι, ← map_neg, ← map_mul, E.ι.injective.eq_iff, hc] at f
  replace f : (p : K) ^ (1 + H.wt b ⬝ᵥ m 0).toNat * c.1 = -(p : K) * _ := f
  rw [← E.aux_sym_7164.2.2.1, ← zpow_natCast, Int.toNat_of_nonneg (by have := abs_le.1 (aux_sym_9946 0 b); omega), zpow_one_add₀ E.ϖ.ne_zero, mul_assoc,
    neg_mul_comm, mul_right_inj' E.ϖ.ne_zero, ← neg_eq_iff_eq_neg] at f
  rw [AuxNs4060.aux_sym_9569, mul_diagonal, ← f, dotProduct_neg, Units.val_zpow_eq_zpow_val, _root_.zpow_neg, neg_mul, mul_right_comm,
    mul_inv_cancel₀ (zpow_ne_zero _ E.ϖ.ne_zero), one_mul]
  exact neg_mem c.2
end aux_sym_6671.aux_sym_5566.AuxNs3190
