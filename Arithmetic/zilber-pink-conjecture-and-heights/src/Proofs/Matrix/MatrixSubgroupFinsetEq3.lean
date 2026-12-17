import Proofs.Matrix.MatrixLinearMapSubgroupMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix aux_sym_6671.L
open W (aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831 aux_sym_995 aux_sym_5458 auxDef_194)
open N.A (aux_sym_6353 AuxStruct67 aux_sym_6424 Dual aux_sym_1473 aux_sym_1601 aux_sym_8744 aux_iff_lem_1007 le_of_submodule_lem_3 aux_lem_4307 aux_mem_lem_2727 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863 aux_sym_3334 aux_sym_1750 aux_decl_511)
open scoped N.aux_sym_10325
variable {n : ℕ} {D : AuxStruct54}

theorem aux_eq_lem_4940 (γ : aux_sym_5527 n) : aux_sym_1372 (aux_sym_3395 γ) = aux_sym_7426 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_eq_lem_1740 (A B : aux_sym_5046 n ℚ) : aux_sym_1372 (A * B) = aux_sym_1372 A * aux_sym_1372 B := aux_eq_lem_15563 A B

theorem aux_lem_173 {Γ : Subgroup (aux_sym_5527 D.n)} {Y : ℕ} (v : AuxNs5727 D Γ Y) : ∃ R : Finset (aux_sym_5527 D.n), R.card ≤ Y ∧ ∀ γ ∈ D.aux_sym_5807 3, ∃ δ ∈ R,
    δ ∈ D.aux_sym_5807 3 ∧ δ * γ ∈ Γ := by
  classical
  have : Finite (D.aux_sym_5807 3 ⧸ Γ.subgroupOf (D.aux_sym_5807 3)) := Nat.finite_of_card_ne_zero v.2.1.ne'
  have := Fintype.ofFinite (D.aux_sym_5807 3 ⧸ Γ.subgroupOf (D.aux_sym_5807 3))
  exact ⟨Finset.univ.image fun q : D.aux_sym_5807 3 ⧸ Γ.subgroupOf (D.aux_sym_5807 3) => (q.out⁻¹).1,
    Finset.card_image_le.trans ((Finset.card_univ.trans Nat.card_eq_fintype_card.symm).trans_le v.2.2), fun γ m =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, m⟩)), Subtype.prop _,
      by simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul] using
        QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := Γ.subgroupOf (D.aux_sym_5807 3)) (QuotientGroup.mk ⟨γ, m⟩))⟩⟩

theorem aux_lt_lem_1142 (w : auxDef_4082) : AuxNs1431 fun c D X => 0 < c ∧ ∀ Z y, AuxNs5263 D Z y → ∃ P, aux_sym_7659 D y P ((X + Z + 2) ^ c) := fun n =>
  let ⟨c, w⟩ := w n
  ⟨c + 1, fun D X l s d => ⟨c.succ_pos, fun Z y k =>
    have Y : (2 : ℝ) ≤ X + Z + 2 := le_add_of_nonneg_left (by positivity)
    (w D X l s d 3 Z y k).1.imp fun P a => ⟨k.1, Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero), fun i => by
      rw [aux_eq_lem_478, ← aux_eq_lem_9594]
      exact (a i).trans (aux_sym_5684 Y c.le_succ)⟩⟩⟩

theorem aux_lem_18042 (l : D.n ≤ n) {T : ℝ} (t : 2 ≤ T) : ∃ s : Finset (aux_sym_5046 D.n ℚ × aux_sym_3583 D.n ℝ),
    (s.card : ℝ) ≤ T ^ (e2 n + (aux_sym_2758 n + 3 * n + 4 + 3) * (3 * (n * n))) ∧ ∀ (B : ℕ) α x P, B ≤ T → D.AuxNs199 D α → matrixDef_334 B α →
      aux_sym_816 α x = x → aux_sym_7659 D x P T → ∃ γ ∈ D.aux_sym_5807 3, ∃ p ∈ s, p.1 * aux_sym_3395 γ = aux_sym_3395 γ * α ∧ aux_sym_816 p.1 p.2 = p.2 ∧ aux_sym_995 D (1 / B) p.2 (aux_sym_47 γ x) := by
  classical
  obtain ⟨S, c1, c2⟩ := aux_sym_205 l t (A := {p : (aux_sym_5046 D.n ℚ × aux_sym_3583 D.n ℝ) × aux_sym_5527 D.n × ℕ // aux_sym_7659 D p.1.2 p.2.1 T ∧ N.AuxNs120 D (aux_sym_1372 p.1.1) ∧
      aux_sym_1372 p.1.1 *ᵥ p.1.2 = p.1.2 ∧ p.2.2 ≤ T ∧ ∀ i j, (p.1.1 i j).den ∣ p.2.2}) (ι := Fin 3 × Fin D.n × Fin D.n)
    (·.1.1.2) (·.1.2.1) (·.2.1) (fun a p => ![(a.1.2.2 : ℝ), (aux_sym_490 a.1.2.1).repr ((a.1.2.2 : ℝ) • aux_sym_1372 a.1.1.1 *ᵥ aux_sym_490 a.1.2.1 p.2.1) p.2.2,
      T ^ (n + 2) * (aux_sym_490 a.1.2.1).repr a.1.1.2 p.2.1] p.1) (N := fun _ => T ^ (aux_sym_2758 n + 3 * n + 4))
    (fun _ => pow_nonneg (by linarith) _) (by
      rintro ⟨⟨⟨α, x⟩, P, q⟩, s, a, e, b, -⟩ ⟨c, i, j⟩
      have k := aux_le_lem_10494 t q.cast_nonneg (b.trans_eq (pow_one T).symm)
      fin_cases c
      · exact aux_sym_1303 t k (by omega)
      · have := aux_eq_lem_3448 a x (aux_sym_490 P i) (aux_sym_490 P i)
        rw [e] at this
        exact aux_sym_1303 t (s.aux_sym_1184 l ((aux_eq_lem_14344 _ _).trans_le (aux_lem_2302 t k (this.trans_le (s.aux_sym_62 i)) ((aux_sym_1771 s.1).aux_sym_4426 _))) j) (by omega)
      · exact aux_sym_1303 t (s.aux_sym_283 l _ i) (by omega))
  refine ⟨S.image (·.1.1), (Nat.cast_le.2 Finset.card_image_le).trans (c1.trans ?_), fun B α x P b a ⟨q, q0, aux_sym_1323, d⟩ e s => ?_⟩
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact aux_lem_2302 t le_rfl (aux_le_lem_6680 t _ (by gcongr)) (by positivity)
  obtain ⟨⟨⟨⟨α', x'⟩, P', q'⟩, s', a', e', b', d'⟩, m, v, k⟩ := c2 ⟨((α, x), P, q), s, (aux_lem_29334 a).1, e, (Nat.cast_le.2 aux_sym_1323).trans b, d⟩
  dsimp only at v
  have r := aux_lem_11007 v
  refine ⟨_, v, _, Finset.mem_image_of_mem _ m, Matrix.map_injective (Rat.cast_injective (α := ℝ)) ((aux_eq_lem_1740 _ _).trans
    (.trans ?_ (aux_eq_lem_1740 _ _).symm)), e', s'.1, (aux_sym_1750 _ _ _).ge.trans (aux_lem_26977 (r.2 x s.1) (P := P') (sq_nonneg _)
      (R := fun _ => T ^ (n + 2)) (fun i => ?_) fun i => ?_).1⟩
  · rw [aux_eq_lem_4940]
    refine toLin'.injective ((aux_sym_490 P).ext fun i => (aux_sym_490 P').ext_elem fun j => ?_)
    have aux_sym_5336 : (q' : ℝ) = q := aux_eq_lem_14693 ⟨q', rfl⟩ ⟨q, rfl⟩ (k (0, i, j))
    have aux_sym_5555 := aux_eq_lem_14693 (aux_eq_lem_3465 (aux_mem_lem_1768 d' (aux_mem_lem_1109 i)) j) (aux_eq_lem_3465 (aux_mem_lem_1768 d (aux_mem_lem_1109 i)) j) (k (1, i, j))
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, aux_sym_5336] at aux_sym_5555
    simp only [toLin'_apply, ← mulVec_mulVec, aux_eq_lem_5197, aux_eq_lem_15972]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 q0.ne') aux_sym_5555
  · rw [aux_sym_47, aux_eq_lem_15972]
    exact k (2, i, i)
  · have aux_sym_9577 : (0 : ℝ) < B := Nat.cast_pos.2 (q0.trans_le aux_sym_1323)
    rw [← aux_eq_lem_5197 (P := P), aux_eq_lem_3448 r.1, one_div, inv_pow, le_inv_mul_iff₀ (pow_pos aux_sym_9577 2), ← pow_mul]
    exact (aux_lem_2302 t (aux_le_lem_10494 t aux_sym_9577.le (b.trans_eq (pow_one T).symm)) (aux_sym_5 l t ((aux_sym_1771 s.1).aux_sym_4426 _) (s.aux_sym_62 i))
      (mul_nonneg (sq_nonneg _) ((aux_sym_1771 s.1).aux_sym_4426 _))).trans (aux_sym_5684 t (by omega))

theorem aux_sym_4293 (w : auxDef_4082) : AuxNs539 := fun n => by
  classical
  obtain ⟨c, w⟩ := aux_lt_lem_1142 w n
  refine ⟨1 + c * (e2 n + (aux_sym_2758 n + 3 * n + 4 + 3) * (3 * (n * n))), fun D X l s d Γ Y B v => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have aux_sym_3389 : (0 : ℝ) ≤ B := B.cast_nonneg
  have t1 : (X + B + 2 : ℝ) ≤ (X + B + 2) ^ c := le_self_pow₀ (by linarith) c0.ne'
  obtain ⟨S, c1, c2⟩ := aux_lem_18042 l (T := (X + B + 2) ^ c) (by linarith)
  obtain ⟨R, r1, r2⟩ := aux_lem_173 v
  refine ⟨(R ×ˢ S).image fun p => (aux_sym_3395 p.1 * p.2.1 * aux_sym_3395 p.1⁻¹, aux_sym_47 p.1 p.2.2), Finset.card_image_le.trans ?_, fun α x a b e k => ?_⟩
  · rw [← pow_mul] at c1
    rw [Finset.card_product, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (le_trans (by exact_mod_cast c1) (Nat.pow_le_pow_left (show X + B + 2 ≤ _ by omega) _))
  obtain ⟨P, u⟩ := w B x k
  obtain ⟨γ, g, p, m, e1, e2, aux_sym_7858, aux_sym_755⟩ := c2 B α x P (by linarith) a b e u
  obtain ⟨δ, m', g', g2⟩ := r2 γ g
  have r := aux_lem_11007 g'
  refine ⟨_, g2, _, Finset.mem_image_of_mem _ (Finset.mk_mem_product m' m), ?_, ?_, r.2 _ aux_sym_7858, ?_⟩
  · show aux_sym_7426 ℚ δ * p.1 * aux_sym_7426 ℚ δ⁻¹ * aux_sym_7426 ℚ (δ * γ) = aux_sym_7426 ℚ (δ * γ) * α
    rw [mul_assoc, ← aux_eq_lem_4990, inv_mul_cancel_left, aux_eq_lem_4990, mul_assoc, mul_assoc]
    exact congrArg _ e1
  · show aux_sym_1372 _ *ᵥ aux_sym_7426 ℝ δ *ᵥ p.2 = aux_sym_7426 ℝ δ *ᵥ p.2
    rw [aux_eq_lem_1740, aux_eq_lem_1740, aux_eq_lem_4940, aux_eq_lem_4940, mulVec_mulVec, mul_assoc, (aux_eq_lem_10532 δ).2, mul_one, ← mulVec_mulVec]
    exact congrArg _ e2
  · rw [← aux_sym_1750, ← aux_eq_lem_3448 r.1, mulVec_sub] at aux_sym_755
    rw [← aux_sym_1750, aux_sym_122.aux_sym_10662]
    exact aux_sym_755

theorem aux_lem_7228 : aux_decl_950 := fun _ => aux_sym_4293

end aux_sym_6671.aux_sym_10278.U
