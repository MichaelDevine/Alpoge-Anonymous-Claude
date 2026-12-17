import Proofs.Derivation.DerivationMvpolyPolyLe6
import Proofs.MvPolynomial.MvpolyMatrixRingHom37
import Proofs.MvPolynomial.MvpolyPolyMatrix228
import Proofs.Matrix.MatrixDetLinearMapEq19

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_9728.aux_sym_10280
open Matrix aux_sym_6671.Z.AuxNs34 aux_sym_6671.aux_sym_6966 aux_sym_6671.aux_sym_6966.Q aux_sym_6671.aux_sym_2639.aux_sym_8648 aux_sym_6671.aux_sym_2962.K aux_sym_5432
open aux_sym_7836 (AuxNs34 aux_sym_83 aux_sym_3395)
open W (aux_sym_816 AuxNs173)
open aux_sym_2639 (AuxNs3832 submoduleLogCardDef AuxStruct232)
open aux_sym_10665 (auxDef_10560)
open aux_sym_10665.P (aux_sym_10006 aux_sym_10662 aux_sym_324)
open aux_sym_2962 (aux_sym_120)
variable {D : AuxStruct54}

theorem aux_lt_lem_67 (D : AuxStruct54) : ∃ Z : ℕ, ∀ γ ∈ D.aux_sym_5807 3, Z * aux_sym_10278.aux_sym_8639 D D.y₀ (aux_sym_47 γ D.y₀ - D.y₀) < 1 → γ = 1 := by
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨C, C0, h⟩ := aux_sym_10665.P.norm_le_lem_318 (D := D) L.aux_lem_25823
  obtain ⟨T, hT⟩ := exists_nat_ge (C * ((1 + ‖D.y₀‖) * (1 + (1 + ‖D.y₀‖))))
  have fin : {A : aux_sym_5046 D.n ℤ | ∀ i, A i ∈ {a : Fin D.n → ℤ | ∀ j, a j ∈ Set.Icc (-T : ℤ) T}}.Finite :=
    .pi' fun _ => .pi' fun _ => Set.finite_Icc _ _
  obtain ⟨c, c0, hc⟩ := ((isCompact_sphere 0 1).union ((fin.image fun A => A.map (Int.cast : ℤ → ℝ) *ᵥ D.y₀ - D.y₀).diff
    (t := {0})).isCompact).exists_forall_le' (f := aux_sym_10278.aux_sym_8639 D D.y₀) (a := 0)
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn fun v m =>
      (L.aux_lem_13689 D.mem).dotProduct_mulVec_pos (m.elim (fun a z => by simp [z] at a) (·.2))
  obtain ⟨Z, aux_sym_5944⟩ := exists_nat_ge c⁻¹
  refine ⟨Z, fun γ g l => by_contra fun n => l.not_ge (le_trans ?_ (mul_le_mul aux_sym_5944 (?_ : c ≤ _) c0.le Z.cast_nonneg))⟩
  · exact (inv_mul_cancel₀ c0.ne').ge
  obtain l | l := le_total ‖aux_sym_47 γ D.y₀ - D.y₀‖ 1
  · refine hc _ (.inr ⟨⟨γ.1, fun i j => abs_le.1 (Int.cast_le (R := ℝ).1 ?_), rfl⟩, fun z =>
      n (aux_eq_lem_6913 g (one_mem _) aux_sym_3129 ((sub_eq_zero.1 z).trans (aux_sym_324 _).symm))⟩)
    rw [Int.cast_abs, Int.cast_natCast]
    refine (h γ (aux_sym_298.aux_sym_9507.aux_lem_7335 g) _ aux_sym_3129 i j).trans (le_trans ?_ hT)
    have := norm_le_norm_sub_add (aux_sym_47 γ D.y₀) D.y₀
    gcongr; linarith
  generalize aux_sym_47 γ D.y₀ - D.y₀ = v at l
  have v0 : ‖v‖ ≠ 0 := (one_pos.trans_le l).ne'
  have := hc (‖v‖⁻¹ • v) (.inl (by simp [norm_smul, v0]))
  rw [← smul_inv_smul₀ v0 v, aux_sym_10278.aux_sym_8639, mulVec_smul, smul_dotProduct, dotProduct_smul]
  exact this.trans (le_trans (le_mul_of_one_le_left (c0.le.trans this) l) (le_mul_of_one_le_left
    (mul_nonneg (norm_nonneg _) (c0.le.trans this)) l))
theorem aux_sym_347 (cn : auxDef_10560) (D : AuxStruct54) : ∃ Z : ℕ, ∀ Γ N, aux_sym_2639.AuxNs5727 D Γ N → ∃ Ξ : Finset _, Γ.relIndex (D.aux_sym_5807 3) ≤ Ξ.card ∧ AuxNs3832 D Γ Z Ξ := by
  classical
  refine (aux_lt_lem_67 D).imp fun Z h Γ N l => ?_
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨Q, _, r, r1, r2, aux_sym_1252⟩ := aux_sym_5990 l.1 l.2.2.1 (le_refl (D.aux_sym_5807 3))
  refine ⟨Finset.univ.image fun q => aux_sym_47 (r q) D.y₀, ?_, fun y m => ?_⟩
  · rw [Finset.card_image_of_injective _ fun q q' e => aux_sym_1252 q q' (by
      rw [aux_eq_lem_6913 (r1 q) (r1 q') aux_sym_3129 e, mul_inv_cancel]; exact one_mem _), Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective (fun q => QuotientGroup.mk ⟨_, inv_mem (r1 q)⟩) (QuotientGroup.forall_mk.2 fun γ =>
      (r2 _ (inv_mem γ.2)).imp fun q a => (QuotientGroup.eq.2 a).symm)
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m
  refine ⟨aux_sym_3705 (r1 q) aux_sym_3129, fun y' m' γ g o => ?_⟩
  obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 m'
  have e := h _ (mul_mem (inv_mem (r1 q)) (mul_mem (l.2.2.2 g) (r1 q'))) (lt_of_eq_of_lt (congrArg _
    (((aux_sym_10278.A.aux_lem_20006 (aux_lem_27576 cn (r1 q))).aux_sym_8639 (a' := D.y₀) (m' := D.mem) _ _).symm.trans (congrArg _ ((mulVec_sub _ _ _).trans
      (congrArg (· - _) ((aux_sym_10662 _ _ _).symm.trans (by rw [mul_inv_cancel_left, aux_sym_10662]))))))) o)
  rw [inv_mul_eq_one] at e
  obtain rfl := aux_sym_1252 q q' (by rwa [e, mul_inv_cancel_right])
  exact ⟨right_eq_mul.1 e, rfl⟩
set_option maxHeartbeats 800000 in
theorem aux_sym_228 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_10256 : F.aux_sym_3740) (cls : auxDef_6581) {p j : ℕ} (E : ℕ) (pp : p.Prime) (c : Nat.Coprime 3 p) {G}
    (g : D.AuxStruct153 3 j G) (n : ∃ y ∈ D.X, G y ≠ 0) : ∃ m ≤ E ^ (2 * D.n ^ 2), ∃ f, D.AuxStruct153 3 (j * m) f ∧ (∃ y ∈ D.X, f y ≠ 0) ∧
      ∀ a ∈ aux_sym_995 D p E 3, ∀ y ∈ D.X, G (aux_sym_816 a y) = 0 → f y = 0 := by
  classical
  obtain ⟨ch, -⟩ := aux_sym_1771 D
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨t, ⟨t1, t2, aux_sym_9222⟩, aux_sym_6281⟩ := exists_minimalFor_of_wellFoundedLT _ Finset.card (cls D p E 3 pp c).2
  have un : ∀ a ∈ t, ∀ b ∈ t, ∀ γ ∈ D.aux_sym_5807 3, a = aux_sym_3395 γ.1 * b → a = b := fun a u b v γ w e => by_contra fun n =>
    (Finset.card_erase_lt_of_mem u).not_ge (aux_sym_6281 ⟨Finset.card_erase_le.trans t1, fun _ m => t2 (Finset.mem_of_mem_erase m),
      fun g m => by
        obtain ⟨δ, d, g₀, m₀, rfl⟩ := aux_sym_9222 g m
        obtain rfl | o := eq_or_ne g₀ a
        · exact ⟨δ * γ, mul_mem d w, b, Finset.mem_erase.2 ⟨Ne.symm n, v⟩, by rw [aux_eq_lem_7136, mul_assoc, ← e]⟩
        · exact ⟨δ, d, g₀, Finset.mem_erase.2 ⟨o, m₀⟩, rfl⟩⟩ Finset.card_erase_le)
  have aux_sym_5026 := fun a : t => aux_lem_963 (aux_lem_15139 (t2 a.2))
  have aux_sym_5355 : ∀ s : Finset t, ∏ a ∈ s, aux_sym_120 D (aux_sym_4062 a.1) j G ∈ aux_sym_10006 D := fun s =>
    prod_mem fun a _ => aux_mem_lem_2018 cn L.aux_lem_25823 L.aux_lem_31058 ch (aux_sym_5026 a) g.1
  refine ⟨t.card, t1, ∏ a : t, aux_sym_120 D (aux_sym_4062 a.1) j G, ⟨aux_sym_5355 _, fun γ w y m => ?_⟩, ?_, fun a' u' y m z => ?_⟩
  · choose δ d π q e using fun a : t => aux_sym_9222 _ (aux_lem_9173 (one_mem _) w ((one_mul γ).symm ▸ w) (t2 a.2))
    simp only [show aux_sym_5088 (1 : aux_sym_5527 D.n) = 1 from map_one (aux_sym_7081 _), one_mul] at e
    rw [Finset.prod_apply, Finset.prod_apply, pow_mul, ← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Fintype.prod_bijective (fun a : t => (⟨π a, q a⟩ : t)) (Finite.injective_iff_bijective.1 fun a b o => Subtype.ext
      (un _ a.2 _ b.2 _ (mul_mem (d a) (inv_mem (d b))) ?_)) _ _ fun a => aux_eq_lem_7745 cn (aux_sym_5026 a) (aux_sym_5026 ⟨_, q a⟩) w (by
        rw [← aux_eq_lem_9447, ← aux_eq_lem_9447, ← L.aux_eq_lem_15563, ← L.aux_eq_lem_15563]; exact congrArg aux_sym_4062 (e a)) (g.2 _ (d a)) m
    rw [← mul_one a.1, ← mul_one b.1, ← aux_eq_lem_11171 γ, ← mul_assoc, ← mul_assoc b.1, e, e, show π a = π b from congrArg Subtype.val o,
      aux_eq_lem_7136, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (aux_sym_3395 (δ b)⁻¹.1), aux_eq_lem_12538, one_mul]
  · have ir := (aux_sym_10256 D ⊤ D.y₀ ⟨aux_sym_3129, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩).2.2.2.2.2.2.2.1
    induction (Finset.univ : Finset t) using Finset.induction_on with
    | empty => exact ⟨_, aux_sym_3129, one_ne_zero⟩
    | insert a s o ih =>
      by_contra! z
      obtain ⟨b, m', n⟩ := n
      obtain ⟨y, m, rfl⟩ := (L.matrix_subset_lem (aux_lem_15139 (t2 a.2))).2 m'
      exact (ir _ _ (aux_mem_lem_2018 cn L.aux_lem_25823 L.aux_lem_31058 ch (aux_sym_5026 a) g.1).1 (aux_sym_5355 s).1 fun y m =>
        (congrFun (Finset.prod_insert o) y).symm.trans (z y m.1)).elim (fun u => n ((aux_lem_10364 cn (aux_sym_5026 a) m).1 (u y ⟨m, L.aux_lem_29828⟩)))
        fun u => ih.elim fun y v => v.2 (u y ⟨v.1, L.aux_lem_29828⟩)
  obtain ⟨δ, d, a, u, rfl⟩ := aux_sym_9222 a' u'
  have := g.2 δ⁻¹ (inv_mem d) (aux_sym_47 δ (aux_sym_816 a y)) (aux_sym_3705 d ((t2 u).1.2 y m))
  rw [aux_eq_lem_8987, aux_eq_lem_5900] at z
  rw [aux_sym_2902.aux_sym_3653, z, mul_zero] at this
  rw [Finset.prod_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨a, u⟩ : t)) ((aux_lem_10364 (f := G) (k := j) cn (aux_sym_5026 ⟨a, u⟩) m).2 this)
theorem aux_decl_322 {X : ℝ} {A M E b n : ℕ} (h : 2 ≤ X) (hA : Real.log A ≤ X) (hM : Real.log M ≤ X) (hE : (E : ℝ) ≤ X)
    (l : n ≤ A * M ^ b + A * E ^ b) : Real.log (1 + n) ≤ (b + 2) * X := by
  have e := Real.add_one_le_exp X
  have a1 := Real.le_exp_of_log_le hA
  have a2 := Real.le_exp_of_log_le hM
  have a3 : (E : ℝ) ≤ Real.exp X := by linarith
  have aux_sym_6438 : (n : ℝ) ≤ Real.exp X * Real.exp X ^ b + Real.exp X * Real.exp X ^ b := (Nat.cast_le.2 l).trans (by push_cast; gcongr)
  have aux_sym_6135 := one_le_mul_of_one_le_of_one_le (show 1 ≤ Real.exp X by linarith) (one_le_pow₀ (show 1 ≤ Real.exp X by linarith) (n := b))
  rw [Real.log_le_iff_le_exp (by positivity), add_mul, Real.exp_add, Real.exp_nat_mul, two_mul, Real.exp_add]
  nlinarith
def aux_sym_6520 {R : Type} [CommSemiring R] (c : ℕ) (U : R) : R :=
  U * (4 * U ^ 2 * U + (U * ((4 * U ^ 2) ^ c + 4 * U ^ 2 * (3 * U)) + 4 * U ^ 2 * U)) * U
theorem aux_lem_805 {U n k' w₁ w₂ J T r : ℝ} {c : ℕ} (aux_sym_9513 : 2 ≤ U) (aux_sym_9461 : 0 < J) (aux_sym_5270 : 0 ≤ k') (a1 : 0 ≤ w₁) (a2 : 0 ≤ w₂) (aux_sym_8380 : 0 ≤ T)
    (aux_sym_6612 : 0 ≤ r) (hn : n ≤ U) (hk : k' ≤ J * (4 * U ^ 2)) (h1 : w₁ ≤ U) (h2 : w₂ ≤ U) (hT : T ≤ U) (hr : r ≤ U) :
    n * (k' * w₂ + (w₁ * (J * (4 * U ^ 2) ^ c + k' * (U + 2 * r)) + k' * U)) * T < J * (⌊aux_sym_6520 c U⌋₊ + 1) :=
  calc _ ≤ U * (J * (4 * U ^ 2) * U + (U * (J * (4 * U ^ 2) ^ c + J * (4 * U ^ 2) * (U + 2 * U)) + J * (4 * U ^ 2) * U)) * U := by
        gcongr
    _ = J * aux_sym_6520 c U := by rw [aux_sym_6520]; ring
    _ < _ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) aux_sym_9461

set_option maxHeartbeats 1000000 in
theorem aux_lem_756 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_10256 : F.aux_sym_3740) (S : aux_sym_10109) : auxDef_7626 S := by
  intro aux_sym_6602 aux aux_sym_10691 h_step_50843 pl lp cls aux_sym_6987 _ D₀ D ι _ cr
  classical
  by_cases al : aux_sym_9507 (S.C D₀)
  swap
  · exact ⟨0, fun X _ _ _ _ _ x _ _ _ _ _ _ _ _ aux_sym_3843 => (al ⟨x, (aux_sym_3843 x (.inl rfl)).1.1, X,
      aux_lem_29198 (aux_sym_3843 x (.inl rfl)).1.1 (aux_sym_3843 x (.inl rfl)).2⟩).elim⟩
  obtain ⟨⟨c₁, aux_sym_6602⟩, ⟨c₂, aux⟩, ⟨c₃, lp⟩, Z, fb⟩ := And.intro (aux_sym_6602 D₀ cr al D.n) (And.intro (aux D.n) (And.intro (lp D₀ cr) (aux_sym_347 cn D)))
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨h_step_13067, -⟩, -⟩, -⟩ := cr
  obtain ⟨b, hb⟩ : ∃ b, b = 3 * D₀.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (b + 3 + 1) * (c₁ + c₃ + Z + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := A.aux_sym_5331 ((4 * .X ^ 2 + .X + (2 * (aux_sym_6520 c₂ .X + 1) + 1)) ^ c₂)
  obtain ⟨e', aux_sym_7719⟩ := A.aux_sym_5331 ((4 * (.X ^ κ) ^ 2 * .X) ^ c₂ * .X ^ (2 * D.n ^ 2))
  simp only [aux_sym_6520, map_pow, map_add, map_mul, map_one, map_ofNat, Polynomial.aeval_X] at he aux_sym_7719
  refine ⟨κ * e + e', fun X Γ N M A k x y p v E d s0 aux_sym_9989 _ pt _ hX cp st _ aux_sym_1303 aux_sym_7269 => ?_⟩
  obtain ⟨A', s0, i0, sub⟩ : ∃ A', submoduleLogCardDef Γ M A' D.n X ∧ ι ∈ A' ∧ A ⊆ A' := ⟨_, s0, Finset.mem_insert_self _ _, Finset.subset_insert _ _⟩
  obtain ⟨h_step_31792, aux_sym_9054, lv, aux_sym_5471, aux_sym_2908, aux_sym_966, ι', Y₀, h_step_15062, aux_sym_4378, hA⟩ := id s0
  obtain ⟨⟨aux_sym_3843, hx⟩, aux_sym_10818, hy⟩ := And.intro (pt x (.inl rfl)) (pt y (.inr rfl))
  have aux_sym_7466 : AuxNs34 p (M ^ 3) := ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), cp.pow_left 3⟩
  have aux_sym_5432 := aux_lt_lem_1317 st
  have aux_sym_549 : (Module.finrank ℚ k + E : ℝ) ≤ X := (le_add_of_nonneg_right p.cast_nonneg).trans hX
  have aux_sym_9697 : (E : ℝ) ≤ X := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans aux_sym_549
  obtain ⟨-, s₁, n₁, m₁, e₁⟩ := cls D₀ p E _ v.hp.1 aux_sym_7466.2.2
  obtain ⟨Q, _, r, r1, r2, aux_sym_1252⟩ := aux_sym_5990 aux_sym_7466.1 (le_refl (D₀.aux_sym_5807 (M ^ 3))) (le_refl (D₀.aux_sym_5807 3))
  have aux_sym_5078 : Fintype.card Q ≤ M ^ b := by
    haveI : NeZero (M ^ 3) := ⟨aux_sym_7466.1.ne'⟩
    refine (Fintype.card_le_of_injective (fun q => (r q).1.map (Int.cast : ℤ → ZMod (M ^ 3))) fun q q' o => aux_sym_1252 q q'
      ((aux_iff_lem_611 (r1 q) (r1 q')).2 (aux_sym_2902.aux_lem_1067.2 o))).trans_eq ?_
    exact (show _ = ((M ^ 3) ^ D₀.n) ^ D₀.n from Fintype.card_fun.trans (by simp)).trans (by rw [hb, ← pow_mul, ← pow_mul, sq])
  have aux_sym_8729 : 1 ≤ X := one_le_two.trans aux_sym_5471
  have aux_sym_10153 : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (b + 3 : ℕ) * X + 2 → j ≤ c₁ + c₃ + Z + 1 → t ^ j ≤ X ^ κ := fun t j t0 l l' => by
    rw [hκ, pow_mul]
    exact (pow_le_pow_left₀ t0 (l.trans (by
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_right (aux_sym_1023 aux_sym_5471 (b + 3)) (zero_le_one.trans aux_sym_8729)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ aux_sym_8729) l')
  replace aux_sym_7269 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_8729 (Nat.le_add_right _ e')) d.cast_nonneg).trans_lt aux_sym_7269
  have UW : X ^ κ ≤ (N + X) ^ κ := pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left N.cast_nonneg) κ
  rw [pow_mul] at aux_sym_7269
  generalize X ^ κ = U at aux_sym_7269 aux_sym_10153 UW
  push_cast at aux_sym_10153
  have aux_sym_768 : 0 ≤ b * X := by positivity
  have aux_sym_7238 : X ≤ U := (pow_one X).symm.trans_le (aux_sym_10153 X 1 (by linarith) (by linarith) (by omega))
  have aux_sym_1437 : (Z : ℝ) ≤ U := le_trans (by exact_mod_cast Z.lt_two_pow_self.le) (aux_sym_10153 2 Z zero_le_two (by linarith) (by omega))
  have aux_sym_9513 := aux_sym_5471.trans aux_sym_7238
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨ρ, w, z, em, aux_sym_9445, ch, w₁, w₂, lw, pb⟩ := aux_sym_6602 D ι' Y₀ h_step_31792 aux_sym_9054 h_step_15062
  have aux_sym_6170 : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (aux_sym_10153 (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have aux_sym_6430 := aux_sym_6170 ρ (le_add_self.trans em.pos.2.2.2.2)
  have h_step_23976 := aux_sym_6170 w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A', aux_sym_5800 ((S.C D₀).θ 3) z α w₁ w₂ U := fun α i => by
    obtain ⟨p1, p2, aux_sym_838, -, f, aux_sym_2364, aux_sym_7726, aux_sym_8279⟩ := pb _ _ (hA α i).1 (hA α i).2.1 lv.1
    have := Real.log_natCast_nonneg M
    exact ⟨p1, p2, aux_sym_838, by linarith, f, aux_sym_2364, aux_sym_7726, fun i => aux_lem_11839 (aux_sym_8279 i) (aux_sym_10153 _ _ (by positivity) (by linarith) (by omega))
      fun _ _ => rfl⟩
  obtain ⟨P₀, hP, aux_sym_6792⟩ : ∃ P₀ : Finset _, (∀ b, b ∈ P₀ ↔ ∃ α ∈ A', ∃ q, aux_sym_816 α (aux_sym_47 (r q) x) = b) ∧ P₀.card ≤ A'.card * M ^ b :=
    ⟨Finset.image₂ (fun α q => aux_sym_816 α (aux_sym_47 (r q) x)) A' Finset.univ, fun b => by simp,
      (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ aux_sym_5078)⟩
  obtain ⟨P₁, hP', h_step_13564⟩ : ∃ P₁ : Finset _, (∀ b, b ∈ P₁ ↔ ∃ α ∈ A', ∃ g ∈ s₁, aux_sym_816 α (aux_sym_816 g y) = b) ∧ P₁.card ≤ A'.card * E ^ b :=
    ⟨Finset.image₂ (fun α g => aux_sym_816 α (aux_sym_816 g y)) A' s₁, fun b => Finset.mem_image₂, (Finset.card_image₂_le _ _ _).trans
      (Nat.mul_le_mul_left _ (n₁.trans (Nat.pow_le_pow_right aux_sym_5432 (by omega))))⟩
  have h_step_47680 : ↑(P₀ ∪ P₁) ⊆ D.X := fun b m => (Finset.mem_union.1 m).elim
    (fun m => let ⟨α, i, q, e⟩ := (hP b).1 m; e ▸ (pb α i).1.2 _ (aux_sym_3705 (r1 q) aux_sym_3843.1))
    fun m => let ⟨α, i, _, q, e⟩ := (hP' b).1 m; e ▸ (pb α i).1.2 _ ((m₁ q).1.2 _ aux_sym_10818.1)
  have h_step_36382 := aux_decl_322 aux_sym_5471 aux_sym_966 aux_sym_2908 aux_sym_9697 ((Finset.card_union_le _ _).trans (add_le_add aux_sym_6792 h_step_13564))
  obtain ⟨s, 𝔇, β, h, cs, wr⟩ := ch _ h_step_47680
  have aux_sym_7933 : 0 ≤ Real.log (1 + (P₀ ∪ P₁).card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  replace cs := of_complex_lem_932 cs (aux_sym_10153 _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := mem_of_complex_lem_187 cs
  have hp : ∀ b ∈ P₀, AuxNs173 (4 * U ^ 2) (s b) := fun b m => by
    have aux_sym_1718 := h_step_47680 (Finset.mem_union_left _ m)
    obtain ⟨α, i, q, rfl⟩ := (hP b).1 m
    obtain ⟨t, t0, o⟩ := aux_lem_1605 (aux_sym_5404 (S.C D₀)) (r1 q) aux_sym_3843.1
    obtain ⟨n0, u, u0, a⟩ := aux_lem_29198 aux_sym_3843.1 hx
    exact of_complex_lem_275 (hs _ aux_sym_1718 _ ((pl _ _ _ _ _ _ _ _ _ _ (pb α i)).1 _ (aux_sym_3705 (r1 q) aux_sym_3843.1) X (by linarith) (aux_lem_28492 em aux_sym_1718)
      ⟨o ▸ smul_ne_zero t0 n0, u / t, div_ne_zero u0 t0, fun i => by
        rw [o, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ t0]; exact a i⟩))
      (by nlinarith [mul_le_mul h_step_23976 aux_sym_7238 (by linarith) (by linarith)])
  obtain ⟨h_step_14826, l', fr⟩ := fb Γ N aux_sym_9989
  have aux_sym_3389 := (hP _).2 ⟨ι, i0, (r2 1 (one_mem _)).choose, rfl⟩
  have h_step_35490 : Real.log N ≤ X := (Real.log_le_log (Nat.cast_pos.2 aux_sym_9989.1) (Nat.cast_le.2 (Nat.le_of_dvd lv.1 ‹_›))).trans aux_sym_2908
  obtain ⟨K, K0, F, aux_sym_5389, aux_sym_543, aux_sym_3399, aux_sym_1508, aux_sym_5985⟩ := aux D Γ N w _ (4 * U ^ 2) s 𝔇 β h aux_sym_9054 ⟨⟨ρ, _, z, (aux_sym_6170 _ le_rfl).trans UY, em, aux_sym_9445,
    of_complex_lem_932 cs UY⟩, wr, aux_sym_9989, by linarith, by linarith, h_step_47680, _, Finset.mem_union_left _ aux_sym_3389, hp _ aux_sym_3389⟩
    (P₀.filter (· ∈ AuxStruct232 S k y x M A)) ((Finset.filter_subset _ _).trans Finset.subset_union_left) h_step_14826 d Z _
    (2 * (⌊aux_sym_6520 c₂ U⌋₊ + 1) + 1) 0 (fun b m => hp b (Finset.mem_filter.1 m).1)
    (aux_sym_1303.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b (Finset.mem_filter.1 m).2⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ aux_sym_6520 c₂ U by rw [aux_sym_6520]; positivity)
        push_cast
        gcongr
        exact this) (he U aux_sym_9513)) d.cast_nonneg) aux_sym_7269)
  have aux_sym_6249 : ∀ α ∈ A', ∀ δ ∈ D₀.aux_sym_5807 (M ^ 3), ∃ γ ∈ Γ, ∀ u, aux_sym_816 α (aux_sym_47 δ u) = aux_sym_47 γ (aux_sym_816 α u) :=
    fun α i δ q => ((aux_sym_10691 D₀ D _ X Γ M A' h_step_13067 s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun u => by
      rw [← aux_eq_lem_5900, ← aux_eq_lem_8987, o.2, aux_eq_lem_8987, aux_eq_lem_5900]⟩
  have aux_sym_4865 : ∀ α ∈ A, ∃ g ∈ s₁, aux_sym_83 D F (aux_sym_816 α (aux_sym_816 g y)) K := fun α i => by
    by_contra! no
    obtain ⟨k', G, aux_sym_3262, aux_sym_6904, aux_sym_3888, h_step_2443, h_step_15509⟩ := aux_sym_1508 K (s₁.image fun g => aux_sym_816 α (aux_sym_816 g y)) (fun b m => Finset.mem_union_right _
      ((hP' b).2 ⟨α, sub i, Finset.mem_image.1 m⟩)) fun b m => let ⟨g, a, e⟩ := Finset.mem_image.1 m; e ▸ no g a
    obtain ⟨ψ, h1, h2, h3⟩ := (pl _ _ _ _ _ _ _ _ _ _ (pb α (sub i))).2 _ _ G aux_sym_6904.1.1 ((aux_sym_6987 _ _ _ _ _ _ _ _ _ _ z one_pos aux_sym_3888).1 sz)
    obtain ⟨g, c, -, z0⟩ := lp X _ _ k x y p v E 1 _ ((K + K) * (⌊aux_sym_6520 c₂ U⌋₊ + 1)) (fun _ => ψ) aux_sym_7466 aux_sym_3843 aux_sym_10818 hy aux_sym_549 (by positivity) st
      (fun _ => ⟨h1, h2⟩) (fun γ c t t' g1 g2 cg => by
        obtain ⟨q, a⟩ := r2 γ c
        obtain ⟨γ', c', e1⟩ := aux_sym_6249 α (sub i) _ a
        have aux_sym_1718 := aux_sym_3705 c aux_sym_3843.1
        refine ⟨0, (h3 _ aux_sym_1718).2 _ (h_step_15509 _ ((pb α (sub i)).1.2 _ aux_sym_1718) _ ?_)⟩
        change aux_sym_83 D F (aux_sym_816 α _) _
        rw [← inv_mul_cancel_right γ (r q), aux_sym_10662, e1]
        exact ((h_step_50843 D).2.2 Γ lv.2.2.2 _ F aux_sym_5389 γ' c' _ ((pb α (sub i)).1.2 _ (aux_sym_3705 (r1 q) aux_sym_3843.1)) _).2 ((congrArg _ (by ring)).mp
          (aux_sym_543 _ (Finset.mem_filter.2 ⟨(hP _).2 ⟨α, sub i, q, rfl⟩, α, i, r q, r1 q, t, t', g1, g2,
            aux_sym_2902.aux_lem_30736 (aux_sym_2902.aux_sym_6724 aux_sym_2902.aux_sym_6933 (aux_sym_2902.aux_lem_4726 ((aux_iff_lem_611 c (r1 q)).1 a))) cg, rfl⟩)))) (by
        have := aux_lem_805 (c := c₂) aux_sym_9513 (show (0 : ℝ) < K + K by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg
          (by positivity) ρ.cast_nonneg (aux_sym_8729.trans aux_sym_7238) aux_sym_3262 (aux_sym_6170 w₁ (le_self_add.trans lw)) h_step_23976
          (aux_sym_10153 (X + 2) c₃ (by positivity) (by linarith) (by omega)) aux_sym_6430
        push_cast
        simpa only [mul_one] using this)
    replace z0 := (h3 _ (c.1.2 _ aux_sym_10818.1)).1 z0
    obtain ⟨δ, c1, g, m, rfl⟩ := e₁ g c
    obtain ⟨γ, c2, e1⟩ := aux_sym_6249 α (sub i) δ c1
    have := aux_sym_6904.2 γ⁻¹ (inv_mem c2) _ (aux_sym_3705 (lv.2.2.2 c2) (h_step_47680 (Finset.mem_union_right _ ((hP' _).2 ⟨α, sub i, g, m, rfl⟩))))
    rw [aux_sym_2902.aux_sym_3653, ← e1, ← aux_eq_lem_5900 δ, ← aux_eq_lem_8987 (aux_sym_3395 δ.1), show G (aux_sym_816 α (aux_sym_816 (aux_sym_3395 δ.1 * g) y)) = 0 from z0, mul_zero] at this
    exact h_step_2443 _ (Finset.mem_image_of_mem _ m) this
  obtain ⟨j, G, aux_sym_7167, g1, g2, aux_sym_8244⟩ := aux_sym_5985 (by_contra fun o => (aux_sym_3399 h_step_14826 (fun b m => ⟨1, one_mem _, b, m, (aux_sym_324 b).symm⟩) l' fr).elim
    fun b a => a.2 (aux_sym_9728.A.aux_lem_32089 (f := fun _ => 0) (fun y m => (not_not.1 fun u => o ⟨y, m, u⟩).symm) (Asymptotics.isBigO_zero _ _)))
  obtain ⟨m, m1, f, f1, f2, aux_sym_2616⟩ := aux_sym_228 cn aux_sym_1771 aux_sym_10256 cls E v.hp.1 (cp.coprime_dvd_left lv.2.1) g1 g2
  have aux_sym_3759 : (0 : ℝ) ≤ N := N.cast_nonneg
  refine ⟨_, f, le_trans ?_ ((aux_sym_7719 _ (by linarith)).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))), f1, f2,
    fun α i => ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul (aux_sym_7167.trans (by gcongr; linarith)) ((Nat.cast_le.2 m1).trans (by rw [Nat.cast_pow]; gcongr; linarith))
      m.cast_nonneg (by positivity)
  obtain ⟨g, a, o⟩ := aux_sym_4865 α i
  obtain ⟨g', a', e1⟩ := (aux_sym_10691 D₀ D _ X Γ M A' h_step_13067 s0 α (sub i)).2 p E v.hp.1 cp g (m₁ a)
  obtain ⟨t, rfl⟩ := lv.2.1
  refine aux_sym_2616 g' ⟨a'.1, a'.2.1, aux_iff_lem_1045.2 ((aux_iff_lem_1045.1 a'.2.2).imp fun _ ⟨T, u, u'⟩ => ⟨_, nsmul_mem u t, u'.trans (mul_smul _ _ _)⟩)⟩ _
    ((pb α (sub i)).1.2 _ aux_sym_10818.1) ?_
  rw [← aux_eq_lem_8987, ← e1, aux_eq_lem_8987]
  exact aux_sym_8244 _ (Finset.mem_union_right _ ((hP' _).2 ⟨α, sub i, g, a, rfl⟩)) o

end aux_sym_6671.aux_sym_9728.aux_sym_10280
