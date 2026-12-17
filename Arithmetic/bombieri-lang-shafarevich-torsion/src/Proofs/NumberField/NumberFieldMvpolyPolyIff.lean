import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace23
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace13
import Proofs.MvPolynomial.MvpolyCardCoeff2
import Proofs.MvPolynomial.MvpolyFinsetCard3
import Proofs.MvPolynomial.MvpolyMatrixDet19
set_option autoImplicit false

namespace AuxNs6005.AuxNs2719
open MvPolynomial AuxNs3482 AuxNs3482.B AuxNs3482.B.Z aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs333 NumberField
open Fintype (card)
open Module (finrank)
attribute [local irreducible] AuxNs3482.aux_sym_8248
variable {L τ κ Λ E : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype Λ] {g : ℕ}
theorem aux_sym_4076 {w : κ → L} {S : τ → κ} (F : AuxStruct302 g (w ∘ S) w) (c : card Λ ≤ g) {P} (b : aux_sym_388 g P) :
    ∃ W : MvPolynomial (Option (τ ⊕ Λ)) ℤ, aux_sym_388 (T 16 g) W ∧
      (∀ (Ω : Type) [Field Ω] (φ : L →+* Ω) (u : Λ → Ω), aeval (Sum.elim (φ ∘ w) u) (aux_sym_6682 S P W) = 0) ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] (a : Ω) (t : τ → Ω) (lam : Λ → ℚ), AlgebraicIndependent ℤ t →
        aeval (fun o : Option _ => o.elim a (Sum.elim t fun l => (lam l : Ω))) W = 0 → (a = 0 ↔ aeval (Sum.elim w fun l => (lam l : L)) P = 0) := by
  obtain ⟨K, _, _, -, φ, i⟩ := aux_sym_9845 (MvPolynomial Λ L)
  have I := AuxNs2719.gen (aux_iff_lem_877.1 F.1) i
  have n := F.2.1
  have a : ∀ l, aux_sym_9536 g (φ.comp C ∘ w ∘ S) (φ (C (w l))) := fun l => (F.2.2 l).imp fun H h => ⟨h.1, h.2.1, by
    have := aux_sym_5461 (φ.comp C) (fun o : Option τ => o.elim (w l) (w ∘ S)) H
    rw [h.2.2, map_zero, option_eq_lem_9] at this
    exact this.symm⟩
  obtain ⟨H, o, s, e⟩ := B.aux_sym_299 K _ _ (3 * g + 2) _ (Sum.elim (φ ∘ C ∘ w) (φ ∘ X)) _ ⟨aux_iff_lem_877.2 I, by simp only [Fintype.card_sum]; omega, by
    rintro (l | l)
    · refine aux_sym_3986 (f := Option.map .inl) (g := g) (Option.map_injective Sum.inl_injective) ?_ (by omega)
      exact (a l).imp fun H h => ⟨h.1, h.2.1, (congrArg (aeval · H) (_root_.funext (by rintro (_ | _) <;> rfl))).trans h.2.2⟩
    · exact ⟨X none - X (some (.inr l)), sub_ne_zero.2 (X_injective.ne (by simp)), aux_lem_8377 (aux_lem_2348 (aux_sym_768 _) (aux_sym_768 _)), by simp⟩⟩
    ⟨P, 1, aux_lem_8377 b, aux_sym_8407, by simp, by rw [map_one, one_mul]⟩
  obtain ⟨W, p, d, z⟩ := aux_sym_9431 o e
  have x : ∀ {j}, Le j (T 0 g) g := .aux_decl_256 (aux_le_lem_4708 0 g)
  have l : 3 * g + 2 ≤ T 2 g := aux_decl_769 2 0 (.add (.mul .aux_sym_373 x) .aux_sym_373)
  replace s : aux_sym_388 (T 11 g) H := aux_lem_8377 s (aux_le_lem_10082 l)
  refine ⟨W, aux_lem_8377 (g := 3 * (T 11 g + 1) ^ Nat.card (Option (τ ⊕ Λ)) + T 11 g) ⟨((totalDegree_le_of_dvd_of_isDomain d o).trans s.1).trans
    (Nat.le_add_left _ _), (aux_sym_2441 o d s.1).trans (by rw [pow_add 2]; exact Nat.mul_le_mul_left _ s.2)⟩ (aux_decl_769 5 11 (.add (.mul .aux_sym_373 (.pow
      (.add (.aux_decl_256 le_rfl) .aux_sym_373) (.aux_decl_256 (aux_decl_548 (le_trans ?_ l))))) (.aux_decl_256 le_rfl))), fun Ω _ ψ u => ?_, fun Ω _ _ b t lam j h => ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum]; omega
  · have : aeval (Sum.elim (C ∘ w) (X : Λ → MvPolynomial Λ L)) (aux_sym_6682 S P W) = 0 :=
      i ((hom φ _ (fun _ => rfl) fun _ => rfl).trans (((option_aeval_lem_4 (φ ∘ C ∘ w) (φ ∘ X) S P W).trans z).trans (map_zero φ).symm))
    exact (hom (eval₂Hom ψ u) _ (by simp) (by simp)).symm.trans ((congrArg _ this).trans (map_zero _))
  refine (aux_sym_196 (y := φ.comp C ∘ w ∘ S) (w := φ ∘ C ∘ w) (lm := φ ∘ X) (fun l => let ⟨_, o, _, e⟩ := a l; aux_sym_1293 e (lead (of_ring_hom_lem_136 _ F.1) o))
    P lam j fun Q q => ?_).trans ?_
  · obtain ⟨R, rfl⟩ := aux_sym_3308 I p z q
    rw [map_mul, h, zero_mul]
  · rw [← hom (φ.comp C) (c := w) (d := fun l => lam l) (c' := φ ∘ C ∘ w) P (fun _ => rfl) fun _ => map_ratCast _ _, map_eq_zero]
omit [Fintype τ] in
theorem aux_sym_241 {k : ℕ} (h : 4 ≤ k) : auxDef_6344 (g + 1) (T k g) ≤ T (k + 4) g := by
  have x : ∀ {j}, Le j (T 0 g) g := .aux_decl_256 (aux_le_lem_4708 0 g)
  have a : 4 * (g + 3) ^ 3 ≤ T 4 g := aux_decl_769 4 0 (.mul .aux_sym_373 (.pow (.add x .aux_sym_373) .aux_sym_373))
  have b : g + 1 ≤ T 1 g := aux_decl_769 1 0 (.add x .aux_sym_373)
  exact aux_decl_769 4 k (.pow (.add (.add (.aux_decl_256 le_rfl) (.aux_decl_256 (aux_decl_548 b))) .aux_sym_373) (.aux_decl_256 (aux_decl_548 a)))
theorem aux_sym_5058 (lam : Λ → ℚ) (c : card Λ ≤ g) : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E), AuxNs1704 (T 31 g) mu ∧
    ∀ Q, aux_sym_388 g Q → (aeval lam Q = 0 ↔ aeval mu Q = 0) := by
  classical
  have n := AuxNs3579.aux_sym_1184 Λ g
  have f := Set.finite_of_encard_le_coe n
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at n
  have x : ∀ {j k}, Le j (T k g) g := .aux_decl_256 (aux_le_lem_4708 _ g)
  replace n := n.trans (aux_le_lem_10082 (aux_decl_769 1 0 (n := 1) (.add x (x.aux_sym_224 c))))
  have m := fun Q => f.mem_toFinset (a := Q)
  generalize f.toFinset = U at n m
  obtain ⟨μ, b, o, c'⟩ : ∃ μ, aux_sym_388 (T 11 g) μ ∧ aeval lam μ ≠ 0 ∧ ∀ Q ∈ U.filter (aeval lam · ≠ 0), Q ∣ μ :=
    ⟨_, aux_lem_8377 ((aux_sym_3452 Λ _ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (U.filter (aeval lam · ≠ 0)) id fun Q h => (m Q).1 (Finset.mem_filter.1 h).1).2
      (aux_decl_769 1 10 (.mul (.aux_decl_256 ((U.card_filter_le _).trans n)) x)),
      by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun Q h => (Finset.mem_filter.1 h).2, fun Q => Finset.dvd_prod_of_mem id⟩
  obtain ⟨E, _, _, A, y, d, h, v⟩ := small Empty (Option Λ) (Option (U.filter (aeval lam · = 0))) ℚ (g + 1) (T 13 g) (fun o => o.elim
    (X (.inr none) * rename (.inr ∘ some) μ - 1) fun Q => rename (.inr ∘ some) Q.1) Empty.elim
    (by rwa [Fintype.card_option, Nat.add_le_add_iff_right]) (by
      rintro (_ | Q)
      · exact aux_lem_8377 (aux_lem_2348 (aux_sym_1517 (aux_sym_768 _) (aux_lem_31030 b _)) aux_sym_8407) (aux_decl_769 2 11 (.add (.add .aux_sym_373 (.aux_decl_256 le_rfl)) .aux_sym_373))
      · exact aux_lem_8377 (aux_lem_31030 ((m _).1 (Finset.mem_filter.1 Q.2).1) _) (aux_le_lem_4708 _ _))
    ⟨algebraMap ℚ _ ∘ fun o => o.elim (aeval lam μ)⁻¹ lam, fun i => by
      rw [← Sum.comp_elim, ← aux_sym_5461, map_eq_zero]
      obtain _ | Q := i
      · simp only [Option.elim_none, map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero]
        exact (inv_mul_cancel₀ o :)
      · exact (aeval_rename _ _ _).trans (Finset.mem_filter.1 Q.2).2⟩
  obtain rfl : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have e : _ ≤ T 17 g := aux_sym_241 (k := 13) (by omega)
  generalize auxDef_6344 (g + 1) (T 13 g) = r at d h e
  replace d : finrank ℚ E ≤ T 19 g := d.trans (aux_decl_769 2 17 (.pow (.aux_decl_256 e) (.aux_decl_256 (aux_decl_769 1 0 (.add x .aux_sym_373)))))
  obtain ⟨K, _, _, mu, j, hj, k, D, s⟩ := aux_sym_8430 (y ∘ some) (B := T 22 g) fun l => (aux_sym_442 (r := (r ^ 3 : ℕ)) ((h (some l)).trans_eq (by simp))).trans
    (aux_decl_526 3 19 (.exp (.mul (.aux_decl_221 (.aux_decl_256 (aux_decl_769 2 17 (.pow (.aux_decl_256 e) .aux_sym_373)))) (.aux_decl_221 (.aux_decl_256 d)))))
  have N : (T 22 g).factorial ≤ T 24 g := aux_decl_769 2 22 (.aux_lem_357 (.aux_decl_256 le_rfl))
  replace k : ∀ j, Le j (T 24 g) (finrank ℚ K) := fun _ => .aux_decl_256 (aux_decl_548 (k.trans d))
  have t : ∀ Q : MvPolynomial Λ ℤ, aeval (y ∘ some) Q = 0 ↔ aeval mu Q = 0 := fun Q => by rw [← hj, ← aux_sym_5461 j mu, map_eq_zero]
  refine ⟨K, inferInstance, inferInstance, mu, ⟨aux_decl_769 0 24 (k 0), (Real.log_le_self (abs_nonneg _)).trans (D.trans (Nat.cast_le.2 ?_)), _,
    Nat.factorial_pos _, aux_decl_548 N, fun l => ⟨(s l).1, fun v => (v.norm_embedding_eq _).ge.trans ((s l).2 _)⟩⟩, fun Q q => Iff.trans
      ⟨fun z => ?_, fun z => by_contra fun o => ?_⟩ (t Q)⟩
  · have := (k 3).aux_lem_357.mul (((Le.mul (j := 0) (.aux_decl_256 N) (.aux_decl_256 N)).pow (k 1)).pow (k 3))
    rw [sq]
    exact aux_decl_769 7 24 (this.mul this)
  · exact ((aeval_rename _ _ _).symm.trans (v (some ⟨Q, Finset.mem_filter.2 ⟨(m Q).2 q, z⟩⟩)) :)
  · obtain ⟨R, rfl⟩ := c' Q (Finset.mem_filter.2 ⟨(m Q).2 q, o⟩)
    have := v none
    simp only [Option.elim_none, map_sub, map_mul, aeval_rename, map_one, sub_eq_zero] at this
    exact left_ne_zero_of_mul (right_ne_zero_of_mul_eq_one this) z
theorem fin [Field E] [NumberField E] {mu : Λ → E} (s : AuxNs1704 g mu) (c : card Λ ≤ g) {ρ} (b : aux_sym_388 g ρ) {a}
    (o : aeval mu ((sumAlgEquiv ℤ τ Λ ρ).coeff a) ≠ 0) (j : E →+* L) {t : τ → L} (z : aeval (Sum.elim t (j ∘ mu)) ρ = 0) : aux_sym_6190 (T 9 g) t := by
  obtain ⟨d, -, N, aux_sym_3759, n, s⟩ := s
  choose m m0 aux_sym_5495 aux_sym_5355 aux_sym_9701 using fun l => aux_sym_5331 (B := N * N) (s l).1 fun φ => by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((s l).2 (.mk φ)) N.cast_nonneg
  have x : ∀ {a j}, a ≤ g → Le j (T 0 g) a := fun h => .aux_decl_256 (h.trans (aux_le_lem_4708 0 g))
  let Y : Option (Option Λ) → MvPolynomial (τ ⊕ Option Λ) ℤ := fun o => o.elim (rename (Sum.map id some) ρ) fun o => o.elim
    (X (.inr none) * rename (.inr ∘ some) ((sumAlgEquiv ℤ τ Λ ρ).coeff a) - 1) fun l => Polynomial.aeval (C (N : ℤ) * X (.inr (some l))) (m l)
  have k : ∀ (Ω : Type) [Field Ω] (t : τ → Ω) (u : Option Λ → Ω), (∀ i, aeval (Sum.elim t u) (Y i) = 0) ↔ aeval (Sum.elim t (u ∘ some)) ρ = 0 ∧
      u none * aeval (u ∘ some) ((sumAlgEquiv ℤ τ Λ ρ).coeff a) = 1 ∧ ∀ l, Polynomial.aeval (N * u (some l)) (m l) = 0 := fun Ω _ t u => by
    simp only [Option.forall, Y, Option.elim, aeval_rename, Sum.elim_comp_map, map_sub, map_mul, aeval_X, map_one, sub_eq_zero,
      ← Polynomial.aeval_algHom_apply, map_natCast]
    rfl
  obtain ⟨μ, p, q, r⟩ := B.rel τ _ _ (g + 1) (T 5 g) Y (by rwa [Fintype.card_option, Nat.add_le_add_iff_right]) (by
    rintro (_ | _ | l)
    · exact aux_lem_8377 (aux_lem_31030 b _) (aux_le_lem_4708 _ _)
    · exact aux_lem_8377 (aux_lem_2348 (aux_sym_1517 (aux_sym_768 _) (aux_lem_31030 (C.AuxNs1804.coeff_of_mvpoly_lem_4 b a) _)) aux_sym_8407) (aux_decl_769 2 0 (.add (.add .aux_sym_373 (x le_rfl)) .aux_sym_373))
    show aux_sym_388 _ (Polynomial.aeval _ _)
    rw [Polynomial.aeval_eq_sum_range]
    refine aux_lem_8377 ((aux_sym_3452 _ _ ((N * N + 1) * finrank ℚ E + g * (N + 1)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun i h => ?_).1 (aux_decl_769 5 0 (.add (.add (.mul (.add
      (.mul (x n) (x n)) .aux_sym_373) (x d)) (.mul (x le_rfl) (.add (x n) .aux_sym_373))) (Finset.card_range _ ▸ .add (x ((aux_sym_5355 l).trans d)) .aux_sym_373)))
    rw [smul_eq_C_mul]
    exact aux_sym_1517 (aux_sym_10347 (aux_sym_9701 l i)) (aux_lem_8377 (C.AuxNs1804.aux_lem_20122 (aux_sym_1517 (aux_sym_10347 (g := N) Nat.lt_two_pow_self.le) (aux_sym_768 _)) i)
      (Nat.mul_le_mul_right _ ((Finset.mem_range_succ_iff.1 h).trans ((aux_sym_5355 l).trans d))))) fun Ω _ _ t ⟨u, h⟩ i => by
    obtain ⟨h, h', e⟩ := (k Ω t u).1 h
    exact right_ne_zero_of_mul_eq_one h' (aux_decl_4 (aux_sym_294 (aux_iff_lem_877.1 i) fun l => AuxNs2719.aux_sym_299 aux_sym_3759 ⟨_, m0 l, e l⟩) h a)
  refine ⟨μ, p, aux_lem_8377 q (aux_sym_241 (by omega)), r L t
    ⟨fun o => o.elim (j (aeval mu ((sumAlgEquiv ℤ τ Λ ρ).coeff a)))⁻¹ (j ∘ mu), (k L _ _).2 ⟨z, ?_, fun l => ?_⟩⟩⟩
  · exact (congrArg _ (aux_sym_5461 j mu _).symm).trans (inv_mul_cancel₀ ((map_ne_zero j).2 o))
  · have := Polynomial.aeval_algHom_apply j.toIntAlgHom (N * mu l) (m l)
    rwa [aux_sym_5495, map_zero, map_mul, map_natCast] at this

theorem aux_sym_6591 : auxDef_12418 := by
  intro L τ κ Λ ι _ _ _ _ _ _ g w S lam F f c b h
  choose W aux_sym_2422 z r using fun a => aux_sym_4076 f c (b a)
  obtain ⟨E, _, _, mu, s, p⟩ := aux_sym_5058 lam (c.trans (aux_le_lem_4708 16 g))
  obtain ⟨K, _, _, _, ψ, -⟩ := aux_sym_9845 L
  have I := aux_iff_lem_877.1 (of_ring_hom_lem_136 ψ f.1)
  have l : T 31 (T 16 g) ≤ T 48 g := aux_le_lem_10082 le_rfl
  replace p : ∀ a i m, aeval (fun l => (lam l : K)) ((sumAlgEquiv ℤ τ Λ ((optionEquivLeft ℤ _ (W a)).coeff i)).coeff m) = 0 ↔ aeval mu _ = 0 :=
    fun a i m => (aux_sym_5461 (Rat.castHom K) lam _ ▸ map_eq_zero _ :).trans (p _ (C.AuxNs1804.coeff_of_mvpoly_lem_4 (coeff_of_mvpoly_option_lem (aux_sym_2422 a) i) m))
  refine ⟨E, inferInstance, inferInstance, mu, ⟨aux_decl_548 (s.1.trans l), s.2.1.trans (Nat.cast_le.2 (aux_decl_548 l)), s.2.2.imp fun N n =>
    ⟨n.1, aux_decl_548 (n.2.1.trans l), n.2.2⟩⟩, fun Ω _ j x e => ⟨fun a => aux_sym_209 (fun Ω _ φ j => ?_) j e, fun o => ?_⟩⟩
  all_goals have := charZero_of_injective_ringHom j.injective
  · obtain ⟨k, q⟩ := aux_sym_176 fun c e => (r (some a) K c _ lam I ((aeval_of_mvpoly_option_lem_5 _ _ _).symm.trans ((Polynomial.eval_map _ _).symm.trans e))).2
      ((h _).2 (Option.some_ne_none a))
    refine aux_sym_2404 (fun i => Iff.trans ?_ (q i)) ((Polynomial.eval_map _ _).trans ((aeval_of_mvpoly_option_lem_5 _ _ _).trans ((option_aeval_lem_4 _ _ _ _ _).symm.trans (z _ Ω φ _))))
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    obtain ⟨N, aux_sym_3759, -, n⟩ := s.2.2
    exact ⟨fun u => co fun m => (p _ i m).2 ((map_eq_zero j).1 ((aux_sym_5461 j _ _).trans (aux_decl_4 (aux_sym_294 (aux_iff_lem_877.1 (of_ring_hom_lem_136 φ f.1)) fun l =>
      (AuxNs2719.aux_sym_299 aux_sym_3759 (n l).1.isAlgebraic).algHom j.toIntAlgHom) u m))), fun u => co fun m => (aux_sym_5461 j _ _).symm.trans ((map_eq_zero j).2 ((p _ i m).1
        (aux_decl_4 (aux_sym_294 I fun l => aux_sym_560 _) u m)))⟩
  · obtain ⟨m, q⟩ := not_forall.1 fun u => (h none).1 ((r none K 0 _ lam I ((aeval_of_mvpoly_option_lem_5 _ _ _).symm.trans ((Polynomial.eval₂_at_zero _).trans
      (co fun m => (p none 0 m).2 (u m))))).1 rfl) rfl
    have v := aux_sym_209 (fun Ω _ φ j => z none Ω φ (j ∘ mu)) j e
    rw [option_aeval_lem_4, o, ← aeval_of_mvpoly_option_lem_5, Polynomial.eval₂_at_zero] at v
    exact aux_sym_10828 (fin s (c.trans ((aux_le_lem_4708 16 g).trans (aux_le_lem_4708 _ _))) (aux_lem_8377 (coeff_of_mvpoly_option_lem (aux_sym_2422 none) 0) (aux_le_lem_4708 _ _)) q j v) (aux_decl_548 (aux_le_lem_10082 l))
end AuxNs6005.AuxNs2719
