import Proofs.MvPolynomial.MvpolyPolyMatrixLe24
import Proofs.Polynomial.PolyMatrixDetIff12
import Proofs.Polynomial.PolyRingHomComplex2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs755
open MvPolynomial AuxNs924
open scoped Classical

theorem proj : auxDef_3720 := fun s ζ F R o b r l Q q p p' h => by
  have u : 2 * R + 2 ≤ F^[0 + 1] R := o.aux_sym_2354 (j := 1) b (le_trans (by nlinarith) (aux_le_lem_4 R))
  have z := q.aux_sym_8412 o (k := 0) (R' := R) (by omega) (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  have w : ∀ x ≤ aux_sym_9569^[3] (aux_sym_9569^[3] (F^[0 + 1] R)), x ≤ F^[2] R := fun x a =>
    o.aux_sym_2354 (j := 3 + 3) (k := 1) b (a.trans (Function.iterate_add_apply aux_sym_9569 3 3 _).ge)
  have v := u.trans (aux_sym_2349 3 _)
  generalize aux_sym_9569^[3] (F^[0 + 1] R) = L at z w v
  replace w : ∀ x ≤ aux_sym_9569 (aux_sym_9569 (aux_sym_9569 L)), x ≤ F^[2] R := w
  have aux_sym_7014 := fun i => (z.aux_decl_138 i).mono le_rfl (aux_le_lem_10351 L)
  have aux_sym_619 := fun i => ((z.aux_decl_121 none).aux_decl_138 i).mono le_rfl (aux_sym_351 le_rfl (show R ≤ L by omega))
  have d : (aux_sym_347 Q p).degree = (aux_sym_347 Q p').degree := congrArg Finset.max (Finset.ext fun i => by
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, complex_coeff_eq_lem_6, complex_coeff_eq_lem_6, Ne, Ne,
      h _ ((aux_sym_7014 i).aux_decl_54 (o.le 2 R) (w _ ((aux_le_lem_10351 _).trans (aux_le_lem_10351 _))))])
  have n : aux_sym_347 Q p = 0 ↔ aux_sym_347 Q p' = 0 := by rw [← Polynomial.degree_eq_bot, d, Polynomial.degree_eq_bot]
  refine ⟨d, ?_⟩
  by_cases n0 : aux_sym_347 Q p = 0
  · rw [n0, n.1 n0]
  have key : ∀ x y : V r, (∀ P, aux_sym_4942 ζ (F^[2] R) P → eval x P = 0 → eval y P = 0) → aux_sym_347 Q x ≠ 0 → aux_sym_347 Q y ≠ 0 →
      ∀ k ≤ R, (aux_sym_347 Q x).roots.toFinset.card ≤ k → (aux_sym_347 Q y).roots.toFinset.card ≤ k := fun x y h n n' k a => by
    have e := mvpoly_eq_lem_125 Q
    have c : Fintype.card (Fin (k + 1) ⊕ Fin (k + 1)) ≤ aux_sym_9569 L := le_trans (by rw [Fintype.card_sum, Fintype.card_fin]; omega) (aux_le_lem_10351 L)
    simp only [aux_lem_30961] at e n n' ⊢
    exact aux_sym_216 (aux_sym_5249 ζ R (aux_sym_9569 L)) .aux_sym_256 aux_sym_7014 aux_sym_619 (e x) (e y) (fun M m => h _ ((aux_sym_5249.det m).aux_decl_54
      (w _ ((aux_sym_351 c (le_trans (by omega) (aux_le_lem_10351 L))).trans (aux_le_lem_10351 _)))
      (w _ (aux_sym_351 ((Nat.factorial_le c).trans (aux_lem_14268 _)) (aux_sym_32 (by omega) (by omega)))))) n n'
  have g : ∀ x : V r, (aux_sym_347 Q x).roots.toFinset.card ≤ R := fun x =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ((mvpoly_poly_le_lem_54 Q x).trans q.aux_sym_377))
  exact le_antisymm (key p' p (fun P a => (h P a).2) (mt n.2 n0) n0 _ (g _) le_rfl) (key p p' (fun P a => (h P a).1) n0 (mt n.2 n0) _ (g _) le_rfl)

theorem aux_lem_16123 : auxDef_3632 := fun s ζ => by
  have : ∀ R : ℕ, ∃ c : ℕ, ∀ P : MvPolynomial (Fin s) ℤ, aux_sym_1601 R P → ‖aeval ζ P‖⁻¹ ≤ c := fun R => by
    obtain ⟨S, -, h⟩ := mvpoly_complex_iff_lem_12 (ζ := ζ) (κ := Empty) (R := R) (R' := R + s + 65536) le_add_self (by omega) (by rw [Fintype.card_empty]; omega)
    refine ⟨S.sup fun Q => ⌈‖Q.coeff 0‖⁻¹⌉₊, fun P p => Nat.ceil_le.1 ?_⟩
    simpa only [coeff_zero_C] using Finset.le_sup (f := fun Q : MvPolynomial Empty ℂ => ⌈‖Q.coeff 0‖⁻¹⌉₊) ((h (C (aeval ζ P))).2
      (aux_sym_4942.of_mvpoly_coeff_lem_8 (d := 0) (totalDegree_C _).le fun w _ => ⟨P, p, by rw [Subsingleton.elim w 0, coeff_zero_C]⟩))
  choose c h using this
  refine ⟨fun t => A 9 t + (s + ⌈‖ζ‖⌉₊ + ∑ i ∈ Finset.range (t + 1), c i), ⟨fun x y l => add_le_add ((ack_mono_right 6).iterate 9 l)
    (add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))), fun _ => le_self_add⟩,
    ⟨(le_self_add.trans le_self_add).trans le_add_self, fun i => (norm_le_pi_norm ζ i).trans
      (Nat.ceil_le.1 ((le_add_self.trans le_self_add).trans le_add_self))⟩, fun t P p z => ?_⟩
  exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 z)).1 ((h t P p).trans (Nat.cast_le.2
    (((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ t)).trans le_add_self).trans le_add_self)))

theorem aux_lem_21589 : auxDef_2454 := fun s ζ R b l a => by
  have g : ∀ t x, x ≤ aux_sym_9569^[28] (t + R) → ((x : ℝ) + 1) ≤ (A 10 (t + R) : ℕ) := fun t x h => by
    have := aux_le_lem_5047 (k := 28 + 1) (R := t + R) (le_trans b le_add_self)
    rw [Function.iterate_succ_apply'] at this
    exact_mod_cast AuxNs4961.up (((show x + 1 ≤ (x + 2) * (x + 2) by nlinarith).trans ((aux_le_lem_4 x).trans (aux_sym_4375 h))).trans this) (by decide)
  refine ⟨⟨fun x y h => (ack_mono_right 6).iterate 10 (Nat.add_le_add_right h R),
    fun t => AuxNs4961.up (j := 9) ((ack_mono_right 6).iterate 9 le_self_add) (by decide)⟩,
    ⟨AuxNs4961.aux_sym_151 (l.trans le_add_self), fun i => (K.AuxNs6209.aux_sym_1298 R _ (a i)).1.trans (g 0 R (le_add_self.trans (aux_sym_2349 _ _)))⟩, fun t P p z => ?_⟩
  have b' : 2 ≤ t + R := by unfold aux_sym_6058 at b; omega
  have q := (of_mvpoly_card_lem_2 (σ := Empty) (R := t + R) (f := fun i => C (ζ i)) (T := map (Int.castRingHom ℂ) P) (by simp)
    (by rw [Fintype.card_fin]; omega) b' (fun i => mvpoly_lem_295 (aux_sym_8505 (a i) le_add_self))
    ⟨(Finset.sup_mono (support_map_subset _ P)).trans (p.1.trans le_self_add), fun m => by
      rw [coeff_map]; exact aux_lem_17504 ((p.2 m).trans (by push_cast; omega)) (by omega)⟩).2 0
  have e : bind₁ (fun i => C (ζ i)) (map (Int.castRingHom ℂ) P) = (C (aeval ζ P) : MvPolynomial Empty ℂ) := by
    clear p z q
    induction P using MvPolynomial.induction_on <;> simp [*]
  rw [e, coeff_zero_C] at q
  exact ((K.AuxNs6209.aux_sym_1298 _ _ q).2.1 z).trans (mul_le_mul_of_nonneg_right (g t _ le_rfl) (norm_nonneg _))

end aux_sym_4729.AuxNs475.AuxNs755
