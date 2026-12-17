import Proofs.NumberField.NumberFieldMvpolyMatrix126
import Proofs.MvPolynomial.MvpolyMatrixRingHomLe5
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe28

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_8837
open MvPolynomial AuxNs4961 K
variable {F : ℕ → ℕ} (aux_sym_7392 : auxDef_961) (id : auxDef_9569) (fl : auxDef_9620) (f : ∀ R, A 31 R ≤ F R)
theorem aux_lem_21235 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_1601 a P) (l : a ≤ b) : aux_sym_1601 b P :=
  ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem aux_le_lem_5134 (g : AuxStruct114 F) (R) : A 31 R ≤ aux_sym_8270 F R := (up (j := 22 + 9) le_rfl).trans (aux_eq_lem_6854.ge.trans
  (((ack_mono_right 6).iterate 22 (g.le R)).trans (aux_le_lem_6760 g (by norm_num))))
include aux_sym_7392 id fl f
theorem aux_lem_30069 : C.ringHomComplexCardDef_2 F := by
  intro R σ B _ _ _ _ ρ b ⟨n, s, d⟩ ι _ a a₀ c h ⟨Q, q, e⟩ v
  choose P p r using h
  obtain ⟨_, k⟩ := aux_sym_4293 (aux_sym_7269 (j := 15) b) (aux_sym_151 n) (S := {P | aux_sym_1601 (A 15 R) P ∧ aeval ρ P = 0}) fun _ h => h.1
  haveI := Fintype.ofFinite {P : MvPolynomial σ ℤ | aux_sym_1601 (A 15 R) P ∧ aeval ρ P = 0}
  rw [aux_eq_lem_6854, Nat.card_eq_fintype_card] at k
  obtain ⟨N, m, z, l, l', y, t, u⟩ := mvpoly_sum_le_of_complex_lem_2 (R := A 19 R) aux_sym_7392 (aux_sym_7269 b) (aux_sym_151 n) (Fintype.card_sum.trans_le (ad b (aux_sym_151 c) k)) (f := Sum.elim P Subtype.val)
    (Sum.forall.2 ⟨fun i => aux_lem_21235 (p i) (aux_sym_151 le_rfl), fun i => aux_lem_21235 i.2.1 (up le_rfl)⟩) (aux_lem_21235 q (aux_sym_151 le_rfl)) fun ξ w => by
      obtain ⟨x, o⟩ := gen b id fl n s d ξ fun P m => w (.inr ⟨P, m⟩)
      rw [← o, ← e]
      exact v x fun i => (congrArg x (r i)).trans ((o _).trans (w (.inl i)))
  have o : A 8 (A 19 R) ≤ F R := (up aux_eq_lem_6854.le).trans (f R)
  refine ⟨N, m, z, l.trans o, l'.trans o, fun i => aeval ρ (y (.inl i)), fun i => ⟨_, aux_lem_21235 (t _) o, rfl⟩, ?_⟩
  have := congrArg (aeval ρ) u
  simp only [map_mul, map_pow, map_natCast, map_sum, map_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← r, ← e] at this
  rwa [Finset.sum_eq_zero (s := .univ) (f := fun i => aeval ρ (y (.inr i)) * aeval ρ i.1) fun i _ => mul_eq_zero_of_right _ i.2.2, add_zero] at this
theorem aux_sym_4978 : C.localizationAlgHomDef_7 F := by
  intro R σ B _ _ _ _ ρ b ⟨n, s, d⟩ m t N h z e
  choose T p r using h
  obtain rfl : t = fun b => aeval ρ (T b) := funext r
  refine aux_sym_36 s z e (Nat.factorial_pos _) fun L _ w M0 h h' i => ?_
  have n' : Fintype.card (σ ⊕ σ) ≤ A 1 R := Fintype.card_sum.trans_le (ad b (j := 0) n n)
  obtain ⟨_, k⟩ := aux_sym_4293 (aux_sym_7269 (j := 20) b) (up n') (S := {P | aux_sym_1601 (A 20 R) P ∧ aeval w P = 0}) fun _ h => h.1
  haveI := Fintype.ofFinite {P : MvPolynomial (σ ⊕ σ) ℤ | aux_sym_1601 (A 20 R) P ∧ aeval w P = 0}
  rw [aux_eq_lem_6854, Nat.card_eq_fintype_card] at k
  have q : ∀ P : MvPolynomial σ ℤ, aux_sym_1601 (A 15 R) P → aux_sym_1601 (A 20 R) (rename (Sum.inl : σ → σ ⊕ σ) P) ∧ aux_sym_1601 (A 20 R) (aux_sym_3480 P) := fun P a =>
    (of_mvpoly_card_lem_4 (aux_sym_7269 b) (aux_sym_151 n) a).imp (aux_lem_21235 · aux_eq_lem_6854.le) (aux_lem_21235 · aux_eq_lem_6854.le)
  obtain ⟨N', j, z', l, -, y, -, u⟩ := mvpoly_sum_le_of_complex_lem_2 (R := A 23 R) aux_sym_7392 (aux_sym_7269 b) (up n') k (f := Subtype.val) (b := X (.inr i)) (fun i => aux_lem_21235 i.2.1 (up le_rfl))
    ((iff_of_mvpoly_lem_28 (aux_sym_7269 b)).2 (AuxNs924.aux_sym_10128 (aux_sym_2745 b (by norm_num)) _)) fun ξ v => (aeval_X _ _).trans (aux_decl_380 z e (gen b id fl n s d) ξ
      (fun P a => ⟨v ⟨_, (q P a.1).1, (h P a.2).1⟩, v ⟨_, (q P a.1).2, (h P a.2).2⟩⟩) (fun c => v ⟨_, (q _ (aux_lem_21235 (p c) (aux_sym_151 le_rfl))).2, h' c⟩) i)
  have := congrArg (aeval w) u
  rw [map_sum, Finset.sum_eq_zero fun i _ => (map_mul _ _ _).trans (mul_eq_zero_of_right _ i.2.2), map_mul, map_natCast, map_pow, aeval_X] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left (ne_zero_of_dvd_ne_zero M0 (Nat.cast_dvd_cast
    (Nat.dvd_factorial z' (l.trans (aux_eq_lem_6854.le.trans (f R)))))))

end aux_sym_4729.aux_sym_8837
