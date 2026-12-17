import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix30
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLt4
import Proofs.Matrix.MatrixFinrankSubmodule22
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomLe5
import Proofs.General.AuxLeLemmas198
import Proofs.MvPolynomial.MvpolyRingHomFinsetLe4

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.aux_sym_6599
open MvPolynomial Height aux_sym_6671 aux_sym_6671.Z.AuxNs34 aux_sym_6671.Z.aux_sym_1601 IntermediateField
open aux_sym_9078.F (aux_sym_138)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht complexDef_221 auxDef_6 aux_sym_6339)
open aux_sym_2832.aux_sym_7288.aux_sym_2880 (aux_sym_9766 aux_le_lem_3373 eq_of_number_field_complex_lem aux_le_lem_1191)
open aux_sym_4729 (A aux_sym_1701 AuxNs30 aux_sym_9152 AuxNs165 aux_sym_6058 AuxStruct114 aux_sym_8270 aux_sym_2788 AuxNs34)
open aux_sym_4729.AuxNs4961 (aux_sym_151 aux_sym_2745 ad aux_sym_255 aux_sym_9569)
section
variable {k : AuxStruct297} [NumberField k] {ι : Type} {s : Finset ι} {H : ℝ} {b : ℕ} {x : k}
theorem card_sum_le_lem_10 {f : ι → k} (h : ∀ i ∈ s, aux_sym_9766 (f i) ≤ H) : aux_sym_9766 (∑ i ∈ s, f i) ≤ s.card * (1 + H) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_9766]
  | insert a s n ih =>
    rw [Finset.sum_insert n, Finset.card_insert_of_notMem n, Nat.cast_succ]
    linarith [log_le_lem_330 (f a) (∑ i ∈ s, f i), h a (Finset.mem_insert_self _ _), ih fun i m => h i (Finset.mem_insert_of_mem m),
      Real.log_two_lt_d9]
theorem sum_prod_le_lem_8 {w : ι → k} (e : ι → ℕ) (h : ∀ i, aux_sym_9766 (w i) ≤ H) : aux_sym_9766 (∏ i ∈ s, w i ^ e i) ≤ (∑ i ∈ s, e i : ℕ) * H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_9766]
  | insert a s n ih =>
    rw [Finset.prod_insert n, Finset.sum_insert n, Nat.cast_add, add_mul]
    refine (aux_lem_10365 _ _).trans (add_le_add ?_ ih)
    rw [aux_sym_9766, logHeight₁_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h a) (Nat.cast_nonneg _)
theorem aux_sym_10882 {f : Polynomial k} (aux_sym_1305 : f ≠ 0) (e : f.eval x = 0) (d : f.natDegree ≤ b) (h : ∀ i, aux_sym_9766 (f.coeff i) ≤ H) :
    aux_sym_9766 x ≤ b * (1 + 2 * H) := by
  have H0 := (aux_le_lem_3373 _).trans (h 0)
  have a : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 aux_sym_1305
  rw [Polynomial.eval_eq_sum_range] at e
  generalize f.natDegree = n at a e d
  cases n with
  | zero => exact (a (by simpa using e)).elim
  | succ n =>
    have := div_le_div_of_nonneg_right (aux_sym_2832.aux_sym_7288.K.finrank_log_le_of_number_field_lem_30 (x := x) (n := n) (c := fun i => f.coeff i / f.coeff (n + 1)) (by
      rw [Finset.sum_range_succ] at e
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_neg_of_add_eq_zero_left e, neg_div, mul_div_cancel_left₀ _ a, neg_add_cancel])) (aux_decl_271 (k := k)).le
    rw [add_div, mul_div_cancel_right₀ _ aux_decl_271.ne', Finset.sum_div] at this
    refine (this.trans (add_le_add (mul_le_of_le_one_right n.cast_nonneg (by linarith [Real.log_two_lt_d9]))
      (Finset.sum_le_card_nsmul _ _ (H + H) fun i _ => (aux_le_lem_5560 _ _).trans (add_le_add (h _) (h _))))).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 d) (by linarith)))
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    linarith
theorem aux_le_lem_311 {n : ℤ} (h : |n| ≤ b) : aux_sym_9766 (n : k) ≤ b := by
  have a : ∀ m : ℕ, aux_sym_9766 (m : k) ≤ m := fun m => by
    simpa using card_sum_le_lem_10 (k := k) (s := Finset.range m) (f := fun _ => 1) (H := 0) fun _ _ => by simp [aux_sym_9766]
  refine le_trans ?_ ((a n.natAbs).trans (Nat.cast_le.2 (Nat.cast_le.1 ((Int.natCast_natAbs n).trans_le h))))
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [aux_sym_9766, logHeight₁_neg]
theorem le_of_complex_lem_14 (h : aux_sym_1701 b (x : ℂ)) : aux_sym_9766 x ≤ b * (1 + 2 * b) := by
  obtain ⟨P, p, d, c, e⟩ := h
  exact aux_sym_10882 ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ k) Int.cast_injective).2 p) ((Polynomial.eval_map_algebraMap _ _).trans
    ((map_eq_zero (algebraMap k ℂ)).1 ((Polynomial.aeval_algebraMap_apply ℂ x P).symm.trans e))) (Polynomial.natDegree_map_le.trans d)
    fun i => by rw [Polynomial.coeff_map]; exact aux_le_lem_311 (c i)
theorem le_of_complex_card_lem [Fintype ι] (aux_sym_10448 : ∀ z : ℂ, aux_sym_1701 b z → z ∈ k) {w : ι → k} (c : Fintype.card ι ≤ b) (H0 : 0 ≤ H) (hw : ∀ i, aux_sym_9766 (w i) ≤ H)
    (h : aux_sym_9152 ℂ b (fun i => (w i : ℂ)) (x : ℂ)) : aux_sym_9766 x ≤ (b * (1 + 2 * ((b + 1) ^ (b + 1) * (1 + (b * (1 + 2 * b) + b)))) : ℕ) * (H + 1) := by
  classical
  have q : ∀ t : ℂ, AuxNs165.e (K := ℂ) ((fun i => (w i : ℂ)), t) = Sum.elim (fun i : ι × Unit => (w i.1 : ℂ)) fun _ : Unit => t := fun t =>
    funext (by rintro (i | ⟨⟩) <;> rfl)
  obtain ⟨P, ⟨d, p⟩, e, t, n⟩ : ∃ P : MvPolynomial (ι × Unit ⊕ Unit) ℂ, AuxNs30 b P ∧ eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => x) P = 0 ∧
      ∃ t, eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => t) P ≠ 0 := (h ()).imp fun P u =>
    ⟨u.1, (congrArg (eval · P) (q x)).symm.trans u.2.1, u.2.2.imp fun t v => (congrArg (eval · P) (q t)).symm.trans_ne v⟩
  have dg : ∀ m ∈ P.support, ∑ i, m (.inl i) + m (.inr ()) ≤ b := fun m u => by
    have := (le_totalDegree u).trans d
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique fun a : Unit => m (.inr a)] at this
  obtain ⟨f, hf⟩ : ∃ f : Polynomial k, f = ∑ m ∈ P.support,
    Polynomial.monomial (m (.inr ())) (⟨P.coeff m, aux_sym_10448 _ (p m)⟩ * ∏ i, w i.1 ^ m (.inl i)) := ⟨_, rfl⟩
  have ev : ∀ t : ℂ, Polynomial.aeval t f = eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => t) P := fun t => by
    rw [hf, map_sum, eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Polynomial.aeval_monomial, Fintype.prod_sum_type, Fintype.prod_unique, map_mul, map_prod, map_pow, mul_assoc]
    rfl
  have N : (P.support.card : ℝ) ≤ (b + 1) ^ (b + 1) := by
    exact_mod_cast (aux_sym_4729.aux_sym_4970.card_le_of_mvpoly_lem_4 d).trans (Nat.pow_le_pow_right b.succ_pos (by simpa using c))
  refine (aux_sym_10882 (f := f) (b := b) (H := (b + 1) ^ (b + 1) * (1 + (b * (1 + 2 * b) + b * H))) (fun z => n (by rw [← ev, z, map_zero]))
    ((map_eq_zero (algebraMap k ℂ)).1 ((Polynomial.aeval_algebraMap_apply ℂ x f).symm.trans ((ev x).trans e)))
    (hf ▸ Polynomial.natDegree_sum_le_of_forall_le _ _ fun m u => (Polynomial.natDegree_monomial_le _).trans (le_add_self.trans (dg m u)))
    fun i => ?_).trans ?_
  · rw [hf, Polynomial.finset_sum_coeff]
    refine (card_sum_le_lem_10 fun m u => ?_).trans (mul_le_mul_of_nonneg_right N (by positivity))
    rw [Polynomial.coeff_monomial]
    split_ifs
    · exact (aux_lem_10365 _ _).trans (add_le_add (le_of_complex_lem_14 (p m)) ((sum_prod_le_lem_8 _ fun i => hw _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_self_add.trans (dg m u))) H0)))
    · exact le_of_eq_of_le (by simp [aux_sym_9766]) (by positivity : (0 : ℝ) ≤ _)
  push_cast
  have : (0 : ℝ) ≤ b * (H + 2 * ((b + 1) ^ (b + 1) * ((1 + b * (1 + 2 * b)) * H + b))) := by positivity
  generalize ((b : ℝ) + 1) ^ (b + 1) = N at this ⊢
  linarith
end
theorem aux_lem_319 {O : ValuationSubring ℂ} (h : ¬ ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) {N : ℕ} (n : 0 < N) : O.valuation (N : ℂ) = 1 := by
  induction N using induction_on_primes with
  | zero => exact n.false.elim
  | one => rw [Nat.cast_one, map_one]
  | prime_mul p a q ih => rw [Nat.cast_mul, map_mul, ih (Nat.pos_of_mul_pos_left n), mul_one,
      ((O.valuation_le_one_iff _).2 (natCast_mem O p)).eq_of_not_lt fun u => h ⟨p, q, u⟩]
attribute [local irreducible] A
open aux_sym_4729.Z aux_sym_4729.Z.AuxNs3922 in
theorem aux_lem_29002 {F : ℕ → ℕ} {S : aux_sym_10109} (g : AuxStruct114 F) (nm : aux_sym_4729.AuxNs3439 F S) (red : aux_sym_4729.auxDef_12687 F) {D : AuxStruct54} {M R : ℕ} (sd : aux_sym_2788 D R) (l : AuxNs34 M R) :
    AuxNs591 (S.C D) (F (F R)) M fun _ : Fin (0 + 1) => 1 := by
  have le : ∀ R, R ≤ F R := fun R => (aux_sym_151 le_rfl).trans (g.le R)
  have s2 := aux_sym_9924 sd (le R)
  have l' : AuxNs34 M (F R) := ⟨l.1, l.2.1, l.2.2.trans (le _)⟩
  have aux_sym_2187 : AuxNs34 3 R := ⟨three_pos, dvd_rfl, aux_sym_4729.K.P.aux_sym_105 sd.1⟩
  have z0 : ∀ {R}, aux_sym_2788 D R → aux_sym_4729.auxDef_6426 ℝ R (0 : aux_sym_3583 D.n ℝ) := fun s _ => aux_sym_4729.AuxNs924.aux_sym_738 (aux_sym_4729.K.P.aux_sym_105 s.1)
  have aux_sym_9297 := nm.nm D M _ sd l
  have aux_sym_1186 := nm.nm D 3 _ sd aux_sym_2187
  obtain ⟨k', -, -, -, h_step_34112, -⟩ := aux_sym_9297.bs
  have dq : H.aux_sym_8996 D 1 1 := ⟨aux_lem_20394, fun i j => by rw [Matrix.one_apply]; split_ifs <;> rfl⟩
  refine ⟨⟨⟨l.1, ⟨1, l.2.1, fun _ => ⟨dq, by rwa [inv_one]⟩⟩, fun _ γ u => ⟨γ, aux_sym_10111 l.2.1 u, by rw [one_mul, mul_one]⟩⟩, rfl⟩,
    ⟨(aux_sym_4729.AuxNs4961.up (ad (j := 2) s2.1 (ad (j := 1) s2.1 (ad (j := 0) s2.1 (aux_sym_151 l'.2.2) (aux_sym_151 aux_sym_9297.r)) (aux_sym_151 aux_sym_1186.r)) (aux_sym_151 s2.2.1.1))).trans (g.le _),
      aux_lem_7231 aux_sym_9297.ζ (le _), aux_lem_7231 aux_sym_1186.ζ (le _)⟩, fun i => ?_, fun γ hγ => ?_⟩
  · rw [aux_eq_lem_15413]
    exact aux_lem_16257 (nm.aux_sym_8744 D D _ 0 M 3 _ sd sd l aux_sym_2187 (fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      exacts [aux_sym_4729.AuxNs924.aux_lem_17504 (c := 1) (by exact_mod_cast l.1.trans_le l.2.2) (l.1.trans_le l.2.2), aux_sym_4729.AuxNs924.aux_sym_738 (l.1.trans_le l.2.2)])
      (z0 sd) (aux_decl_78 aux_lem_20394)) (le _)
  · obtain ⟨t, st, t1, hδ⟩ := ((red D _ sd).2.2 M l.1 l.2.2).2 γ (aux_lem_26490 hγ fun _ _ => one_dvd _)
    have e : aux_decl_598 (S.C D) M M (aux_sym_5088 γ) = aux_decl_598 (S.C D) M M (aux_sym_5088 t) := funext fun u => propext
      ⟨fun p => by simpa using aux_sym_76 h_step_34112 (inv_mem hδ) p, fun p => by simpa using aux_sym_76 h_step_34112 hδ p⟩
    rw [e, aux_eq_lem_15413]
    exact nm.aux_sym_8744 D D _ 0 M M _ s2 s2 l' l' (fun i j => aux_sym_4729.AuxNs924.aux_lem_17504 (st i j).1 (aux_sym_4729.K.P.aux_sym_105 s2.1)) (z0 s2) (aux_decl_78 (aux_lem_10051 t1))
theorem aux_lem_16781 (a : AuxStruct182) (aux_sym_2410 : Z.complexDef_82) (r2 : Z.numberFieldPrimeComplexDef) (fl : aux_sym_4729.K.auxDef_9620) (aux_sym_2405 : aux_sym_4729.Z.auxDef_11346) (aux_sym_5789 : aux_sym_4729.Z.auxDef_9714) {F : ℕ → ℕ} {S : aux_sym_10109} (g : AuxStruct114 F)
    (nm : aux_sym_4729.AuxNs3439 F S) (red : aux_sym_4729.auxDef_12687 F) : AuxNs5875.numberFieldComplexDef_2 (aux_sym_8270 F) S := fun D M R sd l y m k _ η aux_sym_2634 aux_sym_10683 hη => by
  have aux_sym_5109 := aux_lem_29002 g nm red sd l
  obtain ⟨M0, aux_sym_7414, -⟩ := l
  have B : aux_sym_6058 (F (F R)) := le_trans sd.1 (aux_sym_4729.Z.aux_lem_14776 g (j := 0) (k := 2) (by omega) R)
  have N : A 30 (F (F R)) ≤ aux_sym_8270 F R := (aux_sym_4729.Z.aux_sym_5572 g 4 2 R (by omega)).trans (aux_sym_4729.Z.aux_lem_14776 g (by omega) R)
  generalize aux_sym_8270 F R = Z at N ⊢
  generalize F (F R) = b at aux_sym_5109 B N
  generalize S.C D = C at η aux_sym_2634 aux_sym_10683 hη aux_sym_5109 ⊢
  have sz := aux_sym_5109.sz.1
  obtain ⟨-, -, ζ, -, aux_sym_7502, e, -, W⟩ := fl (A 7 b) {z | aux_sym_1701 (A 7 b) z} (aux_sym_4729.AuxNs4961.aux_sym_7269 B) fun _ => id
  rw [← e] at W
  haveI := adjoin.finiteDimensional (aux_sym_7502.tower_top (A := ℚ))
  haveI : NumberField ℚ⟮ζ⟯ := {}
  replace e : ∀ z : ℂ, aux_sym_1701 (A 7 b) z → z ∈ ℚ⟮ζ⟯ := fun z h => e.ge (subset_adjoin _ _ h)
  refine ⟨?_, fun y' m' O v ⟨σ, s, aux_sym_4847⟩ => ?_⟩
  · have u : ∀ i, aux_sym_638 (C.θ 3 y) i ∈ k := fun i => mem_of_ring_hom_lem_14 a.G k fun σ s => (congrFun (aux_decl_44 C M0 aux_sym_7414 (s _ aux_sym_2634) (s _ aux_sym_10683) m m
      (funext fun j => (s _ (hη j ▸ (η j).2)).symm)) i).symm
    obtain ⟨ξ, hξ⟩ : ∃ ξ : _ → k, ∀ i, (ξ i : ℂ) = aux_sym_638 (C.θ 3 y) i := ⟨fun i => ⟨_, u i⟩, fun _ => rfl⟩
    refine ⟨ξ, ⟨⟨m, inferInstance, aux_sym_2634, fun i j => u (i, j)⟩, hξ⟩, ?_⟩
    obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((aux_sym_5404 C).model.ne y m)
    obtain ⟨k', _, le, z⟩ : ∃ (k' : AuxStruct297) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' := ⟨_, aux_sym_2832.aux_sym_7288.intermediate_field_number_field_of_complex_lem k (η := fun _ : Unit => ζ)
      fun _ => (aux_sym_7502.tower_top (A := ℚ)).isAlgebraic, le_sup_left, aux_sym_2832.aux_sym_7288.aux_lem_16176 k (fun _ : Unit => ζ) ()⟩
    have h0 := aux_sym_6339 ξ
    have aux_sym_5200 := aux_sym_4729.AuxNs4961.aux_sym_7269 (j := 7) B
    have o : ∀ {j}, 1 ≤ A j (A 7 b) := aux_sym_2745 aux_sym_5200 (by decide)
    have t : ∀ {j}, 2 ≤ A j (A 7 b) := aux_sym_2745 aux_sym_5200 (by decide)
    have i : ∀ {j}, A 7 b ≤ A j (A 7 b) := aux_sym_151 le_rfl
    have r : ∀ {j}, C.r M ≤ A j (A 7 b) := aux_sym_151 (aux_sym_151 (by omega))
    have n := (aux_sym_255 (j := 9) aux_sym_5200 (aux_sym_255 (j := 8) aux_sym_5200 r r) (aux_sym_255 (j := 8) aux_sym_5200 i (ad (j := 7) aux_sym_5200 o (aux_sym_255 (j := 6) aux_sym_5200 t (aux_sym_255 (j := 5) aux_sym_5200
      (aux_sym_9569 (j := 4) aux_sym_5200 (ad (j := 3) aux_sym_5200 i o) (ad (j := 3) aux_sym_5200 i o)) (ad (j := 4) aux_sym_5200 o (ad (j := 3) aux_sym_5200 (aux_sym_255 (j := 2) aux_sym_5200 i (ad (j := 1) aux_sym_5200 o
        (aux_sym_255 (j := 0) aux_sym_5200 t i))) i))))))).trans (aux_sym_4729.AuxNs4961.aux_eq_lem_6854.le.trans ((aux_sym_4729.AuxNs4961.aux_le_lem_8047 (by decide)).trans N))
    have hw : ∀ i, aux_sym_9766 (⟨_, le (ξ (i, c₁)).2⟩ : k') ≤ ht ξ := fun i =>
      (eq_of_number_field_complex_lem a.h0 (x := (⟨_, le (ξ (i, c₁)).2⟩ : k')) (x' := ξ (i, c₁)) rfl).trans_le (aux_le_lem_1191 ξ (i, c₁))
    have rr : ∀ j, aux_sym_9152 ℂ (A 7 b) (fun i => (ξ (i, c₁) : ℂ)) (η j : ℂ) := fun j => by
      simp only [hη, hξ]
      exact (aux_sym_2405 D C b M _ _ B aux_sym_5109 c₁).2 y m n₁ j.2 (.inl j.1)
    have := fun j => (eq_of_number_field_complex_lem a.h0 (x := η j) (x' := (⟨_, le (η j).2⟩ : k')) rfl).trans_le (le_of_complex_card_lem
      (fun t h => adjoin_simple_le_iff.2 z (e t h)) ((Fintype.card_fin _).trans_le (aux_sym_151 (by omega))) h0 hw (rr j))
    refine (aux_sym_2832.aux_sym_7288.aux_sym_2880.aux_sym_8026 η).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun j _ => this j).trans ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 n) (by linarith)
  have aux_sym_7269 : ∀ p : ℕ, p.Prime → O.valuation (p : ℂ) < 1 → A 30 b < p := fun p q u =>
    not_le.1 fun l => u.ne (complex_eq_lem_146 O (Nat.dvd_factorial q.pos (l.trans N)) v)
  have fx : ∀ z ∈ ℚ⟮ζ⟯, σ z = z := by
    by_cases h : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
    · obtain ⟨p, q, u⟩ := h
      exact fun z w => by_contra fun n => (aux_sym_7269 p q u).not_ge ((Nat.cast_le.1 ((Int.le_of_dvd (abs_pos.2 (NumberField.discr_ne_zero _))
        ((dvd_abs _ _).2 (r2 _ p O σ q u s ⟨z, w, n⟩))).trans W.2)).trans (aux_sym_4729.AuxNs4961.aux_eq_lem_6854.le.trans (aux_sym_4729.AuxNs4961.aux_le_lem_8047 (by decide))))
    · obtain ⟨N', aux_sym_10678, aux_sym_4763⟩ := aux_sym_2832.aux_sym_7288.AuxNs444.aux_sym_4763 ℚ⟮ζ⟯
      exact aux_sym_4763 O σ (aux_lem_319 h aux_sym_10678) s
  refine ⟨⟨σ, s, aux_decl_44 C M0 aux_sym_7414 (fx _ (e _ (aux_sym_4729.Z.aux_lem_7231 aux_sym_5109.sz.2.2 (aux_sym_151 le_rfl)))) (fx _ (e _ (aux_sym_4729.Z.aux_lem_7231 aux_sym_5109.sz.2.1 (aux_sym_151 le_rfl)))) m m' aux_sym_4847⟩, ?_⟩
  rintro nb ⟨γ, hγ, x, rfl, rfl⟩
  obtain ⟨t, t1, t2⟩ := aux_lem_12891 O ((C.base M M0 aux_sym_7414).1.model.ne x m)
  have aux_sym_9222 : C.θ M (aux_sym_47 γ x) t ≠ 0 := fun u => by simpa [aux_sym_638, u, t1] using congrFun aux_sym_4847 (t, t)
  have aux_sym_8421 : ∀ i, aux_sym_138 (C.θ M) t x i ∈ O ∧ O.valuation (aux_sym_138 (C.θ M) t (aux_sym_47 γ x) i - aux_sym_138 (C.θ M) t x i) < 1 := fun i => ⟨t2 i, by
    rw [show aux_sym_138 (C.θ M) t (aux_sym_47 γ x) i = _ from congrFun aux_sym_4847 (i, t)]
    exact s _ (hη (i, t) ▸ isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (η (i, t)))) (t2 i)⟩
  refine ⟨γ, ?_, x, rfl, rfl⟩
  by_cases h : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
  · obtain ⟨p, q, u⟩ := h
    exact aux_sym_5789 D C b M _ _ B aux_sym_5109 p q (aux_sym_7269 p q u) O u x m γ hγ t nb t1 aux_sym_9222 aux_sym_8421
  · obtain ⟨N', aux_sym_10678, hN⟩ := aux_sym_2410 D C M M0 aux_sym_7414
    exact hN x m γ hγ O t (aux_lem_319 h aux_sym_10678) nb t1 aux_sym_9222 aux_sym_8421
end AuxNs1671.aux_sym_6599
