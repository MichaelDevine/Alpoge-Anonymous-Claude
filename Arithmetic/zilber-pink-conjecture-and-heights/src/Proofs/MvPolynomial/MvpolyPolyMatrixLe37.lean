import Proofs.Polynomial.PolySubmoduleLinearMapNeZero
import Proofs.Polynomial.PolyMatrixDetEq39
import Proofs.General.AuxLemmas1568

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs2689
open aux_sym_6671 aux_sym_6671.AuxNs5964 Matrix Finset Polynomial aux_sym_4729.AuxNs924
variable {F G : Sc} {R n a c : ℕ} (g : AuxStruct114 F)
include g

theorem aux_sym_6807 (k R : ℕ) : A (9 * k) R ≤ F^[k] R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply', mul_add, add_comm, ← aux_eq_lem_6854]; exact (g.le _).trans (g.mono ih)
omit g in
theorem aux_sym_212 (j : ℕ) : F (F^[j] R) ≤ F^[j + 1] R := (Function.iterate_succ_apply' F j R).ge
variable (b : aux_sym_6058 R)
include b
omit g in
theorem aux_lem_13945 {K : Type} [CommRing K] (l : c ≤ R) : aux_sym_1701 R (c : K) := by
  simpa using aux_lem_17504 (K := K) (c := c) (R := R) (by simpa using l) (aux_sym_6691 b)
section
variable (j : ℕ) {K ι : Type} [CommRing K] {x y : K} {s : Finset ι} {u v : ι → K}
theorem aux_sym_255 (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a * c ≤ F^[j + 1] R :=
  (aux_sym_351 h h').trans ((aux_le_lem_6280 g (aux_sym_3013 g b j) (k := 1)).trans (aux_sym_212 j))
theorem aux_sym_6979 (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a ^ c ≤ F^[j + 1] R :=
  (aux_sym_32 (le_add_right h) (le_add_right h')).trans ((aux_le_lem_6280 g (aux_sym_3013 g b j) (k := 1)).trans (aux_sym_212 j))
theorem aux_sym_68 (h : a ≤ F^[j] R) (h' : c ≤ F^[j] R) : a + c ≤ F^[j + 1] R := (aux_sym_5847 g (aux_sym_3013 g b j) h h').trans (aux_sym_212 j)
theorem aux_lem_27358 (h : aux_sym_1701 (F^[j] R) x) (h' : aux_sym_1701 (F^[j] R) y) : aux_sym_1701 (F^[j + 1] R) (x + y) := aux_sym_8505 (aux_lem_11234 g (aux_sym_3013 g b j) h h') (aux_sym_212 j)
theorem aux_lem_27463 (h : aux_sym_1701 (F^[j] R) x) (h' : aux_sym_1701 (F^[j] R) y) : aux_sym_1701 (F^[j + 1] R) (x - y) := aux_sym_8505 (aux_lem_21782 g (aux_sym_3013 g b j) h h') (aux_sym_212 j)
theorem prod_mem_lem_10 (l : #s ≤ F^[j] R) (h : aux_sym_8288 (F^[j] R) u) : aux_sym_1701 (F^[j + 1] R) (∏ i ∈ s, u i) :=
  aux_sym_8505 (prod_mem_of_finset_lem_21 g (aux_sym_3013 g b j) l fun i _ => h i) (aux_sym_212 j)
theorem sum_mem_lem_8 (l : #s ≤ F^[j] R) (h : aux_sym_8288 (F^[j] R) u) (h' : aux_sym_8288 (F^[j] R) v) : aux_sym_1701 (F^[j + 1] R) (∑ i ∈ s, u i * v i) :=
  aux_sym_8505 (sum_mem_of_finset_lem_21 g (aux_sym_3013 g b j) l h h') (aux_sym_212 j)
theorem aux_lem_21119 (h : aux_sym_1701 (F^[j] R) x) (l : c ≤ F^[j] R) : aux_sym_1701 (F^[j + 1] R) (x ^ c) := by
  have := prod_mem_lem_10 g b j (s := range c) ((card_range c).trans_le l) fun _ => h
  rwa [prod_const, card_range] at this
theorem of_complex_lem_82 {x : ℂ} {z : ℤ} (h : aux_sym_1701 (F^[j] R) x) (l : |z| ≤ (F^[j] R : ℕ)) : aux_sym_1701 (F^[j + 1] R) (x ^ z) := by
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast]; exact aux_lem_21119 g b j h (by simpa using l)
  · rw [_root_.zpow_neg, zpow_natCast]; exact aux_lem_4805 (aux_lem_21119 g b j h (by simpa using l))
end
theorem aux_lem_23795 (l : n ≤ R) {M : aux_sym_5046 n ℚ} (h : aux_sym_10453 R M) (l' : c ≤ R) : aux_sym_10453 (F^[2] R) (M ^ c) := by
  have B := aux_sym_8675 g b
  have : ∀ k, aux_sym_10453 (aux_sym_9569^[8 * k] (F R)) (M ^ k) := fun k => by
    induction k with
    | zero => exact fun i j => by rw [pow_zero, one_apply]; split_ifs; exacts [aux_lem_14744 B, aux_sym_738 (aux_sym_6691 B)]
    | succ k ih =>
      have e := (aux_sym_4613 g R).trans (aux_sym_2349 (8 * k) _)
      intro i j
      rw [pow_succ, show 8 * (k + 1) = 4 + (4 + 8 * k) by ring, Function.iterate_add_apply, Function.iterate_add_apply, mul_apply]
      exact sum_mem_of_card_lem_2 ((card_fin n).trans_le (l.trans (e.trans (aux_sym_2349 4 _)))) fun t _ => aux_lem_24486 (ih i t) (aux_sym_8505 (h t j) e) ((aux_sym_6691 b).trans e)
  have e : 32 * c ≤ F R := (aux_sym_351 (aux_sym_6691 b) l').trans (aux_le_lem_6280 g b (k := 1))
  exact (this c).mono ((aux_le_lem_3538 (R := F R) (by omega)).trans ((aux_sym_5572 g (F^[1] R)).trans (aux_sym_212 1)))

theorem aux_sym_4076 (l : n ≤ R) {M : aux_sym_5046 n ℚ} (h : aux_sym_10453 R M) : ∃ P : ℚ[X], AuxNs4330 (F^[16] R) (aeval M P) ∧ Set.InjOn (aeval · P) (aux_sym_638 M) ∧
    ∀ x ∈ aux_sym_638 M, aeval x P ≠ 0 ∧ ∀ y ∈ aux_sym_638 M, x + y ∈ aux_sym_638 M → aeval (x + y) P = aeval x P * aeval y P := by
  classical
  have B := aux_sym_3013 g b
  obtain ⟨Λ, e, lc⟩ : ∃ Λ : Finset ℂ, aux_sym_638 M = Λ ∧ Λ.card ≤ (minpoly ℚ M).natDegree := ⟨_, rootSet_def _ _,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)⟩
  have dg : (minpoly ℚ M).natDegree ≤ n :=
    (natDegree_le_of_dvd M.minpoly_dvd_charpoly M.charpoly_monic.ne_zero).trans_eq (by simp)
  replace lc := (lc.trans dg).trans l
  have aux_sym_1726 : ∀ t : Λ, aux_sym_1701 (F^[5] R) (t : ℂ) := fun t => by
    obtain ⟨z, z0, aux_sym_7014⟩ := alg_hom_complex_ne_zero_lem_3 M (e.ge t.2)
    exact aux_sym_8505 (AuxNs187.aux_sym_7358 b ((Fintype.card_fin n).trans_le l) (h.map _) z0 aux_sym_7014) ((aux_lem_29977 (by omega) R).trans (aux_sym_6807 g 5 R))
  have aux_sym_5404 : A 1 (F^[2] R) ≤ F^[3] R := (aux_sym_5572 g _).trans (aux_sym_212 2)
  obtain ⟨u, u1, χ, c1, c2, aux_sym_10146⟩ := ring_hom_complex_ne_zero_of_finset_lem Λ (A 1 (F^[2] R))
    (fun σ a ha => e.le (rootSet_mapsTo σ.toRingHom.toRatAlgHom (e.ge ha))) (fun a a' ne => by
      obtain ⟨ψ, hψ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ (a - a' : ℂ)).1 (sub_ne_zero.2 (Subtype.coe_ne_coe.2 ne)))
      obtain ⟨x, ⟨x1, aux_sym_9368⟩, aux_sym_9616⟩ := (K.AuxNs366.aux_lem_5573 Λ (F^[2] R) {v | ∃ a b c : Λ, (c : ℂ) = a + b ∧
          v = fun i => (Pi.single a 1 : Λ → ℂ) i + (Pi.single b 1 : Λ → ℂ) i - (Pi.single c 1 : Λ → ℂ) i} (B 2)
        ((Fintype.card_coe Λ).trans_le (lc.trans (up g R 0 2))) (by
          rintro _ ⟨p, q, r, -, rfl⟩
          exact aux_sym_1496.2 fun i => aux_lem_27463 g b 1 (aux_lem_27358 g b 0 (aux_lem_11772 b p i) (aux_lem_11772 b q i)) (aux_lem_11772 (B 1) r i))).2
        (.X a - .X a') ((MvPolynomial.totalDegree_sub _ _).trans (le_trans (by simp) (aux_sym_6691 (B 2) (k := 1)))) ⟨fun i => ψ i, by
          rintro _ ⟨p, q, r, k, rfl⟩
          simp [dotProduct, add_mul, sub_mul, sum_add_distrib, Pi.single_apply, k], by
          rw [map_sub] at hψ
          simpa using (Rat.cast_ne_zero (α := ℂ)).2 hψ⟩
      have aux_sym_4502 : ∀ i, ((x i).num : ℚ) = x i := fun i => Rat.coe_int_num_of_den_eq_one (aux_sym_9368 i).1
      refine ⟨fun i => (x i).num, fun p q r k => ?_, fun i => ?_, fun k => aux_sym_9616 ?_⟩
      · have := x1 _ ⟨p, q, r, k, rfl⟩
        simp only [dotProduct, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
          sum_ite_eq', mem_univ, if_true, sub_eq_zero] at this
        rw [← aux_sym_4502 p, ← aux_sym_4502 q, ← aux_sym_4502 r] at this
        exact_mod_cast this.symm
      · have := (aux_sym_9368 i).2
        rw [← aux_sym_4502 i] at this
        exact_mod_cast this
      · rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, ← aux_sym_4502 a, ← aux_sym_4502 a', show (x a).num = (x a').num from k, sub_self])
    (M := F^[7] R) (aux_sym_255 g b 6 (aux_sym_6979 g b 5 (aux_sym_68 g b 4 (aux_sym_255 g b 3 (aux_sym_6691 (B 3)) aux_sym_5404) (aux_sym_6691 (B 4))) (lc.trans (up g R 0 5)))
      ((aux_sym_255 g b 3 aux_sym_5404 aux_sym_5404).trans (up g R 4 6)))
  replace u1 : u ≤ F^[11] R := u1.trans (aux_sym_255 g b 10 ((aux_sym_255 g b 0 lc lc).trans (up g R 1 10))
    (aux_sym_68 g b 9 (aux_sym_255 g b 8 (lc.trans (up g R 0 8)) (aux_sym_68 g b 7 le_rfl le_rfl)) (aux_sym_6691 (B 9))))
  obtain ⟨P, hP⟩ := aux_decl_478 (minpoly ℚ M) χ fun σ a ha => c1 σ a (e.le ha)
  have aux_sym_1403 := minpoly.monic (aux_lem_17650 M)
  obtain ⟨y, aux_sym_2778, y2⟩ := (aux_sym_378 g.le (F^[14] R) (Fin (n + 1)) Λ (of fun t k => (t : ℂ) ^ k.1) (fun t => χ t) ⊥ (B 14)
    ((Fintype.card_fin _).trans_le ((aux_sym_68 g b 0 l (aux_sym_6691 b)).trans (up g R 1 14)))
    (fun t k => aux_sym_8505 (aux_lem_21119 g b 5 (aux_sym_1726 t) ((Nat.lt_succ_iff.1 k.2).trans (l.trans (up g R 0 5)))) (up g R 6 14)) fun t => by
      obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := (aux_sym_10146 t t.2).1
      beta_reduce
      rw [aux_sym_5555]
      exact prod_mem_lem_10 g b 13 ((Fintype.card_coe Λ).trans_le (lc.trans (up g R 0 13))) fun s => of_complex_lem_82 g b 12
        (aux_lem_27358 g b 11 (aux_lem_13945 (B 11) u1) (aux_sym_8505 (aux_sym_1726 s) (up g R 5 11))) ((aux_sym_5336 s).trans (Nat.cast_le.2 (up g R 7 12)))).2
    (fun k => (P %ₘ minpoly ℚ M).coeff k) (funext fun t => by
      rw [← hP t (e.ge t.2), ← aeval_modByMonic_eq_self_of_root (q := minpoly ℚ M) (mem_rootSet.1 (e.ge t.2)).2,
        aeval_eq_sum_range' (Nat.lt_succ_of_le ((natDegree_modByMonic_le P aux_sym_1403).trans dg)), sum_range]
      simp only [mulVec, dotProduct, of_apply, Rat.smul_def, mul_comm])
  have ev : ∀ t ∈ Λ, aeval t (∑ k : Fin (n + 1), monomial k.1 (y k)) = χ t := fun t ht => by
    refine Eq.trans ?_ (congrFun aux_sym_2778 ⟨t, ht⟩)
    simp only [map_sum, aeval_monomial, mulVec, dotProduct, of_apply, eq_ratCast, mul_comm]
  refine ⟨∑ k : Fin (n + 1), monomial k.1 (y k), fun i j => ?_, e ▸ fun s hs t ht k => c2 hs ht ((ev s hs).symm.trans (k.trans (ev t ht))),
    e ▸ fun s hs => ⟨(ev s hs).symm ▸ (aux_sym_10146 s hs).2.1, fun t ht k => by rw [ev s hs, ev t ht, ev _ k, (aux_sym_10146 s hs).2.2 t ht k]⟩⟩
  simp only [map_sum, aeval_monomial, ← Algebra.smul_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact sum_mem_lem_8 g b 15 ((card_fin _).trans_le ((aux_sym_68 g b 0 l (aux_sym_6691 b)).trans (up g R 1 15))) (y2.mono (aux_sym_212 14)) fun k =>
    aux_sym_8505 (aux_lem_23795 g b l h ((Nat.lt_succ_iff.1 k.2).trans l) i j) (up g R 2 15)

omit g b in
theorem aux_decl_321 (h : aux_sym_10637 F G) : auxDef_13919 G := fun D 𝔱 x R s t m => by
  have g := h.1
  have b := s.1
  have l : D.n ≤ R := s.2.1
  refine aux_lem_10039 D 𝔱 x m (aux_sym_8288 (F^[5] R)) (AuxNs4330 (G R)) (fun i j => ?_) (fun ι V f c k => ?_) fun a ha => ?_
  · rw [one_apply]; split_ifs
    exacts [aux_lem_14744 (b.trans (h.aux_sym_333 R 0)), aux_sym_738 ((aux_sym_6691 b).trans (h.aux_sym_333 R 0))]
  · obtain ⟨v, v1, v2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x ∈ 𝔱 | aux_sym_8288 R x}
    have r := ((Submodule.finrank_le (Submodule.span ℚ {x ∈ 𝔱 | aux_sym_8288 R x})).trans_eq (Module.finrank_fin_fun ℚ)).trans l
    obtain ⟨u, u1, aux_sym_8753⟩ := aux_lem_117 ((Submodule.span_range_subtype_eq_top_iff 𝔱 fun i => (v1 i).1).2
      (v2.trans (le_antisymm (Submodule.span_le.2 fun _ a => a.1) t))) V f k
    replace u1 : u ≤ F^[3] R := u1.trans (aux_sym_255 g b 2 (c.trans (aux_sym_68 g b 1 (aux_sym_255 g b 0 l l) (l.trans (up g R 0 1)))) (r.trans (up g R 0 2)))
    refine ⟨_, fun i => ?_, aux_sym_8753⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_mem_lem_8 g b 4 ((card_fin _).trans_le (r.trans (up g R 0 4))) (fun k => aux_lem_21119 g b 3 (aux_lem_13945 (aux_sym_3013 g b 3) u1)
      (k.2.le.trans (r.trans (up g R 0 3)))) fun k => aux_sym_8505 ((v1 k).2 i) (up g R 0 4)
  · exact (aux_sym_4076 g (aux_sym_3013 g b 6) (l.trans (up g R 0 6)) ((aux_sym_8405 g (s.mono (up g R 0 5)) ha).mono (aux_sym_212 5))).imp fun P p =>
      ⟨aux_sym_10453.mono ((Function.iterate_add_apply F 16 6 R).ge.trans (h.aux_sym_333 R _)) p.1, p.2⟩

end aux_sym_4729.aux_sym_5021.AuxNs2689
