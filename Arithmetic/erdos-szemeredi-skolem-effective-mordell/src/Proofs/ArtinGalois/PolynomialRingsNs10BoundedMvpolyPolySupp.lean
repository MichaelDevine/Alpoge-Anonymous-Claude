module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

section Bounded
variable {σ : Type}

private def IsMvpolyPolySuppLePred22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_mem_of_mvpoly_poly_lem_2 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    IsMvpolyPolySuppLePred22 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha, Int.natAbs_zero]

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_62 (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_2 (support_add (p := P) (q := Q)),
    coeff_sum_mem_of_mvpoly_poly_lem_2 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_mem_of_mvpoly_poly_lem_2 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem mvpoly_poly_supp_le_lem_102 (m : σ →₀ ℕ) (c : ℤ) : IsMvpolyPolySuppLePred22 (monomial m c) = c.natAbs := by
  classical
  unfold IsMvpolyPolySuppLePred22
  rw [support_monomial]
  split_ifs with h <;> simp [h, coeff_monomial]

private theorem sum_le_of_mvpoly_poly_lem_34 {β : Type} (s : Finset β) (f : β → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, IsMvpolyPolySuppLePred22 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsMvpolyPolySuppLePred22]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_62 _ _).trans (Nat.add_le_add_left ih _)

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_26 (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P * Q) ≤ IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := by
  calc IsMvpolyPolySuppLePred22 (P * Q)
      = IsMvpolyPolySuppLePred22 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (sum_le_of_mvpoly_poly_lem_34 _ _).trans <| Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_34 _ _).trans
          (Finset.sum_le_sum fun b _ => (mvpoly_poly_supp_le_lem_102 _ _).le)
    _ = IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := by
        simp only [IsMvpolyPolySuppLePred22, Finset.sum_mul_sum, Int.natAbs_mul]

private theorem mvpoly_poly_eq_lem_34 (a : ℕ) : Bounded2 a (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply]
  exact (mvpoly_poly_supp_le_lem_102 0 1).trans_le Nat.one_le_two_pow

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P)
    (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (combinatorics_graph_le_of_mvpoly_poly_lem_26 P Q).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add 2 a b).symm)⟩

private theorem prod_mem_of_mvpoly_poly_lem_12 {β : Type} {a : ℕ} (s : Finset β) (f : β → MvPolynomial σ ℤ)
    (h : ∀ j ∈ s, Bounded2 a (f j)) : Bounded2 (s.card * a) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_34 (σ := σ) 0
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, Nat.succ_mul, add_comm]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (h b (Finset.mem_insert_self b s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem card_sum_mem_of_mvpoly_poly_lem_10 {β : Type} {a : ℕ} (s : Finset β) (f : β → MvPolynomial σ ℤ)
    (h : ∀ j ∈ s, Bounded2 a (f j)) : Bounded2 (a + s.card) (∑ j ∈ s, f j) := by
  refine ⟨(totalDegree_finsetSum s f).trans (Finset.sup_le fun j hj => (h j hj).1.trans
    (Nat.le_add_right a _)), (sum_le_of_mvpoly_poly_lem_34 s f).trans ?_⟩
  calc ∑ j ∈ s, IsMvpolyPolySuppLePred22 (f j) ≤ s.card * 2 ^ a :=
        Finset.sum_le_card_nsmul _ _ _ fun j hj => (h j hj).2
    _ ≤ 2 ^ s.card * 2 ^ a := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = 2 ^ (a + s.card) := by rw [pow_add, mul_comm]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {τ : Type} {a : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) : Bounded2 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem mvpoly_poly_prop_lem_302 {a : ℕ} (i : σ) {k : ℕ} (hk : k ≤ a) :
    Bounded2 a (X i ^ k : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow]; exact hk, ?_⟩
  rw [X_pow_eq_monomial]
  exact (mvpoly_poly_supp_le_lem_102 _ _).trans_le (Nat.one_le_two_pow)


end Bounded

section ArtinGaloisNs2148

private theorem artin_galois_eq_lem_10542 {K ι : Type} [Field K] [CharZero K] [Finite ι] (w : ι → K) :
    ∃ s : Finset ι, AlgebraicIndependent ℚ (fun i : s => w i) ∧
      ∀ l, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : s => w i)) (w l) := by
  classical
  have := Fintype.ofFinite ι
  let T : Finset (Finset ι) := Finset.univ.filter fun s : Finset ι => AlgebraicIndepOn ℚ w ↑s
  have hT : ∀ s : Finset ι, s ∈ T ↔ AlgebraicIndepOn ℚ w ↑s := by simp [T]
  have h0 : (∅ : Finset ι) ∈ T := by
    rw [hT]
    simpa [AlgebraicIndepOn] using (algebraicIndependent_empty_iff ℚ K).2 (algebraMap ℚ K).injective
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image T Finset.card ⟨∅, h0⟩
  have hs' : AlgebraicIndepOn ℚ w (s : Set ι) := (hT s).1 hs
  refine ⟨s, hs', fun l => ?_⟩
  by_contra h
  by_cases hl : l ∈ s
  · exact h (isAlgebraic_algebraMap (⟨w l, Algebra.subset_adjoin ⟨⟨l, hl⟩, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range fun i : s => w i)))
  · have hi : AlgebraicIndepOn ℚ w (insert l (s : Set ι)) :=
      hs'.insert (by rwa [Set.image_eq_range])
    have := hmax (insert l s) ((hT _).2 (by simpa using hi))
    rw [Finset.card_insert_of_notMem hl] at this
    omega

private theorem nat_deg_tot_deg_le_of_mvpoly_poly_lem_12 {K σ : Type} [Field K] [CharZero K] {v : σ → K}
    (core_arithmetic_eq_lem_15176 : AlgebraicIndependent ℚ v) {a : K} {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0)
    (ha : aeval (fun o : Option σ => o.elim a v) H = 0) :
    IsIntegral (gen v) a ∧ (minpoly (gen v) a).natDegree ≤ H.totalDegree := by
  let φ : MvPolynomial σ ℤ →+* gen v :=
    (aeval (R := ℤ) fun i =>
      (⟨v i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩ : gen v)).toRingHom
  have zmodDef_48 : ∀ p, ((φ p : gen v) : K) = aeval v p := by
    intro p
    induction p using MvPolynomial.induction_on <;> simp_all [φ]
  have hφ : Function.Injective φ := by
    intro p q hpq
    have IsConvexMeasureExistsPred82 : AlgebraicIndependent ℤ v := core_arithmetic_eq_lem_15176.restrictScalars (algebraMap ℤ ℚ).injective_int
    apply IsConvexMeasureExistsPred82
    simpa [zmodDef_48] using congrArg Subtype.val hpq
  set p := (optionEquivLeft ℤ σ H).map φ
  have hp0 : p ≠ 0 :=
    (Polynomial.map_ne_zero_iff hφ).2 ((optionEquivLeft ℤ σ).injective.ne (by simpa using hH))
  have hpa : Polynomial.aeval a p = 0 := by
    rw [← ha]
    clear ha hp0 hH
    induction H using MvPolynomial.induction_on with
    | C r => simp [p]
    | add P Q hP hQ => simp_all [p]
    | mul_X P o hP => cases o <;> simp_all [p, optionEquivLeft_X_none, optionEquivLeft_X_some]
  refine ⟨IsAlgebraic.isIntegral (show IsAlgebraic (gen v) a from ⟨p, hp0, hpa⟩), ?_⟩
  calc (minpoly (gen v) a).natDegree ≤ p.natDegree :=
        Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hp0 hpa)
    _ ≤ (optionEquivLeft ℤ σ H).natDegree := Polynomial.natDegree_map_le
    _ ≤ H.totalDegree := by rw [natDegree_optionEquivLeft]; exact degreeOf_le_totalDegree H none

private theorem submodule_prod_mem_of_nat_deg_lem {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]
    (w : ι → K) {D : ℕ} (hD : 0 < D)
    (hw : ∀ l, IsIntegral F (w l) ∧ (minpoly F (w l)).natDegree ≤ D) {a : K}
    (ha : a ∈ Algebra.adjoin F (Set.range w)) :
    a ∈ Submodule.span F (Set.range fun α : ι → Fin D => ∏ l, w l ^ (α l : ℕ)) := by
  classical
  set S := Submodule.span F (Set.range fun α : ι → Fin D => ∏ l, w l ^ (α l : ℕ))
  have deriv_coeff_nat_deg_le_lem_6 : ∀ l n (α : ι → Fin D), w l ^ n * ∏ k ∈ Finset.univ.erase l, w k ^ (α k : ℕ) ∈ S := by
    intro l n α
    set q := minpoly F (w l)
    have hlt : (Polynomial.X ^ n %ₘ q).natDegree < D :=
      (Polynomial.natDegree_modByMonic_lt _ (minpoly.monic (hw l).1) (minpoly.ne_one _ _)).trans_le
        (hw l).2
    have hn : w l ^ n = Polynomial.aeval (w l) (Polynomial.X ^ n %ₘ q) := by
      rw [Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval F (w l))]; simp
    rw [hn, Polynomial.aeval_eq_sum_range' hlt, Finset.sum_mul, Finset.sum_range]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Function.update α l i, ?_⟩)
    dsimp only
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hmul : ∀ l, ∀ b ∈ S, w l * b ∈ S := by
    intro l b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨α, rfl⟩ := hb
      dsimp only
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← mul_assoc, ← pow_succ']
      exact deriv_coeff_nat_deg_le_lem_6 l _ α
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact S.add_mem hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact S.smul_mem r hb
  have core_arithmetic_eq_lem_7230 : ∀ b ∈ S, a * b ∈ S := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hmul l
    | algebraMap r => intro b hb; rw [← Algebra.smul_def]; exact S.smul_mem r hb
    | add x y _ _ hx hy => intro b hb; rw [add_mul]; exact S.add_mem (hx b hb) (hy b hb)
    | mul x y _ _ hx hy => intro b hb; rw [mul_assoc]; exact hx _ (hy b hb)
  have h1 : (1 : K) ∈ S := Submodule.subset_span ⟨fun _ => ⟨0, hD⟩, by simp⟩
  simpa using core_arithmetic_eq_lem_7230 1 h1

end ArtinGaloisNs2148

section ConvexMeasureNs2232

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  let ⟨H, hH, hb, h0⟩ := hx
  ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, h0⟩

private theorem artin_galois_prop_lem_1126 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : QuotOfSize g w x) : QuotOfSize g' w x :=
  let ⟨a, b, ha, hb, h0, h1⟩ := hx
  ⟨a, b, witt_subspace_prop_of_mvpoly_poly_lem_190 h ha, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, h0, h1⟩

private theorem artin_galois_prop_of_inj_lem_48 {σ τ K : Type} [CommRing K] {w : τ → K} {f : σ → τ}
    (hf : Function.Injective f) {x : K} {g : ℕ} (hx : QuotOfSize g (w ∘ f) x) :
    QuotOfSize g w x := by
  obtain ⟨a, b, ha, hb, h0, h1⟩ := hx
  exact ⟨rename f a, rename f b, polynomial_rings_prop_of_mvpoly_poly_lem_1020 hf ha, polynomial_rings_prop_of_mvpoly_poly_lem_1020 hf hb,
    by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩

private theorem card_sum_prop_of_mvpoly_poly_lem_2 {ι μ K : Type} [Field K] [Fintype μ] {w : ι → K} {e d : ℕ}
    (c : μ → K) (m : μ → MvPolynomial ι ℤ) (hc : ∀ j, QuotOfSize e w (c j))
    (hm : ∀ j, Bounded2 d (m j)) :
    QuotOfSize (e + e * Fintype.card μ + d + Fintype.card μ) w (∑ j, c j * aeval w (m j)) := by
  classical
  choose a b ha hb h0 h1 using hc
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Finset μ, Bounded2 (e * Fintype.card μ) (∏ k ∈ s, b k) := fun s =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 ((Nat.mul_le_mul_right e (Finset.card_le_univ s)).trans_eq (mul_comm _ _))
      (prod_mem_of_mvpoly_poly_lem_12 _ _ fun k _ => hb k)
  refine ⟨∑ j, a j * (∏ k ∈ Finset.univ.erase j, b k) * m j, ∏ j, b j, ?_, ?_, ?_, ?_⟩
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by rw [Finset.card_univ])
      (card_sum_mem_of_mvpoly_poly_lem_10 _ _ fun j _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (ha j) (mvpoly_poly_tot_deg_le_lem_206 _)) (hm j))
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_tot_deg_le_lem_206 Finset.univ)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  · rw [map_prod, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [map_mul, map_prod]
    linear_combination (∏ k ∈ Finset.univ.erase j, aeval w (b k)) * aeval w (m j) * h1 j

private theorem artin_galois_le_lem_1256 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b :=
  ((by omega : b < b + 2).trans_le (Nat.le_self_pow (by omega) _)).trans_le (hG.2 b)

private theorem mono_eq_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g :=
  hG.1.monotone_iterate_of_le_map (artin_galois_le_lem_1256 hG g).le h

private theorem artin_galois_le_lem_1494 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i g x y : ℕ} (hx : x ≤ G^[i] g)
    (hy : y ≤ G^[i] g) : x + y ≤ G^[i + 1] g ∧ x * y ≤ G^[i + 1] g ∧ x ^ y ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] g
  have deriv_coeff_nat_deg_le_lem_6 : x ^ y ≤ G m :=
    ((Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
      (hG.2 m)
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m)
  exact ⟨by nlinarith, by nlinarith, deriv_coeff_nat_deg_le_lem_6⟩

private theorem artin_galois_le_lem_438 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i g x : ℕ} (hx : x ≤ G^[i] g) :
    G x ≤ G^[i + 1] g ∧ x + 1 ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  exact ⟨hG.1 hx, hx.trans_lt (artin_galois_le_lem_1256 hG _)⟩

end ConvexMeasureNs2232

theorem artin_galois_eq_lem_2010 : IsArtinGaloisEqPred1382 := by
  intro G G' hGG' h_step_hyp_56674 h_step_hyp_33998 h_exists_hyp_322 h_step_hyp_60506 E g ι _ w x hw hx hxw
  classical
  have hG := hGG'.1
  obtain ⟨s, hs, halg⟩ := artin_galois_eq_lem_10542 w
  let v : s → E.K := fun i => w i
  let E' : ArtinGaloisNs758 := { K := E.K, τ := s, y := v, indep := hs }
  have hcs : Fintype.card s ≤ g :=
    (Fintype.card_coe s).trans_le ((Finset.card_le_univ s).trans hw.2.1)
  have hsize : ∀ {h : ℕ} {a : E.K}, g ≤ h → AlgOfSize h E.y a →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range v)) a → AlgOfSize (G (h + 1)) v a := by
    intro h a hgh ha h_step_hyp_29476
    refine h_step_hyp_33998 E (h + 1) (Option s) (fun o => o.elim a v) ⟨by linarith [hw.1], ?_, ?_⟩ ?_
    · rw [Fintype.card_option]; omega
    · rintro (_ | i)
      · exact artin_galois_prop_lem_3028 (Nat.le_succ h) ha
      · exact artin_galois_prop_lem_3028 (by omega) (hw.2.2 i)
    · rw [hs.option_iff_transcendental]
      exact fun h => h h_step_hyp_29476
  set D := G (g + 1) with h_step_hyp_8568
  have IsPolyCoeffNatDegLePred6 : ∀ l, IsIntegral (gen v) (w l) ∧ (minpoly (gen v) (w l)).natDegree ≤ D := by
    intro l
    obtain ⟨H, hH, h_step_hyp_60686, h_ne_zero_hyp_280⟩ := hsize le_rfl (hw.2.2 l) (halg l)
    exact (nat_deg_tot_deg_le_of_mvpoly_poly_lem_12 hs hH h_ne_zero_hyp_280).imp_right fun h => h.trans h_step_hyp_60686.1
  have hD : 0 < D := (Nat.zero_le _).trans_lt (artin_galois_le_lem_1256 hG _)
  have hint : ∀ a ∈ Algebra.adjoin (gen v) (Set.range w),
      IsAlgebraic (Algebra.adjoin ℚ (Set.range v)) a := by
    intro a ha
    have : IsIntegral (gen v) a := Algebra.adjoin_le (S := integralClosure (gen v) E.K)
      (by rintro _ ⟨l, rfl⟩; exact (IsPolyCoeffNatDegLePred6 l).1) ha
    exact IntermediateField.isAlgebraic_adjoin_iff.1 this.isAlgebraic
  have h_mem_hyp_3590 : x ∈ Algebra.adjoin (gen v) (Set.range w) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (by rintro _ ⟨l, rfl⟩; exact (IsPolyCoeffNatDegLePred6 l).1.isAlgebraic)]
    have hle : gen w ≤ (IntermediateField.adjoin (gen v) (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin (gen v) (Set.range w))
    exact hle hxw
  let mon : (ι → Fin D) → MvPolynomial ι ℤ := fun α => ∏ l, X l ^ (α l : ℕ)
  let z : (ι → Fin D) → E.K := fun α => ∏ l, w l ^ (α l : ℕ)
  have h_step_hyp_18768 : ∀ α, aeval w (mon α) = z α := fun α => by simp [mon, z]
  have h_step_hyp_35070 : ∀ α, Bounded2 (g * D) (mon α) := fun α =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.mul_le_mul_right D (by rw [Finset.card_univ]; exact hw.2.1))
      (prod_mem_of_mvpoly_poly_lem_12 _ _ fun l _ => mvpoly_poly_prop_lem_302 l (α l).2.le)
  set h2 := g * D + g with h_log_height_hyp
  have h_le_hyp_7094 : g ≤ h2 := Nat.le_add_left g _
  have h_eq_hyp_4868 := artin_galois_le_lem_1256 hG h2
  have hz : ∀ α, AlgOfSize (G (G h2 + 1)) v (z α) := by
    intro α
    refine hsize (h_le_hyp_7094.trans h_eq_hyp_4868.le) ?_ (hint _ ?_)
    · exact (h_step_hyp_56674 E h2 ι).1 w (z α) (fun l => artin_galois_prop_lem_3028 h_le_hyp_7094 (hw.2.2 l))
        ⟨mon α, 1, witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_add_right _ _) (h_step_hyp_35070 α), mvpoly_poly_eq_lem_34 _, by simp,
          by rw [map_one, one_mul, h_step_hyp_18768]⟩
    · exact Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _
        (Algebra.subset_adjoin (Set.mem_range_self l)) _
  set h3 := G (G h2 + 1) with h_log_height_eq_hyp_6
  set h4 := h3 + D ^ g with h_le_hyp_5238
  have h_eq_hyp_3280 := artin_galois_le_lem_1256 hG (G h2 + 1)
  have h_le_hyp_11212 : g ≤ h4 := by omega
  have hxv : AlgOfSize h4 v x :=
    artin_galois_prop_lem_3028 ((hG.1 (by omega : g + 1 ≤ G h2 + 1)).trans (Nat.le_add_right _ _))
      (hsize le_rfl hx (hint x h_mem_hyp_3590))
  have h_card_hyp_66 : Fintype.card (ι → Fin D) ≤ D ^ g := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right hD hw.2.1
  obtain ⟨c, hc, hxc⟩ := h_step_hyp_60506 E' h4 (gen v) (ι → Fin D) z x
    (fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    ⟨hcs.trans h_le_hyp_11212, h_card_hyp_66.trans (Nat.le_add_left _ _),
      fun α => artin_galois_prop_lem_3028 (Nat.le_add_right _ _) (hz α)⟩ hxv (submodule_prod_mem_of_nat_deg_lem w hD IsPolyCoeffNatDegLePred6 h_mem_hyp_3590)
  have h_eq_hyp_9394 := artin_galois_le_lem_1256 hG h4
  have hq : ∀ α, QuotOfSize (G (G h4)) w (c α) := fun α =>
    artin_galois_prop_of_inj_lem_48 Subtype.val_injective
      (h_exists_hyp_322 E' (G h4) (c α) ((hcs.trans h_le_hyp_11212).trans h_eq_hyp_9394.le) (hc α).1 (hc α).2)
  have hfin := card_sum_prop_of_mvpoly_poly_lem_2 c mon hq h_step_hyp_35070
  rw [show ∑ α, c α * aeval w (mon α) = x by simp only [h_step_hyp_18768]; exact hxc.symm] at hfin
  refine artin_galois_prop_lem_1126 ?_ hfin
  have up : ∀ {y i j : ℕ}, y ≤ G^[i] g → i ≤ j → y ≤ G^[j] g := fun hy hij =>
    hy.trans (mono_eq_lem hG g hij)
  have a1 : g + 1 ≤ G^[1] g := (artin_galois_le_lem_438 hG (i := 0) le_rfl).2
  have a2 : D ≤ G^[2] g := (artin_galois_le_lem_438 hG a1).1
  have a3 : g * D ≤ G^[3] g := (artin_galois_le_lem_1494 hG (up (i := 0) le_rfl (by omega)) a2).2.1
  have h_le_hyp_9558 : D ^ g ≤ G^[3] g := (artin_galois_le_lem_1494 hG a2 (up (i := 0) le_rfl (by omega))).2.2
  have polynomial_rings_le_lem_1128 : h2 ≤ G^[4] g := (artin_galois_le_lem_1494 hG a3 (up (i := 0) le_rfl (by omega))).1
  have polynomial_rings_exists_lem_148 : G h2 + 1 ≤ G^[6] g := (artin_galois_le_lem_438 hG (artin_galois_le_lem_438 hG polynomial_rings_le_lem_1128).1).2
  have core_arithmetic_le_lem_6554 : h4 ≤ G^[8] g := (artin_galois_le_lem_1494 hG (artin_galois_le_lem_438 hG polynomial_rings_exists_lem_148).1 (up h_le_hyp_9558 (by omega))).1
  have h_step_hyp_32394 : G (G h4) ≤ G^[10] g := (artin_galois_le_lem_438 hG (artin_galois_le_lem_438 hG core_arithmetic_le_lem_6554).1).1
  have coreArithmeticDef_1432 : Fintype.card (ι → Fin D) ≤ G^[10] g := up (h_card_hyp_66.trans h_le_hyp_9558) (by omega)
  have h_step_hyp_1558 : G (G h4) + G (G h4) * Fintype.card (ι → Fin D) ≤ G^[12] g :=
    (artin_galois_le_lem_1494 hG (up h_step_hyp_32394 (by omega)) (artin_galois_le_lem_1494 hG h_step_hyp_32394 coreArithmeticDef_1432).2.1).1
  have h_eq_hyp_1076 := (artin_galois_le_lem_1494 hG h_step_hyp_1558 (up a3 (by omega))).1
  exact ((artin_galois_le_lem_1494 hG h_eq_hyp_1076 (up coreArithmeticDef_1432 (by omega))).1.trans (mono_eq_lem hG g (by omega))).trans
    (hGG'.2 g)

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
