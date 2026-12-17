module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

section Bounded
variable {σ : Type}

private def mvpolyCoeffSumDef_22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_mvpoly_lem_5 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    mvpolyCoeffSumDef_22 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha, Int.natAbs_zero]

private theorem le_of_mvpoly_lem_175 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_5 (support_add (p := P) (q := Q)),
    coeff_sum_eq_of_mvpoly_lem_5 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_mvpoly_lem_5 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem aux_lem_17249 (m : σ →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_22 (monomial m c) = c.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_22
  rw [support_monomial]
  split_ifs with h <;> simp [h, coeff_monomial]

private theorem sum_le_of_mvpoly_finset_lem_10 {β : Type} (s : Finset β) (f : β → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyCoeffSumDef_22 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_22]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (le_of_mvpoly_lem_175 _ _).trans (Nat.add_le_add_left ih _)

private theorem le_of_mvpoly_lem_62 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
  calc mvpolyCoeffSumDef_22 (P * Q)
      = mvpolyCoeffSumDef_22 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (sum_le_of_mvpoly_finset_lem_10 _ _).trans <| Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_10 _ _).trans
          (Finset.sum_le_sum fun b _ => (aux_lem_17249 _ _).le)
    _ = mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
        simp only [mvpolyCoeffSumDef_22, Finset.sum_mul_sum, Int.natAbs_mul]

private theorem aux_sym_413 (a : ℕ) : aux_sym_388 a (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply]
  exact (aux_lem_17249 0 1).trans_le Nat.one_le_two_pow

private theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_lem_8754 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 a P)
    (hQ : aux_sym_388 b Q) :
    aux_sym_388 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (le_of_mvpoly_lem_62 P Q).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add 2 a b).symm)⟩

private theorem prod_of_mvpoly_lem_2 {β : Type} {a : ℕ} (s : Finset β) (f : β → MvPolynomial σ ℤ)
    (h : ∀ j ∈ s, aux_sym_388 a (f j)) : aux_sym_388 (s.card * a) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_413 (σ := σ) 0
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, Nat.succ_mul, add_comm]
    exact aux_lem_8754 (h b (Finset.mem_insert_self b s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem sum_of_mvpoly_lem_2 {β : Type} {a : ℕ} (s : Finset β) (f : β → MvPolynomial σ ℤ)
    (h : ∀ j ∈ s, aux_sym_388 a (f j)) : aux_sym_388 (a + s.card) (∑ j ∈ s, f j) := by
  refine ⟨(totalDegree_finsetSum s f).trans (Finset.sup_le fun j hj => (h j hj).1.trans
    (Nat.le_add_right a _)), (sum_le_of_mvpoly_finset_lem_10 s f).trans ?_⟩
  calc ∑ j ∈ s, mvpolyCoeffSumDef_22 (f j) ≤ s.card * 2 ^ a :=
        Finset.sum_le_card_nsmul _ _ _ fun j hj => (h j hj).2
    _ ≤ 2 ^ s.card * 2 ^ a := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = 2 ^ (a + s.card) := by rw [pow_add, mul_comm]

private theorem aux_sym_10023 {τ : Type} {a : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) : aux_sym_388 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem mvpoly_lem_247 {a : ℕ} (i : σ) {k : ℕ} (hk : k ≤ a) :
    aux_sym_388 a (X i ^ k : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow]; exact hk, ?_⟩
  rw [X_pow_eq_monomial]
  exact (aux_lem_17249 _ _).trans_le (Nat.one_le_two_pow)


end Bounded

section AuxNs4657

private theorem finset_exists_lem_23 {K ι : Type} [Field K] [CharZero K] [Finite ι] (w : ι → K) :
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

private theorem mvpoly_poly_le_of_option_lem {K σ : Type} [Field K] [CharZero K] {v : σ → K}
    (aux_sym_6589 : AlgebraicIndependent ℚ v) {a : K} {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0)
    (ha : aeval (fun o : Option σ => o.elim a v) H = 0) :
    IsIntegral (gen v) a ∧ (minpoly (gen v) a).natDegree ≤ H.totalDegree := by
  let φ : MvPolynomial σ ℤ →+* gen v :=
    (aeval (R := ℤ) fun i =>
      (⟨v i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩ : gen v)).toRingHom
  have aux_sym_1515 : ∀ p, ((φ p : gen v) : K) = aeval v p := by
    intro p
    induction p using MvPolynomial.induction_on <;> simp_all [φ]
  have hφ : Function.Injective φ := by
    intro p q hpq
    have aux_sym_5944 : AlgebraicIndependent ℤ v := aux_sym_6589.restrictScalars (algebraMap ℤ ℚ).injective_int
    apply aux_sym_5944
    simpa [aux_sym_1515] using congrArg Subtype.val hpq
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

private theorem aux_lem_30952 {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]
    (w : ι → K) {D : ℕ} (hD : 0 < D)
    (hw : ∀ l, IsIntegral F (w l) ∧ (minpoly F (w l)).natDegree ≤ D) {a : K}
    (ha : a ∈ Algebra.adjoin F (Set.range w)) :
    a ∈ Submodule.span F (Set.range fun α : ι → Fin D => ∏ l, w l ^ (α l : ℕ)) := by
  classical
  set S := Submodule.span F (Set.range fun α : ι → Fin D => ∏ l, w l ^ (α l : ℕ))
  have aux_sym_5406 : ∀ l n (α : ι → Fin D), w l ^ n * ∏ k ∈ Finset.univ.erase l, w k ^ (α k : ℕ) ∈ S := by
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
      exact aux_sym_5406 l _ α
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact S.add_mem hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact S.smul_mem r hb
  have aux_sym_3246 : ∀ b ∈ S, a * b ∈ S := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hmul l
    | algebraMap r => intro b hb; rw [← Algebra.smul_def]; exact S.smul_mem r hb
    | add x y _ _ hx hy => intro b hb; rw [add_mul]; exact S.add_mem (hx b hb) (hy b hb)
    | mul x y _ _ hx hy => intro b hb; rw [mul_assoc]; exact hx _ (hy b hb)
  have h1 : (1 : K) ∈ S := Submodule.subset_span ⟨fun _ => ⟨0, hD⟩, by simp⟩
  simpa using aux_sym_3246 1 h1

end AuxNs4657

section AuxNs6858

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x :=
  let ⟨H, hH, hb, h0⟩ := hx
  ⟨H, hH, aux_sym_6714 h hb, h0⟩

private theorem aux_sym_3880 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AuxNs6360 g w x) : AuxNs6360 g' w x :=
  let ⟨a, b, ha, hb, h0, h1⟩ := hx
  ⟨a, b, aux_sym_6714 h ha, aux_sym_6714 h hb, h0, h1⟩

private theorem aux_lem_24091 {σ τ K : Type} [CommRing K] {w : τ → K} {f : σ → τ}
    (hf : Function.Injective f) {x : K} {g : ℕ} (hx : AuxNs6360 g (w ∘ f) x) :
    AuxNs6360 g w x := by
  obtain ⟨a, b, ha, hb, h0, h1⟩ := hx
  exact ⟨rename f a, rename f b, aux_sym_10023 hf ha, aux_sym_10023 hf hb,
    by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩

private theorem sum_lem_247 {ι μ K : Type} [Field K] [Fintype μ] {w : ι → K} {e d : ℕ}
    (c : μ → K) (m : μ → MvPolynomial ι ℤ) (hc : ∀ j, AuxNs6360 e w (c j))
    (hm : ∀ j, aux_sym_388 d (m j)) :
    AuxNs6360 (e + e * Fintype.card μ + d + Fintype.card μ) w (∑ j, c j * aeval w (m j)) := by
  classical
  choose a b ha hb h0 h1 using hc
  have aux_sym_8200 : ∀ s : Finset μ, aux_sym_388 (e * Fintype.card μ) (∏ k ∈ s, b k) := fun s =>
    aux_sym_6714 ((Nat.mul_le_mul_right e (Finset.card_le_univ s)).trans_eq (mul_comm _ _))
      (prod_of_mvpoly_lem_2 _ _ fun k _ => hb k)
  refine ⟨∑ j, a j * (∏ k ∈ Finset.univ.erase j, b k) * m j, ∏ j, b j, ?_, ?_, ?_, ?_⟩
  · exact aux_sym_6714 (by rw [Finset.card_univ])
      (sum_of_mvpoly_lem_2 _ _ fun j _ => aux_lem_8754 (aux_lem_8754 (ha j) (aux_sym_8200 _)) (hm j))
  · exact aux_sym_6714 (by omega) (aux_sym_8200 Finset.univ)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  · rw [map_prod, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [map_mul, map_prod]
    linear_combination (∏ k ∈ Finset.univ.erase j, aeval w (b k)) * aeval w (m j) * h1 j

private theorem aux_sym_3933 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b < G b :=
  ((by omega : b < b + 2).trans_le (Nat.le_self_pow (by omega) _)).trans_le (hG.2 b)

private theorem aux_lem_192 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g :=
  hG.1.monotone_iterate_of_le_map (aux_sym_3933 hG g).le h

private theorem aux_le_lem_4350 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i g x y : ℕ} (hx : x ≤ G^[i] g)
    (hy : y ≤ G^[i] g) : x + y ≤ G^[i + 1] g ∧ x * y ≤ G^[i + 1] g ∧ x ^ y ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] g
  have aux_sym_5406 : x ^ y ≤ G m :=
    ((Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
      (hG.2 m)
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m)
  exact ⟨by nlinarith, by nlinarith, aux_sym_5406⟩

private theorem aux_le_lem_1331 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i g x : ℕ} (hx : x ≤ G^[i] g) :
    G x ≤ G^[i + 1] g ∧ x + 1 ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  exact ⟨hG.1 hx, hx.trans_lt (aux_sym_3933 hG _)⟩

end AuxNs6858

theorem aux_lem_6444 : auxDef_9021 := by
  intro G G' hGG' h_step_50180 h_step_29959 h_step_39148 h_step_53547 E g ι _ w x hw hx hxw
  classical
  have hG := hGG'.1
  obtain ⟨s, hs, halg⟩ := finset_exists_lem_23 w
  let v : s → E.K := fun i => w i
  let E' : AuxNs1828 := { K := E.K, τ := s, y := v, indep := hs }
  have hcs : Fintype.card s ≤ g :=
    (Fintype.card_coe s).trans_le ((Finset.card_le_univ s).trans hw.2.1)
  have hsize : ∀ {h : ℕ} {a : E.K}, g ≤ h → aux_sym_9536 h E.y a →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range v)) a → aux_sym_9536 (G (h + 1)) v a := by
    intro h a hgh ha h_step_26040
    refine h_step_29959 E (h + 1) (Option s) (fun o => o.elim a v) ⟨by linarith [hw.1], ?_, ?_⟩ ?_
    · rw [Fintype.card_option]; omega
    · rintro (_ | i)
      · exact aux_sym_10705 (Nat.le_succ h) ha
      · exact aux_sym_10705 (by omega) (hw.2.2 i)
    · rw [hs.option_iff_transcendental]
      exact fun h => h h_step_26040
  set D := G (g + 1) with h_step_7547
  have aux_sym_8921 : ∀ l, IsIntegral (gen v) (w l) ∧ (minpoly (gen v) (w l)).natDegree ≤ D := by
    intro l
    obtain ⟨H, hH, h_step_53716, h_step_8519⟩ := hsize le_rfl (hw.2.2 l) (halg l)
    exact (mvpoly_poly_le_of_option_lem hs hH h_step_8519).imp_right fun h => h.trans h_step_53716.1
  have hD : 0 < D := (Nat.zero_le _).trans_lt (aux_sym_3933 hG _)
  have hint : ∀ a ∈ Algebra.adjoin (gen v) (Set.range w),
      IsAlgebraic (Algebra.adjoin ℚ (Set.range v)) a := by
    intro a ha
    have : IsIntegral (gen v) a := Algebra.adjoin_le (S := integralClosure (gen v) E.K)
      (by rintro _ ⟨l, rfl⟩; exact (aux_sym_8921 l).1) ha
    exact IntermediateField.isAlgebraic_adjoin_iff.1 this.isAlgebraic
  have h_step_46260 : x ∈ Algebra.adjoin (gen v) (Set.range w) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (by rintro _ ⟨l, rfl⟩; exact (aux_sym_8921 l).1.isAlgebraic)]
    have hle : gen w ≤ (IntermediateField.adjoin (gen v) (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin (gen v) (Set.range w))
    exact hle hxw
  let mon : (ι → Fin D) → MvPolynomial ι ℤ := fun α => ∏ l, X l ^ (α l : ℕ)
  let z : (ι → Fin D) → E.K := fun α => ∏ l, w l ^ (α l : ℕ)
  have h_step_16576 : ∀ α, aeval w (mon α) = z α := fun α => by simp [mon, z]
  have h_step_30923 : ∀ α, aux_sym_388 (g * D) (mon α) := fun α =>
    aux_sym_6714 (Nat.mul_le_mul_right D (by rw [Finset.card_univ]; exact hw.2.1))
      (prod_of_mvpoly_lem_2 _ _ fun l _ => mvpoly_lem_247 l (α l).2.le)
  set h2 := g * D + g with h_step_269
  have h_step_25431 : g ≤ h2 := Nat.le_add_left g _
  have h_step_28252 := aux_sym_3933 hG h2
  have hz : ∀ α, aux_sym_9536 (G (G h2 + 1)) v (z α) := by
    intro α
    refine hsize (h_step_25431.trans h_step_28252.le) ?_ (hint _ ?_)
    · exact (h_step_50180 E h2 ι).1 w (z α) (fun l => aux_sym_10705 h_step_25431 (hw.2.2 l))
        ⟨mon α, 1, aux_sym_6714 (Nat.le_add_right _ _) (h_step_30923 α), aux_sym_413 _, by simp,
          by rw [map_one, one_mul, h_step_16576]⟩
    · exact Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _
        (Algebra.subset_adjoin (Set.mem_range_self l)) _
  set h3 := G (G h2 + 1) with h_step_18574
  set h4 := h3 + D ^ g with h_step_18774
  have h_step_18747 := aux_sym_3933 hG (G h2 + 1)
  have h_step_40159 : g ≤ h4 := by omega
  have hxv : aux_sym_9536 h4 v x :=
    aux_sym_10705 ((hG.1 (by omega : g + 1 ≤ G h2 + 1)).trans (Nat.le_add_right _ _))
      (hsize le_rfl hx (hint x h_step_46260))
  have h_step_22144 : Fintype.card (ι → Fin D) ≤ D ^ g := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right hD hw.2.1
  obtain ⟨c, hc, hxc⟩ := h_step_53547 E' h4 (gen v) (ι → Fin D) z x
    (fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    ⟨hcs.trans h_step_40159, h_step_22144.trans (Nat.le_add_left _ _),
      fun α => aux_sym_10705 (Nat.le_add_right _ _) (hz α)⟩ hxv (aux_lem_30952 w hD aux_sym_8921 h_step_46260)
  have h_step_53623 := aux_sym_3933 hG h4
  have hq : ∀ α, AuxNs6360 (G (G h4)) w (c α) := fun α =>
    aux_lem_24091 Subtype.val_injective
      (h_step_39148 E' (G h4) (c α) ((hcs.trans h_step_40159).trans h_step_53623.le) (hc α).1 (hc α).2)
  have hfin := sum_lem_247 c mon hq h_step_30923
  rw [show ∑ α, c α * aeval w (mon α) = x by simp only [h_step_16576]; exact hxc.symm] at hfin
  refine aux_sym_3880 ?_ hfin
  have up : ∀ {y i j : ℕ}, y ≤ G^[i] g → i ≤ j → y ≤ G^[j] g := fun hy hij =>
    hy.trans (aux_lem_192 hG g hij)
  have a1 : g + 1 ≤ G^[1] g := (aux_le_lem_1331 hG (i := 0) le_rfl).2
  have a2 : D ≤ G^[2] g := (aux_le_lem_1331 hG a1).1
  have a3 : g * D ≤ G^[3] g := (aux_le_lem_4350 hG (up (i := 0) le_rfl (by omega)) a2).2.1
  have h_step_34020 : D ^ g ≤ G^[3] g := (aux_le_lem_4350 hG a2 (up (i := 0) le_rfl (by omega))).2.2
  have aux_sym_6438 : h2 ≤ G^[4] g := (aux_le_lem_4350 hG a3 (up (i := 0) le_rfl (by omega))).1
  have aux_sym_1912 : G h2 + 1 ≤ G^[6] g := (aux_le_lem_1331 hG (aux_le_lem_1331 hG aux_sym_6438).1).2
  have aux_sym_10581 : h4 ≤ G^[8] g := (aux_le_lem_4350 hG (aux_le_lem_1331 hG aux_sym_1912).1 (up h_step_34020 (by omega))).1
  have h_step_28555 : G (G h4) ≤ G^[10] g := (aux_le_lem_1331 hG (aux_le_lem_1331 hG aux_sym_10581).1).1
  have aux_sym_5446 : Fintype.card (ι → Fin D) ≤ G^[10] g := up (h_step_22144.trans h_step_34020) (by omega)
  have h_step_1329 : G (G h4) + G (G h4) * Fintype.card (ι → Fin D) ≤ G^[12] g :=
    (aux_le_lem_4350 hG (up h_step_28555 (by omega)) (aux_le_lem_4350 hG h_step_28555 aux_sym_5446).2.1).1
  have h_step_6252 := (aux_le_lem_4350 hG h_step_1329 (up a3 (by omega))).1
  exact ((aux_le_lem_4350 hG h_step_6252 (up aux_sym_5446 (by omega))).1.trans (aux_lem_192 hG g (by omega))).trans
    (hGG'.2 g)

end aux_sym_5167.V.aux_sym_7037.AuxNs32
