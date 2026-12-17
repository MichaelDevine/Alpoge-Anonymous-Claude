import Proofs.WittVector.WittMvpolyMatrix83
import Proofs.General.AuxLeLemmas160
import Proofs.MvPolynomial.MvpolyPrimeEnnrealLe
import Proofs.WittVector.WittMvpolyMatrix84
import Proofs.WittVector.WittMvpolyMatrixEq29
import Proofs.WittVector.WittMvpolySubmodule104
import Proofs.WittVector.WittMvpolyPolyLt3
import Proofs.WittVector.WittMvpolyMatrix80
import Proofs.WittVector.WittMvpolyRingHomLt5
import Proofs.WittVector.WittMvpolyPolyIff5
import Proofs.WittVector.WittMvpolyIdeal15
import Proofs.WittVector.WittMvpolyAlgHom11
import Proofs.WittVector.WittMvpolyFinrank2
import Proofs.WittVector.WittDerivationMvpoly19
import Proofs.WittVector.WittMvpolySubmoduleEq57
import Proofs.WittVector.WittMvpolySubmoduleDefs5
import Proofs.WittVector.WittMvpolySubmodule120
import Proofs.WittVector.WittMvpolySubmodule102

section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

section Weighted
variable {σ R M : Type} [CommRing R] [AddCommMonoid M] [LinearOrder M] (ω : σ → M)

private def AuxNs1162 (w : M) (P : MvPolynomial σ R) : Prop :=
  ∀ e ∈ P.support, Finsupp.weight ω e < w

private def AuxNs6717 (γ : R) (e : σ →₀ ℕ) (P : MvPolynomial σ R) : Prop :=
  AuxNs1162 ω (Finsupp.weight ω e) (P - monomial e γ)

private lemma sum_mem_of_mvpoly_finset_lem {ι : Type} {w : M} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : ∀ i ∈ s, AuxNs1162 ω w (f i)) : AuxNs1162 ω w (∑ i ∈ s, f i) := by
  classical
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact h i hi e he

private lemma finsupp_le_lem_34 {γ : R} {e d : σ →₀ ℕ} (hd : d ∈ (monomial e γ).support) :
    Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]

private lemma finsupp_eq_lem_15 {c : R} {s : σ} {e : σ →₀ ℕ}
    (he : e ∈ (C c * X s).support) : e = Finsupp.single s 1 := by
  classical
  rw [C_mul_X_eq_monomial] at he
  exact Finset.mem_singleton.1 (support_monomial_subset he)

private lemma AuxNs6717.aux_le_lem_1310 {γ : R} {e d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : AuxNs6717 ω γ e P) (hd : d ∈ P.support) : Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  classical
  have hsum : P = (P - monomial e γ) + monomial e γ := by ring
  rw [hsum] at hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact (hP d h).le
  · exact finsupp_le_lem_34 ω h

private lemma of_mvpoly_finsupp_lem_2 [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R} (hP : AuxNs1162 ω w P)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight ω e ≤ w') : AuxNs1162 ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_lt_of_le (hP a ha) (hQ b hb)

private lemma of_mvpoly_finsupp_lem_3 [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R}
    (hP : ∀ e ∈ P.support, Finsupp.weight ω e ≤ w) (hQ : AuxNs1162 ω w' Q) :
    AuxNs1162 ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_le_of_lt (hP a ha) (hQ b hb)

private lemma AuxNs6717.mul [IsOrderedCancelAddMonoid M]
    {γ δ : R} {e f : σ →₀ ℕ} {P Q : MvPolynomial σ R}
    (hP : AuxNs6717 ω γ e P) (hQ : AuxNs6717 ω δ f Q) : AuxNs6717 ω (γ * δ) (e + f) (P * Q) := by
  classical
  have key : P * Q - monomial (e + f) (γ * δ) =
      (P - monomial e γ) * Q + monomial e γ * (Q - monomial f δ) := by
    rw [← monomial_mul_monomial]; ring
  unfold AuxNs6717
  rw [key, map_add]
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact of_mvpoly_finsupp_lem_2 ω hP (fun _ h' => hQ.aux_le_lem_1310 ω h') d h
  · exact of_mvpoly_finsupp_lem_3 ω (fun _ h' => finsupp_le_lem_34 ω h') hQ d h

private lemma mvpoly_lem_92 : AuxNs6717 ω (1 : R) 0 (1 : MvPolynomial σ R) := by
  intro e he
  simp at he

private lemma sum_prod_mem_of_mvpoly_lem_16 [IsOrderedCancelAddMonoid M]
    {ι : Type} (s : Finset ι) (γ : ι → R) (e : ι → σ →₀ ℕ)
    (P : ι → MvPolynomial σ R) (h : ∀ i ∈ s, AuxNs6717 ω (γ i) (e i) (P i)) :
    AuxNs6717 ω (∏ i ∈ s, γ i) (∑ i ∈ s, e i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_lem_92 ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul ω
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma AuxNs6717.pow [IsOrderedCancelAddMonoid M]
    {γ : R} {e : σ →₀ ℕ} {P : MvPolynomial σ R} (hP : AuxNs6717 ω γ e P)
    (k : ℕ) : AuxNs6717 ω (γ ^ k) (k • e) (P ^ k) := by
  induction k with
  | zero => simpa using mvpoly_lem_92 ω
  | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul ω hP

private lemma prod_of_mvpoly_alg_hom_lem [IsOrderedCancelAddMonoid M]
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (c : σ → R)
    (h : ∀ v, AuxNs6717 ω (c v) (Finsupp.single v 1) (φ (X v))) (d : σ →₀ ℕ) :
    AuxNs6717 ω (d.prod fun v k => c v ^ k) d (φ (monomial d 1)) := by
  classical
  have hφ : φ (monomial d 1) = ∏ v ∈ d.support, φ (X v) ^ d v := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp
  have hd : ∑ v ∈ d.support, d v • Finsupp.single v 1 = d := by
    simp_rw [Finsupp.smul_single_one]
    exact Finsupp.sum_single d
  have := sum_prod_mem_of_mvpoly_lem_16 ω d.support (fun v => c v ^ d v) (fun v => d v • Finsupp.single v 1)
    (fun v => φ (X v) ^ d v) fun v _ => (h v).pow ω (d v)
  rw [hd] at this
  rw [hφ]
  exact this

private lemma AuxNs6717.aux_sym_213 [DecidableEq σ] {γ : R} {d e : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : AuxNs6717 ω γ d P) (hde : Finsupp.weight ω d ≤ Finsupp.weight ω e) :
    P.coeff e = if d = e then γ else 0 := by
  have h0 : (P - monomial d γ).coeff e = 0 := by
    by_contra aux_sym_8036
    exact absurd (hP e (mem_support_iff.2 aux_sym_8036)) (not_lt.2 hde)
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at h0
  exact h0

end Weighted

private def aux_sym_7156 (p n m : ℕ) (v : aux_sym_384 fun _ : Fin n => m + 1) : Lex (Fin n → ℕ) :=
  toLex fun l => if v.1.1 = l then p ^ v.1.2 else 0

private lemma finsupp_eq_lem_34 (p n m : ℕ) (I : aux_sym_87 fun _ : Fin n => m + 1) :
    Finsupp.weight (aux_sym_7156 p n m) I = toLex (aux_sym_8248 p I) := by
  rw [← toLex_ofLex (Finsupp.weight (aux_sym_7156 p n m) I)]
  congr 1
  funext l
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum]
  change (∑ x ∈ I.support, I x • (ofLex (aux_sym_7156 p n m x) : Fin n → ℕ)) l = _
  simp [Finset.sum_apply, aux_sym_7156]

private lemma prod_eq_lem_125 (p m : ℕ) {n : ℕ} {S : Type} [CommRing S]
    (I : aux_sym_87 fun _ : Fin n => m + 1) (a : Fin n → Fin n → S) :
    (I.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k) = ∏ i, a i i ^ aux_sym_8248 p I i := by
  classical
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1.1]
  · simp [← pow_mul, mul_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem aux_lem_16677 : AuxNs6727 := by
  intro p _ m n S _ P I a hI ha
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hw : ∀ w, Finsupp.weight (aux_sym_7156 p n m) (Finsupp.single w 1) = aux_sym_7156 p n m w := by
    intro w; simp [Finsupp.weight_apply]
  have hX : ∀ v, AuxNs6717 (aux_sym_7156 p n m) (a v.1.1 v.1.1 ^ p ^ v.1.2) (Finsupp.single v 1)
      (aux_sym_378 p m a (X v)) := by
    intro v
    have hsplit : aux_sym_378 p m a (X v) - monomial (Finsupp.single v 1) (a v.1.1 v.1.1 ^ p ^ v.1.2) =
        ∑ k ∈ Finset.univ.erase v.1.1, C (a v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
      have hm : ∀ b : S, C b * X v = monomial (Finsupp.single v 1) b := fun b => C_mul_X_eq_monomial
      rw [aux_sym_378, aeval_X, ← Finset.add_sum_erase _ _ (Finset.mem_univ v.1.1), ← hm]
      exact add_sub_cancel_left _ _
    unfold AuxNs6717
    rw [hsplit, hw]
    refine sum_mem_of_mvpoly_finset_lem _ _ _ fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
    · rw [ha _ _ hlt, zero_pow (pow_ne_zero _ hp.ne'), C_0, zero_mul]
      intro e he
      simp at he
    · intro e he
      rw [finsupp_eq_lem_15 he]
      refine lt_of_eq_of_lt (hw _) ?_
      exact ⟨v.1.1, fun i hi => by simp [aux_sym_7156, hi.ne', (hi.trans hgt).ne'],
        by simp [aux_sym_7156, hgt.ne', hp]⟩
  have hle : ∀ d ∈ P.support,
      Finsupp.weight (aux_sym_7156 p n m) d ≤ Finsupp.weight (aux_sym_7156 p n m) I := by
    intro d hd
    rw [finsupp_eq_lem_34, finsupp_eq_lem_34]
    exact hI d hd
  have hC : ∀ b, aux_sym_378 p m a (C b) = C b := fun b => by simp [aux_sym_378]
  have h_step_12338 : ∀ d ∈ P.support, (aux_sym_378 p m a (monomial d (P.coeff d))).coeff I =
      if d = I then P.coeff d * d.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k else 0 := by
    intro d hd
    rw [← mul_one (P.coeff d), ← C_mul_monomial, map_mul, hC, coeff_C_mul,
      (prod_of_mvpoly_alg_hom_lem _ (aux_sym_378 p m a) _ hX d).aux_sym_213 _ (hle d hd), mul_one, mul_ite, mul_zero]
  conv_lhs => rw [as_sum P]
  rw [map_sum, coeff_sum, Finset.sum_congr rfl h_step_12338, Finset.sum_ite_eq', prod_eq_lem_125]
  split_ifs with h
  · ring
  · simp only [mem_support_iff, not_not] at h
    rw [h, mul_zero]

end aux_sym_5167.V.AuxNs391

end

end

section

namespace aux_sym_5167.V.AuxNs391

theorem aux_sym_7066 : auxDef_8382 := aux_lem_28970

theorem aux_lem_19362 : primeEnnrealFinsuppDef := aux_lem_846

theorem aux_decl_614 : auxDef_3656 :=
  aux_lem_30035
    (fun p _ => aux_sym_5167.aux_sym_10678.AuxNs27.aux_lem_21226 p (aux_sym_5167.aux_sym_10678.AuxNs27.prime_lem_7 p)
      (aux_sym_5167.aux_sym_10678.AuxNs27.prime_lem_11 p) (aux_sym_5167.aux_sym_10678.AuxNs27.prime_lem_22 p))
    aux_lem_19362

theorem aux_lem_12331 : wittMvpolyMatrixDef_4 := aux_lem_25359

theorem aux_lem_3626 : wittMvpolyPrimeDef_41 :=
  aux_lem_5417
    (fun p _ K _ _ => ⟨aux_sym_5167.aux_sym_10678.AuxNs27.aux_decl_568 p K,
      aux_sym_5167.aux_sym_10678.AuxNs5246.prime_lem_18 p K aux_sym_5167.aux_sym_10678.AuxNs5246.aux_decl_911,
      aux_sym_5167.aux_sym_10678.AuxNs5246.prime_lem_25 p K (aux_sym_5167.aux_sym_10678.AuxNs5246.aux_decl_661 p) aux_sym_5167.aux_sym_10678.AuxNs5246.aux_decl_911,
      aux_sym_5167.aux_sym_10678.AuxNs5246.prime_lem_12 p K (aux_sym_5167.aux_sym_10678.AuxNs5246.aux_decl_661 p) aux_sym_5167.aux_sym_10678.AuxNs5246.aux_decl_911⟩)
    aux_decl_614 aux_lem_12331

theorem aux_lem_8569 : primeDef_129 := aux_lem_13316

theorem aux_sym_5650 : sumDef_148 := aux_lem_18265

theorem aux_lem_33329 : wittMvpolyPrimeDef_8 := aux_lem_31555 aux_sym_5650

theorem aux_lem_29914 : AuxNs4966 := aux_lem_22034 aux_lem_33329

theorem aux_sym_1397 : AuxNs440 := aux_lem_14671 aux_sym_5650 aux_lem_8569

theorem aux_lem_2813 : wittMvpolyPrimeDef_14 := aux_lem_17873 aux_sym_5650 aux_lem_8569 aux_lem_33329

theorem aux_sym_10066 : AuxNs6727 := aux_lem_16677

theorem aux_lem_1913 : AuxNs5303 := aux_lem_32234 aux_sym_5650 aux_lem_8569

theorem aux_lem_1705 : AuxNs4217 :=
  aux_lem_1907 aux_sym_1397 aux_lem_2813 aux_sym_10066 aux_lem_1913

end aux_sym_5167.V.AuxNs391

end
