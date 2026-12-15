module
public import Proofs.WittSubspace.EffectiveFormMvpolyPolyMvpoly
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open MvPolynomial Arithmetic2.V.EffectiveForm Finset
open Fintype (card)

private theorem tot_deg_le_of_mvpoly_poly_lem_360 {σ τ : Type} (P : MvPolynomial (σ ⊕ τ) ℤ) :
    (sumAlgEquiv ℤ σ τ P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [← support_sum_monomial_coeff P]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [monomial_eq, map_mul, sumAlgEquiv_C_inl, Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((sum_le_sum fun v _ => ?_).trans (le_totalDegree hm))
  rw [map_pow]
  refine (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ ?_).trans (mul_one _).le)
  rcases v with b | t
  · rw [sumAlgEquiv_X_inl, totalDegree_X]
  · rw [sumAlgEquiv_X_inr, totalDegree_C]
    exact zero_le_one

private theorem matrix_linear_eq_of_mvpoly_poly_lem_2 {σ τ R : Type} [CommRing R] (x : σ → R) (w : τ → R)
    (P : MvPolynomial (σ ⊕ τ) ℤ) :
    aeval (Sum.elim x w) P = (sumAlgEquiv ℤ σ τ P).eval₂ (aeval w).toRingHom x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, sumAlgEquiv_C_inl, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP =>
    rcases i with b | t
    · simp [hP, sumAlgEquiv_X_inl]
    · simp [hP, sumAlgEquiv_X_inr]

private theorem det_coeff_le_of_poly_matrix_lem {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (M : Matrix ι ι (Polynomial S)) (K : ℕ) (hM : ∀ i j, (M i j).natDegree ≤ K) :
    M.det.coeff (card ι * K) = (M.map fun p => p.coeff K).det ∧
      M.det.natDegree ≤ card ι * K := by
  refine ⟨?_, ?_⟩
  · simp only [Matrix.det_apply, Polynomial.finsetSum_coeff, Units.smul_def,
      Polynomial.coeff_smul, Matrix.map_apply]
    refine sum_congr rfl fun σ _ => ?_
    rw [← card_univ, Polynomial.coeff_prod_of_natDegree_le (s := univ) (f := fun i => M (σ i) i)
      (n := K) (h := fun i _ => hM _ _)]
  · rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    rw [Units.smul_def]
    refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    simpa using sum_le_sum fun i (_ : i ∈ univ) => hM (σ i) i

section Reduction

variable {τ β : Type} [Fintype β] (ν : β → Polynomial (MvPolynomial τ ℤ))
  (r : β → ℕ → Polynomial (MvPolynomial τ ℤ))

private abbrev MvpolyPolyNatDegStruct8 : Type := ∀ b, Fin (ν b).natDegree

private def mvpolyPolyCoeffDef_58 (γ : β → ℕ) (γ' : MvpolyPolyNatDegStruct8 ν) : MvPolynomial τ ℤ :=
  ∏ b, (r b (γ b)).coeff (γ' b)

private def mvpolyPolyMvpolyDef_148 (P : MvPolynomial (β ⊕ τ) ℤ) (γ γ' : MvpolyPolyNatDegStruct8 ν) :
    MvPolynomial τ ℤ :=
  ∑ α ∈ (sumAlgEquiv ℤ β τ P).support,
    (sumAlgEquiv ℤ β τ P).coeff α * mvpolyPolyCoeffDef_58 ν r (fun b => α b + γ b) γ'

private def mvpolyPolyMatrixDef_164 (h : Polynomial (MvPolynomial (β ⊕ τ) ℤ)) :
    Matrix (MvpolyPolyNatDegStruct8 ν) (MvpolyPolyNatDegStruct8 ν) (Polynomial (MvPolynomial τ ℤ)) :=
  Matrix.of fun γ γ' => ∑ k ∈ range (h.natDegree + 1),
    Polynomial.C (mvpolyPolyMvpolyDef_148 ν r (h.coeff k) γ γ') * Polynomial.X ^ k

variable {ν r}

private theorem coeff_eq_of_mvpoly_poly_lem_340 (h : Polynomial (MvPolynomial (β ⊕ τ) ℤ))
    (γ γ' : MvpolyPolyNatDegStruct8 ν) (k : ℕ) :
    (mvpolyPolyMatrixDef_164 ν r h γ γ').coeff k = mvpolyPolyMvpolyDef_148 ν r (h.coeff k) γ γ' := by
  simp only [mvpolyPolyMatrixDef_164, Matrix.of_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split_ifs with hk
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [mvpolyPolyMvpolyDef_148]

private theorem nat_deg_le_of_mvpoly_poly_lem_24 (h : Polynomial (MvPolynomial (β ⊕ τ) ℤ))
    (γ γ' : MvpolyPolyNatDegStruct8 ν) : (mvpolyPolyMatrixDef_164 ν r h γ γ').natDegree ≤ h.natDegree :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))

variable {R : Type} [CommRing R] {E : ℕ}
  (hr : ∀ b j, j ≤ E → ∃ q,
    Polynomial.C (ν b).leadingCoeff ^ E * Polynomial.X ^ j = q * ν b + r b j)
  (IsPolyCoeffNatDegLePred6 : ∀ b j, (r b j).natDegree < (ν b).natDegree)
  {w : τ → R} {x : β → R} (hx : ∀ b, mvpolyPolyMvpolyDef_76 w (x b) (ν b) = 0)
include hr IsPolyCoeffNatDegLePred6 hx

omit [Fintype β] in
private theorem coeff_nat_deg_prop_of_sum_lem_2 (b : β) {j : ℕ} (hj : j ≤ E) :
    aeval w (ν b).leadingCoeff ^ E * x b ^ j =
      ∑ i : Fin (ν b).natDegree, aeval w ((r b j).coeff i) * x b ^ (i : ℕ) := by
  obtain ⟨q, hq⟩ := hr b j hj
  have := congrArg (Polynomial.eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] R).toRingHom (x b)) hq
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
    show Polynomial.eval₂ _ (x b) (ν b) = 0 from hx b, mul_zero, zero_add,
    Polynomial.eval₂_eq_sum_range' _ (IsPolyCoeffNatDegLePred6 b j)] at this
  rw [Fin.sum_univ_eq_sum_range (fun i => aeval w ((r b j).coeff i) * x b ^ i)]
  simpa [Polynomial.eval₂_pow] using this

variable [DecidableEq β]

private theorem prod_prop_of_sum_lem_32 (γ : β → ℕ) (hγ : ∀ b, γ b ≤ E) :
    aeval w (∏ b, (ν b).leadingCoeff ^ E) * ∏ b, x b ^ γ b =
      ∑ γ' : MvpolyPolyNatDegStruct8 ν, aeval w (mvpolyPolyCoeffDef_58 ν r γ γ') * ∏ b, x b ^ (γ' b : ℕ) := by
  rw [map_prod, ← prod_mul_distrib]
  simp_rw [map_pow, coeff_nat_deg_prop_of_sum_lem_2 hr IsPolyCoeffNatDegLePred6 hx _ (hγ _)]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  simp [mvpolyPolyCoeffDef_58, map_prod, prod_mul_distrib]

private theorem sum_prod_eq_of_mvpoly_poly_lem_4 (P : MvPolynomial (β ⊕ τ) ℤ)
    (hP : ∀ b, P.totalDegree + (ν b).natDegree ≤ E) (γ : MvpolyPolyNatDegStruct8 ν) :
    aeval w (∏ b, (ν b).leadingCoeff ^ E) * aeval (Sum.elim x w) P * ∏ b, x b ^ (γ b : ℕ) =
      ∑ γ', aeval w (mvpolyPolyMvpolyDef_148 ν r P γ γ') * ∏ b, x b ^ (γ' b : ℕ) := by
  rw [matrix_linear_eq_of_mvpoly_poly_lem_2, eval₂_eq', mul_sum, sum_mul]
  simp only [mvpolyPolyMvpolyDef_148, map_sum, map_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun α hα => ?_
  have hle (b : β) : α b + γ b ≤ E := by
    have := (monomial_le_degreeOf b hα).trans ((degreeOf_le_totalDegree _ b).trans
      (tot_deg_le_of_mvpoly_poly_lem_360 P))
    have := (γ b).2
    have := hP b
    omega
  calc _ = aeval w ((sumAlgEquiv ℤ β τ P).coeff α) *
        (aeval w (∏ b, (ν b).leadingCoeff ^ E) * ∏ b, x b ^ (α b + γ b)) := by
        simp only [pow_add, prod_mul_distrib, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        ring
    _ = _ := by
      rw [prod_prop_of_sum_lem_32 hr IsPolyCoeffNatDegLePred6 hx _ hle, mul_sum]
      simp only [mul_assoc]

end Reduction

section ConvexMeasureNs2232

variable {σ : Type}

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P 0).1 h hP

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem sum_prod_mem_of_mvpoly_poly_lem_16 {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + #s) (∑ i ∈ s, f i) ∧ Bounded2 (#s * g) (∏ i ∈ s, f i) :=
  (combinatorics_graph_eq_lem_6106 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h

private theorem det_card_prop_of_mvpoly_poly_lem_8 {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial σ ℤ)) (h : ∀ i j, Bounded2 g (M i j)) :
    Bounded2 (card ι * (g + card ι)) M.det :=
  (combinatorics_graph_eq_lem_6106 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

private theorem coeff_prop_of_mvpoly_poly_lem_66 {β : Type} {g : ℕ} {P : MvPolynomial (β ⊕ σ) ℤ}
    (hP : Bounded2 g P) (α : β →₀ ℕ) : Bounded2 g ((sumAlgEquiv ℤ β σ P).coeff α) :=
  (combinatorics_graph_eq_lem_6106 β σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P hP α

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_118 {g : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : Bounded2 g P) : PolynomialRingsNs1488 g (optionEquivLeft ℤ σ P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P hP

private theorem matrix_linear_prop_of_mvpoly_poly_lem_112 {g : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : PolynomialRingsNs1488 g (optionEquivLeft ℤ σ P)) : Bounded2 (2 * g + 1) P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 P hP

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {g g' : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hp : PolynomialRingsNs1488 g p) : PolynomialRingsNs1488 g' p :=
  ⟨hp.1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hp.2 k)⟩

end ConvexMeasureNs2232

section h_step_hyp_24868

variable {τ β : Type} [Fintype β] {ν : β → Polynomial (MvPolynomial τ ℤ)}
  {r : β → ℕ → Polynomial (MvPolynomial τ ℤ)}

private theorem matrix_linear_prop_of_mvpoly_poly_lem_94 {c g : ℕ} (hrc : ∀ b j k, Bounded2 c ((r b j).coeff k))
    {P : MvPolynomial (β ⊕ τ) ℤ} (hP : Bounded2 g P) (γ γ' : MvpolyPolyNatDegStruct8 ν) :
    Bounded2 (g + card β * c + (g + 1) ^ card β) (mvpolyPolyMvpolyDef_148 ν r P γ γ') := by
  classical
  have hsupp : #(sumAlgEquiv ℤ β τ P).support ≤ (g + 1) ^ card β := by
    refine (card_le_card_of_injOn (t := Fintype.piFinset fun _ : β => range (g + 1))
      (fun α : β →₀ ℕ => (α : β → ℕ)) (fun α hα => ?_) DFunLike.coe_injective.injOn).trans
        (by simp)
    refine Fintype.mem_piFinset.mpr fun b => mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (monomial_le_degreeOf b (mem_coe.mp hα)).trans ((degreeOf_le_totalDegree _ b).trans
      ((tot_deg_le_of_mvpoly_poly_lem_360 P).trans hP.1))
  unfold mvpolyPolyMvpolyDef_148 mvpolyPolyCoeffDef_58
  refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (sum_prod_mem_of_mvpoly_poly_lem_16 _ _ fun α _ => polynomial_rings_prop_of_mvpoly_poly_lem_300
    (coeff_prop_of_mvpoly_poly_lem_66 hP α)
    (sum_prod_mem_of_mvpoly_poly_lem_16 univ _ fun b _ => hrc _ _ _).2).1
  rw [card_univ]
  exact Nat.add_le_add_left hsupp _

end h_step_hyp_24868

private theorem matrix_linear_le_lem_2 {G G' : ℕ → ℕ} (hG : Lift G G') {g n c : ℕ} (hc : c ≤ g)
    (hn : n ≤ g ^ c) :
    n * (2 * (g + c * (2 * g * (g + 1)) + (g + 1) ^ c) + 1 + n) ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, h_mem_hyp_2968, -⟩ := core_arithmetic_eq_lem_4820 G hG.1
  have up {x i j : ℕ} (hx : x ≤ G^[i] g) (hij : i ≤ j) : x ≤ G^[j] g :=
    hx.trans (hmono i j g g hij le_rfl)
  have add {i x y : ℕ} (hx : x ≤ G^[i] g) (hy : y ≤ G^[i] g) : x + y ≤ G^[i + 1] g :=
    (h_mem_hyp_2968 i g x y hx hy).1
  have mul {i x y : ℕ} (hx : x ≤ G^[i] g) (hy : y ≤ G^[i] g) : x * y ≤ G^[i + 1] g :=
    (h_mem_hyp_2968 i g x y hx hy).2.1
  have pow {i x y : ℕ} (hx : x ≤ G^[i] g) (hy : y ≤ G^[i] g) : x ^ y ≤ G^[i + 1] g :=
    (h_mem_hyp_2968 i g x y hx hy).2.2.1
  have h1 : 1 ≤ G^[1] g := Nat.succ_le_of_lt ((Nat.zero_le g).trans_lt (hlt g))
  have hg : g ≤ G^[1] g := (hlt g).le
  have hc1 : c ≤ G^[1] g := hc.trans hg
  have h2 : 2 ≤ G^[2] g := add h1 h1
  have hg1 : g + 1 ≤ G^[2] g := add hg h1
  have hn2 : n ≤ G^[2] g := hn.trans (pow hg hc1)
  have hp : (g + 1) ^ c ≤ G^[3] g := pow hg1 (up hc1 (by norm_num))
  have h2g : 2 * g ≤ G^[3] g := mul h2 (up hg (by norm_num))
  have hE : 2 * g * (g + 1) ≤ G^[4] g := mul h2g (up hg1 (by norm_num))
  have h_step_hyp_39136 : c * (2 * g * (g + 1)) ≤ G^[5] g := mul (up hc1 (by norm_num)) hE
  have hs : g + c * (2 * g * (g + 1)) ≤ G^[6] g := add (up hg (by norm_num)) h_step_hyp_39136
  have hR : g + c * (2 * g * (g + 1)) + (g + 1) ^ c ≤ G^[7] g := add hs (up hp (by norm_num))
  have h_le_hyp_2010 := mul (up h2 (by norm_num : 2 ≤ 7)) hR
  have h_le_hyp_1710 := add h_le_hyp_2010 (up h1 (by norm_num : 1 ≤ 8))
  have hsum := add h_le_hyp_1710 (up hn2 (by norm_num : 2 ≤ 9))
  have core_arithmetic_eq_lem_7230 := mul (up hn2 (by norm_num : 2 ≤ 10)) hsum
  exact (up core_arithmetic_eq_lem_7230 (by norm_num : 10 + 1 ≤ 99)).trans (hG.2 g)

theorem poly_exists_lem : IsPolynomialRingsEqPred358 := by
  intro h_eq_hyp_7050 G G' hG τ β _ g ν h hβ hν hh h_step_hyp_18768
  classical
  choose q r hqr using fun b j =>
    h_eq_hyp_7050 τ g (2 * g) (min j (2 * g)) (ν b) (hν b).1 (hν b).2 (min_le_right _ _)
  have hr (b : β) (j : ℕ) (hj : j ≤ 2 * g) : ∃ q, Polynomial.C (ν b).leadingCoeff ^ (2 * g) *
      Polynomial.X ^ j = q * ν b + r b j :=
    ⟨q b j, by simpa [min_eq_left hj] using (hqr b j).1⟩
  have IsPolyCoeffNatDegLePred6 (b : β) (j : ℕ) : (r b j).natDegree < (ν b).natDegree := (hqr b j).2.1
  have polynomial_rings_le_of_mvpoly_poly_lem_152 (b : β) (j : ℕ) (hj : j < (ν b).natDegree) :
      r b j = Polynomial.C ((ν b).leadingCoeff ^ (2 * g)) * Polynomial.X ^ j := by
    have h_le_hyp_9772 : j ≤ 2 * g := by have := (hν b).1.1; omega
    have h1 := (hqr b j).1
    rw [min_eq_left h_le_hyp_9772, (hqr b j).2.2.2.2 (by rwa [min_eq_left h_le_hyp_9772]), zero_mul, zero_add] at h1
    rw [Polynomial.C_pow]
    exact h1.symm
  set M := mvpolyPolyMatrixDef_164 ν r h
  set A := ∏ b, (ν b).leadingCoeff ^ (2 * g)
  have hA : A ≠ 0 := prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _
    (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (hν b).2))
  have hdiag : M.map (fun p => p.coeff h.natDegree) = Matrix.diagonal fun _ => A := by
    ext γ γ' : 1
    rw [Matrix.map_apply, coeff_eq_of_mvpoly_poly_lem_340, h_step_hyp_18768.coeff_natDegree, Matrix.diagonal_apply]
    simp only [mvpolyPolyMvpolyDef_148, map_one, support_one, sum_singleton, coeff_one, ↓reduceIte, one_mul,
      Finsupp.coe_zero, Pi.zero_apply, zero_add, mvpolyPolyCoeffDef_58, polynomial_rings_le_of_mvpoly_poly_lem_152 _ _ (γ _).2,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with hγ
    · simp [hγ, A]
    · obtain ⟨b, hb⟩ := Function.ne_iff.mp hγ
      refine prod_eq_zero (mem_univ b) ?_
      exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext h).symm hb
  obtain ⟨hcoeff, log_height_abs_le_lem⟩ := det_coeff_le_of_poly_matrix_lem M h.natDegree
    (nat_deg_le_of_mvpoly_poly_lem_24 h)
  rw [hdiag, Matrix.det_diagonal, prod_const, card_univ] at hcoeff
  have hnd : M.det.natDegree = card (MvpolyPolyNatDegStruct8 ν) * h.natDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero log_height_abs_le_lem (hcoeff ▸ pow_ne_zero _ hA)
  refine ⟨M.det, 2 * g * card (MvpolyPolyNatDegStruct8 ν), ?_, ?_, ?_⟩
  · set matrixDef_32 := g + card β * (2 * g * (g + 1)) + (g + 1) ^ card β
    have h_step_hyp_1538 (γ γ' : MvpolyPolyNatDegStruct8 ν) : PolynomialRingsNs1488 matrixDef_32 (M γ γ') :=
      ⟨(nat_deg_le_of_mvpoly_poly_lem_24 h γ γ').trans (hh.1.trans (by omega)), fun k => by
        rw [coeff_eq_of_mvpoly_poly_lem_340]
        exact matrix_linear_prop_of_mvpoly_poly_lem_94 (fun b j k => ((hqr b j).2.2.2.1 k).2) (hh.2 k) γ γ'⟩
    set M' := M.map (optionEquivLeft ℤ τ).symm
    have diff_det_eq_of_matrix_lem_6 := det_card_prop_of_mvpoly_poly_lem_8 M' fun γ γ' =>
      matrix_linear_prop_of_mvpoly_poly_lem_112 (by simpa [M'] using h_step_hyp_1538 γ γ')
    have hM : optionEquivLeft ℤ τ M'.det = M.det := by
      rw [← AlgEquiv.coe_ringEquiv, ← RingEquiv.coe_toRingHom, RingHom.map_det]
      congr 1
      ext γ γ' : 1
      simp [M']
    have matrix_linear_eq_of_mvpoly_poly_lem_444 := combinatorics_graph_prop_of_mvpoly_poly_lem_118 diff_det_eq_of_matrix_lem_6
    rw [hM] at matrix_linear_eq_of_mvpoly_poly_lem_444
    exact witt_subspace_prop_of_mvpoly_poly_lem_18 (matrix_linear_le_lem_2 hG hβ (by simpa using prod_le_pow_card univ _ g fun b _ =>
      (hν b).1.1)) matrix_linear_eq_of_mvpoly_poly_lem_444
  · rw [Polynomial.leadingCoeff, hnd, hcoeff, pow_mul, ← prod_pow]
    simp only [prod_pow]
  · intro R _ _ w x z hx hz
    set v : MvpolyPolyNatDegStruct8 ν → R := fun γ => ∏ b, x b ^ (γ b : ℕ)
    have core_arithmetic_eq_lem_15176 : v ≠ 0 := fun h0 => by simpa [v] using congrFun h0 fun b => ⟨0, (hν b).2⟩
    set φ := Polynomial.eval₂RingHom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] R).toRingHom z
    have hP (k : ℕ) (b : β) : (h.coeff k).totalDegree + (ν b).natDegree ≤ 2 * g := by
      have := (hh.2 k).1
      have := (hν b).1.1
      omega
    have h_eq_hyp_322 : Matrix.mulVec (φ.mapMatrix M) v = 0 := by
      funext γ
      have hM (γ' : MvpolyPolyNatDegStruct8 ν) : φ (M γ γ') = ∑ k ∈ range (h.natDegree + 1),
          aeval w (mvpolyPolyMvpolyDef_148 ν r (h.coeff k) γ γ') * z ^ k := by
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range'
          _ (Nat.lt_succ_of_le (nat_deg_le_of_mvpoly_poly_lem_24 h γ γ'))]
        simp [coeff_eq_of_mvpoly_poly_lem_340]
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, hM,
        sum_mul, Pi.zero_apply]
      rw [sum_comm]
      calc _ = ∑ k ∈ range (h.natDegree + 1), (aeval w A * aeval (Sum.elim x w) (h.coeff k) *
            v γ) * z ^ k := by
            refine sum_congr rfl fun k _ => ?_
            rw [sum_prod_eq_of_mvpoly_poly_lem_4 hr IsPolyCoeffNatDegLePred6 hx _ (hP k), sum_mul]
            exact sum_congr rfl fun γ' _ => by ring
        _ = aeval w A * v γ * mvpolyPolyMvpolyDef_76 (Sum.elim x w) z h := by
            rw [mvpolyPolyMvpolyDef_76, Polynomial.eval₂_eq_sum_range, mul_sum]
            refine sum_congr rfl fun k _ => ?_
            simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
            ring
        _ = 0 := by rw [hz, mul_zero]
    have := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_322⟩
    rwa [← RingHom.map_det] at this

end Arithmetic2.CurveReduction.EffectiveForm
