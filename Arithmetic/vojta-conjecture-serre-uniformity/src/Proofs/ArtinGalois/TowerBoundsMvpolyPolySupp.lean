import Proofs.PolynomialRings.TowerBoundsFinrankSeparableExists
import Proofs.PolynomialRings.WittSubspaceNs1084DerivEqMvpoly
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section
namespace Arithmetic2.TowerBounds
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.DivisorialModels Arithmetic2.PolynomialRingsNs264

private def IsMvpolyPolySuppLePred22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_abs_mem_of_mvpoly_poly_lem_2 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : IsMvpolyPolySuppLePred22 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_62 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  classical
  rw [coeff_abs_mem_of_mvpoly_poly_lem_2 (support_add (p := P) (q := Q)),
    coeff_abs_mem_of_mvpoly_poly_lem_2 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_abs_mem_of_mvpoly_poly_lem_2 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem mvpoly_poly_supp_le_lem_102 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    IsMvpolyPolySuppLePred22 (monomial m c) = c.natAbs := by
  classical
  unfold IsMvpolyPolySuppLePred22
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem mvpoly_poly_eq_lem_2614 {σ : Type} : IsMvpolyPolySuppLePred22 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, mvpoly_poly_supp_le_lem_102]; rfl

private theorem mvpoly_poly_sum_le_lem_6 {σ : Type} (a : σ) : IsMvpolyPolySuppLePred22 (X a : MvPolynomial σ ℤ) = 1 := by
  rw [show (X a : MvPolynomial σ ℤ) = monomial (Finsupp.single a 1) 1 from rfl, mvpoly_poly_supp_le_lem_102]; rfl

private theorem sum_le_of_mvpoly_poly_lem_34 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, IsMvpolyPolySuppLePred22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [IsMvpolyPolySuppLePred22]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (combinatorics_graph_le_of_mvpoly_poly_lem_62 _ _).trans (Nat.add_le_add_left ih _)

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_26 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P * Q) ≤ IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := by
  calc IsMvpolyPolySuppLePred22 (P * Q)
      = IsMvpolyPolySuppLePred22 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, IsMvpolyPolySuppLePred22 (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := sum_le_of_mvpoly_poly_lem_34 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_34 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => mvpoly_poly_supp_le_lem_102 _ _))
    _ = IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := by
        unfold IsMvpolyPolySuppLePred22
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem artin_galois_le_of_mvpoly_poly_lem_20 {σ : Type} (P : MvPolynomial σ ℤ) (k : ℕ) :
    IsMvpolyPolySuppLePred22 (P ^ k) ≤ IsMvpolyPolySuppLePred22 P ^ k := by
  induction k with
  | zero => simp [mvpoly_poly_eq_lem_2614]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem prod_le_of_mvpoly_poly_lem_28 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, IsMvpolyPolySuppLePred22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpoly_poly_eq_lem_2614]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem tot_deg_le_of_mvpoly_poly_lem_124 {σ τ R : Type} [CommRing R] (P : MvPolynomial σ ℤ)
    (s : σ → MvPolynomial τ R) (hs : ∀ i, (s i).totalDegree ≤ 1) :
    (aeval s P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (m i) (hs i)))
    (le_trans (le_of_eq ?_) (le_totalDegree hm))
  simp only [mul_one]
  rfl

private theorem artin_galois_prop_of_mvpoly_poly_lem_218 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (s : σ → MvPolynomial τ ℤ) (hs : ∀ i, (s i).totalDegree ≤ 1 ∧ IsMvpolyPolySuppLePred22 (s i) ≤ 1) :
    Bounded2 g (aeval s P) := by
  refine ⟨(tot_deg_le_of_mvpoly_poly_lem_124 P s fun i => (hs i).1).trans hP.1, ?_⟩
  show IsMvpolyPolySuppLePred22 _ ≤ _
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_poly_lem_34 _ _).trans (le_trans (Finset.sum_le_sum fun m _ => ?_) hP.2)
  rw [aeval_monomial, algebraMap_eq]
  refine (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans ?_
  rw [C_apply, mvpoly_poly_supp_le_lem_102]
  refine le_trans (Nat.mul_le_mul_left _ ((prod_le_of_mvpoly_poly_lem_28 _ _).trans ?_)) (le_of_eq (mul_one _))
  calc ∏ i ∈ m.support, IsMvpolyPolySuppLePred22 (s i ^ m i) ≤ ∏ i ∈ m.support, 1 :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ =>
          (artin_galois_le_of_mvpoly_poly_lem_20 _ _).trans ((Nat.pow_le_pow_left (hs i).2 _).trans (le_of_eq (one_pow _)))
    _ = 1 := Finset.prod_const_one

private theorem artin_galois_eq_of_mvpoly_poly_lem_152 {σ τ R L : Type} [CommRing R] [CommRing L] (ρ : R →+* L) (v : τ → L)
    (s : σ → MvPolynomial τ R) (f : MvPolynomial σ ℤ) :
    eval₂ ρ v (aeval s f) = aeval (fun i => eval₂ ρ v (s i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp; exact map_intCast (eval₂Hom ρ v) a
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem artin_galois_eq_of_mvpoly_poly_lem_160 {σ τ L : Type} [CommRing L] (w : τ → L) (s : σ → MvPolynomial τ ℤ)
    (f : MvPolynomial σ ℤ) : aeval w (aeval s f) = aeval (fun i => aeval w (s i)) f :=
  artin_galois_eq_of_mvpoly_poly_lem_152 (algebraMap ℤ L) w s f

private theorem witt_subspace_eq_of_mvpoly_poly_lem_132 {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (v : σ → R)
    (H : MvPolynomial σ ℤ) : aeval (fun i => φ (v i)) H = φ (aeval v H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem mvpoly_poly_deriv_eq_lem_152 {σ R : Type} [CommRing R] [DecidableEq σ] (θ : R) (i : σ)
    (Φ : MvPolynomial (Option σ) ℤ) :
    pderiv i (aeval (fun o : Option σ => o.elim (C θ) X) Φ : MvPolynomial σ R) =
      aeval (fun o : Option σ => o.elim (C θ) X) (pderiv (some i) Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o with
    | none => simp [Derivation.leibniz, hp]
    | some j => simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply]; split_ifs <;> simp

private def mvpolyPolyDef_382 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) : Fin (n + 2) → L :=
  Fin.cons (α := fun _ => L) 1 (Fin.snoc (α := fun _ => L) (fun j => v (some j)) (v none))

private theorem artin_galois_eq_lem_10576 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) : mvpolyPolyDef_382 v 0 = 1 := by
  simp [mvpolyPolyDef_382]

private theorem artin_galois_eq_lem_9420 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) :
    mvpolyPolyDef_382 v (Fin.last _) = v none := by
  rw [← Fin.succ_last]; simp [mvpolyPolyDef_382]

private theorem artin_galois_eq_lem_1428 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) (j : Fin n) :
    mvpolyPolyDef_382 v j.succ.castSucc = v (some j) := by
  rw [← Fin.succ_castSucc]; simp [mvpolyPolyDef_382]

private theorem artin_galois_eq_lem_6908 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) (j : Fin n) :
    mvpolyPolyDef_382 v j.castSucc.succ = v (some j) := by
  simp [mvpolyPolyDef_382]

private theorem artin_galois_prop_lem_2996 {n : ℕ} {p : Fin (n + 2) → Prop} (h0 : p 0) (hl : p (Fin.last _))
    (hs : ∀ j : Fin n, p j.succ.castSucc) (i : Fin (n + 2)) : p i := by
  refine Fin.cases h0 (fun k => ?_) i
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [Fin.succ_last]; exact hl
  · rw [Fin.succ_castSucc]; exact hs j

private theorem artin_galois_eq_lem_6954 {L : Type} [One L] {n : ℕ} (u : Fin (n + 2) → L) (hu : u 0 = 1) :
    mvpolyPolyDef_382 (fun o => o.elim (u (Fin.last _)) fun j => u j.succ.castSucc) = u := by
  funext i
  refine artin_galois_prop_lem_2996 (p := fun i => mvpolyPolyDef_382 _ i = u i) ?_ ?_ (fun j => ?_) i
  · rw [artin_galois_eq_lem_10576, hu]
  · rw [artin_galois_eq_lem_9420]; rfl
  · rw [artin_galois_eq_lem_1428]; rfl

private def IsMvpolyPolyTotDegLePred2 (n : ℕ) : Option (Fin (n + 2)) → MvPolynomial (Option (Option (Fin n))) ℤ :=
  fun o => o.elim (X none) (mvpolyPolyDef_382 fun o' => X (some o'))

private theorem tot_deg_le_lem_62 (n : ℕ) (o : Option (Fin (n + 2))) :
    (IsMvpolyPolyTotDegLePred2 n o).totalDegree ≤ 1 ∧ IsMvpolyPolySuppLePred22 (IsMvpolyPolyTotDegLePred2 n o) ≤ 1 := by
  cases o with
  | none => exact ⟨(totalDegree_X _).le, (mvpoly_poly_sum_le_lem_6 _).le⟩
  | some i =>
    refine artin_galois_prop_lem_2996 (p := fun i => (IsMvpolyPolyTotDegLePred2 n (some i)).totalDegree ≤ 1 ∧
      IsMvpolyPolySuppLePred22 (IsMvpolyPolyTotDegLePred2 n (some i)) ≤ 1) ?_ ?_ (fun j => ?_) i
    · simp only [IsMvpolyPolyTotDegLePred2, Option.elim, artin_galois_eq_lem_10576, totalDegree_one, mvpoly_poly_eq_lem_2614]; omega
    · simp only [IsMvpolyPolyTotDegLePred2, Option.elim, artin_galois_eq_lem_9420]
      exact ⟨(totalDegree_X _).le, (mvpoly_poly_sum_le_lem_6 _).le⟩
    · simp only [IsMvpolyPolyTotDegLePred2, Option.elim, artin_galois_eq_lem_1428]
      exact ⟨(totalDegree_X _).le, (mvpoly_poly_sum_le_lem_6 _).le⟩

private theorem artin_galois_eq_of_mvpoly_poly_lem_214 {k L : Type} [Field k] [CommRing L] {n : ℕ} (θ : k)
    (Φ : MvPolynomial (Option (Fin (n + 2))) ℤ) (ρ : k →+* L) (v : Option (Fin n) → L) :
    eval₂ ρ v (aeval (fun o : Option (Option (Fin n)) => o.elim (C θ) X) (aeval (IsMvpolyPolyTotDegLePred2 n) Φ)) =
      eval₂ ρ (mvpolyPolyDef_382 v) (aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ) := by
  rw [artin_galois_eq_of_mvpoly_poly_lem_152, artin_galois_eq_of_mvpoly_poly_lem_160, artin_galois_eq_of_mvpoly_poly_lem_152]
  refine congrArg (fun w => aeval w Φ) (funext fun o => ?_)
  cases o with
  | none => simp [IsMvpolyPolyTotDegLePred2]
  | some i =>
    refine artin_galois_prop_lem_2996 (p := fun i => aeval (fun o => eval₂ ρ v (Option.elim o (C θ) X))
      (IsMvpolyPolyTotDegLePred2 n (some i)) = eval₂ ρ (mvpolyPolyDef_382 v) (Option.elim (some i) (C θ) X)) ?_ ?_ (fun j => ?_) i
    · simp [IsMvpolyPolyTotDegLePred2, artin_galois_eq_lem_10576]
    · simp [IsMvpolyPolyTotDegLePred2, artin_galois_eq_lem_9420]
    · simp [IsMvpolyPolyTotDegLePred2, artin_galois_eq_lem_1428, artin_galois_eq_lem_6908]

private theorem artin_galois_eq_zero_of_mvpoly_poly_lem_52 {k : Type} [Field k] [Infinite k] {n N : ℕ}
    {Ψ : MvPolynomial (Fin (n + 2)) k} (hΨ : Ψ.IsHomogeneous N)
    (h : ∀ u : Fin (n + 2) → k, u 0 = 1 → eval u Ψ = 0) : Ψ = 0 := by
  have hX : X 0 * Ψ = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_mul, eval_X, map_zero]
    by_cases hw : w 0 = 0
    · rw [hw, zero_mul]
    have hu : w = w 0 • fun i => w i / w 0 := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    have h2 := WittSubspaceNs1084.polynomial_rings_eq_of_mvpoly_poly_lem_1042 hΨ (RingHom.id k) (w 0) fun i => w i / w 0
    rw [← hu] at h2
    have h3 : eval (fun i => w i / w 0) Ψ = 0 := h _ (div_self hw)
    change w 0 * eval₂ (RingHom.id k) w Ψ = 0
    rw [h2]
    change w 0 * (w 0 ^ N * eval (fun i => w i / w 0) Ψ) = 0
    rw [h3, mul_zero, mul_zero]
  exact (mul_eq_zero.1 hX).resolve_left (X_ne_zero _)

private theorem mvpoly_poly_exists_lem_60 {k : Type} [Field k] {n : ℕ} (p : MvPolynomial (Fin (n + 2)) k) :
    ∃ (D : ℕ) (H : MvPolynomial (Fin (n + 2)) k), H.IsHomogeneous D ∧
      ∀ (L : Type) [CommRing L] (ρ : k →+* L) (u : Fin (n + 2) → L), u 0 = 1 →
        eval₂ ρ u H = eval₂ ρ u p := by
  refine ⟨p.totalDegree, ∑ d ∈ Finset.range (p.totalDegree + 1),
    X 0 ^ (p.totalDegree - d) * homogeneousComponent d p, ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun d hd => ?_
    have hd' : d ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have := (isHomogeneous_X_pow (R := k) (0 : Fin (n + 2)) (p.totalDegree - d)).mul
      (homogeneousComponent_isHomogeneous d p)
    rwa [Nat.sub_add_cancel hd'] at this
  · intro L _ ρ u hu
    conv_rhs => rw [← sum_homogeneousComponent p]
    simp [hu]

private theorem artin_galois_exists_lem_62 {K : Type} [Field K] {m : ℕ} (O : ValuationSubring K) (x : Fin (m + 1) → K)
    (hx : ∀ b, x b ≠ 0) : ∃ b, ∀ i, x i / x b ∈ O := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (x i)) ⟨0, Finset.mem_univ _⟩
  refine ⟨b, fun i => ?_⟩
  have hvb : O.valuation (x b) ≠ 0 := (Valuation.ne_zero_iff _).2 (hx b)
  rw [← ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
  calc O.valuation (x i) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
        by gcongr ?_ * _; exact hb i (Finset.mem_univ _)
    _ = 1 := mul_inv_cancel₀ hvb

private theorem mvpoly_poly_le_lem_296 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (h : g ≤ g') :
    Bounded2 g' P := (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

private theorem mvpoly_poly_eq_lem_1908 {σ : Type} (a : σ) : Bounded2 1 (X a : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 1 1 0 0).2.2.1 a

private theorem mvpoly_poly_prod_eq_lem_16 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  have := (combinatorics_graph_eq_lem_6106 σ σ g g 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  rwa [C_1] at this

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_386 {σ : Type} (a : σ) {Q : MvPolynomial σ ℤ} (hQ : Bounded2 1 Q) :
    Bounded2 2 (X a - Q) := by
  rw [sub_eq_add_neg]
  exact (combinatorics_graph_eq_lem_6106 σ σ 1 1 (X a) (-Q)).2.2.2.2.2.1 (mvpoly_poly_eq_lem_1908 a) ((combinatorics_graph_eq_lem_6106 σ σ 1 1 Q Q).2.2.2.2.1 hQ)

private theorem matrix_linear_prop_of_mvpoly_poly_lem_318 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem mvpoly_poly_prod_prop_lem_2 {σ : Type} {n : ℕ} (t : Fin n → σ) :
    Bounded2 n (∏ l, (X (t l) : MvPolynomial σ ℤ)) := by
  have := ((combinatorics_graph_eq_lem_6106 σ (Fin n) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ (fun l => X (t l))
    fun l _ => mvpoly_poly_eq_lem_1908 (t l)).2
  simpa using this

private theorem deriv_prop_of_mvpoly_poly_lem_24 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) := (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem artin_galois_prop_of_mvpoly_poly_lem_126 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) :
    Bounded2 g (rename f P) := (combinatorics_graph_eq_lem_6106 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private def artinGaloisDef_1358 (P : Pair) (z : Fin (P.n + 2) → P.K) (t : P.K) (h_step_hyp_21172 : z 0 = 1) (hz : ∀ i, z i ≠ 0)
    (ht : t ≠ 0) (hadj : IntermediateField.adjoin ℚ (Set.range (Fin.snoc (α := fun _ => P.K) z t)) = ⊤) :
    Pair where
  K := P.K
  M := P.n + 2
  x := Fin.snoc (α := fun _ => P.K) z t
  x_zero := by rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact h_step_hyp_21172
  x_ne b := by
    refine Fin.lastCases ?_ (fun i => ?_) b
    · rw [Fin.snoc_last]; exact ht
    · rw [Fin.snoc_castSucc]; exact hz i
  adjoin_x := hadj
  n := P.n
  deriv_sum_eq_of_coeff_lem := P.deriv_sum_eq_of_coeff_lem
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

theorem artin_galois_eq_lem_8504 : IsPolynomialRingsEqPred128 := by
  unfold IsPolynomialRingsEqPred128 IsMvpolyPolyEqPred92
  intro prime model residue h_step_hyp_31570 core_arithmetic_eq_lem_3246 A e err lang g k _ _ θ n N Φ Ψ hadj h_ne_zero_hyp_2022 hθ hΦ hn hnN hhom polynomial_rings_eq_of_mvpoly_poly_lem_560
    F _ _ _ x hx hx0
  have hΨ : Ψ = aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ := rfl
  clear_value Ψ
  beta_reduce
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have h_le_hyp_6990 : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h_le_hyp_2770 : 2 * g ≤ (g + 2) ^ 6 :=
    calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_eq_hyp_3550 : Ψ ≠ 0 := by
    rintro rfl
    have := polynomial_rings_eq_of_mvpoly_poly_lem_560 (fun _ => 1) fun i => by simp
    exact one_ne_zero (congrFun this 0)
  have hN2 : 2 ≤ N := by omega
  have h_ne_zero_hyp_1574 : N ≤ g := by
    rw [← hhom.totalDegree h_eq_hyp_3550, hΨ]
    refine (tot_deg_le_of_mvpoly_poly_lem_124 Φ _ fun o => ?_).trans hΦ.1
    cases o with
    | none => simp
    | some i => exact (totalDegree_X _).le
  have hprime : Prime Ψ := prime k (n + 2) N Ψ (by omega) (by omega) hhom polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hlast : pderiv (Fin.last _) Ψ ≠ 0 := WittSubspaceNs1084.deriv_ne_zero_of_mvpoly_poly_lem_4 hhom hN2 polynomial_rings_eq_of_mvpoly_poly_lem_560 _
  obtain ⟨P, h, ⟨W⟩⟩ := model k n N Ψ hN2 hhom hprime hlast
  subst h
  have h_eq_hyp_9790 : ∀ h : P.n + 2 = P.n + 2, rename (Fin.cast h) Ψ = Ψ := fun h => by
    rw [Fin.cast_refl]; exact rename_id_apply Ψ
  rw [h_eq_hyp_9790] at W
  have h_step_hyp_27710 : eval₂ W.ι W.z Ψ = 0 := (W.generic N Ψ hhom).2 dvd_rfl
  have hD0 : eval₂ W.ι W.z (pderiv (Fin.last _) Ψ) ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := (W.generic (N - 1) _ hhom.pderiv).1 h0
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hlast hq
    have h1 := hhom.pderiv.totalDegree hlast
    rw [hq, totalDegree_mul_of_isDomain hprime.ne_zero polynomial_rings_eq_lem_1442, hhom.totalDegree hprime.ne_zero] at h1
    omega
  have hz : ∀ i, W.z i ≠ 0 := by
    intro i
    obtain ⟨b, hb⟩ := W.combinatorics_graph_eq_lem_462 i
    have := P.x_ne b
    rw [W.polynomial_rings_eq_lem_5546, hb] at this
    exact right_ne_zero_of_mul this
  have h_mem_hyp_3852 : W.ι θ ≠ 0 := (map_ne_zero W.ι).2 h_ne_zero_hyp_2022
  have h_eq_hyp_3164 : IntermediateField.adjoin ℚ (Set.range (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ))) = ⊤ := by
    rw [eq_top_iff, ← P.adjoin_x, IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    rw [W.polynomial_rings_eq_lem_5546 b]
    refine mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨(W.e b).castSucc, by simp⟩)
    have hγ : W.γ b ∈ IntermediateField.adjoin ℚ {θ} := by rw [hadj]; trivial
    have h1 : W.ι.toRatAlgHom (W.γ b) ∈ (IntermediateField.adjoin ℚ {θ}).map W.ι.toRatAlgHom :=
      (IntermediateField.mem_map _).2 ⟨_, hγ, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h1
    refine IntermediateField.adjoin_le_iff.2 ?_ h1
    rw [Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin _ _ ⟨Fin.last _, by rw [Fin.snoc_last]; rfl⟩
  set D := eval₂ W.ι W.z (pderiv (Fin.last _) Ψ) with hD
  obtain ⟨f, hf⟩ : ∃ f : Fin (P.n + 1) → P.K, ∀ i, f i = W.z i.castSucc / D := ⟨_, fun _ => rfl⟩
  have h_step_hyp_60110 : ∀ i, IsValExistsPred36 P 1 0 (f i) := fun i => by
    rw [hf]; exact core_arithmetic_eq_lem_3246 P _ (residue k P N Ψ W hnN hhom polynomial_rings_eq_of_mvpoly_poly_lem_560 (Fin.castSucc i))
  set P' := artinGaloisDef_1358 P W.z (W.ι θ) W.z_zero hz h_mem_hyp_3852 h_eq_hyp_3164
  obtain ⟨T, hT⟩ : ∃ T : Fin P.n → Fin (P.n + 2 + 1), ∀ l, T l = l.succ.castSucc.castSucc :=
    ⟨_, fun _ => rfl⟩
  have hxc : ∀ i, P'.x i.castSucc = W.z i := fun i => Fin.snoc_castSucc (α := fun _ => P.K) _ _ i
  have h_cont_hyp_276 : ∀ i : Fin P'.M, P'.x i.castSucc = W.z i := fun i => Fin.snoc_castSucc (α := fun _ => P.K) _ _ i
  have hxl : P'.x (Fin.last _) = W.ι θ := Fin.snoc_last (α := fun _ => P.K) _ _
  have h_step_hyp_16180 : P'.x ∘ T = fun l => W.z l.succ.castSucc := by funext l; show P'.x (T l) = _; rw [hT, hxc]
  have hv1 : ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)),
      ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1 := fun O b => by
    obtain ⟨j, -⟩ := P.proper; exact ⟨j, by rw [W.empty j, map_one, Valuation.map_one]⟩
  have log_height_le_lem_26 : ∀ i, IsValExistsPred36 P' 1 0 (f i) := by
    intro i O b' hO _
    obtain ⟨b, hb⟩ := artin_galois_exists_lem_62 O P.x P.x_ne
    obtain ⟨u, hu0, hfu, hunit⟩ := h_step_hyp_60110 i O b hO hb
    refine ⟨u, hu0, ?_, fun _ => hunit (hv1 O b)⟩
    rw [pow_zero, one_mul, pow_one] at hfu ⊢
    exact hfu
  have h_step_hyp_33200 : AlgebraicIndependent ℚ (fun l : Fin P.n => W.z l.succ.castSucc) :=
    WittSubspaceNs1084.polynomial_rings_prop_lem_658 _ (fun j => P.deriv_sum_eq_of_coeff_lem j) fun i j => W.dual i j
  have hind : AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) := by
    have : (fun i : Fin P.n => f i.succ / f 0) = fun i => W.z i.succ.castSucc := by
      funext i
      rw [hf, hf, Fin.castSucc_zero, W.z_zero, div_div_div_cancel_right₀ hD0, div_one]
    rw [this]; exact h_step_hyp_33200
  have h_step_hyp_48670 : Bounded2 g (aeval (IsMvpolyPolyTotDegLePred2 P.n) Φ) := artin_galois_prop_of_mvpoly_poly_lem_218 hΦ _ (tot_deg_le_lem_62 P.n)
  have h_ne_zero_hyp_1442 : aeval (fun o : Option (Option (Fin P.n)) => o.elim (C θ) X) (aeval (IsMvpolyPolyTotDegLePred2 P.n) Φ) ≠ 0 := by
    intro h0
    apply h_eq_hyp_3550
    refine artin_galois_eq_zero_of_mvpoly_poly_lem_52 hhom fun u hu => ?_
    have := artin_galois_eq_of_mvpoly_poly_lem_214 θ Φ (RingHom.id k) (fun o => o.elim (u (Fin.last _)) fun j => u j.succ.castSucc)
    rw [h0, eval₂_zero, artin_galois_eq_lem_6954 u hu, ← hΨ] at this
    exact this.symm
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hdvd⟩ := h_step_hyp_31570 g k (Option (Fin P.n)) θ _ hθ h_step_hyp_48670 h_ne_zero_hyp_1442
  have h_step_hyp_24646 : aeval (fun o : Option (Fin P.n) => o.elim (W.z (Fin.last _)) fun j => W.z j.succ.castSucc) H = 0 := by
    obtain ⟨r, hr⟩ := hdvd
    have h1 := congrArg
      (eval₂ W.ι (fun o : Option (Fin P.n) => o.elim (W.z (Fin.last _)) fun j => W.z j.succ.castSucc)) hr
    rw [eval₂_mul, artin_galois_eq_of_mvpoly_poly_lem_214, artin_galois_eq_lem_6954 _ W.z_zero, ← hΨ, h_step_hyp_27710, zero_mul, eval₂_map] at h1
    rw [aeval_def, show algebraMap ℤ P.K = W.ι.comp (Int.castRingHom k) from Subsingleton.elim _ _]
    exact h1
  have hrel : ∀ b, AlgOfSize ((g + 2) ^ 6) (P'.x ∘ T) (P'.x b) := by
    rw [h_step_hyp_16180]
    intro b
    refine Fin.lastCases ?_ (fun i => ?_) b
    · rw [hxl]
      obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_15656⟩ := hθ
      unfold AlgOfSize Exceptional
      refine ⟨rename (fun _ => none) H, fun h0 => h_ne_zero_hyp_280 (rename_injective _ (fun a b _ => Subsingleton.elim a b)
        (by rw [h0, map_zero])), mvpoly_poly_le_lem_296 (artin_galois_prop_of_mvpoly_poly_lem_126 h_step_hyp_60686 _) (by omega), ?_⟩
      rw [aeval_rename]
      have h1 := witt_subspace_eq_of_mvpoly_poly_lem_132 W.ι (fun _ => θ) H
      rw [h_step_hyp_15656, map_zero] at h1
      exact h1
    · rw [h_cont_hyp_276]
      refine artin_galois_prop_lem_2996 (p := fun i => AlgOfSize ((g + 2) ^ 6) (fun l : Fin P.n => W.z l.succ.castSucc) (W.z i))
        ?_ ?_ (fun j => ?_) i
      · rw [W.z_zero]
        unfold AlgOfSize Exceptional
        exact ⟨X none - 1, fun h0 => by simpa using congrArg (eval fun _ => (0 : ℤ)) h0,
          mvpoly_poly_le_lem_296 (polynomial_rings_prop_of_mvpoly_poly_lem_386 none (mvpoly_poly_prod_eq_lem_16 1)) (by omega), by simp⟩
      · unfold AlgOfSize Exceptional
        exact ⟨H, h_ne_zero_hyp_280, mvpoly_poly_le_lem_296 h_step_hyp_60686 le_rfl, h_step_hyp_24646⟩
      · unfold AlgOfSize Exceptional
        exact ⟨X none - X (some j), fun h0 => by simpa using congrArg (eval fun o => o.elim (1 : ℤ) fun _ => 0) h0,
          mvpoly_poly_le_lem_296 (polynomial_rings_prop_of_mvpoly_poly_lem_386 none (mvpoly_poly_eq_lem_1908 (some j))) (by omega), by simp⟩
  have h_lt_hyp_1466 : P.matrixDetDef_90 (fun l => W.z l.succ.castSucc) = ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹ := by
    show (Matrix.of fun a b => P.deriv_sum_eq_of_coeff_lem b (W.z a.succ.castSucc) / W.z a.succ.castSucc).det = _
    rw [← Matrix.det_diagonal]
    congr 1
    ext a b
    rw [Matrix.of_apply, W.dual, Matrix.diagonal_apply]
    split_ifs <;> simp
  have matrix_eq_zero_lem_168 : P'.matrixDetDef_90 (P'.x ∘ T) = ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹ :=
    (congrArg P.matrixDetDef_90 h_step_hyp_16180).trans h_lt_hyp_1466
  obtain ⟨bp, abelian_heights_eq_lem_1782⟩ : ∃ bp : MvPolynomial (Fin (P.n + 2 + 1)) ℤ, bp = rename
      (fun o : Option (Fin (P.n + 2)) => o.elim (Fin.last (P.n + 2)) Fin.castSucc) (pderiv (some (Fin.last _)) Φ) :=
    ⟨_, rfl⟩
  have hb : aeval P'.x bp = D := by
    rw [abelian_heights_eq_lem_1782]
    show aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) (rename
      (fun o : Option (Fin (P.n + 2)) => o.elim (Fin.last (P.n + 2)) Fin.castSucc) (pderiv (some (Fin.last _)) Φ)) = D
    have hpd : pderiv (Fin.last _) Ψ =
        aeval (fun o : Option (Fin (P.n + 2)) => o.elim (C θ) X) (pderiv (some (Fin.last _)) Φ) := by
      rw [hΨ, mvpoly_poly_deriv_eq_lem_152]
    rw [aeval_rename, hD, hpd, artin_galois_eq_of_mvpoly_poly_lem_152]
    refine congrArg (fun w => aeval w _) (funext fun o => ?_)
    cases o with
    | none => simp
    | some j => simp
  have h_step_hyp_48964 : IsWittSubspaceLePred192 ((g + 2) ^ 6) P' T 1 0 f := by
    unfold IsWittSubspaceLePred192 IsWittSubspaceLePred70
    refine ⟨⟨?_, ?_, hrel, fun _ => mvpoly_poly_prod_eq_lem_16 _⟩, ?_, fun i => ?_⟩
    · show P.n + 2 + 1 ≤ _; omega
    · have h := h_step_hyp_33200; rw [← h_step_hyp_16180] at h; exact h
    · show 1 + 0 + (P.n + 1) ≤ _; omega
    · unfold QuotOfSize
      refine ⟨X (Fin.castSucc (n := P.n + 2) i.castSucc) * ∏ l, X (T l), bp,
        mvpoly_poly_le_lem_296 (matrix_linear_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_eq_lem_1908 _) (mvpoly_poly_prod_prop_lem_2 T)) (by omega),
        by rw [abelian_heights_eq_lem_1782]; exact mvpoly_poly_le_lem_296 (artin_galois_prop_of_mvpoly_poly_lem_126 (deriv_prop_of_mvpoly_poly_lem_24 hΦ _) _) h_le_hyp_2770, by rw [hb]; exact hD0, ?_⟩
      rw [hb, pow_one, hf]
      erw [matrix_eq_zero_lem_168]
      show D * (W.z i.castSucc / D / ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹) =
        aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ))
          (X (Fin.castSucc (n := P.n + 2) i.castSucc) * ∏ l, X (T l) : MvPolynomial (Fin (P.n + 2 + 1)) ℤ)
      have hA : aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) (X (Fin.castSucc (n := P.n + 2) i.castSucc) *
          ∏ l, X (T l) : MvPolynomial (Fin (P.n + 2 + 1)) ℤ) =
          W.z i.castSucc * ∏ l : Fin P.n, W.z l.succ.castSucc := by
        simp only [map_mul, map_prod, aeval_X, hT, Fin.snoc_castSucc]
      refine Eq.trans ?_ hA.symm
      rw [Finset.prod_inv_distrib]
      have mvpoly_poly_tot_deg_le_lem_206 : ∏ l : Fin P.n, W.z l.succ.castSucc ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hz _
      field_simp
  set y : Fin (P.n + 2 + 1) → F := Fin.snoc (α := fun _ => F) (fun i => x i / x 0) (algebraMap k F θ) with hy
  have hspec : Specialises P'.x y := by
    show ∀ p : MvPolynomial (Fin (P.n + 2 + 1)) ℤ, aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) p = 0 →
      aeval y p = 0
    intro p hp
    obtain ⟨Dg, H, hH, h_le_hyp_4384⟩ := mvpoly_poly_exists_lem_60
      (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (P.n + 2)) k) X (C θ)) p)
    have hq : ∀ (L : Type) [CommRing L] (ρ : k →+* L) (v : Fin (P.n + 2) → L),
        eval₂ ρ v (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (P.n + 2)) k) X (C θ)) p) =
          aeval (Fin.snoc (α := fun _ => L) v (ρ θ)) p := by
      intro L _ ρ v
      rw [artin_galois_eq_of_mvpoly_poly_lem_152]
      refine congrArg (fun w => aeval w p) (funext fun j => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    have h_mem_hyp_3410 : eval₂ W.ι W.z H = 0 := by
      rw [h_le_hyp_4384 _ W.ι W.z W.z_zero, hq]
      exact hp
    obtain ⟨r, hr⟩ := (W.generic Dg H hH).1 h_mem_hyp_3410
    have hxH : aeval x H = 0 := by rw [hr, map_mul, hx, zero_mul]
    have hu0 : (fun i => x i / x 0) 0 = 1 := div_self hx0
    have hxu : (x 0 • fun i => x i / x 0) = x := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    have h2 := WittSubspaceNs1084.polynomial_rings_eq_of_mvpoly_poly_lem_1042 hH (algebraMap k F) (x 0) fun i => x i / x 0
    rw [hxu, ← aeval_def, hxH, h_le_hyp_4384 F (algebraMap k F) (fun i => x i / x 0) hu0,
      hq F (algebraMap k F) (fun i => x i / x 0)] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hx0)
  have hyT : y ∘ T = fun l => x l.succ.castSucc / x 0 := by
    funext l; show y (T l) = _; rw [hT, hy, Fin.snoc_castSucc]
  have htc : P'.IsPrimeSpectrumIdealNormIdealLtPred4 y = 0 := by
    unfold Pair.IsPrimeSpectrumIdealNormIdealLtPred4
    rw [finsum_eq_zero_of_forall_eq_zero, zero_div]
    intro v
    simp only [finsum_eq_if, ite_eq_right_iff]
    intro core_arithmetic_eq_lem_15176
    obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_15176 ⟨0, Nat.one_pos⟩
    rw [show P'.g ⟨0, Nat.one_pos⟩ = 1 from rfl, show P'.deg ⟨0, Nat.one_pos⟩ = 0 from rfl, map_one, map_one,
      pow_zero] at hb
    exact absurd hb (lt_irrefl _)
  have hxy : Height.logHeight x ≤ Height.logHeight y := by
    have h1 : x = x 0 • (y ∘ Fin.castSucc) := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hy, Fin.snoc_castSucc]
      field_simp
    calc Height.logHeight x = Height.logHeight (y ∘ Fin.castSucc) := by
          conv_lhs => rw [h1]
          exact Height.logHeight_smul_eq_logHeight _ hx0
      _ ≤ Height.logHeight y := Height.logHeight_comp_le _ _
  rcases lang ((g + 2) ^ 6) P' T 1 f h_step_hyp_48964 log_height_le_lem_26 hind F y hspec with hex | hle
  · left
    exact (congrArg (fun w : Fin P.n → F => Exceptional (e ((g + 2) ^ 6) (Module.finrank ℚ F)) w) hyT).mp hex
  · right
    rw [htc, mul_zero, zero_add] at hle
    exact (div_le_div_of_nonneg_right hxy (Nat.cast_nonneg _)).trans hle

end Arithmetic2.TowerBounds
