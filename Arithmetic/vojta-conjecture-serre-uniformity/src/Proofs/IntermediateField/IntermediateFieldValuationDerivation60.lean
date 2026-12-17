import Proofs.MvPolynomial.MvpolyOptionAeval2
import Proofs.Derivation.DerivationMvpolyRingHomEq10
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section
namespace aux_sym_5167.AuxNs1827
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_6159 aux_sym_5167.AuxNs890

private def mvpolyCoeffSumDef_22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_finset_lem_3 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mvpolyCoeffSumDef_22 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem le_of_mvpoly_lem_175 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_3 (support_add (p := P) (q := Q)),
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem aux_lem_17249 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    mvpolyCoeffSumDef_22 (monomial m c) = c.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_22
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem mvpoly_eq_lem_236 {σ : Type} : mvpolyCoeffSumDef_22 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, aux_lem_17249]; rfl

private theorem mvpoly_eq_lem_129 {σ : Type} (a : σ) : mvpolyCoeffSumDef_22 (X a : MvPolynomial σ ℤ) = 1 := by
  rw [show (X a : MvPolynomial σ ℤ) = monomial (Finsupp.single a 1) 1 from rfl, aux_lem_17249]; rfl

private theorem sum_le_of_mvpoly_finset_lem_10 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyCoeffSumDef_22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpolyCoeffSumDef_22]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (le_of_mvpoly_lem_175 _ _).trans (Nat.add_le_add_left ih _)

private theorem le_of_mvpoly_lem_62 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
  calc mvpolyCoeffSumDef_22 (P * Q)
      = mvpolyCoeffSumDef_22 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, mvpolyCoeffSumDef_22 (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := sum_le_of_mvpoly_finset_lem_10 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_10 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => aux_lem_17249 _ _))
    _ = mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
        unfold mvpolyCoeffSumDef_22
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem le_of_mvpoly_lem_65 {σ : Type} (P : MvPolynomial σ ℤ) (k : ℕ) :
    mvpolyCoeffSumDef_22 (P ^ k) ≤ mvpolyCoeffSumDef_22 P ^ k := by
  induction k with
  | zero => simp [mvpoly_eq_lem_236]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (le_of_mvpoly_lem_62 _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem prod_le_of_mvpoly_finset_lem_11 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, mvpolyCoeffSumDef_22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpoly_eq_lem_236]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (le_of_mvpoly_lem_62 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem mvpoly_aeval_le_lem_16 {σ τ R : Type} [CommRing R] (P : MvPolynomial σ ℤ)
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

private theorem aeval_of_mvpoly_lem_53 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (s : σ → MvPolynomial τ ℤ) (hs : ∀ i, (s i).totalDegree ≤ 1 ∧ mvpolyCoeffSumDef_22 (s i) ≤ 1) :
    aux_sym_388 g (aeval s P) := by
  refine ⟨(mvpoly_aeval_le_lem_16 P s fun i => (hs i).1).trans hP.1, ?_⟩
  show mvpolyCoeffSumDef_22 _ ≤ _
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans (le_trans (Finset.sum_le_sum fun m _ => ?_) hP.2)
  rw [aeval_monomial, algebraMap_eq]
  refine (le_of_mvpoly_lem_62 _ _).trans ?_
  rw [C_apply, aux_lem_17249]
  refine le_trans (Nat.mul_le_mul_left _ ((prod_le_of_mvpoly_finset_lem_11 _ _).trans ?_)) (le_of_eq (mul_one _))
  calc ∏ i ∈ m.support, mvpolyCoeffSumDef_22 (s i ^ m i) ≤ ∏ i ∈ m.support, 1 :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ =>
          (le_of_mvpoly_lem_65 _ _).trans ((Nat.pow_le_pow_left (hs i).2 _).trans (le_of_eq (one_pow _)))
    _ = 1 := Finset.prod_const_one

private theorem aeval_eval_eq_of_mvpoly_lem_30 {σ τ R L : Type} [CommRing R] [CommRing L] (ρ : R →+* L) (v : τ → L)
    (s : σ → MvPolynomial τ R) (f : MvPolynomial σ ℤ) :
    eval₂ ρ v (aeval s f) = aeval (fun i => eval₂ ρ v (s i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp; exact map_intCast (eval₂Hom ρ v) a
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_eq_of_mvpoly_lem_95 {σ τ L : Type} [CommRing L] (w : τ → L) (s : σ → MvPolynomial τ ℤ)
    (f : MvPolynomial σ ℤ) : aeval w (aeval s f) = aeval (fun i => aeval w (s i)) f :=
  aeval_eval_eq_of_mvpoly_lem_30 (algebraMap ℤ L) w s f

private theorem aeval_eq_of_mvpoly_ring_hom_lem_9 {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (v : σ → R)
    (H : MvPolynomial σ ℤ) : aeval (fun i => φ (v i)) H = φ (aeval v H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem mvpoly_aeval_lem_39 {σ R : Type} [CommRing R] [DecidableEq σ] (θ : R) (i : σ)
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

private def optionDef_35 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) : Fin (n + 2) → L :=
  Fin.cons (α := fun _ => L) 1 (Fin.snoc (α := fun _ => L) (fun j => v (some j)) (v none))

private theorem eq_of_option_lem_98 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) : optionDef_35 v 0 = 1 := by
  simp [optionDef_35]

private theorem eq_of_option_lem_85 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) :
    optionDef_35 v (Fin.last _) = v none := by
  rw [← Fin.succ_last]; simp [optionDef_35]

private theorem eq_of_option_lem_11 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) (j : Fin n) :
    optionDef_35 v j.succ.castSucc = v (some j) := by
  rw [← Fin.succ_castSucc]; simp [optionDef_35]

private theorem eq_of_option_lem_62 {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) (j : Fin n) :
    optionDef_35 v j.castSucc.succ = v (some j) := by
  simp [optionDef_35]

private theorem aux_lem_32224 {n : ℕ} {p : Fin (n + 2) → Prop} (h0 : p 0) (hl : p (Fin.last _))
    (hs : ∀ j : Fin n, p j.succ.castSucc) (i : Fin (n + 2)) : p i := by
  refine Fin.cases h0 (fun k => ?_) i
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [Fin.succ_last]; exact hl
  · rw [Fin.succ_castSucc]; exact hs j

private theorem aux_eq_lem_11097 {L : Type} [One L] {n : ℕ} (u : Fin (n + 2) → L) (hu : u 0 = 1) :
    optionDef_35 (fun o => o.elim (u (Fin.last _)) fun j => u j.succ.castSucc) = u := by
  funext i
  refine aux_lem_32224 (p := fun i => optionDef_35 _ i = u i) ?_ ?_ (fun j => ?_) i
  · rw [eq_of_option_lem_98, hu]
  · rw [eq_of_option_lem_85]; rfl
  · rw [eq_of_option_lem_11]; rfl

private def mvpolyOptionDef_3 (n : ℕ) : Option (Fin (n + 2)) → MvPolynomial (Option (Option (Fin n))) ℤ :=
  fun o => o.elim (X none) (optionDef_35 fun o' => X (some o'))

private theorem mvpoly_le_of_option_lem_5 (n : ℕ) (o : Option (Fin (n + 2))) :
    (mvpolyOptionDef_3 n o).totalDegree ≤ 1 ∧ mvpolyCoeffSumDef_22 (mvpolyOptionDef_3 n o) ≤ 1 := by
  cases o with
  | none => exact ⟨(totalDegree_X _).le, (mvpoly_eq_lem_129 _).le⟩
  | some i =>
    refine aux_lem_32224 (p := fun i => (mvpolyOptionDef_3 n (some i)).totalDegree ≤ 1 ∧
      mvpolyCoeffSumDef_22 (mvpolyOptionDef_3 n (some i)) ≤ 1) ?_ ?_ (fun j => ?_) i
    · simp only [mvpolyOptionDef_3, Option.elim, eq_of_option_lem_98, totalDegree_one, mvpoly_eq_lem_236]; omega
    · simp only [mvpolyOptionDef_3, Option.elim, eq_of_option_lem_85]
      exact ⟨(totalDegree_X _).le, (mvpoly_eq_lem_129 _).le⟩
    · simp only [mvpolyOptionDef_3, Option.elim, eq_of_option_lem_11]
      exact ⟨(totalDegree_X _).le, (mvpoly_eq_lem_129 _).le⟩

private theorem option_aeval_of_mvpoly_lem_7 {k L : Type} [Field k] [CommRing L] {n : ℕ} (θ : k)
    (Φ : MvPolynomial (Option (Fin (n + 2))) ℤ) (ρ : k →+* L) (v : Option (Fin n) → L) :
    eval₂ ρ v (aeval (fun o : Option (Option (Fin n)) => o.elim (C θ) X) (aeval (mvpolyOptionDef_3 n) Φ)) =
      eval₂ ρ (optionDef_35 v) (aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ) := by
  rw [aeval_eval_eq_of_mvpoly_lem_30, aeval_eq_of_mvpoly_lem_95, aeval_eval_eq_of_mvpoly_lem_30]
  refine congrArg (fun w => aeval w Φ) (funext fun o => ?_)
  cases o with
  | none => simp [mvpolyOptionDef_3]
  | some i =>
    refine aux_lem_32224 (p := fun i => aeval (fun o => eval₂ ρ v (Option.elim o (C θ) X))
      (mvpolyOptionDef_3 n (some i)) = eval₂ ρ (optionDef_35 v) (Option.elim (some i) (C θ) X)) ?_ ?_ (fun j => ?_) i
    · simp [mvpolyOptionDef_3, eq_of_option_lem_98]
    · simp [mvpolyOptionDef_3, eq_of_option_lem_85]
    · simp [mvpolyOptionDef_3, eq_of_option_lem_11, eq_of_option_lem_62]

private theorem eq_zero_of_mvpoly_eval_lem_2 {k : Type} [Field k] [Infinite k] {n N : ℕ}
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
    have h2 := AuxNs6103.eval_eq_of_mvpoly_ring_hom_lem_26 hΨ (RingHom.id k) (w 0) fun i => w i / w 0
    rw [← hu] at h2
    have h3 : eval (fun i => w i / w 0) Ψ = 0 := h _ (div_self hw)
    change w 0 * eval₂ (RingHom.id k) w Ψ = 0
    rw [h2]
    change w 0 * (w 0 ^ N * eval (fun i => w i / w 0) Ψ) = 0
    rw [h3, mul_zero, mul_zero]
  exact (mul_eq_zero.1 hX).resolve_left (X_ne_zero _)

private theorem mvpoly_ring_hom_eq_lem_6 {k : Type} [Field k] {n : ℕ} (p : MvPolynomial (Fin (n + 2)) k) :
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

private theorem aux_mem_lem_167 {K : Type} [Field K] {m : ℕ} (O : ValuationSubring K) (x : Fin (m + 1) → K)
    (hx : ∀ b, x b ≠ 0) : ∃ b, ∀ i, x i / x b ∈ O := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (x i)) ⟨0, Finset.mem_univ _⟩
  refine ⟨b, fun i => ?_⟩
  have hvb : O.valuation (x b) ≠ 0 := (Valuation.ne_zero_iff _).2 (hx b)
  rw [← ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
  calc O.valuation (x i) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
        by gcongr ?_ * _; exact hb i (Finset.mem_univ _)
    _ = 1 := mul_inv_cancel₀ hvb

private theorem aux_lem_27466 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (h : g ≤ g') :
    aux_sym_388 g' P := (aux_lem_31905 σ σ g g' P P).1 h hP

private theorem mvpoly_lem_222 {σ : Type} (a : σ) : aux_sym_388 1 (X a : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 1 1 0 0).2.2.1 a

private theorem mvpoly_lem_121 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  have := (aux_lem_31905 σ σ g g 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  rwa [C_1] at this

private theorem of_mvpoly_lem_142 {σ : Type} (a : σ) {Q : MvPolynomial σ ℤ} (hQ : aux_sym_388 1 Q) :
    aux_sym_388 2 (X a - Q) := by
  rw [sub_eq_add_neg]
  exact (aux_lem_31905 σ σ 1 1 (X a) (-Q)).2.2.2.2.2.1 (mvpoly_lem_222 a) ((aux_lem_31905 σ σ 1 1 Q Q).2.2.2.2.1 hQ)

private theorem of_mvpoly_lem_243 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) := (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem mvpoly_prod_lem_5 {σ : Type} {n : ℕ} (t : Fin n → σ) :
    aux_sym_388 n (∏ l, (X (t l) : MvPolynomial σ ℤ)) := by
  have := ((aux_lem_31905 σ (Fin n) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ (fun l => X (t l))
    fun l _ => mvpoly_lem_222 (t l)).2
  simpa using this

private theorem mvpoly_lem_232 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (i : σ) :
    aux_sym_388 (2 * g) (pderiv i P) := (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem of_mvpoly_lem_131 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (f : σ → τ) :
    aux_sym_388 g (rename f P) := (aux_lem_31905 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private def intermediateFieldDef_64 (P : Pair) (z : Fin (P.n + 2) → P.K) (t : P.K) (h_step_18726 : z 0 = 1) (hz : ∀ i, z i ≠ 0)
    (ht : t ≠ 0) (hadj : IntermediateField.adjoin ℚ (Set.range (Fin.snoc (α := fun _ => P.K) z t)) = ⊤) :
    Pair where
  K := P.K
  M := P.n + 2
  x := Fin.snoc (α := fun _ => P.K) z t
  x_zero := by rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact h_step_18726
  x_ne b := by
    refine Fin.lastCases ?_ (fun i => ?_) b
    · rw [Fin.snoc_last]; exact ht
    · rw [Fin.snoc_castSucc]; exact hz i
  intermediate_field_fld_3 := hadj
  n := P.n
  aux_sym_1508 := P.aux_sym_1508
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

theorem aux_lem_26861 : auxDef_1575 := by
  unfold auxDef_1575 intermediateFieldNumberFieldMvpolyDef_10
  intro prime model residue h_step_27844 aux_sym_1540 A e err lang g k _ _ θ n N Φ Ψ hadj h_step_54337 hθ hΦ hn hnN hhom aux_sym_4595
    F _ _ _ x hx hx0
  have hΨ : Ψ = aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ := rfl
  clear_value Ψ
  beta_reduce
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have h_step_25071 : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h_step_10228 : 2 * g ≤ (g + 2) ^ 6 :=
    calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_20187 : Ψ ≠ 0 := by
    rintro rfl
    have := aux_sym_4595 (fun _ => 1) fun i => by simp
    exact one_ne_zero (congrFun this 0)
  have hN2 : 2 ≤ N := by omega
  have h_step_43032 : N ≤ g := by
    rw [← hhom.totalDegree h_step_20187, hΨ]
    refine (mvpoly_aeval_le_lem_16 Φ _ fun o => ?_).trans hΦ.1
    cases o with
    | none => simp
    | some i => exact (totalDegree_X _).le
  have hprime : Prime Ψ := prime k (n + 2) N Ψ (by omega) (by omega) hhom aux_sym_4595
  have hlast : pderiv (Fin.last _) Ψ ≠ 0 := AuxNs6103.mvpoly_ne_zero_of_aeval_lem hhom hN2 aux_sym_4595 _
  obtain ⟨P, h, ⟨W⟩⟩ := model k n N Ψ hN2 hhom hprime hlast
  subst h
  have h_step_55918 : ∀ h : P.n + 2 = P.n + 2, rename (Fin.cast h) Ψ = Ψ := fun h => by
    rw [Fin.cast_refl]; exact rename_id_apply Ψ
  rw [h_step_55918] at W
  have h_step_24497 : eval₂ W.ι W.z Ψ = 0 := (W.aux_sym_7162 N Ψ hhom).2 dvd_rfl
  have hD0 : eval₂ W.ι W.z (pderiv (Fin.last _) Ψ) ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := (W.aux_sym_7162 (N - 1) _ hhom.pderiv).1 h0
    have aux_sym_2439 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hlast hq
    have h1 := hhom.pderiv.totalDegree hlast
    rw [hq, totalDegree_mul_of_isDomain hprime.ne_zero aux_sym_2439, hhom.totalDegree hprime.ne_zero] at h1
    omega
  have hz : ∀ i, W.z i ≠ 0 := by
    intro i
    obtain ⟨b, hb⟩ := W.aux_sym_1139 i
    have := P.x_ne b
    rw [W.aux_sym_8284, hb] at this
    exact right_ne_zero_of_mul this
  have h_step_49299 : W.ι θ ≠ 0 := (map_ne_zero W.ι).2 h_step_54337
  have h_step_18062 : IntermediateField.adjoin ℚ (Set.range (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ))) = ⊤ := by
    rw [eq_top_iff, ← P.intermediate_field_fld_3, IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    rw [W.aux_sym_8284 b]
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
  have h_step_53210 : ∀ i, aevalDef_11 P 1 0 (f i) := fun i => by
    rw [hf]; exact aux_sym_1540 P _ (residue k P N Ψ W hnN hhom aux_sym_4595 (Fin.castSucc i))
  set P' := intermediateFieldDef_64 P W.z (W.ι θ) W.z_zero hz h_step_49299 h_step_18062
  obtain ⟨T, hT⟩ : ∃ T : Fin P.n → Fin (P.n + 2 + 1), ∀ l, T l = l.succ.castSucc.castSucc :=
    ⟨_, fun _ => rfl⟩
  have hxc : ∀ i, P'.x i.castSucc = W.z i := fun i => Fin.snoc_castSucc (α := fun _ => P.K) _ _ i
  have h_step_56048 : ∀ i : Fin P'.M, P'.x i.castSucc = W.z i := fun i => Fin.snoc_castSucc (α := fun _ => P.K) _ _ i
  have hxl : P'.x (Fin.last _) = W.ι θ := Fin.snoc_last (α := fun _ => P.K) _ _
  have h_step_14262 : P'.x ∘ T = fun l => W.z l.succ.castSucc := by funext l; show P'.x (T l) = _; rw [hT, hxc]
  have hv1 : ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)),
      ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1 := fun O b => by
    obtain ⟨j, -⟩ := P.proper; exact ⟨j, by rw [W.empty j, map_one, Valuation.map_one]⟩
  have aux_sym_2075 : ∀ i, aevalDef_11 P' 1 0 (f i) := by
    intro i O b' hO _
    obtain ⟨b, hb⟩ := aux_mem_lem_167 O P.x P.x_ne
    obtain ⟨u, hu0, hfu, hunit⟩ := h_step_53210 i O b hO hb
    refine ⟨u, hu0, ?_, fun _ => hunit (hv1 O b)⟩
    rw [pow_zero, one_mul, pow_one] at hfu ⊢
    exact hfu
  have h_step_29254 : AlgebraicIndependent ℚ (fun l : Fin P.n => W.z l.succ.castSucc) :=
    AuxNs6103.of_derivation_lem_100 _ (fun j => P.aux_sym_1508 j) fun i j => W.dual i j
  have hind : AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) := by
    have : (fun i : Fin P.n => f i.succ / f 0) = fun i => W.z i.succ.castSucc := by
      funext i
      rw [hf, hf, Fin.castSucc_zero, W.z_zero, div_div_div_cancel_right₀ hD0, div_one]
    rw [this]; exact h_step_29254
  have h_step_43071 : aux_sym_388 g (aeval (mvpolyOptionDef_3 P.n) Φ) := aeval_of_mvpoly_lem_53 hΦ _ (mvpoly_le_of_option_lem_5 P.n)
  have h_step_40051 : aeval (fun o : Option (Option (Fin P.n)) => o.elim (C θ) X) (aeval (mvpolyOptionDef_3 P.n) Φ) ≠ 0 := by
    intro h0
    apply h_step_20187
    refine eq_zero_of_mvpoly_eval_lem_2 hhom fun u hu => ?_
    have := option_aeval_of_mvpoly_lem_7 θ Φ (RingHom.id k) (fun o => o.elim (u (Fin.last _)) fun j => u j.succ.castSucc)
    rw [h0, eval₂_zero, aux_eq_lem_11097 u hu, ← hΨ] at this
    exact this.symm
  obtain ⟨H, h_step_8519, h_step_53716, hdvd⟩ := h_step_27844 g k (Option (Fin P.n)) θ _ hθ h_step_43071 h_step_40051
  have h_step_21811 : aeval (fun o : Option (Fin P.n) => o.elim (W.z (Fin.last _)) fun j => W.z j.succ.castSucc) H = 0 := by
    obtain ⟨r, hr⟩ := hdvd
    have h1 := congrArg
      (eval₂ W.ι (fun o : Option (Fin P.n) => o.elim (W.z (Fin.last _)) fun j => W.z j.succ.castSucc)) hr
    rw [eval₂_mul, option_aeval_of_mvpoly_lem_7, aux_eq_lem_11097 _ W.z_zero, ← hΨ, h_step_24497, zero_mul, eval₂_map] at h1
    rw [aeval_def, show algebraMap ℤ P.K = W.ι.comp (Int.castRingHom k) from Subsingleton.elim _ _]
    exact h1
  have hrel : ∀ b, aux_sym_9536 ((g + 2) ^ 6) (P'.x ∘ T) (P'.x b) := by
    rw [h_step_14262]
    intro b
    refine Fin.lastCases ?_ (fun i => ?_) b
    · rw [hxl]
      obtain ⟨H, h_step_8519, h_step_53716, h_step_13816⟩ := hθ
      unfold aux_sym_9536 aux_sym_6190
      refine ⟨rename (fun _ => none) H, fun h0 => h_step_8519 (rename_injective _ (fun a b _ => Subsingleton.elim a b)
        (by rw [h0, map_zero])), aux_lem_27466 (of_mvpoly_lem_131 h_step_53716 _) (by omega), ?_⟩
      rw [aeval_rename]
      have h1 := aeval_eq_of_mvpoly_ring_hom_lem_9 W.ι (fun _ => θ) H
      rw [h_step_13816, map_zero] at h1
      exact h1
    · rw [h_step_56048]
      refine aux_lem_32224 (p := fun i => aux_sym_9536 ((g + 2) ^ 6) (fun l : Fin P.n => W.z l.succ.castSucc) (W.z i))
        ?_ ?_ (fun j => ?_) i
      · rw [W.z_zero]
        unfold aux_sym_9536 aux_sym_6190
        exact ⟨X none - 1, fun h0 => by simpa using congrArg (eval fun _ => (0 : ℤ)) h0,
          aux_lem_27466 (of_mvpoly_lem_142 none (mvpoly_lem_121 1)) (by omega), by simp⟩
      · unfold aux_sym_9536 aux_sym_6190
        exact ⟨H, h_step_8519, aux_lem_27466 h_step_53716 le_rfl, h_step_21811⟩
      · unfold aux_sym_9536 aux_sym_6190
        exact ⟨X none - X (some j), fun h0 => by simpa using congrArg (eval fun o => o.elim (1 : ℤ) fun _ => 0) h0,
          aux_lem_27466 (of_mvpoly_lem_142 none (mvpoly_lem_222 (some j))) (by omega), by simp⟩
  have h_step_35628 : P.aux_sym_10671 (fun l => W.z l.succ.castSucc) = ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹ := by
    show (Matrix.of fun a b => P.aux_sym_1508 b (W.z a.succ.castSucc) / W.z a.succ.castSucc).det = _
    rw [← Matrix.det_diagonal]
    congr 1
    ext a b
    rw [Matrix.of_apply, W.dual, Matrix.diagonal_apply]
    split_ifs <;> simp
  have aux_sym_5952 : P'.aux_sym_10671 (P'.x ∘ T) = ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹ :=
    (congrArg P.aux_sym_10671 h_step_14262).trans h_step_35628
  obtain ⟨bp, aux_sym_6233⟩ : ∃ bp : MvPolynomial (Fin (P.n + 2 + 1)) ℤ, bp = rename
      (fun o : Option (Fin (P.n + 2)) => o.elim (Fin.last (P.n + 2)) Fin.castSucc) (pderiv (some (Fin.last _)) Φ) :=
    ⟨_, rfl⟩
  have hb : aeval P'.x bp = D := by
    rw [aux_sym_6233]
    show aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) (rename
      (fun o : Option (Fin (P.n + 2)) => o.elim (Fin.last (P.n + 2)) Fin.castSucc) (pderiv (some (Fin.last _)) Φ)) = D
    have hpd : pderiv (Fin.last _) Ψ =
        aeval (fun o : Option (Fin (P.n + 2)) => o.elim (C θ) X) (pderiv (some (Fin.last _)) Φ) := by
      rw [hΨ, mvpoly_aeval_lem_39]
    rw [aeval_rename, hD, hpd, aeval_eval_eq_of_mvpoly_lem_30]
    refine congrArg (fun w => aeval w _) (funext fun o => ?_)
    cases o with
    | none => simp
    | some j => simp
  have h_step_43326 : auxDef_12992 ((g + 2) ^ 6) P' T 1 0 f := by
    unfold auxDef_12992 auxDef_4018
    refine ⟨⟨?_, ?_, hrel, fun _ => mvpoly_lem_121 _⟩, ?_, fun i => ?_⟩
    · show P.n + 2 + 1 ≤ _; omega
    · have h := h_step_29254; rw [← h_step_14262] at h; exact h
    · show 1 + 0 + (P.n + 1) ≤ _; omega
    · unfold AuxNs6360
      refine ⟨X (Fin.castSucc (n := P.n + 2) i.castSucc) * ∏ l, X (T l), bp,
        aux_lem_27466 (of_mvpoly_lem_243 (mvpoly_lem_222 _) (mvpoly_prod_lem_5 T)) (by omega),
        by rw [aux_sym_6233]; exact aux_lem_27466 (of_mvpoly_lem_131 (mvpoly_lem_232 hΦ _) _) h_step_10228, by rw [hb]; exact hD0, ?_⟩
      rw [hb, pow_one, hf]
      erw [aux_sym_5952]
      show D * (W.z i.castSucc / D / ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹) =
        aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ))
          (X (Fin.castSucc (n := P.n + 2) i.castSucc) * ∏ l, X (T l) : MvPolynomial (Fin (P.n + 2 + 1)) ℤ)
      have hA : aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) (X (Fin.castSucc (n := P.n + 2) i.castSucc) *
          ∏ l, X (T l) : MvPolynomial (Fin (P.n + 2 + 1)) ℤ) =
          W.z i.castSucc * ∏ l : Fin P.n, W.z l.succ.castSucc := by
        simp only [map_mul, map_prod, aeval_X, hT, Fin.snoc_castSucc]
      refine Eq.trans ?_ hA.symm
      rw [Finset.prod_inv_distrib]
      have aux_sym_8200 : ∏ l : Fin P.n, W.z l.succ.castSucc ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hz _
      field_simp
  set y : Fin (P.n + 2 + 1) → F := Fin.snoc (α := fun _ => F) (fun i => x i / x 0) (algebraMap k F θ) with hy
  have hspec : AuxNs3351 P'.x y := by
    show ∀ p : MvPolynomial (Fin (P.n + 2 + 1)) ℤ, aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) p = 0 →
      aeval y p = 0
    intro p hp
    obtain ⟨Dg, H, hH, h_step_16007⟩ := mvpoly_ring_hom_eq_lem_6
      (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (P.n + 2)) k) X (C θ)) p)
    have hq : ∀ (L : Type) [CommRing L] (ρ : k →+* L) (v : Fin (P.n + 2) → L),
        eval₂ ρ v (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (P.n + 2)) k) X (C θ)) p) =
          aeval (Fin.snoc (α := fun _ => L) v (ρ θ)) p := by
      intro L _ ρ v
      rw [aeval_eval_eq_of_mvpoly_lem_30]
      refine congrArg (fun w => aeval w p) (funext fun j => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    have h_step_44395 : eval₂ W.ι W.z H = 0 := by
      rw [h_step_16007 _ W.ι W.z W.z_zero, hq]
      exact hp
    obtain ⟨r, hr⟩ := (W.aux_sym_7162 Dg H hH).1 h_step_44395
    have hxH : aeval x H = 0 := by rw [hr, map_mul, hx, zero_mul]
    have hu0 : (fun i => x i / x 0) 0 = 1 := div_self hx0
    have hxu : (x 0 • fun i => x i / x 0) = x := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    have h2 := AuxNs6103.eval_eq_of_mvpoly_ring_hom_lem_26 hH (algebraMap k F) (x 0) fun i => x i / x 0
    rw [hxu, ← aeval_def, hxH, h_step_16007 F (algebraMap k F) (fun i => x i / x 0) hu0,
      hq F (algebraMap k F) (fun i => x i / x 0)] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hx0)
  have hyT : y ∘ T = fun l => x l.succ.castSucc / x 0 := by
    funext l; show y (T l) = _; rw [hT, hy, Fin.snoc_castSucc]
  have htc : P'.logSumDef_13 y = 0 := by
    unfold Pair.logSumDef_13
    rw [finsum_eq_zero_of_forall_eq_zero, zero_div]
    intro v
    simp only [finsum_eq_if, ite_eq_right_iff]
    intro aux_sym_6589
    obtain ⟨b, hb⟩ := aux_sym_6589 ⟨0, Nat.one_pos⟩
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
  rcases lang ((g + 2) ^ 6) P' T 1 f h_step_43326 aux_sym_2075 hind F y hspec with hex | hle
  · left
    exact (congrArg (fun w : Fin P.n → F => aux_sym_6190 (e ((g + 2) ^ 6) (Module.finrank ℚ F)) w) hyT).mp hex
  · right
    rw [htc, mul_zero, zero_add] at hle
    exact (div_le_div_of_nonneg_right hxy (Nat.cast_nonneg _)).trans hle

end aux_sym_5167.AuxNs1827
