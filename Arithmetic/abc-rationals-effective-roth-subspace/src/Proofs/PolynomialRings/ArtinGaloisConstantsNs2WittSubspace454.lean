import Proofs.ArtinGalois.WittSubspaceNs940MvpolyPoly380

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs940.ArtinGaloisConstantsNs2
open MvPolynomial

def wittSubspaceDef_454 {s : ℕ} (e : Fin s → ℕ) (P : mvpolyPolyDef_380 (s + 1)) : Polynomial (mvpolyPolyDef_380 s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 :
    Fin (s + 1) → mvpolyPolyDef_380 (s + 1)) P)

def polyDef_76 {s : ℕ} (e : Fin s → ℕ) : mvpolyPolyDef_380 (s + 1) →+* Polynomial (mvpolyPolyDef_380 s) :=
  (finSuccEquiv ℤ s).toRingEquiv.toRingHom.comp
    (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 :
      Fin (s + 1) → mvpolyPolyDef_380 (s + 1))).toRingHom

theorem poly_eq_lem_80 {s : ℕ} (e : Fin s → ℕ) (P : mvpolyPolyDef_380 (s + 1)) : polyDef_76 e P = wittSubspaceDef_454 e P :=
  rfl

theorem poly_eq_lem_138 {s : ℕ} (c : ℤ) : finSuccEquiv ℤ s (C c) = Polynomial.C (C c) := by
  rw [finSuccEquiv_apply, eval₂Hom_C]
  rfl

theorem mvpoly_poly_eq_lem_1848 {s : ℕ} (e : Fin s → ℕ) (c : ℤ) : wittSubspaceDef_454 e (C c) = Polynomial.C (C c) := by
  rw [wittSubspaceDef_454, aeval_C, MvPolynomial.algebraMap_eq, poly_eq_lem_138]

theorem polynomial_rings_eq_lem_1318 {s : ℕ} (e : Fin s → ℕ) : wittSubspaceDef_454 e (X 0) = Polynomial.X := by
  rw [wittSubspaceDef_454, aeval_X, Fin.cases_zero, finSuccEquiv_X_zero]

theorem poly_eq_lem_32 {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    wittSubspaceDef_454 e (X i.succ) = Polynomial.C (X i) + Polynomial.C (C (e i : ℤ)) * Polynomial.X := by
  rw [wittSubspaceDef_454, aeval_X, Fin.cases_succ, map_add, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero,
    poly_eq_lem_138]

theorem poly_coeff_nat_deg_le_lem_12 {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (wittSubspaceDef_454 e (X j)).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [polynomial_rings_eq_lem_1318]
    exact Polynomial.natDegree_X_le
  · rw [poly_eq_lem_32, add_comm]
    exact Polynomial.natDegree_linear_le

theorem poly_coeff_eq_lem_44 {s : ℕ} (e : Fin s → ℕ) : (wittSubspaceDef_454 e (X 0)).coeff 1 = 1 := by
  rw [polynomial_rings_eq_lem_1318, Polynomial.coeff_X_one]

theorem coeff_eq_lem_194 {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    (wittSubspaceDef_454 e (X i.succ)).coeff 1 = C (e i : ℤ) := by
  simp [poly_eq_lem_32]

theorem poly_supp_coeff_mem_lem_2 {s : ℕ} (e : Fin s → ℕ) (H : mvpolyPolyDef_380 (s + 1)) :
    wittSubspaceDef_454 e H = ∑ a ∈ H.support, Polynomial.C (C (H.coeff a)) * ∏ j, wittSubspaceDef_454 e (X j) ^ a j := by
  rw [← poly_eq_lem_80]
  conv_lhs => rw [H.as_sum]
  simp only [map_sum, monomial_eq, map_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    map_prod, map_pow]
  simp only [poly_eq_lem_80, mvpoly_poly_eq_lem_1848]

theorem coeff_nat_deg_le_of_poly_lem_40 {R ι : Type} [CommRing R] (S : Finset ι)
    (g : ι → Polynomial R) (a : ι → ℕ) (hg : ∀ j, (g j).natDegree ≤ 1) :
    (∏ j ∈ S, g j ^ a j).natDegree ≤ ∑ j ∈ S, a j ∧
      (∏ j ∈ S, g j ^ a j).coeff (∑ j ∈ S, a j) = ∏ j ∈ S, (g j).coeff 1 ^ a j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (g j ^ a j).natDegree ≤ a j := by
      simpa using Polynomial.natDegree_pow_le_of_le (a j) (hg j)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    simpa using congrArg (· * _) (Polynomial.coeff_pow_of_natDegree_le (m := a j) (hg j))

theorem coeff_prod_eq_lem_24 {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) :
    ∏ j, (wittSubspaceDef_454 e (X j)).coeff 1 ^ a j = C (∏ i, (e i : ℤ) ^ a i.succ) := by
  simp [Fin.prod_univ_succ, poly_coeff_eq_lem_44, coeff_eq_lem_194]

theorem polynomial_rings_eq_lem_266 {s : ℕ} (a : Fin (s + 1) →₀ ℕ) :
    (a.sum fun _ k => k) = a 0 + (Finsupp.tail a).sum fun _ k => k := by
  simp [Finsupp.sum_fintype, Fin.sum_univ_succ, Finsupp.tail_apply]

def suppCoeffTotDegDef {s : ℕ} (H : mvpolyPolyDef_380 (s + 1)) : mvpolyPolyDef_380 s :=
  ∑ a ∈ H.support.filter (fun a => (a.sum fun _ k => k) = H.totalDegree),
    monomial (Finsupp.tail a) (H.coeff a)

theorem prod_eq_lem_414 {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) (c : ℤ) :
    eval (fun i => (e i : ℤ)) (monomial (Finsupp.tail a) c) = c * ∏ i, (e i : ℤ) ^ a i.succ := by
  simp [eval_monomial, Finsupp.prod_fintype, Finsupp.tail_apply]

theorem coeff_nat_deg_tot_deg_le_lem {s : ℕ} (e : Fin s → ℕ) (H : mvpolyPolyDef_380 (s + 1)) :
    (wittSubspaceDef_454 e H).natDegree ≤ H.totalDegree ∧
      (wittSubspaceDef_454 e H).coeff H.totalDegree = C (eval (fun i => (e i : ℤ)) (suppCoeffTotDegDef H)) := by
  classical
  have key (a : Fin (s + 1) →₀ ℕ) : (∏ j, wittSubspaceDef_454 e (X j) ^ a j).natDegree ≤ ∑ j, a j ∧
      (∏ j, wittSubspaceDef_454 e (X j) ^ a j).coeff (∑ j, a j) = C (∏ i, (e i : ℤ) ^ a i.succ) := by
    obtain ⟨h1, h2⟩ := coeff_nat_deg_le_of_poly_lem_40 Finset.univ (fun j => wittSubspaceDef_454 e (X j)) a
      (poly_coeff_nat_deg_le_lem_12 e)
    exact ⟨h1, h2.trans (coeff_prod_eq_lem_24 e a)⟩
  have hsum (a : Fin (s + 1) →₀ ℕ) : (a.sum fun _ k => k) = ∑ j, a j :=
    Finsupp.sum_fintype _ _ fun _ => rfl
  have hle (a) (ha : a ∈ H.support) : ∑ j, a j ≤ H.totalDegree :=
    (hsum a).symm.le.trans (le_totalDegree ha)
  rw [poly_supp_coeff_mem_lem_2]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((key a).1.trans (hle a ha)), ?_⟩
  rw [Polynomial.finsetSum_coeff, suppCoeffTotDegDef, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, hsum a, (key a).2, prod_eq_lem_414, map_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((key a).1.trans_lt
      ((hle a ha).lt_of_ne (by rwa [hsum a] at h))), mul_zero]

theorem tot_deg_le_lem_182 {s : ℕ} (H : mvpolyPolyDef_380 (s + 1)) :
    (suppCoeffTotDegDef H).totalDegree ≤ H.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (tot_deg_le_lem_126 _ _).trans ?_
  have h := (Finset.mem_filter.1 ha).2
  have h' := polynomial_rings_eq_lem_266 a
  omega

theorem supp_ne_zero_lem_2 {s : ℕ} (H : mvpolyPolyDef_380 (s + 1)) (hH : H ≠ 0) : suppCoeffTotDegDef H ≠ 0 := by
  classical
  obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup H.support (support_nonempty.2 hH)
    fun a => a.sum fun _ k => k
  have hcoeff : (suppCoeffTotDegDef H).coeff (Finsupp.tail a₀) = H.coeff a₀ := by
    rw [suppCoeffTotDegDef, coeff_sum, Finset.sum_eq_single a₀]
    · simp
    · intro b hb hba
      rw [coeff_monomial, ite_eq_right_iff]
      intro ht
      have h1 := polynomial_rings_eq_lem_266 b
      have h2 := polynomial_rings_eq_lem_266 a₀
      have hb' := (Finset.mem_filter.1 hb).2
      rw [ht] at h1
      have h0 : b 0 = a₀ 0 := by rw [totalDegree] at hb'; omega
      exact (hba (by rw [← Finsupp.cons_tail b, ← Finsupp.cons_tail a₀, h0, ht])).elim
    · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, hsup.symm⟩) h
  intro h
  apply mem_support_iff.1 ha₀
  rw [← hcoeff, h]
  simp

theorem tot_deg_exists_lem_10 {s : ℕ} (H : mvpolyPolyDef_380 (s + 1)) (hH : H ≠ 0) :
    ∃ (e : Fin s → ℕ) (h₀ : ℤ), (∀ i, e i ≤ H.totalDegree) ∧ h₀ ≠ 0 ∧
    (wittSubspaceDef_454 e H).leadingCoeff = C h₀ := by
  classical
  set D := H.totalDegree
  obtain ⟨x, hxS, coeff_ne_zero_of_val_lem⟩ : ∃ x : Fin s → ℤ,
      (∀ i, x i ∈ (Finset.range (D + 1)).image fun k : ℕ => (k : ℤ)) ∧
        eval x (suppCoeffTotDegDef H) ≠ 0 := by
    by_contra! hcon
    refine supp_ne_zero_lem_2 H hH (eq_zero_of_eval_zero_at_prod_finset _ _ (fun i => ?_) hcon)
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    exact (degreeOf_le_totalDegree _ i).trans (tot_deg_le_lem_182 H)
  choose k hk hkx using fun i => Finset.mem_image.1 (hxS i)
  obtain rfl : x = fun i => (k i : ℤ) := funext fun i => (hkx i).symm
  obtain ⟨h1, h2⟩ := coeff_nat_deg_tot_deg_le_lem k H
  have hc : (wittSubspaceDef_454 k H).coeff D ≠ 0 := by
    rw [h2]
    exact fun h => coeff_ne_zero_of_val_lem (C_injective (Fin s) ℤ (by rw [h, map_zero]))
  refine ⟨k, _, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk i)), coeff_ne_zero_of_val_lem, ?_⟩
  rw [Polynomial.leadingCoeff, le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero hc), h2]

theorem polynomial_rings_eq_lem_6390 {s : ℕ} (e : Fin s → ℕ) (P : mvpolyPolyDef_380 (s + 1)) (t : Fin (s + 1) → ℚ) :
    (wittSubspaceDef_454 e P).eval₂ (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0) = aeval t P := by
  have h : (Polynomial.eval₂RingHom (aeval fun i => t i.succ - e i * t 0).toRingHom
      (t 0)).comp (polyDef_76 e) = (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [poly_eq_lem_80, polynomial_rings_eq_lem_1318]
    · simp [poly_eq_lem_80, poly_eq_lem_32]
  exact RingHom.congr_fun h P

theorem tot_deg_le_of_mvpoly_poly_lem_10 {σ τ : Type} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) :
    (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul le_rfl (hQ i)).trans (mul_one _).le)

theorem coeff_prop_lem_38 {X b s : ℕ} {f : mvpolyPolyDef_380 (s + 1)} (hf : ConvexMeasurePermNs X b f) (k : ℕ) :
    ConvexMeasurePermNs X b ((finSuccEquiv ℤ s f).coeff k) := by
  classical
  refine ⟨?_, le_trans ?_ hf.2⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · simp [h]
    · exact (Nat.le_add_right _ _).trans
        ((totalDegree_coeff_finSuccEquiv_add_le f k h).trans hf.1)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) :=
      fun m m' h => by simpa using congrArg Finsupp.tail h
    calc mvpolyPolySuppDef_48 ((finSuccEquiv ℤ s f).coeff k)
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩,
            (f.coeff m).natAbs := by
          simp [mvpolyPolySuppDef_48, Finset.sum_map, finSuccEquiv_coeff_coeff]
      _ ≤ mvpolyPolySuppDef_48 f := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rwa [mem_support_iff, finSuccEquiv_coeff_coeff, ← mem_support_iff] at hm'

theorem tot_deg_le_lem_82 {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (Fin.cases (X 0) (fun i => X i.succ + C (e i : ℤ) * X 0) j :
      mvpolyPolyDef_380 (s + 1)).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (totalDegree_X _).le
  · refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [C_mul_X_eq_monomial]
    exact (tot_deg_le_lem_126 _ _).trans (by simp)

theorem mvpoly_poly_eq_lem_1792 {X b s : ℕ} (e : Fin s → ℕ) (hX : 2 ≤ X) (he : ∀ i, e i ≤ b)
    (j : Fin (s + 1)) :
    ConvexMeasurePermNs X (b + 1) (Fin.cases (MvPolynomial.X 0)
      (fun i => MvPolynomial.X i.succ + C (e i : ℤ) * MvPolynomial.X 0) j : mvpolyPolyDef_380 (s + 1)) := by
  refine ⟨(tot_deg_le_lem_82 e j).trans (by omega), ?_⟩
  have deriv_coeff_nat_deg_le_lem_6 := abs_le_lem_1302 hX (b + 1)
  refine Fin.cases ?_ (fun i => ?_) j
  · change ExplicitBounds.mvpolyPolySuppDef_48 (MvPolynomial.X 0 : mvpolyPolyDef_380 (s + 1)) ≤ _
    rw [ExplicitBounds.mvpoly_poly_matrix_le_lem_12]
    omega
  · simp only [Fin.cases_succ]
    refine (ExplicitBounds.mvpoly_poly_supp_le_lem_46 _ _).trans ?_
    rw [ExplicitBounds.mvpoly_poly_matrix_le_lem_12, C_mul_X_eq_monomial, ExplicitBounds.mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_natCast]
    have := he i
    omega

theorem nat_deg_le_lem_146 (hSC : MvpolyPolyDerivStruct30) {X b s : ℕ} (e : Fin s → ℕ) (P : mvpolyPolyDef_380 (s + 1))
    (hX : 2 ≤ X) (he : ∀ i, e i ≤ b) (hP : ConvexMeasurePermNs X b P) :
    MatrixLinearNs2674 X (b + b * (b + 1)) (wittSubspaceDef_454 e P) ∧ (wittSubspaceDef_454 e P).natDegree ≤ b := by
  have hsub := (hSC (Fin (s + 1)) X b (b + 1) P P hX).2.2.2.2.2 (Fin (s + 1)) _ hP
    (mvpoly_poly_eq_lem_1792 e hX he)
  have IsPolyCoeffNatDegLePred6 : (wittSubspaceDef_454 e P).natDegree ≤ b := by
    rw [wittSubspaceDef_454, natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans
      ((tot_deg_le_of_mvpoly_poly_lem_10 _ (tot_deg_le_lem_82 e) P).trans hP.1)
  exact ⟨⟨IsPolyCoeffNatDegLePred6.trans (Nat.le_add_right _ _), coeff_prop_lem_38 hsub⟩, IsPolyCoeffNatDegLePred6⟩

end ExplicitBounds.WittSubspaceNs940.ArtinGaloisConstantsNs2
