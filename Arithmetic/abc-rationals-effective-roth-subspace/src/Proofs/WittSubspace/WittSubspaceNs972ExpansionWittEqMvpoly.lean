import Proofs.WittSubspace.WittSubspaceNs972AbsSumProd

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittSubspaceNs972

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section expansion
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

private theorem witt_eq_of_mvpoly_lem_50 {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (φ : S →+* S') (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a)
    (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x P) = WittSubspaceNs940.wittMvpolyPolyDef_6 p K
        (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x) =
      WittSubspaceNs940.wittMvpolyPolyDef_6 p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [WittSubspaceNs940.wittMvpolyPolyDef_6, WittVector.map_coeff, hφ]
    · simp [WittSubspaceNs940.wittMvpolyPolyDef_6]
  exact RingHom.congr_fun e P

private theorem coeff_eq_of_witt_mvpoly_lem_18 {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K)) {j : ℕ} (hj : j < N) :
    (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x P).coeff j = (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x) =
      (WittVector.truncate N).comp (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x') :=
    MvPolynomial.ringHom_ext
        (fun w => by simp [WittSubspaceNs940.wittMvpolyPolyDef_6]) fun i => by simpa [WittSubspaceNs940.wittMvpolyPolyDef_6] using h i
  exact WittSubspaceNs882.witt_coeff_iff_lem_8.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
private def wittMatrixDef_8 : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) fun _ : ι => n) :=
  ArtinGaloisNs1088.map (C : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι →+* CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)
      fun _ : ι => n) (threeSiteGhzOrWittVar p (fun _ : ι => n) K)

variable (p K n ι) in
private def IsMatrixLinearLtPred52 : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) fun _ : ι => n) :=
  wittMatrixDef_8 p K n ι + threeSiteGhzOrWittVar p (fun _ : ι => n) (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)

private theorem coeff_eq_of_witt_mvpoly_lem_24 (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => n) K ((WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) P).coeff j) =
      (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (IsMatrixLinearLtPred52 p K n ι) P).coeff j := by
  change (WittVector.map (ev K (fun _ : ι => n) (IsMatrixLinearLtPred52 p K n ι) :
      WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι →+* CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)
          fun _ : ι => n) (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p _ K) P)).coeff j = _
  rw [witt_eq_of_mvpoly_lem_50 _ (fun a => by simp)]
  exact coeff_eq_of_witt_mvpoly_lem_18 (fun l => witt_eq_lem_228 (IsMatrixLinearLtPred52 p K n ι) l) P hj

private theorem witt_eq_of_mvpoly_lem_8 (P : MvPolynomial ι (WittVector p K)) :
    WittSubspaceNs940.wittMvpolyPolyDef_6 p K (wittMatrixDef_8 p K n ι) P =
      WittVector.map (C : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι →+* CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)
          fun _ : ι => n)
        (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) P) :=
  (witt_eq_of_mvpoly_lem_50 _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

private theorem witt_subspace_prop_of_witt_lem_104 {m : ℕ} (a : WittVector p (CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)
    fun _ : ι => n)) :
    WittJetPolynomials.LinearRecurrenceNs54 (IsWittSubspaceLePred8 p K n ι) 0 m a := fun _ _ => coeff_iff_lem_10.2 fun J => witt_subspace_mem_lem_126 <| by
  simpa using witt_subspace_le_lem_98 (p := p) (ω := 1) (fun _ => zero_le_one) J

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_2506 {m : ℕ} (hm : m < n) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (IsWittSubspaceLePred8 p K n ι) 1 m (threeSiteGhzOrWittVar p
        (fun _ : ι => n) (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) l) := fun j hj => by
  classical
  refine coeff_iff_lem_10.2 fun J => ?_
  rw [WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · refine witt_subspace_mem_lem_126 ?_
    rw [← h, prime_le_lem_106, witt_subspace_lt_lem_168]
    simp [WittSubspaceNs882.wittSubspaceDef_22]
  · exact zero_mem _

private theorem witt_subspace_mem_lem_134 (a : K) :
    algebraMap K (CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) fun _ : ι => n) a ∈ (submoduleDef_128 p K n ι).F 0 :=
  coeff_iff_lem_44.2 fun J => by
    classical
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs with h
    · rw [← h, witt_subspace_eq_zero_lem_118, MvPolynomial.algebraMap_eq]; exact supp_coeff_sum_mem_lem_50 a (by simp)
    · exact zero_mem _

private theorem witt_subspace_prop_lem_670 {m : ℕ} (hm : m < n) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (submoduleDef_128 p K n ι) 1 m (wittMatrixDef_8 p K n ι l) := fun j hj => by
  classical
  refine coeff_iff_lem_44.2 fun J => ?_
  simp only [wittMatrixDef_8, ArtinGaloisNs1088.map, WittVector.map_coeff,
    WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_C]
  split_ifs with h
  · rw [← h, witt_subspace_eq_zero_lem_118, sub_zero]
    exact supp_coeff_le_lem_12 _ (le_of_eq (by rw [witt_subspace_lt_lem_168]; simp [WittSubspaceNs882.wittSubspaceDef_22]))
  · exact zero_mem _

private theorem witt_subspace_eq_lem_2064 {m : ℕ} (hm : m < n) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (submoduleDef_128 p K n ι) 1 m (threeSiteGhzOrWittVar p
        (fun _ : ι => n) (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) l) := fun j hj => by
  classical
  refine coeff_iff_lem_44.2 fun J => ?_
  rw [WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · rw [← h, prime_le_lem_106, witt_subspace_lt_lem_168]
    exact witt_subspace_mem_lem_580 (by simp [WittSubspaceNs882.wittSubspaceDef_22])
  · exact zero_mem _

private theorem witt_subspace_prop_of_witt_mvpoly_lem_72 {m : ℕ} {z : ι → WittVector p (CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)
    fun _ : ι => n)}
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (submoduleDef_128 p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : WittJetPolynomials.LinearRecurrenceNs54 (submoduleDef_128 p K n ι) c m (WittSubspaceNs940.wittMvpolyPolyDef_6 p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
  rw [WittSubspaceNs940.wittMvpolyPolyDef_6, eval₂Hom_monomial]
  have h1 : WittJetPolynomials.LinearRecurrenceNs54 (submoduleDef_128 p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    WittJetPolynomials.LinearRecurrenceNs54.IsAbelianHeightsLePred24 (fun w => witt_subspace_mem_lem_134 w) (P.coeff a)
  have h2 := witt_subspace_eq_of_witt_lem_48 (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono mono_le_lem_102 ?_
  have : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast (le_totalDegree ha).trans hP
  linarith

private theorem witt_subspace_prop_of_witt_mvpoly_lem_66 {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    WittJetPolynomials.LinearRecurrenceNs54 (IsWittSubspaceLePred8 p K n ι) 1 m
      (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (IsMatrixLinearLtPred52 p K n ι) P - WittSubspaceNs940.wittMvpolyPolyDef_6 p K (wittMatrixDef_8 p K n ι)
          P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [WittSubspaceNs940.wittMvpolyPolyDef_6, eval₂Hom_C, sub_self]; exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : WittSubspaceNs940.wittMvpolyPolyDef_6 p K (IsMatrixLinearLtPred52 p K n ι) (P * X l) -
          WittSubspaceNs940.wittMvpolyPolyDef_6 p K (wittMatrixDef_8 p K n ι) (P * X l) =
        WittSubspaceNs940.wittMvpolyPolyDef_6 p K (IsMatrixLinearLtPred52 p K n ι) P * threeSiteGhzOrWittVar p
            (fun _ : ι => n) (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) l +
          (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (IsMatrixLinearLtPred52 p K n ι) P - WittSubspaceNs940.wittMvpolyPolyDef_6 p K (wittMatrixDef_8 p K n
              ι) P) *
            wittMatrixDef_8 p K n ι l := by
      simp only [map_mul, WittSubspaceNs940.wittMvpolyPolyDef_6, eval₂Hom_X', IsMatrixLinearLtPred52, Pi.add_apply]
      ring
    rw [e]
    exact (((witt_subspace_prop_of_witt_lem_104 _).mul (witt_subspace_eq_lem_2506 hm l)).core_arithmetic_eq_lem_216 (zero_add 1)).add
      ((hP.mul (witt_subspace_prop_of_witt_lem_104 _)).core_arithmetic_eq_lem_216 (add_zero 1))

private theorem coeff_mem_lem_20 {r : ArtinGaloisNs1088 p κ (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)} (i : κ) {j : ℕ} (hj :
    j < n)
    {lo hi e : ℝ} (hl : lo ≤ (p : ℝ) ^ j * IsWittSubspaceLePred136 p n) (hh : (p : ℝ) ^ j * IsWittSubspaceLePred136 p n ≤ hi)
    (he : 0 ≤ e) : (r i).coeff j ∈ IsSubmoduleLePred32 K r lo hi e := by
  have h1 : (r i).coeff j ∈ (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 lo ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (WittSubspaceNs882.wittSubspaceDef_22 i j hj), Submodule.mem_inf.2
      ⟨supp_le_lem_52 _ (by rwa [witt_subspace_lt_lem_168]), supp_coeff_le_lem_12 _ (by rwa [witt_subspace_lt_lem_168])⟩, ideal_eq_lem_354 r _⟩
  have h := Submodule.mul_mem_mul h1
    (witt_subspace_mem_lem_580 (p := p) (dep := fun _ : ι => n) (K := K) (ω := 1) he)
  rwa [mul_one] at h

private theorem coeff_mem_lem_198 {r : ArtinGaloisNs1088 p κ (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)} {c : ℝ} (hc : 0 ≤ c)
    (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)
        fun _ : ι => n) ∈ (IsCoeffIffPred6 K r c).F ((p : ℤ) ^ j) :=
  coeff_iff_lem_62.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, witt_subspace_eq_zero_lem_118, sub_zero, sub_zero]
      exact coeff_mem_lem_20 i hj (by push_cast; rfl) (by push_cast; rfl)
        (mul_nonneg hc (mul_nonneg (by positivity) witt_subspace_le_lem_56))
    · exact zero_mem _

variable (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)

private theorem coeff_mem_of_witt_mvpoly_lem_2 (hF : ∀ i, (F i).totalDegree ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => n) K ((WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (IsCoeffIffPred6 K
          (fun i => WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i)) c).F
        ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  set G := WittSubspaceNs940.wittMvpolyPolyDef_6 p K (IsMatrixLinearLtPred52 p K n ι) (F i) - WittSubspaceNs940.wittMvpolyPolyDef_6 p K (wittMatrixDef_8 p
      K n ι) (F i)
  have hT : WittJetPolynomials.LinearRecurrenceNs54 (submoduleDef_128 p K n ι) c (n - 1) G := by
    simp only [G, sub_eq_add_neg]
    exact (witt_subspace_prop_of_witt_mvpoly_lem_72 (fun l => (witt_subspace_prop_lem_670 hm l).add (witt_subspace_eq_lem_2064 hm l))
      c _ (hF i)).add (witt_subspace_prop_of_witt_mvpoly_lem_72 (witt_subspace_prop_lem_670 hm) c _ (hF i)).mvpoly_poly_eq_lem_14
  have hG : WittJetPolynomials.LinearRecurrenceNs54 (IsCoeffIffPred6 K
      (fun i => WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) G := fun j' hj' =>
    witt_subspace_mem_lem_194 (witt_subspace_prop_of_witt_mvpoly_lem_66 hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : WittJetPolynomials.LinearRecurrenceNs54 (IsCoeffIffPred6 K
      (fun i => WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (wittMatrixDef_8 p K n ι) (F i)) := fun j' hj' => by
    rw [witt_eq_of_mvpoly_lem_8, WittVector.map_coeff, one_mul]
    exact coeff_mem_lem_198 (Nat.cast_nonneg c) i (by omega)
  simpa [G, coeff_eq_of_witt_mvpoly_lem_24 _ hj] using (hY.add hG) j (by omega)

private theorem supp_sum_mem_of_witt_mvpoly_lem (hF : ∀ i, (F i).totalDegree ≤ c) (a : CombinatoricsGraphNs4 fun _ : κ => n) :
    core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => n) K (ev K (fun _ : κ => n)
            (fun i => WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i)) (monomial a 1)) ∈
      (IsCoeffIffPred6 K (fun i => WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact sum_prod_mem_lem_128 _ a.support _ (fun v => a v) _ fun v _ =>
    coeff_mem_of_witt_mvpoly_lem_2 F c hF v.1.1 v.2

omit [Fact p.Prime] in
private theorem supp_sum_mem_lem_48 (a : CombinatoricsGraphNs4 fun _ : κ => n) :
    deg_ne_lem p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * IsWittSubspaceLePred136 p n := by
  rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [witt_subspace_lt_lem_168]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

private theorem witt_subspace_mem_of_tot_deg_lem [Finite ι] (hF : ∀ i, (F i).totalDegree ≤ c) (k : ℕ)
    (t b : ℝ) (I : CombinatoricsGraphNs4 fun _ : ι => n) (a : CombinatoricsGraphNs4 fun _ : κ => n) (core_arithmetic_prop_lem_2528 : t ≤ deg_ne_lem p 1 a)
    (hak : deg_ne_lem p 1 a ≤ k) {B : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι} (hB : B ∈ IsSubmoduleAbsLePred p
        (fun _ : ι => n) K 1 b) :
    D p K I (ev K
        (fun _ : κ => n) (fun i => WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      IsSubmoduleLePred32 K (fun i => WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i)) (t - deg_ne_lem p 1 I) k
        (b + c * k) := by
  classical
  have := Fintype.ofFinite ι
  rw [sum_mem_lem_210]
  refine sum_mem fun x hx => ?_
  have hx' : deg_ne_lem p 1 x.1 + deg_ne_lem p 1 x.2 = deg_ne_lem p 1 I := by
    rw [← artin_galois_eq_lem_7762, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := coeff_iff_lem_62.1 (supp_sum_mem_of_witt_mvpoly_lem F c hF a) x.1
  rw [← supp_sum_mem_lem_48] at h1
  have h3 := witt_subspace_mem_lem_230 h1 (witt_subspace_mem_lem_516 x.2 hB)
  have hx1 : 0 ≤ deg_ne_lem p 1 x.1 := witt_subspace_le_lem_98 (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ deg_ne_lem p 1 x.2 := witt_subspace_le_lem_98 (ω := 1) (fun _ => zero_le_one) _
  have h_eq_hyp_9468 : (c : ℝ) * deg_ne_lem p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact witt_subspace_le_lem_966 (by linarith) hak (by linarith) h3

end expansion

theorem submodule_prime_eq_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    WittSubspaceNs940.WittMvpolyPolyStruct14 p K n := by
  intro ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (witt_subspace_mem_of_tot_deg_lem F c hF k t b I a
      (supp_iff_lem_72.1 (Submodule.mem_inf.1 hQ).1 a ha) (supp_iff_lem_50.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end ExplicitBounds.WittSubspaceNs972
