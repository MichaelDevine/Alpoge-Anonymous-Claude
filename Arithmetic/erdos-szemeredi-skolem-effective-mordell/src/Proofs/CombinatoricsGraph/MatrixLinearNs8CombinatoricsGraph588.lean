module
public import Proofs.MatrixLinear.MatrixLinearNs8CardSumLt

@[expose] public section

noncomputable section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial MatrixLinearNs2248

variable {ι B : Type*} [CommRing B]

private def combinatoricsGraphDef_588 [DecidableEq ι] (J : Finset ι) (z : ℤ) : matrixLinearDef_856 ι B :=
  AddMonoidAlgebra.single (fun i => if i ∈ J then z else 0) 1

private theorem combinatorics_graph_eq_lem_1318 [DecidableEq ι] (J : Finset ι) (a b : ℤ) :
    (combinatoricsGraphDef_588 J a : matrixLinearDef_856 ι B) * combinatoricsGraphDef_588 J b = combinatoricsGraphDef_588 J (a + b) := by
  rw [combinatoricsGraphDef_588, combinatoricsGraphDef_588, AddMonoidAlgebra.single_mul_single, mul_one, combinatoricsGraphDef_588]
  congr 1
  funext i
  split_ifs <;> simp_all

private theorem combinatorics_graph_eq_lem_3504 [DecidableEq ι] (J : Finset ι) :
    (combinatoricsGraphDef_588 J 0 : matrixLinearDef_856 ι B) = 1 := by
  rw [combinatoricsGraphDef_588, AddMonoidAlgebra.one_def]
  congr 1
  funext i
  simp

private theorem combinatorics_graph_eq_lem_3762 [DecidableEq ι] (z : ℤ) :
    (combinatoricsGraphDef_588 ∅ z : matrixLinearDef_856 ι B) = 1 := by
  rw [combinatoricsGraphDef_588, AddMonoidAlgebra.one_def]
  congr 1

private theorem combinatorics_graph_eq_lem_6392 [DecidableEq ι] (J : Finset ι) (z : ℤ)
    (g : matrixLinearDef_856 ι B) : combinatoricsGraphDef_588 J (-z) * (combinatoricsGraphDef_588 J z * g) = g := by
  rw [← mul_assoc, combinatorics_graph_eq_lem_1318, neg_add_cancel, combinatorics_graph_eq_lem_3504, one_mul]

private theorem combinatorics_graph_eq_lem_160 [DecidableEq ι] {J : Finset ι} {j : ι} (hj : j ∈ J)
    (z : ℤ) : (combinatoricsGraphDef_588 J z : matrixLinearDef_856 ι B) = combinatoricsGraphDef_588 {j} z * combinatoricsGraphDef_588 (J.erase j) z := by
  rw [combinatoricsGraphDef_588, combinatoricsGraphDef_588, combinatoricsGraphDef_588, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp [hj]
  · simp [h]

private theorem combinatorics_graph_eq_lem_1182 [DecidableEq ι] (i : ι) (n : ℕ) :
    mvpolyPolyDef_992 ι B (X i ^ n) = combinatoricsGraphDef_588 {i} n := by
  rw [map_pow, combinatoricsGraphDef_588]
  simp only [mvpolyPolyDef_992, X, AddMonoidAlgebra.mapDomainRingHom_apply]
  erw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow]
  congr 1
  · funext k
    by_cases h : k = i <;> simp [matrixLinearDef_472, h]
  · simp

private theorem prod_mem_lem_90 [DecidableEq ι] (J : Finset ι) (n : ℕ) :
    mvpolyPolyDef_992 ι B (∏ i ∈ J, X i ^ n) = combinatoricsGraphDef_588 J n := by
  induction J using Finset.induction_on with
  | empty => simp [combinatorics_graph_eq_lem_3762]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, ih, combinatorics_graph_eq_lem_1182,
      combinatorics_graph_eq_lem_160 (Finset.mem_insert_self a s), Finset.erase_insert ha]

private theorem inj_eq_lem_106 : Function.Injective (matrixLinearDef_472 ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [matrixLinearDef_472] using congrFun h i

private theorem mvpoly_poly_inj_eq_lem_20 : Function.Injective (mvpolyPolyDef_992 ι B) :=
  AddMonoidAlgebra.mapDomain_injective inj_eq_lem_106

private theorem coeff_eq_of_mvpoly_poly_lem_206 (p : MvPolynomial ι B) (d : ι →₀ ℕ) :
    (mvpolyPolyDef_992 ι B p).coeff (matrixLinearDef_472 ι d) = p.coeff d :=
  Finsupp.mapDomain_apply_of_injective inj_eq_lem_106 _ _

private theorem supp_exists_of_mvpoly_poly_lem_18 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mvpolyPolyDef_992 ι B p).coeff.support) :
    ∃ d ∈ p.support, matrixLinearDef_472 ι d = a := by
  classical
  exact Finset.mem_image.1 (Finsupp.mapDomain_support ha)

private theorem combinatorics_graph_exists_of_supp_coeff_lem [Finite ι] (f : matrixLinearDef_856 ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, mvpolyPolyDef_992 ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ inj_eq_lem_106 f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [matrixLinearDef_472, hf a ha i]

private theorem supp_coeff_mem_lem_6 {b a : ι → ℤ} {f : matrixLinearDef_856 ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_102 [DecidableEq ι] (J : Finset ι) (z : ℤ)
    (p : MvPolynomial ι B) : ConvexMeasureConeNs26 J (combinatoricsGraphDef_588 J z * mvpolyPolyDef_992 ι B p) := fun a ha i hi => by
  obtain ⟨d, -, hd⟩ := supp_exists_of_mvpoly_poly_lem_18 (supp_coeff_mem_lem_6 ha)
  have := congrFun hd i
  simp only [matrixLinearDef_472, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.neg_apply, hi,
    ↓reduceIte, neg_zero, zero_add] at this
  omega

private theorem card_prop_lem_68 [Fintype ι] [DecidableEq ι] {d : ℤ}
    {g : matrixLinearDef_856 ι B} (hg : IsSuppCoeffSumMemPred d g) (J : Finset ι) (z : ℤ) :
    IsSuppCoeffSumMemPred (d + z * J.card) (combinatoricsGraphDef_588 J z * g) := fun a ha => by
  have := hg _ (supp_coeff_mem_lem_6 ha)
  have hs : ∑ i, (if i ∈ J then z else 0) = z * J.card := by
    simp [Finset.sum_ite_mem, mul_comm]
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib] at this
  linarith

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_66 [Fintype ι] {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) : IsSuppCoeffSumMemPred n (mvpolyPolyDef_992 ι B p) := fun a ha => by
  obtain ⟨d, hd, rfl⟩ := supp_exists_of_mvpoly_poly_lem_18 ha
  have h := hp (Finsupp.mem_support_iff.1 hd)
  change Finsupp.weight (fun _ => 1) d = n at h
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at h
  simp only [matrixLinearDef_472, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact_mod_cast h

private theorem submodule_mem_of_mvpoly_poly_lem_4 [Fintype ι] {p : MvPolynomial ι B}
    {n : ℕ} (h : IsSuppCoeffSumMemPred n (mvpolyPolyDef_992 ι B p)) : p ∈ homogeneousSubmodule ι B n := by
  rw [mem_homogeneousSubmodule]
  intro d hd
  have h' := h _ (by rwa [Finsupp.mem_support_iff, coeff_eq_of_mvpoly_poly_lem_206])
  change Finsupp.weight (fun _ => 1) d = n
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
  simp only [matrixLinearDef_472, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h'
  exact_mod_cast h'

private theorem combinatorics_graph_exists_lem_204 [Finite ι] [DecidableEq ι] {K : Finset ι}
    {g : matrixLinearDef_856 ι B} (hg : ConvexMeasureConeNs26 K g) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∃ r, mvpolyPolyDef_992 ι B r = combinatoricsGraphDef_588 K n * g := by
  have := Fintype.ofFinite ι
  refine ⟨g.coeff.support.sup fun a => Finset.univ.sup fun i => (-a i).toNat,
    fun n hn => combinatorics_graph_exists_of_supp_coeff_lem _ fun a ha i => ?_⟩
  have ha' := supp_coeff_mem_lem_6 ha
  have h1 := (Finset.le_sup
    (f := fun i => (-(-(fun i => if i ∈ K then (n : ℤ) else 0) + a) i).toNat)
    (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat) ha')
  by_cases hi : i ∈ K
  · simp only [Pi.add_apply, Pi.neg_apply, hi, ↓reduceIte] at h1
    omega
  · have := hg _ ha' i hi
    simpa [hi] using this

private theorem sum_le_lem_468 {α β : Type*} [Fintype α] [Fintype β] (F : α → β → ℕ) (a : α) (b : β) :
    F a b ≤ ∑ a, ∑ b, F a b :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, F a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

private theorem ideal_prod_mem_of_mvpoly_poly_lem [LinearOrder ι] (𝔞 : Ideal (MvPolynomial ι B)) (I : Finset ι)
    (n : ℕ) (v : MvPolynomial ι B ⧸ 𝔞) :
    (IsSubmoduleLePred14 (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) I ^ n) v =
      Ideal.Quotient.mk 𝔞 (∏ i ∈ I, X i ^ n) * v := by
  have hlist : ∀ l : List ι,
      (l.map fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))).prod =
        LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (l.map X).prod) := by
    intro l
    induction l with
    | nil => simp [LinearMap.mulLeft_one]; rfl
    | cons a l ih => simp [ih, LinearMap.mulLeft_mul, Module.End.mul_eq_comp]
  have h_mvpoly_poly_le_hyp_2 : ((I.sort (· ≤ ·)).map X).prod = ∏ i ∈ I, (X i : MvPolynomial ι B) := by
    rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq I (r := (· ≤ ·)), Multiset.map_coe,
      Multiset.prod_coe]
  rw [IsSubmoduleLePred14, hlist, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, ← map_pow, h_mvpoly_poly_le_hyp_2,
    Finset.prod_pow]

private theorem ideal_card_lt_of_mvpoly_poly_lem [LinearOrder ι] (𝔞 : Ideal (MvPolynomial ι B)) (N : ℕ)
    (r : Finset ι → MvPolynomial ι B) (J : Finset ι) :
    IsCardSumLtPred2 (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) N
        (fun K => Ideal.Quotient.mk 𝔞 (r K)) J =
      Ideal.Quotient.mk 𝔞
        (∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * r (J.erase j))) := by
  simp [IsCardSumLtPred2, LinearMap.pow_mulLeft, map_sum]

private theorem card_sum_lt_lem_2 [LinearOrder ι] (g : Finset ι → matrixLinearDef_856 ι B)
    (J : Finset ι) (z : ℤ) :
    combinatoricsGraphDef_588 J z * IsCardSumLtPred g J = ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card •
      (combinatoricsGraphDef_588 {j} z * (combinatoricsGraphDef_588 (J.erase j) z * g (J.erase j))) := by
  rw [IsCardSumLtPred, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_smul_comm, combinatorics_graph_eq_lem_160 hj, mul_assoc]

theorem combinatorics_graph_eq_lem_200 : MvpolyPolyIdealStruct48.{u} := by
  intro ι B _ _ _ C 𝔞 hrank h_step_hyp_26878 hpres q m hex N c hc h_card_exists_hyp
  set L := mvpolyPolyDef_992 ι B
  set k₀ : Fin (C.rank 0) := ⟨0, by omega⟩
  have hlift : ∀ I : Finset ι, ∃ p : MvPolynomial ι B, p ∈ homogeneousSubmodule ι B (m + q * N) ∧
      (I.card = q → Ideal.Quotient.mk 𝔞 p = c I) ∧ (I.card ≠ q → p = 0) := by
    intro I
    by_cases hI : I.card = q
    · obtain ⟨⟨p, hp⟩, hpc⟩ := LinearMap.mem_range.1 (hc I hI)
      exact ⟨p, hp, fun _ => hpc, fun h => (h hI).elim⟩
    · exact ⟨0, Submodule.zero_mem _, fun h => (hI h).elim, fun _ => rfl⟩
  choose P h_step_hyp_59982 hPc hP0 using hlift
  set g : Finset ι → MvPolynomial ι B := fun J =>
    ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * P (J.erase j))
  have hg0 : ∀ J : Finset ι, J.card ≠ q + 1 → g J = 0 := fun J matrix_eq_zero_lem_168 =>
    Finset.sum_eq_zero fun j hj => by
      have := Finset.card_pos.2 ⟨j, hj⟩
      rw [hP0 _ (by rw [Finset.card_erase_of_mem hj]; omega), mul_zero, smul_zero]
  have h_step_hyp_48378 : ∀ J : Finset ι, ∃ (M : ℕ) (U : Fin (C.rank 1) → MvPolynomial ι B),
      (J.card ≠ q + 1 → U = 0) ∧ (C.diff 0).mulVec U = fun _ => (∏ i ∈ J, X i ^ M) * g J := by
    intro J
    by_cases matrix_eq_zero_lem_168 : J.card = q + 1
    · obtain ⟨M, hM⟩ := h_card_exists_hyp J matrix_eq_zero_lem_168
      have hk : IsCardSumLtPred2 (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) N c J =
          Ideal.Quotient.mk 𝔞 (g J) := by
        rw [← ideal_card_lt_of_mvpoly_poly_lem]
        refine Finset.sum_congr rfl fun j hj => ?_
        dsimp only
        rw [hPc _ (by rw [Finset.card_erase_of_mem hj, matrix_eq_zero_lem_168]; rfl)]
      have hmem : (∏ i ∈ J, X i ^ M) * g J ∈ 𝔞 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, ← ideal_prod_mem_of_mvpoly_poly_lem, ← hk, hM]
      obtain ⟨U, hU⟩ := (hpres fun _ => (∏ i ∈ J, X i ^ M) * g J).2 fun _ => hmem
      exact ⟨M, U, fun h => (h matrix_eq_zero_lem_168).elim, hU⟩
    · exact ⟨0, 0, fun _ => rfl, by rw [Matrix.mulVec_zero, hg0 J matrix_eq_zero_lem_168, mul_zero]; rfl⟩
  choose M U h_le_hyp_6554 hU using h_step_hyp_48378
  set c' : Finset ι → Fin (C.rank 0) → matrixLinearDef_856 ι B := fun I _ => combinatoricsGraphDef_588 I (-N) * L (P I)
  set e : Finset ι → Fin (C.rank 1) → matrixLinearDef_856 ι B :=
    fun J => (combinatoricsGraphDef_588 J (-(N + M J : ℤ)) : matrixLinearDef_856 ι B) • (L ∘ U J)
  have hc' : CoreArithmeticNs2174 q c' :=
    ⟨fun I hI => by_contra fun h => hI (funext fun _ => by simp [c', hP0 I h]),
      fun I _ => combinatorics_graph_prop_of_mvpoly_poly_lem_102 _ _ _⟩
  have h_step_hyp_61594 : CoreArithmeticNs2596 (C.mvpolyPolySubmoduleDef 0 m) c' := fun I k => by
    by_cases hI : I.card = q
    · have := card_prop_lem_68
        (combinatorics_graph_prop_of_mvpoly_poly_lem_66 ((mem_homogeneousSubmodule _ _).1 (h_step_hyp_59982 I))) I (-N)
      convert this using 1
      simp [MatrixLinearNs2248.mvpolyPolySubmoduleDef, h_step_hyp_26878, hI]
      ring
    · simp [c', hP0 I hI, IsSuppCoeffSumMemPred]
  have he : CoreArithmeticNs2174 (q + 1) e :=
    ⟨fun J matrix_eq_zero_lem_168 => by_contra fun h => matrix_eq_zero_lem_168 (funext fun l => by simp [e, h_le_hyp_6554 J h]),
      fun J l => show ConvexMeasureConeNs26 J (combinatoricsGraphDef_588 J _ * L (U J l)) from combinatorics_graph_prop_of_mvpoly_poly_lem_102 _ _ _⟩
  have h_step_hyp_54720 : ∀ J, combinatoricsGraphDef_588 J N * IsCardSumLtPred (fun I => combinatoricsGraphDef_588 I (-N) * L (P I)) J = L (g J) := by
    intro J
    rw [card_sum_lt_lem_2]
    simp only [g, map_sum, map_zsmul, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [combinatorics_graph_eq_lem_1182, ← mul_assoc (combinatoricsGraphDef_588 (J.erase j) _), combinatorics_graph_eq_lem_1318,
      add_neg_cancel, combinatorics_graph_eq_lem_3504, one_mul]
  have hcd : IsCardSumLtPred c' = C.matrixLinearDef_1014 0 e := by
    funext J k
    have h1 : IsCardSumLtPred c' J k = IsCardSumLtPred (fun I => combinatoricsGraphDef_588 I (-N) * L (P I)) J := by
      simp [IsCardSumLtPred, c', Finset.sum_apply]
    rw [h1, ← combinatorics_graph_eq_lem_6392 J N (IsCardSumLtPred _ J), h_step_hyp_54720, matrixLinearDef_1014, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul, ← RingHom.map_mulVec, hU, map_mul, prod_mem_lem_90,
      ← mul_assoc, combinatorics_graph_eq_lem_1318]
    congr 3
    ring
  obtain ⟨b', f, hb', h_step_hyp_11232, hf, -, hcf⟩ := hex c' e hc' h_step_hyp_61594 he hcd
  choose CoreArithmeticNs1070 h_le_hyp_4398 using fun K l => combinatorics_graph_exists_lem_204 (hb'.convex_measure_prop_lem_1182 K l)
  choose Nf h_step_hyp_60142 using fun K l => combinatorics_graph_exists_lem_204 (hf.convex_measure_prop_lem_1182 K l)
  set N' := ∑ K, ∑ l, CoreArithmeticNs1070 K l + ∑ K, ∑ l, Nf K l
  choose r hr using fun K l => h_le_hyp_4398 K l (N + N') (by have := sum_le_lem_468 CoreArithmeticNs1070 K l; omega)
  choose s hs using fun K l => h_step_hyp_60142 K l (N + N') (by have := sum_le_lem_468 Nf K l; omega)
  refine ⟨N', fun K => Ideal.Quotient.mk 𝔞 (r K k₀), fun K _ => ?_, fun I hI => ?_⟩
  · refine LinearMap.mem_range.2 ⟨⟨r K k₀, submodule_mem_of_mvpoly_poly_lem_4 ?_⟩, rfl⟩
    rw [hr]
    convert card_prop_lem_68 (h_step_hyp_11232 K k₀) K (N + N' : ℕ) using 1
    simp [MatrixLinearNs2248.mvpolyPolySubmoduleDef, h_step_hyp_26878]
    ring
  ·
    have key : L ((∏ i ∈ I, X i ^ N') * P I) = L (∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
        (X j ^ (N + N') * r (I.erase j) k₀) + (C.diff 0).mulVec (s I) k₀) := by
      have h := congrArg (combinatoricsGraphDef_588 I (N + N' : ℕ) * ·) (congrFun (congrFun hcf I) k₀)
      simp only [Pi.add_apply, mul_add] at h
      have h_step_hyp_55382 : combinatoricsGraphDef_588 I (N + N' : ℕ) * c' I k₀ = L ((∏ i ∈ I, X i ^ N') * P I) := by
        rw [map_mul, prod_mem_lem_90, ← mul_assoc, combinatorics_graph_eq_lem_1318]
        congr 2
        push_cast
        ring
      have h_step_hyp_18064 : combinatoricsGraphDef_588 I (N + N' : ℕ) * IsCardSumLtPred b' I k₀ =
          L (∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
            (X j ^ (N + N') * r (I.erase j) k₀)) := by
        have : IsCardSumLtPred b' I k₀ = IsCardSumLtPred (fun K => b' K k₀) I := by
          simp [IsCardSumLtPred, Finset.sum_apply]
        rw [this, card_sum_lt_lem_2, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, map_mul, combinatorics_graph_eq_lem_1182, hr]
      have hfI : combinatoricsGraphDef_588 I (N + N' : ℕ) * C.matrixLinearDef_1014 0 f I k₀ =
          L ((C.diff 0).mulVec (s I) k₀) := by
        have : (combinatoricsGraphDef_588 I (N + N' : ℕ) : matrixLinearDef_856 ι B) • f I = L ∘ s I :=
          funext fun l => (hs I l).symm
        rw [matrixLinearDef_1014, ← smul_eq_mul, ← Pi.smul_apply, ← Matrix.mulVec_smul, this,
          ← RingHom.map_mulVec]
      rw [map_add, ← h_step_hyp_55382, ← h_step_hyp_18064, ← hfI, h]
    have matrix_linear_eq_of_mvpoly_poly_lem_444 := mvpoly_poly_inj_eq_lem_20 key
    rw [ideal_prod_mem_of_mvpoly_poly_lem, ← hPc I hI, ← map_mul, ideal_card_lt_of_mvpoly_poly_lem, matrix_linear_eq_of_mvpoly_poly_lem_444, map_add, add_eq_left.2]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (hpres _).1 ⟨s I, rfl⟩ k₀

end Arithmetic2.AbelianHeights.MatrixLinearNs8
