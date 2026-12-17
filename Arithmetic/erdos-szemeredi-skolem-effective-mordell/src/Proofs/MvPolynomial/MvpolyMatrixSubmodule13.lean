module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule

@[expose] public section

noncomputable section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial AuxNs5437

variable {ι B : Type*} [CommRing B]

private def finsetDef_389 [DecidableEq ι] (J : Finset ι) (z : ℤ) : auxDef_7772 ι B :=
  AddMonoidAlgebra.single (fun i => if i ∈ J then z else 0) 1

private theorem eq_of_finset_lem_104 [DecidableEq ι] (J : Finset ι) (a b : ℤ) :
    (finsetDef_389 J a : auxDef_7772 ι B) * finsetDef_389 J b = finsetDef_389 J (a + b) := by
  rw [finsetDef_389, finsetDef_389, AddMonoidAlgebra.single_mul_single, mul_one, finsetDef_389]
  congr 1
  funext i
  split_ifs <;> simp_all

private theorem eq_of_finset_lem_240 [DecidableEq ι] (J : Finset ι) :
    (finsetDef_389 J 0 : auxDef_7772 ι B) = 1 := by
  rw [finsetDef_389, AddMonoidAlgebra.one_def]
  congr 1
  funext i
  simp

private theorem aux_eq_lem_10078 [DecidableEq ι] (z : ℤ) :
    (finsetDef_389 ∅ z : auxDef_7772 ι B) = 1 := by
  rw [finsetDef_389, AddMonoidAlgebra.one_def]
  congr 1

private theorem eq_of_finset_lem_447 [DecidableEq ι] (J : Finset ι) (z : ℤ)
    (g : auxDef_7772 ι B) : finsetDef_389 J (-z) * (finsetDef_389 J z * g) = g := by
  rw [← mul_assoc, eq_of_finset_lem_104, neg_add_cancel, eq_of_finset_lem_240, one_mul]

private theorem eq_of_finset_lem_11 [DecidableEq ι] {J : Finset ι} {j : ι} (hj : j ∈ J)
    (z : ℤ) : (finsetDef_389 J z : auxDef_7772 ι B) = finsetDef_389 {j} z * finsetDef_389 (J.erase j) z := by
  rw [finsetDef_389, finsetDef_389, finsetDef_389, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp [hj]
  · simp [h]

private theorem aux_eq_lem_3578 [DecidableEq ι] (i : ι) (n : ℕ) :
    mvpolyRingHomDef_11 ι B (X i ^ n) = finsetDef_389 {i} n := by
  rw [map_pow, finsetDef_389]
  simp only [mvpolyRingHomDef_11, X, AddMonoidAlgebra.mapDomainRingHom_apply]
  erw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow]
  congr 1
  · funext k
    by_cases h : k = i <;> simp [auxDef_4238, h]
  · simp

private theorem prod_eq_of_finset_lem_9 [DecidableEq ι] (J : Finset ι) (n : ℕ) :
    mvpolyRingHomDef_11 ι B (∏ i ∈ J, X i ^ n) = finsetDef_389 J n := by
  induction J using Finset.induction_on with
  | empty => simp [aux_eq_lem_10078]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, ih, aux_eq_lem_3578,
      eq_of_finset_lem_11 (Finset.mem_insert_self a s), Finset.erase_insert ha]

private theorem aux_injective_lem_78 : Function.Injective (auxDef_4238 ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [auxDef_4238] using congrFun h i

private theorem aux_injective_lem_260 : Function.Injective (mvpolyRingHomDef_11 ι B) :=
  AddMonoidAlgebra.mapDomain_injective aux_injective_lem_78

private theorem coeff_eq_of_mvpoly_lem_44 (p : MvPolynomial ι B) (d : ι →₀ ℕ) :
    (mvpolyRingHomDef_11 ι B p).coeff (auxDef_4238 ι d) = p.coeff d :=
  Finsupp.mapDomain_apply_of_injective aux_injective_lem_78 _ _

private theorem eq_of_mvpoly_coeff_lem_9 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mvpolyRingHomDef_11 ι B p).coeff.support) :
    ∃ d ∈ p.support, auxDef_4238 ι d = a := by
  classical
  exact Finset.mem_image.1 (Finsupp.mapDomain_support ha)

private theorem aux_eq_lem_5526 [Finite ι] (f : auxDef_7772 ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, mvpolyRingHomDef_11 ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ aux_injective_lem_78 f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [auxDef_4238, hf a ha i]

private theorem coeff_mem_lem_11 {b a : ι → ℤ} {f : auxDef_7772 ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

private theorem of_mvpoly_finset_lem_12 [DecidableEq ι] (J : Finset ι) (z : ℤ)
    (p : MvPolynomial ι B) : AuxNs6681 J (finsetDef_389 J z * mvpolyRingHomDef_11 ι B p) := fun a ha i hi => by
  obtain ⟨d, -, hd⟩ := eq_of_mvpoly_coeff_lem_9 (coeff_mem_lem_11 ha)
  have := congrFun hd i
  simp only [auxDef_4238, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.neg_apply, hi,
    ↓reduceIte, neg_zero, zero_add] at this
  omega

private theorem card_of_finset_lem_13 [Fintype ι] [DecidableEq ι] {d : ℤ}
    {g : auxDef_7772 ι B} (hg : coeffSumDef_3 d g) (J : Finset ι) (z : ℤ) :
    coeffSumDef_3 (d + z * J.card) (finsetDef_389 J z * g) := fun a ha => by
  have := hg _ (coeff_mem_lem_11 ha)
  have hs : ∑ i, (if i ∈ J then z else 0) = z * J.card := by
    simp [Finset.sum_ite_mem, mul_comm]
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib] at this
  linarith

private theorem of_mvpoly_lem_164 [Fintype ι] {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) : coeffSumDef_3 n (mvpolyRingHomDef_11 ι B p) := fun a ha => by
  obtain ⟨d, hd, rfl⟩ := eq_of_mvpoly_coeff_lem_9 ha
  have h := hp (Finsupp.mem_support_iff.1 hd)
  change Finsupp.weight (fun _ => 1) d = n at h
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at h
  simp only [auxDef_4238, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact_mod_cast h

private theorem mem_of_mvpoly_lem_25 [Fintype ι] {p : MvPolynomial ι B}
    {n : ℕ} (h : coeffSumDef_3 n (mvpolyRingHomDef_11 ι B p)) : p ∈ homogeneousSubmodule ι B n := by
  rw [mem_homogeneousSubmodule]
  intro d hd
  have h' := h _ (by rwa [Finsupp.mem_support_iff, coeff_eq_of_mvpoly_lem_44])
  change Finsupp.weight (fun _ => 1) d = n
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
  simp only [auxDef_4238, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h'
  exact_mod_cast h'

private theorem le_of_finset_lem_68 [Finite ι] [DecidableEq ι] {K : Finset ι}
    {g : auxDef_7772 ι B} (hg : AuxNs6681 K g) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∃ r, mvpolyRingHomDef_11 ι B r = finsetDef_389 K n * g := by
  have := Fintype.ofFinite ι
  refine ⟨g.coeff.support.sup fun a => Finset.univ.sup fun i => (-a i).toNat,
    fun n hn => aux_eq_lem_5526 _ fun a ha i => ?_⟩
  have ha' := coeff_mem_lem_11 ha
  have h1 := (Finset.le_sup
    (f := fun i => (-(-(fun i => if i ∈ K then (n : ℤ) else 0) + a) i).toNat)
    (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat) ha')
  by_cases hi : i ∈ K
  · simp only [Pi.add_apply, Pi.neg_apply, hi, ↓reduceIte] at h1
    omega
  · have := hg _ ha' i hi
    simpa [hi] using this

private theorem sum_le_lem_136 {α β : Type*} [Fintype α] [Fintype β] (F : α → β → ℕ) (a : α) (b : β) :
    F a b ≤ ∑ a, ∑ b, F a b :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, F a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

private theorem linear_map_ideal_mem_of_mvpoly_lem [LinearOrder ι] (𝔞 : Ideal (MvPolynomial ι B)) (I : Finset ι)
    (n : ℕ) (v : MvPolynomial ι B ⧸ 𝔞) :
    (finsetProdDef_20 (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) I ^ n) v =
      Ideal.Quotient.mk 𝔞 (∏ i ∈ I, X i ^ n) * v := by
  have hlist : ∀ l : List ι,
      (l.map fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))).prod =
        LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (l.map X).prod) := by
    intro l
    induction l with
    | nil => simp [LinearMap.mulLeft_one]; rfl
    | cons a l ih => simp [ih, LinearMap.mulLeft_mul, Module.End.mul_eq_comp]
  have h_step_4386 : ((I.sort (· ≤ ·)).map X).prod = ∏ i ∈ I, (X i : MvPolynomial ι B) := by
    rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq I (r := (· ≤ ·)), Multiset.map_coe,
      Multiset.prod_coe]
  rw [finsetProdDef_20, hlist, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, ← map_pow, h_step_4386,
    Finset.prod_pow]

private theorem linear_map_ideal_lt_of_mvpoly_lem [LinearOrder ι] (𝔞 : Ideal (MvPolynomial ι B)) (N : ℕ)
    (r : Finset ι → MvPolynomial ι B) (J : Finset ι) :
    aux_sym_6721 (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) N
        (fun K => Ideal.Quotient.mk 𝔞 (r K)) J =
      Ideal.Quotient.mk 𝔞
        (∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * r (J.erase j))) := by
  simp [aux_sym_6721, LinearMap.pow_mulLeft, map_sum]

private theorem card_sum_lt_of_finset_lem [LinearOrder ι] (g : Finset ι → auxDef_7772 ι B)
    (J : Finset ι) (z : ℤ) :
    finsetDef_389 J z * finsetCardSumDef_6 g J = ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card •
      (finsetDef_389 {j} z * (finsetDef_389 (J.erase j) z * g (J.erase j))) := by
  rw [finsetCardSumDef_6, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_smul_comm, eq_of_finset_lem_11 hj, mul_assoc]

theorem aux_lem_1350 : mvpolyMatrixLinearMapDef.{u} := by
  intro ι B _ _ _ C 𝔞 hrank h_step_23765 hpres q m hex N c hc h_step_45800
  set L := mvpolyRingHomDef_11 ι B
  set k₀ : Fin (C.rank 0) := ⟨0, by omega⟩
  have hlift : ∀ I : Finset ι, ∃ p : MvPolynomial ι B, p ∈ homogeneousSubmodule ι B (m + q * N) ∧
      (I.card = q → Ideal.Quotient.mk 𝔞 p = c I) ∧ (I.card ≠ q → p = 0) := by
    intro I
    by_cases hI : I.card = q
    · obtain ⟨⟨p, hp⟩, hpc⟩ := LinearMap.mem_range.1 (hc I hI)
      exact ⟨p, hp, fun _ => hpc, fun h => (h hI).elim⟩
    · exact ⟨0, Submodule.zero_mem _, fun h => (hI h).elim, fun _ => rfl⟩
  choose P h_step_53092 hPc hP0 using hlift
  set g : Finset ι → MvPolynomial ι B := fun J =>
    ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * P (J.erase j))
  have hg0 : ∀ J : Finset ι, J.card ≠ q + 1 → g J = 0 := fun J aux_sym_5952 =>
    Finset.sum_eq_zero fun j hj => by
      have := Finset.card_pos.2 ⟨j, hj⟩
      rw [hP0 _ (by rw [Finset.card_erase_of_mem hj]; omega), mul_zero, smul_zero]
  have h_step_42802 : ∀ J : Finset ι, ∃ (M : ℕ) (U : Fin (C.rank 1) → MvPolynomial ι B),
      (J.card ≠ q + 1 → U = 0) ∧ (C.diff 0).mulVec U = fun _ => (∏ i ∈ J, X i ^ M) * g J := by
    intro J
    by_cases aux_sym_5952 : J.card = q + 1
    · obtain ⟨M, hM⟩ := h_step_45800 J aux_sym_5952
      have hk : aux_sym_6721 (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) N c J =
          Ideal.Quotient.mk 𝔞 (g J) := by
        rw [← linear_map_ideal_lt_of_mvpoly_lem]
        refine Finset.sum_congr rfl fun j hj => ?_
        dsimp only
        rw [hPc _ (by rw [Finset.card_erase_of_mem hj, aux_sym_5952]; rfl)]
      have hmem : (∏ i ∈ J, X i ^ M) * g J ∈ 𝔞 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, ← linear_map_ideal_mem_of_mvpoly_lem, ← hk, hM]
      obtain ⟨U, hU⟩ := (hpres fun _ => (∏ i ∈ J, X i ^ M) * g J).2 fun _ => hmem
      exact ⟨M, U, fun h => (h aux_sym_5952).elim, hU⟩
    · exact ⟨0, 0, fun _ => rfl, by rw [Matrix.mulVec_zero, hg0 J aux_sym_5952, mul_zero]; rfl⟩
  choose M U h_step_23455 hU using h_step_42802
  set c' : Finset ι → Fin (C.rank 0) → auxDef_7772 ι B := fun I _ => finsetDef_389 I (-N) * L (P I)
  set e : Finset ι → Fin (C.rank 1) → auxDef_7772 ι B :=
    fun J => (finsetDef_389 J (-(N + M J : ℤ)) : auxDef_7772 ι B) • (L ∘ U J)
  have hc' : AuxNs3712 q c' :=
    ⟨fun I hI => by_contra fun h => hI (funext fun _ => by simp [c', hP0 I h]),
      fun I _ => of_mvpoly_finset_lem_12 _ _ _⟩
  have h_step_54503 : AuxNs4429 (C.aux_decl_169 0 m) c' := fun I k => by
    by_cases hI : I.card = q
    · have := card_of_finset_lem_13
        (of_mvpoly_lem_164 ((mem_homogeneousSubmodule _ _).1 (h_step_53092 I))) I (-N)
      convert this using 1
      simp [AuxNs5437.aux_decl_169, h_step_23765, hI]
      ring
    · simp [c', hP0 I hI, coeffSumDef_3]
  have he : AuxNs3712 (q + 1) e :=
    ⟨fun J aux_sym_5952 => by_contra fun h => aux_sym_5952 (funext fun l => by simp [e, h_step_23455 J h]),
      fun J l => show AuxNs6681 J (finsetDef_389 J _ * L (U J l)) from of_mvpoly_finset_lem_12 _ _ _⟩
  have h_step_48459 : ∀ J, finsetDef_389 J N * finsetCardSumDef_6 (fun I => finsetDef_389 I (-N) * L (P I)) J = L (g J) := by
    intro J
    rw [card_sum_lt_of_finset_lem]
    simp only [g, map_sum, map_zsmul, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aux_eq_lem_3578, ← mul_assoc (finsetDef_389 (J.erase j) _), eq_of_finset_lem_104,
      add_neg_cancel, eq_of_finset_lem_240, one_mul]
  have hcd : finsetCardSumDef_6 c' = C.matrixFinsetDef_11 0 e := by
    funext J k
    have h1 : finsetCardSumDef_6 c' J k = finsetCardSumDef_6 (fun I => finsetDef_389 I (-N) * L (P I)) J := by
      simp [finsetCardSumDef_6, c', Finset.sum_apply]
    rw [h1, ← eq_of_finset_lem_447 J N (finsetCardSumDef_6 _ J), h_step_48459, matrixFinsetDef_11, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul, ← RingHom.map_mulVec, hU, map_mul, prod_eq_of_finset_lem_9,
      ← mul_assoc, eq_of_finset_lem_104]
    congr 3
    ring
  obtain ⟨b', f, hb', h_step_9865, hf, -, hcf⟩ := hex c' e hc' h_step_54503 he hcd
  choose aux_sym_2733 h_step_16038 using fun K l => le_of_finset_lem_68 (hb'.aux_sym_7447 K l)
  choose Nf h_step_53245 using fun K l => le_of_finset_lem_68 (hf.aux_sym_7447 K l)
  set N' := ∑ K, ∑ l, aux_sym_2733 K l + ∑ K, ∑ l, Nf K l
  choose r hr using fun K l => h_step_16038 K l (N + N') (by have := sum_le_lem_136 aux_sym_2733 K l; omega)
  choose s hs using fun K l => h_step_53245 K l (N + N') (by have := sum_le_lem_136 Nf K l; omega)
  refine ⟨N', fun K => Ideal.Quotient.mk 𝔞 (r K k₀), fun K _ => ?_, fun I hI => ?_⟩
  · refine LinearMap.mem_range.2 ⟨⟨r K k₀, mem_of_mvpoly_lem_25 ?_⟩, rfl⟩
    rw [hr]
    convert card_of_finset_lem_13 (h_step_9865 K k₀) K (N + N' : ℕ) using 1
    simp [AuxNs5437.aux_decl_169, h_step_23765]
    ring
  ·
    have key : L ((∏ i ∈ I, X i ^ N') * P I) = L (∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
        (X j ^ (N + N') * r (I.erase j) k₀) + (C.diff 0).mulVec (s I) k₀) := by
      have h := congrArg (finsetDef_389 I (N + N' : ℕ) * ·) (congrFun (congrFun hcf I) k₀)
      simp only [Pi.add_apply, mul_add] at h
      have h_step_49039 : finsetDef_389 I (N + N' : ℕ) * c' I k₀ = L ((∏ i ∈ I, X i ^ N') * P I) := by
        rw [map_mul, prod_eq_of_finset_lem_9, ← mul_assoc, eq_of_finset_lem_104]
        congr 2
        push_cast
        ring
      have h_step_15960 : finsetDef_389 I (N + N' : ℕ) * finsetCardSumDef_6 b' I k₀ =
          L (∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
            (X j ^ (N + N') * r (I.erase j) k₀)) := by
        have : finsetCardSumDef_6 b' I k₀ = finsetCardSumDef_6 (fun K => b' K k₀) I := by
          simp [finsetCardSumDef_6, Finset.sum_apply]
        rw [this, card_sum_lt_of_finset_lem, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, map_mul, aux_eq_lem_3578, hr]
      have hfI : finsetDef_389 I (N + N' : ℕ) * C.matrixFinsetDef_11 0 f I k₀ =
          L ((C.diff 0).mulVec (s I) k₀) := by
        have : (finsetDef_389 I (N + N' : ℕ) : auxDef_7772 ι B) • f I = L ∘ s I :=
          funext fun l => (hs I l).symm
        rw [matrixFinsetDef_11, ← smul_eq_mul, ← Pi.smul_apply, ← Matrix.mulVec_smul, this,
          ← RingHom.map_mulVec]
      rw [map_add, ← h_step_49039, ← h_step_15960, ← hfI, h]
    have aux_sym_8159 := aux_injective_lem_260 key
    rw [linear_map_ideal_mem_of_mvpoly_lem, ← hPc I hI, ← map_mul, linear_map_ideal_lt_of_mvpoly_lem, aux_sym_8159, map_add, add_eq_left.2]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (hpres _).1 ⟨s I, rfl⟩ k₀

end aux_sym_5167.aux_sym_6953.AuxNs41
