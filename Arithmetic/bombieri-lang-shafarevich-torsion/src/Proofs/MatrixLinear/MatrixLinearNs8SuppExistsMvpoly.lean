module
public import Proofs.MatrixLinear.MatrixLinearNs8Submodule34
public import Proofs.CombinatoricsGraph.MatrixLinearNs8CardLt38
public import Proofs.CombinatoricsGraph.MatrixLinearNs8SuppCoeffExists
public import Proofs.CoreArithmetic.MatrixLinearNs8MatrixEq1046
public import Mathlib.Algebra.DirectSum.Module

public section

noncomputable section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial MatrixLinearNs2248

variable {ι B : Type u} [CommRing B]

private lemma supp_exists_of_mvpoly_poly_lem_18 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mvpolyPolyDef_992 ι B p).coeff.support) : ∃ e ∈ p.support, matrixLinearDef_472 ι e = a := by
  classical
  simpa [mvpolyPolyDef_992] using Finsupp.mapDomain_support ha

private lemma matrix_linear_prop_of_mvpoly_poly_lem_372 (J : Finset ι) (p : MvPolynomial ι B) :
    ConvexMeasureConeNs26 J (mvpolyPolyDef_992 ι B p) := by
  intro a ha i _
  obtain ⟨e, -, rfl⟩ := supp_exists_of_mvpoly_poly_lem_18 ha
  simp [matrixLinearDef_472]

private lemma core_arithmetic_prop_lem_2376 (J : Finset ι) : ConvexMeasureConeNs26 J (0 : matrixLinearDef_856 ι B) := by
  intro a ha
  simp at ha

private lemma core_arithmetic_prop_lem_2128 [Fintype ι] (d : ℤ) :
    IsSuppCoeffSumMemPred d (0 : matrixLinearDef_856 ι B) := by
  intro a ha
  simp at ha

private lemma inj_eq_lem_106 : Function.Injective (matrixLinearDef_472 ι) := by
  intro e e' h
  ext i
  simpa [matrixLinearDef_472] using congrFun h i

private lemma mvpoly_poly_inj_eq_lem_20 : Function.Injective (mvpolyPolyDef_992 ι B) :=
  AddMonoidAlgebra.mapDomain_injective inj_eq_lem_106

private lemma combinatorics_graph_exists_of_supp_coeff_lem [Finite ι] {g : matrixLinearDef_856 ι B} (hg : ConvexMeasureConeNs26 ∅ g) :
    ∃ p, mvpolyPolyDef_992 ι B p = g := by
  refine ⟨AddMonoidAlgebra.comapDomain _ inj_eq_lem_106 g,
    AddMonoidAlgebra.mapDomain_comapDomain ?_ _⟩
  intro a ha
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [matrixLinearDef_472, hg a ha i (Finset.notMem_empty i)]

private lemma submodule_iff_of_mvpoly_poly_lem [Fintype ι] (p : MvPolynomial ι B) (d : ℤ) :
    IsSuppCoeffSumMemPred d (mvpolyPolyDef_992 ι B p) ↔
      p ∈ if 0 ≤ d then homogeneousSubmodule ι B d.toNat else ⊥ := by
  classical
  have hsupp : (mvpolyPolyDef_992 ι B p).coeff.support = p.support.image (matrixLinearDef_472 ι) :=
    Finsupp.mapDomain_support_of_injective inj_eq_lem_106 _
  have hsum (e : ι →₀ ℕ) : ∑ i, matrixLinearDef_472 ι e i = (e.degree : ℤ) := by
    simp [matrixLinearDef_472, Finsupp.degree_eq_sum]
  have IsPolyCoeffNatDegLePred6 (e : ι →₀ ℕ) : e.degree = Finsupp.weight 1 e := by
    rw [Finsupp.degree_eq_weight_one]
    rfl
  simp only [IsSuppCoeffSumMemPred, hsupp, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hsum]
  split_ifs with hd
  · rw [mem_homogeneousSubmodule]
    refine ⟨fun h e he => ?_, fun h e he => ?_⟩
    · have := h e (mem_support_iff.2 he)
      rw [← IsPolyCoeffNatDegLePred6]
      omega
    · have := h (mem_support_iff.1 he)
      rw [← IsPolyCoeffNatDegLePred6] at this
      omega
  · rw [Submodule.mem_bot]
    refine ⟨fun h => ?_, fun h e he => ?_⟩
    · by_contra hp
      obtain ⟨e, he⟩ := support_nonempty.2 hp
      have := h e he
      omega
    · simp [h] at he

private def mvpolyPolyDef_344 (κ : Type*) : (κ → MvPolynomial ι B) →ₗ[B] κ → matrixLinearDef_856 ι B :=
  LinearMap.pi fun l =>
    AddMonoidAlgebra.mapDomainLinearMap B B (matrixLinearDef_472 ι) ∘ₗ LinearMap.proj l

private lemma matrix_linear_eq_of_mvpoly_poly_lem_270 {κ : Type*} (v : κ → MvPolynomial ι B) :
    mvpolyPolyDef_344 κ v = fun l => mvpolyPolyDef_992 ι B (v l) :=
  rfl

private lemma matrix_linear_eq_zero_of_card_lem_2 {κ : Type*} {n : ℕ} {c : Finset ι → κ → matrixLinearDef_856 ι B}
    (hc : CoreArithmeticNs2174 n c) {J : Finset ι} (matrix_eq_zero_lem_168 : J.card ≠ n) : c J = 0 :=
  by_contra fun h => matrix_eq_zero_lem_168 (hc.card_eq J h)

private lemma matrix_linear_eq_zero_of_card_lem [Fintype ι] {κ : Type*} {n : ℕ}
    {c : Finset ι → κ → matrixLinearDef_856 ι B} (hc : CoreArithmeticNs2174 n c) (hn : Fintype.card ι < n) :
    c = 0 :=
  funext fun J => matrix_linear_eq_zero_of_card_lem_2 hc fun h => by
    have := Finset.card_le_univ J
    omega

private def matrixLinearDef_1474 [LinearOrder ι] (M : Type*) [AddCommGroup M] [Module B M] :
    (Finset ι → M) →ₗ[B] Finset ι → M where
  toFun := IsCardSumLtPred
  map_add' c c' := by
    ext J
    simp [IsCardSumLtPred, Finset.sum_add_distrib]
  map_smul' b c := by
    ext J
    simp [IsCardSumLtPred, Finset.smul_sum, smul_comm b]

private lemma card_eq_lem_88 [LinearOrder ι] {M : Type*} [AddCommGroup M] (w : M)
    (J : Finset ι) : IsCardSumLtPred (Pi.single ∅ w) J = if J.card = 1 then w else 0 := by
  split_ifs with h
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    simp [IsCardSumLtPred, Finset.filter_singleton]
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Pi.single_eq_of_ne, smul_zero]
    intro he
    have h₁ := Finset.card_erase_of_mem hj
    have h₂ := Finset.card_pos.2 ⟨j, hj⟩
    rw [he, Finset.card_empty] at h₁
    omega

namespace MatrixLinearNs2248

variable (C : MatrixLinearNs2248 ι B)

private def matrixLinearDef_326 : (Finset ι → Fin (C.rank 1) → matrixLinearDef_856 ι B) →ₗ[B]
    Finset ι → Fin (C.rank 0) → matrixLinearDef_856 ι B :=
  LinearMap.pi fun J =>
    ((Matrix.mulVecLin ((C.diff 0).map (mvpolyPolyDef_992 ι B))).restrictScalars B) ∘ₗ LinearMap.proj J

private lemma matrix_linear_eq_lem_13934 (e : Finset ι → Fin (C.rank 1) → matrixLinearDef_856 ι B) :
    C.matrixLinearDef_326 e = C.matrixLinearDef_1014 0 e :=
  rfl

variable [Fintype ι]

private lemma matrix_linear_iff_lem_406 {j : ℕ} {J : Finset ι} {d : ℤ}
    {v : Fin (C.rank j) → matrixLinearDef_856 ι B} :
    v ∈ C.submoduleDef_34 j J d ↔ ∀ l, ConvexMeasureConeNs26 J (v l) ∧ IsSuppCoeffSumMemPred (d - C.twist j l) (v l) :=
  Iff.rfl

private def submoduleDef_262 (j n : ℕ) (m : ℤ) :
    Submodule B (Finset ι → Fin (C.rank j) → matrixLinearDef_856 ι B) :=
  Submodule.pi Set.univ fun J => if J.card = n then C.submoduleDef_34 j J m else ⊥

variable {C} in
private lemma matrix_linear_iff_lem_986 {j n : ℕ} {m : ℤ}
    {c : Finset ι → Fin (C.rank j) → matrixLinearDef_856 ι B} :
    c ∈ C.submoduleDef_262 j n m ↔ CoreArithmeticNs2174 n c ∧ CoreArithmeticNs2596 (C.mvpolyPolySubmoduleDef j m) c := by
  simp only [submoduleDef_262, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨⟨fun J matrix_eq_zero_lem_168 => ?_, fun J l => ?_⟩, fun J l => ?_⟩ <;> have hc := h J <;>
      split_ifs at hc with hn
    · exact hn
    · exact absurd ((Submodule.mem_bot B).1 hc) matrix_eq_zero_lem_168
    · exact (C.matrix_linear_iff_lem_406.1 hc l).1
    · simpa [(Submodule.mem_bot B).1 hc] using core_arithmetic_prop_lem_2376 J
    · exact (C.matrix_linear_iff_lem_406.1 hc l).2
    · simpa [(Submodule.mem_bot B).1 hc] using core_arithmetic_prop_lem_2128 _
  · rintro ⟨hc, hh⟩ J
    split_ifs with hn
    · exact fun l => ⟨hc.convex_measure_prop_lem_1182 J l, hh J l⟩
    · exact (Submodule.mem_bot B).2 (matrix_linear_eq_zero_of_card_lem_2 hc hn)

private def submoduleDef_116 (n : ℕ) (m : ℤ) : Submodule B (C.submoduleDef_262 0 n m) :=
  ((C.submoduleDef_262 1 n m).map C.matrixLinearDef_326).comap (C.submoduleDef_262 0 n m).subtype

private abbrev CardStruct54 (n : ℕ) (m : ℤ) : Type u :=
  C.submoduleDef_262 0 n m ⧸ C.submoduleDef_116 n m

variable {C} in
private lemma matrix_linear_prop_of_card_lem_16 {m : ℤ} {p : ℕ} (hp : Fintype.card ι < p) :
    Subsingleton (C.CardStruct54 p m) := by
  have : Subsingleton (C.submoduleDef_262 0 p m) := ⟨fun x y => Subtype.ext <| by
    rw [matrix_linear_eq_zero_of_card_lem (matrix_linear_iff_lem_986.1 x.2).1 hp,
      matrix_linear_eq_zero_of_card_lem (matrix_linear_iff_lem_986.1 y.2).1 hp]⟩
  exact (Submodule.mkQ_surjective _).subsingleton

private def mvpolyPolyDef_402 (n : ℕ) (m : ℤ) (J : {J : Finset ι // J.card = n}) :
    C.submoduleDef_262 0 n m →ₗ[B] C.submoduleDef_34 0 J.1 m :=
  ((LinearMap.proj J.1).comp (C.submoduleDef_262 0 n m).subtype).codRestrict _ fun c => by
    have := Submodule.mem_pi.1 c.2 J.1 (Set.mem_univ _)
    split_ifs at this with h
    · exact this
    · exact absurd J.2 h

private def cardDef_54 (n : ℕ) (m : ℤ) :
    C.submoduleDef_262 0 n m →ₗ[B] (J : {J : Finset ι // J.card = n}) → C.MatrixLinearStruct270 J.1 m :=
  LinearMap.pi fun J => (Submodule.mkQ _) ∘ₗ C.mvpolyPolyDef_402 n m J

private lemma submodule_surj_card_mem_lem (n : ℕ) (m : ℤ) : Function.Surjective (C.cardDef_54 n m) := by
  classical
  intro g
  choose r hr using fun J => Submodule.mkQ_surjective _ (g J)
  have hmem : (fun K => if h : K.card = n then (r ⟨K, h⟩ : Fin (C.rank 0) → matrixLinearDef_856 ι B)
      else 0) ∈ C.submoduleDef_262 0 n m := by
    refine Submodule.mem_pi.2 fun K _ => ?_
    dsimp only
    split_ifs with h
    · exact (r ⟨K, h⟩).2
    · exact zero_mem _
  refine ⟨⟨_, hmem⟩, funext fun J => ?_⟩
  rw [← hr J]
  simp only [cardDef_54, LinearMap.pi_apply, LinearMap.comp_apply]
  congr 1
  apply Subtype.ext
  simp only [mvpolyPolyDef_402, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply]
  split_ifs with h
  · rfl
  · exact absurd J.2 h

private lemma matrix_linear_eq_lem_9324 (n : ℕ) (m : ℤ) :
    LinearMap.ker (C.cardDef_54 n m) = C.submoduleDef_116 n m := by
  classical
  ext ⟨c, hc⟩
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have matrix_eq_zero_lem_168 : ∀ J : {J : Finset ι // J.card = n}, ∃ u ∈ C.submoduleDef_34 1 J.1 m,
        ((C.diff 0).map (mvpolyPolyDef_992 ι B)).mulVec u = c J.1 := by
      intro J
      have := congrFun h J
      simp only [cardDef_54, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.mem_map] at this
      exact this
    choose u hu huc using matrix_eq_zero_lem_168
    refine Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨fun K => if h : K.card = n then u ⟨K, h⟩ else 0, ?_, funext fun K => ?_⟩)
    · refine Submodule.mem_pi.2 fun K _ => ?_
      split_ifs with h
      · exact hu _
      · exact zero_mem _
    · rw [matrix_linear_eq_lem_13934, matrixLinearDef_1014]
      split_ifs with h
      · exact huc ⟨K, h⟩
      · simp [matrix_linear_eq_zero_of_card_lem_2 (matrix_linear_iff_lem_986.1 hc).1 h]
  · intro h
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 h)
    funext J
    simp only [cardDef_54, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_map]
    refine ⟨e J.1, ?_, ?_⟩
    · have := Submodule.mem_pi.1 he J.1 (Set.mem_univ _)
      split_ifs at this with h'
      · exact this
      · exact absurd J.2 h'
    · exact congrFun hce J.1

variable {C}

private lemma matrix_linear_prop_lem_60 {m : ℤ}
    (h_step_hyp_63328 : ∀ J : Finset ι, J.Nonempty → Module.Flat B (C.MatrixLinearStruct270 J m)) {p : ℕ}
    (hp : 1 ≤ p) : Module.Flat B (C.CardStruct54 p m) := by
  classical
  have (J : {J : Finset ι // J.card = p}) : Module.Flat B (C.MatrixLinearStruct270 J.1 m) :=
    h_step_hyp_63328 J.1 (Finset.card_pos.1 (by rw [J.2]; omega))
  exact Module.Flat.of_linearEquiv
    (((Submodule.quotEquivOfEq _ _ (C.matrix_linear_eq_lem_9324 p m).symm).trans
      ((C.cardDef_54 p m).quotKerEquivOfSurjective (C.submodule_surj_card_mem_lem p m))).trans
      (DirectSum.linearEquivFunOnFintype B _ _).symm)

variable (C)

variable [LinearOrder ι]

private lemma matrix_linear_mem_lem_596 {j n : ℕ} {m : ℤ} {c : Finset ι → Fin (C.rank j) → matrixLinearDef_856 ι B}
    (hc : c ∈ C.submoduleDef_262 j n m) : IsCardSumLtPred c ∈ C.submoduleDef_262 j (n + 1) m := by
  rw [matrix_linear_iff_lem_986] at hc ⊢
  have h := combinatorics_graph_eq_lem_5138 ι B _ n (C.mvpolyPolySubmoduleDef j m) c
  exact ⟨h.1 hc.1, h.2 hc.2⟩

private def matrixLinearDef_1156 (n : ℕ) (m : ℤ) :
    C.submoduleDef_262 0 n m →ₗ[B] C.submoduleDef_262 0 (n + 1) m :=
  (matrixLinearDef_1474 _).restrict fun _ hc => C.matrix_linear_mem_lem_596 hc

private def matrixLinearDef_66 (n : ℕ) (m : ℤ) : C.CardStruct54 n m →ₗ[B] C.CardStruct54 (n + 1) m :=
  (C.submoduleDef_116 n m).mapQ (C.submoduleDef_116 (n + 1) m) (C.matrixLinearDef_1156 n m) fun x hx => by
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
    refine Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨IsCardSumLtPred e, C.matrix_linear_mem_lem_596 he, ?_⟩)
    rw [matrix_linear_eq_lem_13934, (matrix_eq_lem_1046 ι B C 0).1, ← matrix_linear_eq_lem_13934, hce]
    rfl

variable {C}

private lemma matrix_linear_mem_lem_1756 {m : ℤ} (h₀ : C.IsMatrixLinearExistsPred28 0 0 m)
    {c : Finset ι → Fin (C.rank 0) → matrixLinearDef_856 ι B} (hc : c ∈ C.submoduleDef_262 0 0 m)
    {e : Finset ι → Fin (C.rank 1) → matrixLinearDef_856 ι B} (he : CoreArithmeticNs2174 1 e)
    (hce : IsCardSumLtPred c = C.matrixLinearDef_1014 0 e) : c ∈ (C.submoduleDef_262 1 0 m).map C.matrixLinearDef_326 := by
  rw [matrix_linear_iff_lem_986] at hc
  obtain ⟨b, f, -, -, hf, hfh, h_step_hyp_59474⟩ := h₀ c e hc.1 hc.2 he hce
  refine Submodule.mem_map.2 ⟨f, matrix_linear_iff_lem_986.2 ⟨hf, hfh⟩, funext fun J => ?_⟩
  rcases eq_or_ne J ∅ with rfl | matrix_eq_zero_lem_168
  · rw [h_step_hyp_59474]
    simp [IsCardSumLtPred, matrix_linear_eq_lem_13934]
  · have hJ' : J.card ≠ 0 := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 matrix_eq_zero_lem_168)
    rw [matrix_linear_eq_lem_13934, matrix_linear_eq_zero_of_card_lem_2 hc.1 hJ']
    simp [matrixLinearDef_1014, matrix_linear_eq_zero_of_card_lem_2 hf hJ']

private lemma inj_prop_lem_8 {m : ℤ} (h₀ : C.IsMatrixLinearExistsPred28 0 0 m) :
    Function.Injective (C.matrixLinearDef_66 0 m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, matrixLinearDef_66, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_comap.2
    (matrix_linear_mem_lem_1756 h₀ hc (matrix_linear_iff_lem_986.1 he).1 hce.symm)

private lemma matrix_linear_eq_of_card_lem_16 {m : ℤ} (hex : ∀ n ≤ Fintype.card ι, C.IsMatrixLinearExistsPred28 0 n m)
    (p : ℕ) : LinearMap.range (C.matrixLinearDef_66 p m) = LinearMap.ker (C.matrixLinearDef_66 (p + 1) m) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    simp only [LinearMap.mem_ker, Submodule.mkQ_apply, matrixLinearDef_66, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have h : C.matrixLinearDef_1156 (p + 1) m (C.matrixLinearDef_1156 p m ⟨c, hc⟩) = 0 :=
      Subtype.ext (combinatorics_graph_ne_lem_20 ι _ c)
    rw [h]
    exact zero_mem _
  · intro x hx
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, matrixLinearDef_66, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
    have hc' := matrix_linear_iff_lem_986.1 hc
    by_cases hp : p + 1 ≤ Fintype.card ι
    · obtain ⟨b, f, hb, h_tendsto_hyp_68, hf, hfh, h_step_hyp_59474⟩ :=
        hex (p + 1) hp c e hc'.1 hc'.2 (matrix_linear_iff_lem_986.1 he).1 hce.symm
      refine ⟨Submodule.Quotient.mk ⟨b, matrix_linear_iff_lem_986.2 ⟨hb, h_tendsto_hyp_68⟩⟩, ?_⟩
      rw [matrixLinearDef_66, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine Submodule.mem_comap.2 (Submodule.mem_map.2
        ⟨-f, neg_mem (matrix_linear_iff_lem_986.2 ⟨hf, hfh⟩), ?_⟩)
      change C.matrixLinearDef_326 (-f) = IsCardSumLtPred b - c
      rw [map_neg, matrix_linear_eq_lem_13934, h_step_hyp_59474]
      abel
    · obtain rfl : c = 0 := matrix_linear_eq_zero_of_card_lem hc'.1 (by omega)
      refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact zero_mem _


variable (C) in
private def IsAbsLtPred8 (m : ℤ) : C.abs_exists_lem_108 0 m →ₗ[B] C.submoduleDef_262 0 0 m :=
  (LinearMap.single B (fun _ : Finset ι => Fin (C.rank 0) → matrixLinearDef_856 ι B) ∅ ∘ₗ
    mvpolyPolyDef_344 _ ∘ₗ (C.abs_exists_lem_108 0 m).subtype).codRestrict _ fun v => by
    refine matrix_linear_iff_lem_986.2 ⟨⟨fun J matrix_eq_zero_lem_168 => ?_, fun J l => ?_⟩, fun J l => ?_⟩ <;>
      rcases eq_or_ne J ∅ with rfl | hJ'
    · rfl
    · simp [hJ'] at matrix_eq_zero_lem_168
    · simpa [matrix_linear_eq_of_mvpoly_poly_lem_270] using matrix_linear_prop_of_mvpoly_poly_lem_372 ∅ (v.1 l)
    · simpa [hJ'] using core_arithmetic_prop_lem_2376 J
    · simpa [matrix_linear_eq_of_mvpoly_poly_lem_270, MatrixLinearNs2248.mvpolyPolySubmoduleDef] using
        (submodule_iff_of_mvpoly_poly_lem _ _).2 (Submodule.mem_pi.1 v.2 l (Set.mem_univ _))
    · simpa [hJ'] using core_arithmetic_prop_lem_2128 _

private lemma matrix_linear_eq_lem_8490 {m : ℤ} (v : C.abs_exists_lem_108 0 m) :
    (C.IsAbsLtPred8 m v : Finset ι → Fin (C.rank 0) → matrixLinearDef_856 ι B) =
      Pi.single ∅ fun l => mvpolyPolyDef_992 ι B (v.1 l) :=
  rfl

variable (C) in
private def surjDef_6 (m : ℤ) : C.abs_exists_lem_108 0 m →ₗ[B] C.CardStruct54 0 m :=
  (C.submoduleDef_116 0 m).mkQ ∘ₗ C.IsAbsLtPred8 m

private lemma surj_prop_lem_88 {m : ℤ} :
    Function.Surjective (C.surjDef_6 m) := by
  intro x
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  have hc' := matrix_linear_iff_lem_986.1 hc
  choose p hp using fun l => combinatorics_graph_exists_of_supp_coeff_lem (hc'.1.convex_measure_prop_lem_1182 ∅ l)
  have core_arithmetic_eq_lem_15176 : p ∈ C.abs_exists_lem_108 0 m := Submodule.mem_pi.2 fun l _ =>
    (submodule_iff_of_mvpoly_poly_lem _ _).1 (by rw [hp]; exact hc'.2 ∅ l)
  refine ⟨⟨p, core_arithmetic_eq_lem_15176⟩, ?_⟩
  change (C.submoduleDef_116 0 m).mkQ (C.IsAbsLtPred8 m ⟨p, core_arithmetic_eq_lem_15176⟩) = _
  congr 1
  apply Subtype.ext
  funext J
  rw [matrix_linear_eq_lem_8490]
  rcases eq_or_ne J ∅ with rfl | matrix_eq_zero_lem_168
  · rw [Pi.single_eq_same]
    exact funext hp
  · rw [Pi.single_eq_of_ne matrix_eq_zero_lem_168]
    exact (matrix_linear_eq_zero_of_card_lem_2 hc'.1
      (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 matrix_eq_zero_lem_168))).symm

private lemma matrix_eq_lem_1840 {m : ℤ} (h₀ : C.IsMatrixLinearExistsPred28 0 0 m) :
    LinearMap.ker (C.surjDef_6 m) =
      (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
        (C.abs_exists_lem_108 0 m).subtype := by
  ext v
  rw [LinearMap.mem_ker, surjDef_6, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, submoduleDef_116, Submodule.mem_comap, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.subtype_apply, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨f, hf, hfv⟩ := Submodule.mem_map.1 h
    have hf' := matrix_linear_iff_lem_986.1 hf
    choose u hu using fun l => combinatorics_graph_exists_of_supp_coeff_lem (hf'.1.convex_measure_prop_lem_1182 ∅ l)
    have hfu : f ∅ = fun l => mvpolyPolyDef_992 ι B (u l) := funext fun l => (hu l).symm
    refine ⟨u, funext fun k => mvpoly_poly_inj_eq_lem_20 ?_⟩
    have := congrFun (congrFun hfv ∅) k
    rw [matrix_linear_eq_lem_8490, Pi.single_eq_same, matrix_linear_eq_lem_13934, matrixLinearDef_1014, hfu] at this
    rw [← this]
    simp [RingHom.map_mulVec, Function.comp_def]
  · rintro ⟨u, hu⟩
    refine matrix_linear_mem_lem_1756 h₀ (C.IsAbsLtPred8 m v).2
      (e := fun J => if J.card = 1 then fun l => mvpolyPolyDef_992 ι B (u l) else 0)
      ⟨fun J matrix_eq_zero_lem_168 => ?_, fun J l => ?_⟩ ?_
    · by_contra h
      simp [h] at matrix_eq_zero_lem_168
    · split_ifs
      · exact matrix_linear_prop_of_mvpoly_poly_lem_372 J (u l)
      · exact core_arithmetic_prop_lem_2376 J
    · funext J
      rw [matrix_linear_eq_lem_8490, card_eq_lem_88, matrixLinearDef_1014]
      split_ifs
      · funext k
        rw [← hu]
        simp [RingHom.map_mulVec, Function.comp_def]
      · simp

private def submoduleSurjDef {m : ℤ} (h₀ : C.IsMatrixLinearExistsPred28 0 0 m) : C.IsMatrixLinearIffPred80 m ≃ₗ[B] C.CardStruct54 0 m :=
  (Submodule.quotEquivOfEq _ _ (matrix_eq_lem_1840 h₀).symm).trans
    ((C.surjDef_6 m).quotKerEquivOfSurjective surj_prop_lem_88)

end MatrixLinearNs2248

theorem matrix_linear_eq_lem_7288 : IsMatrixLinearEqPred1410 := by
  intro matrix_linear_exists_of_mvpoly_poly_lem_80 ι B _ _ _ _ C m hex h_step_hyp_63328
  have h₀ := hex 0 (Nat.zero_le _)
  have : Module.Flat B (C.CardStruct54 0 m) :=
    matrix_linear_exists_of_mvpoly_poly_lem_80 B (fun p => C.CardStruct54 p m) (fun p => C.matrixLinearDef_66 p m) (Fintype.card ι)
      (inj_prop_lem_8 h₀) (matrix_linear_eq_of_card_lem_16 hex)
      (fun _ hp => matrix_linear_prop_of_card_lem_16 hp) (fun _ hp => matrix_linear_prop_lem_60 h_step_hyp_63328 hp)
  exact Module.Flat.of_linearEquiv (submoduleSurjDef h₀)

end Arithmetic2.AbelianHeights.MatrixLinearNs8


