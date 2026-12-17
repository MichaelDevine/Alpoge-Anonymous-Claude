module
public import Proofs.MvPolynomial.MvpolyPolyMatrix13
public import Proofs.IntermediateField.IntermediateFieldMatrixSubfield
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

private def submoduleComplexDef_14 (g M D : ℕ) : Submodule ℂ (aux_sym_765 g) :=
  Submodule.span ℂ {F | F ∈ aux_sym_7552 g M ∧ ∃ e < D, AuxNs6355 e F}

private theorem aux_le_lem_8245 {M A B : ℕ} (h : A ≤ B) : submoduleComplexDef_14 g M A ≤ submoduleComplexDef_14 g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem aux_mem_lem_610 {M D e : ℕ} {F : aux_sym_765 g} (hF : F ∈ aux_sym_7552 g M)
    (hd : AuxNs6355 e F) (he : e < D) : F ∈ submoduleComplexDef_14 g M D :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem aux_eq_lem_6267 (g M : ℕ) : submoduleComplexDef_14 g M 0 = ⊥ := by
  rw [submoduleComplexDef_14, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem aux_eq_lem_15374 (g M D : ℕ) : submoduleComplexDef_14 g M (D + 1) = submoduleComplexDef_14 g M D ⊔ submoduleDef_18 g M D := by
  rw [submoduleComplexDef_14, submoduleComplexDef_14, submoduleDef_18, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one D), hd⟩
    · exact ⟨hF, D, Nat.lt_add_one D, hd⟩

private theorem finrank_complex_le_lem {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (submoduleDef_18 g M d) ∧
      Module.finrank ℂ (submoduleDef_18 g M d) ≤ C * (d + 1) ^ n) (D : ℕ) :
    FiniteDimensional ℂ (submoduleComplexDef_14 g M D) ∧ Module.finrank ℂ (submoduleComplexDef_14 g M D) ≤ D * (C * D ^ n) := by
  induction D with
  | zero =>
    rw [aux_eq_lem_6267]
    exact ⟨inferInstance, by simp⟩
  | succ D ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨h_step_30417, hle'⟩ := hC D
    rw [aux_eq_lem_15374]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : D ^ n ≤ (D + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ D) n
    calc Module.finrank ℂ (submoduleComplexDef_14 g M D) + Module.finrank ℂ (submoduleDef_18 g M D)
        ≤ D * (C * D ^ n) + C * (D + 1) ^ n := add_le_add hle hle'
      _ ≤ D * (C * (D + 1) ^ n) + C * (D + 1) ^ n := by gcongr
      _ = (D + 1) * (C * (D + 1) ^ n) := by ring

private theorem aux_mem_lem_2379 {M A B : ℕ} {F G : aux_sym_765 g} (hF : F ∈ submoduleComplexDef_14 g M A)
    (hG : G ∈ submoduleComplexDef_14 g M B) : F * G ∈ submoduleComplexDef_14 g M (A + B) := by
  have h : submoduleComplexDef_14 g M A * submoduleComplexDef_14 g M B ≤ submoduleComplexDef_14 g M (A + B) := by
    rw [submoduleComplexDef_14, submoduleComplexDef_14, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', aux_sym_7719, hd'⟩, rfl⟩
    exact aux_mem_lem_610 (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem aux_mem_lem_176 (g M : ℕ) : (1 : aux_sym_765 g) ∈ submoduleComplexDef_14 g M 1 :=
  aux_mem_lem_610 (one_mem _) (by simpa using alg_hom_complex_lem_23 (g := g) 1) Nat.zero_lt_one

private theorem aux_mem_lem_2573 {M D : ℕ} {F : aux_sym_765 g} (hF : F ∈ submoduleComplexDef_14 g M D) (a : ℕ) :
    F ^ a ∈ submoduleComplexDef_14 g M (D * a + 1) := by
  induction a with
  | zero => simpa using aux_mem_lem_176 g M
  | succ a ih =>
    rw [pow_succ]
    have h := aux_mem_lem_2379 ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem aux_mem_lem_2617 {M : ℕ} {F : aux_sym_765 g} (hF : F ∈ subalgebraComplexDef_4 g M) :
    ∃ D, F ∈ submoduleComplexDef_14 g M D := by
  rw [subalgebraComplexDef_4] at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨D, G, hG, rfl⟩ := aux_lem_2139 g M F hF
    exact ⟨D, Submodule.sum_mem _ fun d hd => aux_mem_lem_610 (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩
  | algebraMap c =>
    refine ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (aux_mem_lem_176 g M)
  | add F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, add_mem (aux_le_lem_8245 (Nat.le_add_right A B) hA)
      (aux_le_lem_8245 (Nat.le_add_left B A) hB)⟩
  | mul F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, aux_mem_lem_2379 hA hB⟩

private theorem aux_mem_lem_2596 {M : ℕ} (N : AuxNs5899 g M) (i : optionDef_95 g) :
    N.aux_sym_198 i ∈ submoduleComplexDef_14 g M 2 :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (aux_mem_lem_610 (aux_sym_4061 M a) (aux_lem_8698 M a) one_lt_two)

private theorem card_prod_mem_lem {M : ℕ} (N : AuxNs5899 g M) (k : ℕ)
    (f : optionDef_95 g → Fin (k + 1)) :
    ∏ i, N.aux_sym_198 i ^ (f i : ℕ) ∈ submoduleComplexDef_14 g M (Fintype.card (optionDef_95 g) * (2 * k + 1) + 1) := by
  classical
  have key : ∀ s : Finset (optionDef_95 g),
      ∏ i ∈ s, N.aux_sym_198 i ^ (f i : ℕ) ∈ submoduleComplexDef_14 g M (s.card * (2 * k + 1) + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using aux_mem_lem_176 g M
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have aux_sym_5406 : N.aux_sym_198 a ^ (f a : ℕ) ∈ submoduleComplexDef_14 g M (2 * k + 1) :=
        aux_le_lem_8245 (by have := (f a).is_lt; omega) (aux_mem_lem_2573 (aux_mem_lem_2596 N a) (f a))
      have h := aux_mem_lem_2379 aux_sym_5406 ih
      refine aux_le_lem_8245 (le_of_eq ?_) h
      ring
  exact key Finset.univ

private theorem le_of_complex_lem_5 {M C : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (submoduleDef_18 g M d) ∧
      Module.finrank ℂ (submoduleDef_18 g M d) ≤ C * (d + 1) ^ Fintype.card (auxDef_8359 g))
    (N : AuxNs5899 g M) {ι : Type*} [Fintype ι] (y : ι → aux_sym_765 g)
    (hy : ∀ i, y i ∈ subalgebraComplexDef_4 g M)
    (hind : ∀ p : ι → MvPolynomial (optionDef_95 g) ℂ,
      ∑ i, MvPolynomial.aeval N.aux_sym_198 (p i) * y i = 0 → ∀ i, p i = 0) :
    Fintype.card ι ≤ C * (2 * Fintype.card (optionDef_95 g) + 1) ^ Fintype.card (optionDef_95 g) := by
  classical
  choose D hD using fun i => aux_mem_lem_2617 (hy i)
  set k := ∑ i, D i with hk
  set m := Fintype.card (optionDef_95 g) with hm
  set n := Fintype.card (auxDef_8359 g) with hn
  have hmn : m = n + 1 := by simp [hm, hn]
  set L := m * (2 * k + 1) + 1 + k with hL
  let v : (optionDef_95 g → Fin (k + 1)) × ι → aux_sym_765 g := fun p => (∏ i, N.aux_sym_198 i ^ (p.1 i : ℕ)) * y p.2
  have aux_sym_6589 : ∀ p, v p ∈ submoduleComplexDef_14 g M L := fun p =>
    aux_mem_lem_2379 (card_prod_mem_lem N k p.1)
      (aux_le_lem_8245 (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ p.2)) (hD p.2))
  let e : (optionDef_95 g → Fin (k + 1)) → (optionDef_95 g →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    let q : ι → MvPolynomial (optionDef_95 g) ℂ := fun i => ∑ f, MvPolynomial.monomial (e f) (c (f, i))
    have hq : ∑ i, MvPolynomial.aeval N.aux_sym_198 (q i) * y i = 0 := by
      rw [← hc, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Algebra.smul_def,
        mul_assoc]
      simp [e, v]
    have h := congrArg (fun r : MvPolynomial (optionDef_95 g) ℂ => r.coeff (e p.1)) (hind q hq p.2)
    simpa [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he.eq_iff] using h
  obtain ⟨hfin, hle⟩ := finrank_complex_le_lem hC L
  have hw : LinearIndependent ℂ (fun p => (⟨v p, aux_sym_6589 p⟩ : submoduleComplexDef_14 g M L)) :=
    LinearIndependent.of_comp (submoduleComplexDef_14 g M L).subtype hli
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  have h_step_48636 : L ≤ (2 * m + 1) * (k + 1) := by rw [hL]; nlinarith
  have h1 : (k + 1) ^ m * Fintype.card ι ≤ C * L ^ m := by
    calc (k + 1) ^ m * Fintype.card ι ≤ L * (C * L ^ n) := hcard.trans hle
      _ = C * L ^ m := by rw [hmn, pow_succ]; ring
  have h2 : C * L ^ m ≤ C * (2 * m + 1) ^ m * (k + 1) ^ m := by
    rw [mul_assoc, ← mul_pow]
    gcongr
  have hpos : 0 < (k + 1) ^ m := by positivity
  have h3 : (k + 1) ^ m * Fintype.card ι ≤ (k + 1) ^ m * (C * (2 * m + 1) ^ m) := by
    calc (k + 1) ^ m * Fintype.card ι ≤ C * (2 * m + 1) ^ m * (k + 1) ^ m := h1.trans h2
      _ = (k + 1) ^ m * (C * (2 * m + 1) ^ m) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hpos

universe u in
private theorem of_alg_hom_card_lem {P : Type*} {A : Type u} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [IsNoetherianRing P] [CharZero P] [CommRing A] [IsDomain A] [Algebra P A]
    (hinj : Function.Injective (algebraMap P A)) (hint : ∀ a : A, IsIntegral P a) (n : ℕ)
    (h_step_40890 : ∀ (ι : Type u) [Fintype ι] (y : ι → A),
      (∀ p : ι → P, ∑ i, p i • y i = 0 → ∀ i, p i = 0) → Fintype.card ι ≤ n) :
    Module.Finite P A := by
  classical
  have h_step_42221 : Function.Injective (algebraMap A (FractionRing A)) := IsFractionRing.injective A _
  have hPL : Function.Injective (algebraMap P (FractionRing A)) := by
    rw [IsScalarTower.algebraMap_eq P A (FractionRing A)]
    exact h_step_42221.comp hinj
  have : FaithfulSMul P (FractionRing A) := (faithfulSMul_iff_algebraMap_injective _ _).2 hPL
  let _ : Algebra (FractionRing P) (FractionRing A) := FractionRing.liftAlgebra P _
  have : CharZero (FractionRing P) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective P (FractionRing P))
  have hfd : FiniteDimensional (FractionRing P) (FractionRing A) := by
    refine Module.rank_lt_aleph0_iff.1
      ((rank_le (n := n) fun s hs => ?_).trans_lt (Cardinal.natCast_lt_aleph0))
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) s
    choose z hz using hb
    have aux_sym_989 : algebraMap A (FractionRing A) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    have hc := h_step_40890 s (fun x => z x x.2) fun p hp x => ?_
    · simpa using hc
    apply IsFractionRing.injective P (FractionRing P)
    rw [map_zero]
    refine Fintype.linearIndependent_iff.1 hs (fun x => algebraMap P (FractionRing P) (p x)) ?_ x
    have h1 := congrArg (algebraMap A (FractionRing A)) hp
    rw [map_sum, map_zero] at h1
    apply mul_right_injective₀ aux_sym_989
    simp only [mul_zero, Finset.mul_sum]
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Algebra.smul_def (p x), map_mul, hz x x.2, Algebra.smul_def (b : A) (x : FractionRing A),
      ← IsScalarTower.algebraMap_apply P A (FractionRing A),
      IsScalarTower.algebraMap_apply P (FractionRing P) (FractionRing A), Algebra.smul_def]
    ring
  have : Module.Finite P (integralClosure P (FractionRing A)) :=
    IsIntegralClosure.finite P (FractionRing P) (FractionRing A) (integralClosure P (FractionRing A))
  let ψ : A →ₗ[P] integralClosure P (FractionRing A) :=
    { toFun := fun a => ⟨algebraMap A (FractionRing A) a, (hint a).map (IsScalarTower.toAlgHom P A _)⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_smul' := fun r a => Subtype.ext (by
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply P A (FractionRing A)]) }
  have hψ : Function.Injective ψ := fun a b hab => h_step_42221 (congrArg Subtype.val hab)
  have : IsNoetherian P A := isNoetherian_of_ker_bot ψ (LinearMap.ker_eq_bot.2 hψ)
  exact Module.IsNoetherian.finite P A

private theorem complex_of_mvpoly_poly_lem_8 {M C : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (submoduleDef_18 g M d) ∧
      Module.finrank ℂ (submoduleDef_18 g M d) ≤ C * (d + 1) ^ Fintype.card (auxDef_8359 g))
    (N : AuxNs5899 g M)
    (hν : ∀ y ∈ subalgebraComplexDef_4 g M, ∃ ν : Polynomial (MvPolynomial (optionDef_95 g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom y ν = 0) :
    Algebra.FiniteType ℂ (subalgebraComplexDef_4 g M) := by
  classical
  have h_step_39813 : ∀ i, N.aux_sym_198 i ∈ subalgebraComplexDef_4 g M := fun i =>
    Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (aux_sym_4061 M a)) _
  let φ : MvPolynomial (optionDef_95 g) ℂ →ₐ[ℂ] subalgebraComplexDef_4 g M :=
    MvPolynomial.aeval fun i => (⟨N.aux_sym_198 i, h_step_39813 i⟩ : subalgebraComplexDef_4 g M)
  have hcomp : (subalgebraComplexDef_4 g M).val.comp φ = MvPolynomial.aeval N.aux_sym_198 :=
    MvPolynomial.algHom_ext fun i => by simp [φ]
  have h_step_9483 : ∀ p, (φ p : aux_sym_765 g) = MvPolynomial.aeval N.aux_sym_198 p := fun p =>
    congrArg (fun ψ : MvPolynomial (optionDef_95 g) ℂ →ₐ[ℂ] aux_sym_765 g => ψ p) hcomp
  have h_step_53293 : Function.Injective φ := by
    intro p q hpq
    have h := congrArg (fun a : subalgebraComplexDef_4 g M => (a : aux_sym_765 g)) hpq
    simp only [h_step_9483] at h
    exact N.aux_sym_2425 h
  let _ : Algebra (MvPolynomial (optionDef_95 g) ℂ) (subalgebraComplexDef_4 g M) := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (optionDef_95 g) ℂ) (subalgebraComplexDef_4 g M) :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hint : ∀ a : subalgebraComplexDef_4 g M, IsIntegral (MvPolynomial (optionDef_95 g) ℂ) a := by
    intro a
    obtain ⟨ν, h_step_16576, aux_sym_398⟩ := hν a a.2
    refine ⟨ν, h_step_16576, Subtype.ext ?_⟩
    have h1 := Polynomial.hom_eval₂ ν (algebraMap (MvPolynomial (optionDef_95 g) ℂ) (subalgebraComplexDef_4 g M))
      (subalgebraComplexDef_4 g M).val.toRingHom a
    have h_step_3492 : (subalgebraComplexDef_4 g M).val.toRingHom.comp (algebraMap (MvPolynomial (optionDef_95 g) ℂ) (subalgebraComplexDef_4 g M)) =
        (MvPolynomial.aeval N.aux_sym_198).toRingHom :=
      RingHom.ext h_step_9483
    change (subalgebraComplexDef_4 g M).val.toRingHom
      (Polynomial.eval₂ (algebraMap (MvPolynomial (optionDef_95 g) ℂ) (subalgebraComplexDef_4 g M)) a ν) = 0
    rw [h1, h_step_3492]
    exact aux_sym_398
  have : Module.Finite (MvPolynomial (optionDef_95 g) ℂ) (subalgebraComplexDef_4 g M) :=
    of_alg_hom_card_lem h_step_53293 hint _ fun ι _ y hy => by
      refine le_of_complex_lem_5 hC N (fun i => (y i : aux_sym_765 g)) (fun i => (y i).2) fun p hp => hy p ?_
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, MulMemClass.coe_mul]
      exact congrArg (· * (y i : aux_sym_765 g)) (h_step_9483 (p i))
  exact Algebra.FiniteType.trans (S := MvPolynomial (optionDef_95 g) ℂ) inferInstance inferInstance

theorem complex_lem_127 {g M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) :
    Algebra.FiniteType ℂ (subalgebraComplexDef_4 g M) := by
  obtain ⟨N⟩ := aux_nonempty_lem_73 hL
  obtain ⟨C, hC⟩ := finrank_complex_le_lem_3 hL
  refine complex_of_mvpoly_poly_lem_8 hC N fun y hy => ?_
  obtain ⟨ν, δ, h_step_16576, -, aux_sym_398, -⟩ := AuxNs5899.mvpoly_poly_ne_zero_lem_4 hL N y hy
  exact ⟨ν, h_step_16576, aux_sym_398⟩

theorem complex_le_lem_37 (h : auxDef_358) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Algebra.FiniteType ℂ (subalgebraComplexDef_4 g M) := by
  obtain ⟨c, M₀, h_step_7816⟩ := aux_le_lem_2818 h g
  exact ⟨M₀, fun M hM aux_sym_7333 h4 => complex_lem_127 (h_step_7816 M hM aux_sym_7333 h4)⟩

private abbrev subalgebraDef_29 (g M : ℕ) : Subalgebra ℚ (aux_sym_765 g) :=
  Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M))

private theorem aux_lem_18771 {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (auxDef_11426 M) (8 * M ^ 2) := by
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
  rw [auxDef_11426]
  convert h using 3
  push_cast
  ring

private theorem complex_mem_of_intermediate_field_lem {M : ℕ} (hM : 0 < M) (k : IntermediateField.adjoin ℚ {auxDef_11426 M}) :
    (k : ℂ) ∈ Algebra.adjoin ℚ {auxDef_11426 M} := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    ((aux_lem_18771 hM).isIntegral (by positivity)).tower_top.isAlgebraic]
  exact k.2

private theorem alg_hom_complex_mem_of_subalgebra_lem {M : ℕ} {S : Subalgebra ℚ (aux_sym_765 g)}
    (hS : algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M) ∈ S) {k : ℂ} (hk : k ∈ Algebra.adjoin ℚ {auxDef_11426 M}) :
    algebraMap ℂ (aux_sym_765 g) k ∈ S := by
  induction hk using Algebra.adjoin_induction with
  | mem k hk => rwa [Set.mem_singleton_iff.1 hk]
  | algebraMap q =>
    rw [← IsScalarTower.algebraMap_apply]
    exact S.algebraMap_mem q
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

private theorem intermediate_field_submodule_mem_of_complex_lem {M : ℕ} (hM : 0 < M) {T : Set (aux_sym_765 g)} (hT : T ⊆ aux_sym_7552 g M)
    {y : aux_sym_765 g} (hy : y ∈ aux_sym_7552 g M) (hyT : y ∈ Submodule.span ℂ T) :
    y ∈ Submodule.span (IntermediateField.adjoin ℚ {auxDef_11426 M}) T := by
  classical
  set K := IntermediateField.adjoin ℚ {auxDef_11426 M}
  obtain ⟨b, h_step_6004, h_step_26873, hli⟩ := exists_linearIndependent K T
  by_contra hnot
  rw [← h_step_26873] at hnot
  have hyb : y ∉ b := fun h => hnot (Submodule.subset_span h)
  have h_step_21558 : LinearIndepOn K id (insert y b) := (linearIndepOn_id_insert hyb).2 ⟨hli, hnot⟩
  have hmem : ∀ x : (insert y b : Set (aux_sym_765 g)), (x : aux_sym_765 g) ∈ aux_sym_7552 g M := by
    rintro ⟨x, hx | hx⟩
    · exact hx ▸ hy
    · exact hT (h_step_6004 hx)
  have hC : LinearIndepOn ℂ id (insert y b) := aux_lem_17225 hM _ _ hmem h_step_21558
  refine ((linearIndepOn_id_insert hyb).1 hC).2 ((Submodule.span_le.2 fun x hx => ?_) hyT)
  have hx : x ∈ Submodule.span K b := h_step_26873 ▸ Submodule.subset_span hx
  exact Submodule.span_le_restrictScalars K ℂ b hx

private theorem of_finset_sum_lem_14 {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {y : B} {m : ℕ}
    (c : ℕ → B) (hc : ∀ i, c i ∈ integralClosure R B) (hy : y ^ m = ∑ i ∈ Finset.range m, c i * y ^ i) :
    IsIntegral R y := by
  let c' : Fin m → integralClosure R B := fun j => -⟨c j, hc j⟩
  have hyA : IsIntegral (integralClosure R B) y := by
    refine ⟨Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (c' j) * Polynomial.X ^ (j : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c'), ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    rw [hy, Finset.sum_range, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    change c j * y ^ (j : ℕ) + ((-⟨c j, hc j⟩ : integralClosure R B) : B) * y ^ (j : ℕ) = 0
    rw [NegMemClass.coe_neg, neg_mul, add_neg_cancel]
  exact isIntegral_trans y hyA

private theorem mem_of_mvpoly_poly_lem_14 {M : ℕ} (hM : 0 < M) (N : AuxNs5899 g M)
    (hν : ∀ y ∈ subalgebraComplexDef_4 g M, ∃ ν : Polynomial (MvPolynomial (optionDef_95 g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom y ν = 0)
    {y : aux_sym_765 g} (hy : y ∈ aux_sym_7552 g M) : y ∈ integralClosure (subalgebraDef_29 g M) (aux_sym_765 g) := by
  classical
  obtain ⟨ν, h_step_16576, aux_sym_398⟩ := hν y (Algebra.subset_adjoin hy)
  set m := ν.natDegree
  have h_step_30739 : (subalgebraDef_29 g M : Set (aux_sym_765 g)) ⊆ aux_sym_7552 g M :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact aux_sym_4061 M a)
  have aux_sym_4336 : ∀ p : MvPolynomial (optionDef_95 g) ℂ,
      MvPolynomial.aeval N.aux_sym_198 p ∈ Submodule.span ℂ (subalgebraDef_29 g M : Set (aux_sym_765 g)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span (one_mem _))
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      have hf : N.aux_sym_198 i ∈ Submodule.span ℂ (subalgebraDef_29 g M : Set (aux_sym_765 g)) :=
        Submodule.sum_mem _ fun a _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Algebra.subset_adjoin ⟨a, rfl⟩))
      have h := Submodule.mul_mem_mul hp hf
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_mem ha hb
  let T : Set (aux_sym_765 g) := {z | ∃ r ∈ subalgebraDef_29 g M, ∃ i < m, z = r * y ^ i}
  have hT : T ⊆ aux_sym_7552 g M := by
    rintro _ ⟨r, hr, i, -, rfl⟩
    exact mul_mem (h_step_30739 hr) (pow_mem hy i)
  have h_step_41845 : ∀ z ∈ Submodule.span ℂ (subalgebraDef_29 g M : Set (aux_sym_765 g)), ∀ i < m,
      z * y ^ i ∈ Submodule.span ℂ T := by
    intro z hz i hi
    induction hz using Submodule.span_induction with
    | mem r hr => exact Submodule.subset_span ⟨r, hr, i, hi, rfl⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  have hyT : y ^ m ∈ Submodule.span ℂ T := by
    rw [h_step_16576.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at aux_sym_398
    rw [eq_neg_of_add_eq_zero_left aux_sym_398]
    refine neg_mem (Submodule.sum_mem _ fun i hi => ?_)
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact h_step_41845 _ (aux_sym_4336 _) i (Finset.mem_range.1 hi)
  have h_step_15471 := intermediate_field_submodule_mem_of_complex_lem hM hT (pow_mem hy m) hyT
  have hRA : ∀ r ∈ subalgebraDef_29 g M, r ∈ integralClosure (subalgebraDef_29 g M) (aux_sym_765 g) :=
    fun r hr => isIntegral_algebraMap (x := (⟨r, hr⟩ : subalgebraDef_29 g M))
  have h_step_30234 : algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M) ∈ integralClosure (subalgebraDef_29 g M) (aux_sym_765 g) := by
    have h := ((aux_lem_18771 hM).isIntegral (by positivity)).map
      (algebraMap ℂ (aux_sym_765 g)).toIntAlgHom
    exact h.tower_top
  have hsum : ∀ z ∈ Submodule.span (IntermediateField.adjoin ℚ {auxDef_11426 M}) T,
      ∃ c : ℕ → aux_sym_765 g, (∀ i, c i ∈ integralClosure (subalgebraDef_29 g M) (aux_sym_765 g)) ∧
        z = ∑ i ∈ Finset.range m, c i * y ^ i := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, hr, i, hi, rfl⟩ := hz
      refine ⟨fun j => if j = i then r else 0, fun j => ?_, ?_⟩
      · show (if j = i then r else 0) ∈ integralClosure (subalgebraDef_29 g M) (aux_sym_765 g)
        split_ifs
        · exact hRA r hr
        · exact zero_mem _
      · simp [Finset.mem_range.2 hi]
    | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, hc, rfl⟩ := ha
      obtain ⟨c', hc', rfl⟩ := hb
      exact ⟨c + c', fun i => add_mem (hc i) (hc' i), by simp [add_mul, Finset.sum_add_distrib]⟩
    | smul k a _ ha =>
      obtain ⟨c, hc, rfl⟩ := ha
      have hk : algebraMap ℂ (aux_sym_765 g) (k : ℂ) ∈ integralClosure (subalgebraDef_29 g M) (aux_sym_765 g) :=
        alg_hom_complex_mem_of_subalgebra_lem (S := (integralClosure (subalgebraDef_29 g M) (aux_sym_765 g)).restrictScalars ℚ) h_step_30234
          (complex_mem_of_intermediate_field_lem hM k)
      refine ⟨fun i => algebraMap ℂ (aux_sym_765 g) (k : ℂ) * c i, fun i => mul_mem hk (hc i), ?_⟩
      change algebraMap ℂ (aux_sym_765 g) (k : ℂ) * _ = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  obtain ⟨c, hc, h_step_52055⟩ := hsum _ h_step_15471
  exact of_finset_sum_lem_14 c hc h_step_52055

private theorem finset_le_of_complex_lem {M : ℕ} (hM : 0 < M) (hfin : Algebra.FiniteType ℂ (subalgebraComplexDef_4 g M)) :
    ∃ G : Finset (aux_sym_765 g), (G : Set (aux_sym_765 g)) ⊆ aux_sym_7552 g M ∧
      aux_sym_7552 g M ≤ Algebra.adjoin ℚ (G : Set (aux_sym_765 g)) := by
  classical
  obtain ⟨t, ht⟩ := hfin.out
  have h_step_26873 : ∀ a : subalgebraComplexDef_4 g M, ∃ T : Finset (aux_sym_765 g), (T : Set (aux_sym_765 g)) ⊆ aux_sym_7552 g M ∧
      (a : aux_sym_765 g) ∈ Submodule.span ℂ (T : Set (aux_sym_765 g)) := by
    intro a
    have ha : (a : aux_sym_765 g) ∈ Algebra.adjoin ℂ (aux_sym_7552 g M : Set (aux_sym_765 g)) := a.2
    have aux_sym_446 : Submonoid.closure (aux_sym_7552 g M : Set (aux_sym_765 g)) = (aux_sym_7552 g M).toSubmonoid :=
      Submonoid.closure_eq (aux_sym_7552 g M).toSubmonoid
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, aux_sym_446] at ha
    exact Submodule.mem_span_finite_of_mem_span ha
  choose T hT h_step_31216 using h_step_26873
  set S := t.biUnion T
  have hS : (S : Set (aux_sym_765 g)) ⊆ aux_sym_7552 g M := by
    intro x hx
    obtain ⟨a, -, hxa⟩ := Finset.mem_biUnion.1 hx
    exact hT a hxa
  have hCS : subalgebraComplexDef_4 g M ≤ Algebra.adjoin ℂ (S : Set (aux_sym_765 g)) := by
    intro y hy
    have hy' : (⟨y, hy⟩ : subalgebraComplexDef_4 g M) ∈ Algebra.adjoin ℂ (t : Set (subalgebraComplexDef_4 g M)) :=
      ht ▸ Algebra.mem_top
    have aux_sym_5060 : y ∈ (Algebra.adjoin ℂ (t : Set (subalgebraComplexDef_4 g M))).map (subalgebraComplexDef_4 g M).val :=
      Subalgebra.mem_map.2 ⟨_, hy', rfl⟩
    rw [AlgHom.map_adjoin] at aux_sym_5060
    refine Algebra.adjoin_le ?_ aux_sym_5060
    rintro _ ⟨a, ha, rfl⟩
    exact (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin ℂ (S : Set (aux_sym_765 g))))).2
      (fun x hx => Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨a, ha, hx⟩)) (h_step_31216 a)
  set ζ := algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M)
  refine ⟨insert ζ S, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset (alg_hom_complex_mem_lem_3 M) hS
  have h_step_4947 : Submonoid.closure (S : Set (aux_sym_765 g)) ≤
      (Algebra.adjoin ℚ ((insert ζ S : Finset (aux_sym_765 g)) : Set (aux_sym_765 g))).toSubmonoid :=
    Submonoid.closure_le.2 fun x hx => Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
  have hζ : ζ ∈ Algebra.adjoin ℚ ((insert ζ S : Finset (aux_sym_765 g)) : Set (aux_sym_765 g)) :=
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_self ζ S))
  intro y hy
  have h_step_32025 : y ∈ Algebra.adjoin ℂ (S : Set (aux_sym_765 g)) := hCS (Algebra.subset_adjoin hy)
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at h_step_32025
  obtain ⟨U, h_step_25699, hyU⟩ := Submodule.mem_span_finite_of_mem_span h_step_32025
  have h_step_23503 : (U : Set (aux_sym_765 g)) ⊆ aux_sym_7552 g M := fun x hx =>
    (Submonoid.closure_le.2 hS : Submonoid.closure (S : Set (aux_sym_765 g)) ≤ (aux_sym_7552 g M).toSubmonoid) (h_step_25699 hx)
  have h_step_15471 := intermediate_field_submodule_mem_of_complex_lem hM h_step_23503 hy hyU
  clear hy h_step_32025 hyU
  induction h_step_15471 using Submodule.span_induction with
  | mem x hx => exact h_step_4947 (h_step_25699 hx)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul k x _ hx =>
    change algebraMap ℂ (aux_sym_765 g) (k : ℂ) * x ∈ _
    exact mul_mem (alg_hom_complex_mem_of_subalgebra_lem hζ (complex_mem_of_intermediate_field_lem hM k)) hx

theorem aux_lem_4097 {g M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) : submoduleFinsetDef_6 g M := by
  classical
  have aux_sym_7333 : 0 < M := hL.aux_sym_233
  obtain ⟨N⟩ := aux_nonempty_lem_73 hL
  have hν : ∀ y ∈ subalgebraComplexDef_4 g M, ∃ ν : Polynomial (MvPolynomial (optionDef_95 g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom y ν = 0 := fun y hy => by
    obtain ⟨ν, δ, h_step_16576, -, aux_sym_398, -⟩ := AuxNs5899.mvpoly_poly_ne_zero_lem_4 hL N y hy
    exact ⟨ν, h_step_16576, aux_sym_398⟩
  obtain ⟨G, h_step_54421, h_step_50127⟩ := finset_le_of_complex_lem aux_sym_7333 (complex_lem_127 hL)
  obtain ⟨s, hs⟩ := fg_adjoin_of_finite (R := subalgebraDef_29 g M) G.finite_toSet
    fun x hx => mem_of_mvpoly_poly_lem_14 aux_sym_7333 N hν (h_step_54421 hx)
  refine ⟨s, ?_⟩
  rw [hs, Subalgebra.coe_toSubmodule]
  ext y
  constructor
  · intro hy
    have hsub : (G : Set (aux_sym_765 g)) ⊆
        ((Algebra.adjoin (subalgebraDef_29 g M) (G : Set (aux_sym_765 g))).restrictScalars ℚ : Set (aux_sym_765 g)) :=
      Algebra.subset_adjoin
    exact Algebra.adjoin_le hsub (h_step_50127 hy)
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact h_step_54421 hx
    | algebraMap r =>
      exact Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact aux_sym_4061 M a) r.2
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb

theorem aux_le_lem_9870 (h : auxDef_358) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    submoduleFinsetDef_6 g M := by
  obtain ⟨c, M₀, h_step_7816⟩ := aux_le_lem_2818 h g
  exact ⟨M₀, fun M hM aux_sym_7333 h4 => aux_lem_4097 (h_step_7816 M hM aux_sym_7333 h4)⟩

end aux_sym_5167.aux_sym_6953
