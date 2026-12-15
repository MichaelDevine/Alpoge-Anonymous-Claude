import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs862

open IsLocalRing Polynomial


theorem transfer {M : ArtinGaloisNs80} {W W' : ValuationSubring M.K} {c c' : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.artin_galois_iff_of_mvpoly_poly_lem_72) (hc' : c' ∈ M.artin_galois_iff_of_mvpoly_poly_lem_72) (hW : (c.1 : Set M.K) ⊆ W)
    (hW' : (c.1 : Set M.K) ⊆ W') (h_step_hyp_50286 : ∀ b ∈ c.1, W.valuation b < 1 ↔ W'.valuation b < 1)
    (h' : (c'.1 : Set M.K) ⊆ W') (y : M.K) (hy : y ∈ c'.1) :
    y ∈ W ∧ (W.valuation y = 1 ↔ W'.valuation y = 1) := by
  obtain ⟨s, hs, hs1, hsy⟩ := M.atlas.separated W' c hc c' hc' hW' h' y hy
  have h_step_hyp_13802 : W.valuation s = 1 := by
    rcases ((W.valuation_le_one_iff s).2 (hW hs)).lt_or_eq with h | h
    · exact absurd ((h_step_hyp_50286 s hs).1 h) (by rw [hs1]; exact lt_irrefl 1)
    · exact h
  have h_val_hyp_228 : W.valuation (s * y) ≤ 1 := (W.valuation_le_one_iff _).2 (hW hsy)
  rw [map_mul, h_step_hyp_13802, one_mul] at h_val_hyp_228
  have hy' : W'.valuation y ≤ 1 := (W'.valuation_le_one_iff _).2 (h' hy)
  have key := h_step_hyp_50286 (s * y) hsy
  rw [map_mul, map_mul, h_step_hyp_13802, hs1, one_mul, one_mul] at key
  refine ⟨(W.valuation_le_one_iff _).1 h_val_hyp_228, ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · rcases hy'.lt_or_eq with h2 | h2
    · exact absurd (key.2 h2) (by rw [h1]; exact lt_irrefl 1)
    · exact h2
  · rcases h_val_hyp_228.lt_or_eq with h2 | h2
    · exact absurd (key.1 h2) (by rw [h1]; exact lt_irrefl 1)
    · exact h2

theorem schemes_curves_le_lem_342 {M : ArtinGaloisNs80} {Γ : CoreArithmeticNs1128 M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : MatrixLinearStruct96 Γ Q A) {W W' : ValuationSubring M.K} (h_step_hyp_40116 : Dominates W' (A : Set M.K))
    {c : Subalgebra M.O M.K × M.K} (hc : c ∈ M.artin_galois_iff_of_mvpoly_poly_lem_72) (hW : (c.1 : Set M.K) ⊆ W)
    (hW' : (c.1 : Set M.K) ⊆ W') (h_step_hyp_50286 : ∀ b ∈ c.1, W.valuation b < 1 ↔ W'.valuation b < 1) :
    Dominates W (A : Set M.K) := by
  obtain ⟨c', hc', hle, hloc⟩ := hA.artin_galois_eq_lem_7100
  have h' : (c'.1 : Set M.K) ⊆ W' := fun y hy => h_step_hyp_40116.1 (hle hy)
  have hT := transfer hc hc' hW hW' h_step_hyp_50286 h'
  have key : ∀ f ∈ A, W.valuation f ≤ 1 ∧ (W.valuation f = 1 → W'.valuation f = 1) := by
    intro f hf
    obtain ⟨s, hs, hs0, h_mem_hyp_2552, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := hloc f hf
    have h_ne_zero_hyp_1010 : W'.valuation s = 1 :=
      (W'.valuation_eq_one_iff ⟨s, h_step_hyp_40116.1 (hle hs)⟩).1
        (IsUnit.of_mul_eq_one ⟨s⁻¹, h_step_hyp_40116.1 h_mem_hyp_2552⟩ (Subtype.ext (by simp [hs0])))
    have h_val_hyp_288 : W.valuation s = 1 := (hT s hs).2.2 h_ne_zero_hyp_1010
    obtain ⟨h_step_hyp_26620, h_step_hyp_48160⟩ := hT (s * f) polynomial_rings_eq_of_mvpoly_poly_lem_1140
    have hvf : W.valuation (s * f) = W.valuation f := by rw [map_mul, h_val_hyp_288, one_mul]
    have h_step_hyp_52994 : W'.valuation (s * f) = W'.valuation f := by rw [map_mul, h_ne_zero_hyp_1010, one_mul]
    refine ⟨?_, fun h1 => ?_⟩
    · rw [← hvf]; exact (W.valuation_le_one_iff _).2 h_step_hyp_26620
    · rw [← h_step_hyp_52994]; exact h_step_hyp_48160.1 (by rw [hvf]; exact h1)
  exact ⟨fun f hf => (W.valuation_le_one_iff f).1 (key f hf).1,
    fun f hf h1 => h_step_hyp_40116.2 f hf ((key f hf).2 h1)⟩


theorem witt_subspace_mem_of_submodule_lem {M : ArtinGaloisNs80} (B : Subalgebra M.O M.K) (p : Ideal B)
    (hp : p ∈ (Ideal.map (algebraMap M.O B) (maximalIdeal M.O)).minimalPrimes) (z : B)
    (het : (aeval z : M.O[X] →ₐ[M.O] B).toRingHom.Etale)
    (h : M.O[X]) (hh : aeval z h ∈ p) (n : ℕ) : h.coeff n ∈ maximalIdeal M.O := by
  let _ : Algebra M.O[X] B := (aeval z : M.O[X] →ₐ[M.O] B).toRingHom.toAlgebra
  have : Module.Flat M.O[X] B := (RingHom.Etale.iff_flat_and_formallyUnramified.1 het).1
  have : Algebra.HasGoingDown M.O[X] B := Algebra.HasGoingDown.of_flat
  have : (Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O)).IsPrime :=
    Ideal.isPrime_map_C_of_isPrime
  have : p.IsPrime := hp.1.1
  have h_mem_hyp_3354 : ∀ a, algebraMap M.O[X] B (C a) = algebraMap M.O B a := fun a => aeval_C z a
  have hle : Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O) ≤ p.under M.O[X] := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    show algebraMap M.O[X] B (C a) ∈ p
    rw [h_mem_hyp_3354]
    exact hp.1.2 (Ideal.mem_map_of_mem _ ha)
  have heq : Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O) = p.under M.O[X] := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨P, hPp, hP, hlo⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt p (lt_of_le_of_ne hle coeff_ne_zero_of_val_lem)
    have hIP : Ideal.map (algebraMap M.O B) (maximalIdeal M.O) ≤ P := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      have h1 : C a ∈ P.under M.O[X] := by
        rw [← hlo.over]; exact Ideal.mem_map_of_mem _ ha
      show algebraMap M.O B a ∈ P
      rw [← h_mem_hyp_3354]; exact h1
    have hpP : p ≤ P := hp.2 ⟨hP, hIP⟩ hPp
    apply coeff_ne_zero_of_val_lem
    rw [hlo.over, le_antisymm hPp hpP]
  have : h ∈ p.under M.O[X] := hh
  rw [← heq] at this
  exact Ideal.mem_map_C_iff.1 this n

theorem ideal_val_lt_lem {K : Type} [Field K] (A : Subring K) (p : Ideal A) [p.IsPrime] :
    ∃ V' : ValuationSubring K, (∀ y ∈ A, y ∈ V') ∧ ∀ y : A, V'.valuation y.1 < 1 ↔ y ∈ p := by
  obtain ⟨V', hle, hloc⟩ := (LocalSubring.ofPrime A p).exists_le_valuationSubring
  have hB : ∀ y ∈ A, y ∈ V' := fun y hy => hle (LocalSubring.le_ofPrime A p hy)
  refine ⟨V', hB, fun y => ?_⟩
  rw [← not_iff_not]
  have h1 : ¬ V'.valuation y.1 < 1 ↔ IsUnit (⟨y.1, hB _ y.2⟩ : V') := by
    rw [V'.valuation_eq_one_iff]
    exact ⟨fun h => le_antisymm (V'.valuation_le_one _) (not_lt.1 h), fun h => by
      rw [show V'.valuation y.1 = 1 from h]; exact lt_irrefl 1⟩
  rw [h1, ← Ideal.mem_primeCompl_iff,
    ← IsLocalization.AtPrime.isUnit_to_map_iff (LocalSubring.ofPrime A p).toSubring p y]
  constructor
  · intro hu
    exact hloc.map_nonunit _ hu
  · intro hu
    exact hu.map (Subring.inclusion hle)

def statement_type_bridge {R K : Type} [CommRing R] [Field K] [Algebra R K] (B : Subalgebra R K) :
    B.toSubring →+* B := RingHom.id B

theorem val_lt_of_ideal_prime_lem_4 (M : ArtinGaloisNs80) (c : Subalgebra M.O M.K × M.K) (hc : c ∈ M.artin_galois_iff_of_mvpoly_poly_lem_72)
    (p : Ideal c.1) (hp : p ∈ (Ideal.map (algebraMap M.O c.1) (maximalIdeal M.O)).minimalPrimes) :
    ∃ Γ' : CoreArithmeticNs1128 M, (∀ y ∈ c.1, y ∈ Γ'.V) ∧ ∀ y : c.1, Γ'.V.valuation y.1 < 1 → y ∈ p := by
  obtain ⟨_, hz, het⟩ := M.atlas.artin_galois_eq_lem_7100 c hc
  have : p.IsPrime := hp.1.1
  have : (p.comap (statement_type_bridge c.1)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨V', hB, zmodDef_48⟩ := ideal_val_lt_lem c.1.toSubring (p.comap (statement_type_bridge c.1))
  have h_mvpoly_poly_hyp_94 : ∀ y : c.1, V'.valuation y.1 < 1 ↔ y ∈ p := fun y => zmodDef_48 y
  let φ : M.O →+* V' :=
    (algebraMap M.O M.K).codRestrict V' (fun a => hB _ (c.1.algebraMap_mem a))
  have hφ : IsLocalHom φ := ⟨fun a ha => by
    by_contra hna
    have hp' : algebraMap M.O c.1 a ∈ p :=
      hp.1.2 (Ideal.mem_map_of_mem _ ((mem_maximalIdeal a).2 hna))
    have h1 := (h_mvpoly_poly_hyp_94 (algebraMap M.O c.1 a)).2 hp'
    have h2 := (V'.valuation_eq_one_iff (φ a)).1 ha
    exact absurd h2 (ne_of_lt h1)⟩
  let _ : Algebra M.PolynomialRingsStruct14 (ResidueField V') := (ResidueField.map φ).toAlgebra
  let x : V' := ⟨c.2, hB _ hz⟩
  have h_not_hyp_46 : Transcendental M.PolynomialRingsStruct14 (residue V' x) := by
    rintro ⟨q, polynomial_rings_eq_lem_1442, hq⟩
    obtain ⟨h, rfl⟩ := Polynomial.map_surjective (residue M.O) residue_surjective q
    let ι : c.1 →+* V' := (c.1.val.toRingHom).codRestrict V' (fun y => hB _ y.2)
    have e : ((aeval (residue V' x)).toRingHom.comp (mapRingHom (residue M.O)) :
        M.O[X] →+* ResidueField V') =
        (residue V').comp (ι.comp (aeval (⟨c.2, hz⟩ : c.1)).toRingHom) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · show aeval (residue V' x) (Polynomial.map (residue M.O) (C a)) =
          residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) (C a)))
        rw [Polynomial.map_C, aeval_C, aeval_C]
        show ResidueField.map φ (residue M.O a) = _
        rw [ResidueField.map_residue]
        rfl
      · show aeval (residue V' x) (Polynomial.map (residue M.O) Polynomial.X) =
          residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) Polynomial.X))
        rw [Polynomial.map_X, aeval_X, aeval_X]
        rfl
    have h2 : residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) h)) = 0 :=
      (RingHom.congr_fun e h).symm.trans hq
    rw [residue_eq_zero_iff, V'.valuation_lt_one_iff] at h2
    have h3 := witt_subspace_mem_of_submodule_lem c.1 p hp _ het h ((h_mvpoly_poly_hyp_94 (aeval (⟨c.2, hz⟩ : c.1) h)).1 h2)
    apply polynomial_rings_eq_lem_1442
    ext n
    rw [coeff_map, coeff_zero, residue_eq_zero_iff]
    exact h3 n
  let Γ' : CoreArithmeticNs1128 M :=
    { V := V'
      L := ResidueField V'
      ρ := residue V'
      combinatorics_graph_eq_lem_462 := residue_surjective
      base := fun a => hB _ (c.1.algebraMap_mem a)
      const := fun a => (ResidueField.map_residue φ a).symm
      generic := ⟨c, hc, fun y hy => hB y hy, x, rfl, h_not_hyp_46⟩ }
  exact ⟨Γ', hB, fun y hy => (h_mvpoly_poly_hyp_94 y).1 hy⟩

end SchemesCurvesNs862

theorem SchemesCurvesNs862 : IsCoreArithmeticEqPred2328 := by
  intro b M Γ W hW
  obtain ⟨c, hc, h_step_hyp_42952⟩ := M.atlas.cover W hW.1
  let h_step_hyp_9708 : c.1 →+* W := (c.1.val.toRingHom).codRestrict W (fun y => h_step_hyp_42952 y.2)
  let m : Ideal c.1 := (IsLocalRing.maximalIdeal W).comap h_step_hyp_9708
  have hm : ∀ y : c.1, y ∈ m ↔ W.valuation y.1 < 1 := fun y => W.valuation_lt_one_iff (h_step_hyp_9708 y)
  have : m.IsPrime := Ideal.comap_isPrime _ _
  have hIm : Ideal.map (algebraMap M.O c.1) (IsLocalRing.maximalIdeal M.O) ≤ m := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact (hm (algebraMap M.O c.1 a)).2 (hW.2 a ha)
  obtain ⟨p, hp, matrix_linear_eq_lem_7668⟩ := Ideal.exists_minimalPrimes_le hIm
  obtain ⟨Γ', hB', h_mvpoly_poly_hyp_94⟩ := SchemesCurvesNs862.val_lt_of_ideal_prime_lem_4 M c hc p hp
  have hV : Γ.V = Γ'.V := b.val_fld_1742 M Γ Γ'
  have h_prod_eq_hyp_14 : ∀ y ∈ c.1, y ∈ Γ.V := fun y hy => by rw [hV]; exact hB' y hy
  have hVW : ∀ y : c.1, Γ.V.valuation y.1 < 1 → W.valuation y.1 < 1 := fun y hy =>
    (hm y).1 (matrix_linear_eq_lem_7668 (h_mvpoly_poly_hyp_94 y (by rw [← hV]; exact hy)))
  have hunit : ∀ y : c.1, ¬ W.valuation y.1 < 1 → Γ.V.valuation y.1 = 1 := fun y hy =>
    le_antisymm ((Γ.V.valuation_le_one_iff _).2 (h_prod_eq_hyp_14 _ y.2))
      (not_lt.1 (fun h => hy (hVW y h)))
  let m' : Ideal c.1.toSubring := m.comap (SchemesCurvesNs862.statement_type_bridge c.1)
  have : m'.IsPrime := Ideal.comap_isPrime _ _
  let MatrixLinearNs1918 := LocalSubring.ofPrime c.1.toSubring m'
  have h_step_hyp_18992 : ∀ x : MatrixLinearNs1918.toSubring, x.1 ∈ Γ.V := by
    intro x
    obtain ⟨⟨y, s⟩, core_arithmetic_eq_lem_9086⟩ := IsLocalization.surj m'.primeCompl x
    have e : x.1 * (s : c.1.toSubring).1 = y.1 := congrArg Subtype.val core_arithmetic_eq_lem_9086
    have hs : ¬ W.valuation (s : c.1.toSubring).1 < 1 := fun h => s.2 ((hm _).2 h)
    have h_card_supp_le_hyp := hunit ⟨_, (s : c.1.toSubring).2⟩ hs
    have hy := (Γ.V.valuation_le_one_iff _).2 (h_prod_eq_hyp_14 _ y.2)
    rw [← e, map_mul, h_card_supp_le_hyp, mul_one] at hy
    exact (Γ.V.valuation_le_one_iff _).1 hy
  let incl : MatrixLinearNs1918.toSubring →+* Γ.V := (MatrixLinearNs1918.toSubring.subtype).codRestrict Γ.V h_step_hyp_18992
  let ρ' : MatrixLinearNs1918.toSubring →+* Γ.L := Γ.ρ.comp incl
  obtain ⟨Q, h_mem_hyp_1032, h_mem_hyp_2912⟩ := (LocalSubring.range ρ').exists_le_valuationSubring
  have hmem : ∀ x, ρ' x ∈ (LocalSubring.range ρ').toSubring := fun x => by
    rw [LocalSubring.range_toSubring]; exact RingHom.mem_range_self ρ' x
  let j : MatrixLinearNs1918.toSubring →+* (LocalSubring.range ρ').toSubring := ρ'.codRestrict _ hmem
  have hj : Function.Surjective j := by
    rintro ⟨u, hu⟩
    rw [LocalSubring.range_toSubring] at hu
    obtain ⟨x, rfl⟩ := hu
    exact ⟨x, rfl⟩
  have h_step_hyp_38908 : IsLocalHom j := IsLocalHom.of_surjective j hj
  let h_le_hyp_9428 : c.1 → MatrixLinearNs1918.toSubring := fun y => algebraMap c.1.toSubring MatrixLinearNs1918.toSubring ⟨y.1, y.2⟩
  have h_step_hyp_20340 : ∀ y : c.1, IsUnit (h_le_hyp_9428 y) ↔ ¬ W.valuation y.1 < 1 := fun y =>
    (IsLocalization.AtPrime.isUnit_to_map_iff MatrixLinearNs1918.toSubring m' (⟨y.1, y.2⟩ : c.1.toSubring)).trans
      (Ideal.mem_primeCompl_iff.trans (not_congr (hm y)))
  have h_step_hyp_9322 : ∀ y : c.1, Γ.ρ ⟨y.1, h_prod_eq_hyp_14 _ y.2⟩ ∈ Q := fun y => h_mem_hyp_1032 (j (h_le_hyp_9428 y)).2
  have h_step_hyp_37808 : ∀ f : Γ.V, f.1 ∈ c.1 → Γ.ρ f ∈ Q := fun f hf => h_step_hyp_9322 ⟨f.1, hf⟩
  have h_le_hyp_5894 : ∀ y : c.1, Q.valuation (Γ.ρ ⟨y.1, h_prod_eq_hyp_14 _ y.2⟩) = 1 ↔ ¬ W.valuation y.1 < 1 := by
    intro y
    rw [← Q.valuation_eq_one_iff ⟨_, h_step_hyp_9322 y⟩, ← h_step_hyp_20340 y]
    constructor
    · intro hu
      exact h_step_hyp_38908.map_nonunit _ (h_mem_hyp_2912.map_nonunit _ hu)
    · intro hu
      exact (hu.map j).map (Subring.inclusion h_mem_hyp_1032)
  obtain ⟨-, W'', -, h_step_hyp_40918⟩ := b.val_fld_3982 M.K Γ.L Γ.V Γ.ρ Q Γ.combinatorics_graph_eq_lem_462
  have h_le_hyp_1082 : Over M.PolynomialRingsStruct14 Q := by
    intro a
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
    rw [← Γ.const a]
    exact h_step_hyp_37808 _ (c.1.algebraMap_mem a)
  obtain ⟨A, hA⟩ := b.val_fld_2720 M Γ Q h_le_hyp_1082
  have h_step_hyp_57522 : Dominates W'' (A : Set M.K) := by
    refine ⟨fun x hx => (h_step_hyp_40918 ⟨x, hA.le hx⟩).1.2 ?_, fun x hx h1 =>
      hA.unit ⟨x, hA.le hx⟩ hx ((h_step_hyp_40918 _).2.1 h1)⟩
    rw [← SetLike.mem_coe, ← hA.image]
    exact ⟨_, hx, rfl⟩
  have h_subset_hyp_234 : (c.1 : Set M.K) ⊆ W'' := fun y hy => (h_step_hyp_40918 ⟨y, h_prod_eq_hyp_14 y hy⟩).1.2 (h_step_hyp_37808 _ hy)
  have h_step_hyp_50286 : ∀ y ∈ c.1, W.valuation y < 1 ↔ W''.valuation y < 1 := by
    intro y hy
    have h1 := (h_step_hyp_40918 ⟨y, h_prod_eq_hyp_14 y hy⟩).2
    have h2 := h_le_hyp_5894 ⟨y, hy⟩
    have h3 : W''.valuation y ≤ 1 := (W''.valuation_le_one_iff _).2 (h_subset_hyp_234 hy)
    constructor
    · intro h
      rcases h3.lt_or_eq with h4 | h4
      · exact h4
      · exact absurd h (h2.1 (h1.1 h4))
    · intro h
      by_contra h5
      exact (ne_of_lt h) (h1.2 (h2.2 h5))
  exact ⟨Q, A, hA, SchemesCurvesNs862.schemes_curves_le_lem_342 hA h_step_hyp_57522 hc h_step_hyp_42952 h_subset_hyp_234 h_step_hyp_50286⟩

end Arithmetic2.SmoothCurve
