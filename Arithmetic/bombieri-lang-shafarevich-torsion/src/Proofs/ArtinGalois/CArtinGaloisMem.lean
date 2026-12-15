import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756
import Proofs.ArtinGalois.CWittSubspaceStruct140
import Proofs.PolynomialRings.PolynomialRingsNs366PolyPoly2
import Proofs.PolynomialRings.PolynomialRingsNs576PolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs3310ArtinGalois1528
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180
import Proofs.ArtinGalois.MatrixLinearNs1854ArtinGaloisNe
import Proofs.ArtinGalois.ArtinGaloisNs894ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs618ArtinGaloisIff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714.C

open PolynomialRingsNs360 TensorLiouvilleNs66 MatrixLinearNs610 MvPolynomial
open PolynomialRingsNs1492 (mvpolyPolyIdealDef_142)

noncomputable section

theorem artin_galois_mem_lem_1280 (S : Finset ℂ) : ∃ linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ, Countable linear_recurrence_eq_lem_476 ∧
    (∀ z : ℂ, IsAlgebraic linear_recurrence_eq_lem_476 z → z ∈ linear_recurrence_eq_lem_476) ∧ ∀ c ∈ S, c ∈ linear_recurrence_eq_lem_476 := by
  let K1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (S : Set ℂ)
  have hK1 : Countable K1 := by
    have e : (K1 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) : Set ℂ) := by
      show ((K1.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ))
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union S.countable_toSet)
    have h3 : ((K1 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  let E : IntermediateField K1 ℂ := algebraicClosure K1 ℂ
  refine ⟨E.restrictScalars ℚ, ?_, ?_, ?_⟩
  · have h1 : {z : ℂ | IsAlgebraic K1 z}.Countable := Algebraic.countable K1 ℂ
    have h2 : ((E.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
      h1.mono fun z hz => mem_algebraicClosure_iff.mp hz
    exact h2.to_subtype
  · intro z hz
    have h1 : IsAlgebraic E z := hz
    have h2 : z ∈ algebraicClosure E ℂ := mem_algebraicClosure_iff.mpr h1
    rw [algebraicClosure.algebraicClosure_eq_bot] at h2
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp h2
    rw [← hw]
    exact w.2
  · intro c hc
    have h1 : c ∈ K1 := IntermediateField.subset_adjoin ℚ (S : Set ℂ) hc
    show c ∈ E
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := K1) (A := ℂ) ⟨c, h1⟩

theorem artin_galois_le_lem_1376 {linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ} (h : ∀ z : ℂ, IsAlgebraic linear_recurrence_eq_lem_476 z → z ∈ linear_recurrence_eq_lem_476) :
    algebraicClosure ℚ ℂ ≤ linear_recurrence_eq_lem_476 := by
  intro z hz
  exact h z ((mem_algebraicClosure_iff.mp hz).tower_top _)

theorem mvpoly_poly_ideal_le_lem_38 {n δ : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : IsMvpolyPolyAbsExistsPred30 Set.univ δ p) :
    ∃ bs : Finset (MvPolynomial (Fin n) ℂ), (∀ b ∈ bs, b ∈ p ∧ b.totalDegree ≤ δ) ∧
      p ≤ (Ideal.span (bs : Set (MvPolynomial (Fin n) ℂ))).radical := by
  classical
  set A : Set (MvPolynomial (Fin n) ℂ) :=
    {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} with hA
  have hfg : (Submodule.span (MvPolynomial (Fin n) ℂ) A).FG := IsNoetherian.noetherian _
  obtain ⟨bs, h_step_hyp_2234, h_mem_hyp_2074⟩ := (Submodule.fg_span_iff_fg_span_finset_subset A).mp hfg
  refine ⟨bs, fun b hb => ⟨(h_step_hyp_2234 hb).1, (h_step_hyp_2234 hb).2.1⟩, ?_⟩
  refine le_trans (le_of_eq h) ?_
  show (Ideal.span A).radical ≤ _
  rw [Ideal.span, h_mem_hyp_2074]

theorem mvpoly_poly_mem_lem_32 {n : ℕ} {linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ} {g : MvPolynomial (Fin n) ℂ}
    (h : ∀ c ∈ g.coeffs, c ∈ linear_recurrence_eq_lem_476) : g ∈ Set.range (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ)) := by
  rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
  intro c hc
  exact ⟨⟨c, h c hc⟩, rfl⟩

theorem mvpoly_poly_tot_deg_eq_lem_34 {n : ℕ} {linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) linear_recurrence_eq_lem_476) :
    (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ) G).totalDegree = G.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective G (RingHom.injective (algebraMap linear_recurrence_eq_lem_476 ℂ))]

theorem mvpoly_poly_eq_lem_1976 {n : ℕ} {linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) linear_recurrence_eq_lem_476) :
    (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ) G).vars = G.vars :=
  MvPolynomial.vars_map_of_injective (p := G) (RingHom.injective (algebraMap linear_recurrence_eq_lem_476 ℂ))

theorem card_le_lem_1010 {n : ℕ} {linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ} {ξ : Fin n → ℂ} {S : Finset (Fin n)}
    (h : AlgebraicIndependent linear_recurrence_eq_lem_476 (fun i : S => ξ i)) : S.card ≤ mvpolyPolyIdealDef_142 linear_recurrence_eq_lem_476 ξ := by
  have h1 : ((S.card : ℕ) : ℕ∞) ≤ TensorLiouvilleNs66.artinGaloisDef_56 linear_recurrence_eq_lem_476 (Set.range ξ) := by
    unfold TensorLiouvilleNs66.artinGaloisDef_56
    calc ((S.card : ℕ) : ℕ∞) = ENat.card S := by simp
      _ ≤ (Set.range (fun i : S => ξ i)).encard := h.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid linear_recurrence_eq_lem_476 ℂ).eRk (Set.range ξ) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun i : S => ξ i), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact h.to_subtype_range
  rw [← PolynomialRingsNs1492.MatrixLinearNs1854.artin_galois_eq_lem_4738] at h1
  exact_mod_cast h1

theorem artin_galois_le_lem_2018 {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ] (φ : K1 →+* K2)
    (hφ : ∀ c, algebraMap K2 ℂ (φ c) = algebraMap K1 ℂ c) {z : ℂ} (h : IsAlgebraic K1 z) :
    IsAlgebraic K2 z := by
  obtain ⟨p, hp0, hpz⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have e : (algebraMap K2 ℂ).comp φ = algebraMap K1 ℂ := RingHom.ext hφ
  rw [e, ← Polynomial.aeval_def]
  exact hpz

theorem artin_galois_prop_lem_714 {linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ} {A B : Set ℂ} {a : ℂ}
    (ha : IsAlgebraic (IntermediateField.adjoin linear_recurrence_eq_lem_476 A) a) (hA : ∀ b ∈ A, IsAlgebraic (IntermediateField.adjoin linear_recurrence_eq_lem_476 B) b) :
    IsAlgebraic (IntermediateField.adjoin linear_recurrence_eq_lem_476 B) a := by
  rw [← TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_iff_lem_24] at ha ⊢
  have h1 : A ⊆ (AlgebraicIndependent.matroid linear_recurrence_eq_lem_476 ℂ).closure B := fun b hb =>
    (TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_iff_lem_24 B b).2 (hA b hb)
  exact (AlgebraicIndependent.matroid linear_recurrence_eq_lem_476 ℂ).closure_subset_closure_of_subset_closure h1 ha

theorem artin_galois_prop_lem_1166 {n : ℕ} {linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ} {x : Fin n → ℂ} (h : mvpolyPolyIdealDef_142 linear_recurrence_eq_lem_476 x = 0) (i : Fin n) :
    IsAlgebraic linear_recurrence_eq_lem_476 (x i) := by
  by_contra hi
  have h1 : AlgebraicIndependent linear_recurrence_eq_lem_476 (fun j : ({i} : Finset (Fin n)) => x j) := by
    have : Subsingleton ({i} : Finset (Fin n)) := ⟨fun a b => Subtype.ext
      ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
    exact (algebraicIndependent_singleton_iff ⟨i, Finset.mem_singleton_self i⟩).mpr
      (show Transcendental linear_recurrence_eq_lem_476 (x i) from hi)
  have h2 := card_le_lem_1010 h1
  simp [h] at h2

theorem artin_galois_prop_lem_1556 {n : ℕ} {linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ linear_recurrence_eq_lem_476) {x : Fin n → ℂ}
    {T1 : Finset (Fin n)} {a i : Fin n} (ha : a ∈ T1) {N : ℕ} (h : IsPolynomialRingsExistsPred266 N (x a) (x i)) :
    IsAlgebraic (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x '' (T1 : Set (Fin n)))) (x i) := by
  have h1 := TensorLiouvilleNs66.Z.PolynomialRingsNs576.abs_eq_lem_1466 N (x a) (x i) h
  have hsub : ((IntermediateField.adjoin AlgebraicNumbers {x a}).toSubfield : Set ℂ) ⊆
      (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x '' (T1 : Set (Fin n)))).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_mono
    apply Set.union_subset_union
    · rintro _ ⟨c, rfl⟩
      exact ⟨⟨c, hQb c.2⟩, rfl⟩
    · rintro _ rfl
      exact ⟨a, ha, rfl⟩
  let φ : IntermediateField.adjoin AlgebraicNumbers {x a} →+* IntermediateField.adjoin linear_recurrence_eq_lem_476 (x '' (T1 : Set (Fin n))) :=
    { toFun := fun c => ⟨c, hsub c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact artin_galois_le_lem_2018 φ (fun _ => rfl) h1

theorem card_subset_lem {n : ℕ} (linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (T1 : Finset (Fin n))
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x '' (T1 : Set (Fin n)))) (x i)) :
    ∃ I : Finset (Fin n), I ⊆ T1 ∧ AlgebraicIndependent linear_recurrence_eq_lem_476 (fun i : I => x i) ∧
      (∀ i, IsAlgebraic (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x '' (I : Set (Fin n)))) (x i)) ∧ I.card = mvpolyPolyIdealDef_142 linear_recurrence_eq_lem_476 x := by
  classical
  obtain ⟨I', h_step_hyp_18304, h_step_hyp_27530, h_step_hyp_7576⟩ := PolynomialRingsNs1492.MatrixLinearNs1854.card_eq_lem_508 linear_recurrence_eq_lem_476 ℂ T1 (fun t : T1 => x t)
  let I : Finset (Fin n) := I'.map (Function.Embedding.subtype _)
  have h_step_hyp_36990 : x '' (I : Set (Fin n)) = Set.range (fun t : I' => x t) := by
    ext z
    simp only [I, Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨⟨t, ht⟩, rfl⟩
      exact ⟨t, ⟨t, ht, rfl⟩, rfl⟩
  have h_step_hyp_28002 : x '' (T1 : Set (Fin n)) = Set.range (fun t : T1 => x t) := by
    ext z
    simp
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at hi
    obtain ⟨t, _, rfl⟩ := hi
    exact t.2
  · have hf : ∀ i : I, ∃ t : I', (t : T1).1 = i.1 := fun i => by
      have h2 := i.2
      simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at h2
      obtain ⟨t, ht, he⟩ := h2
      exact ⟨⟨t, ht⟩, he⟩
    choose f hf using hf
    have hfinj : Function.Injective f := fun i j hij =>
      Subtype.ext ((hf i).symm.trans ((congrArg (fun t : I' => (t : T1).1) hij).trans (hf j)))
    have h3 := h_step_hyp_27530.comp f hfinj
    have e : (fun i : I => x i) = (fun t : I' => x t) ∘ f := by
      funext i
      simp only [Function.comp]
      rw [hf i]
    rw [e]
    exact h3
  · intro i
    rw [h_step_hyp_36990]
    refine artin_galois_prop_lem_714 (h i) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact h_step_hyp_7576 ⟨t, ht⟩
  · have hcard : I.card = I'.card := Finset.card_map _
    rw [hcard, h_step_hyp_18304]
    apply le_antisymm
    · exact AbelianHeightsNs494.ArtinGaloisNs894.artin_galois_le_lem_2846 _ _ fun t => (isAlgebraic_algebraMap (R := IntermediateField.adjoin linear_recurrence_eq_lem_476 (Set.range x))
        (A := ℂ) ⟨x t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩)
    · exact AbelianHeightsNs494.ArtinGaloisNs894.artin_galois_le_lem_2846 _ _ fun i => by rw [← h_step_hyp_28002]; exact h i

theorem disjoint_exists_lem_20 {n : ℕ} (ξ : Fin n → ℂ) (J : Finset (Fin n)) :
    ∃ S : Finset (Fin n), Disjoint S J ∧ (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ IsPolynomialRingsExistsPred266 N (ξ i) (ξ a)) ∧
      ∀ i, i ∉ J → i ∉ S → ∃ s ∈ S, ∃ N, IsPolynomialRingsExistsPred266 N (ξ s) (ξ i) := by
  classical
  let U : Finset (Finset (Fin n)) := (Finset.univ.filter (fun i => i ∉ J)).powerset.filter
    (fun S => ∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ IsPolynomialRingsExistsPred266 N (ξ i) (ξ a))
  have h_le_hyp_6554 : (∅ : Finset (Fin n)) ∈ U := by simp [U]
  obtain ⟨S, hSU, h_step_hyp_44422⟩ := Finset.exists_max_image U Finset.card ⟨∅, h_le_hyp_6554⟩
  simp only [U, Finset.mem_filter, Finset.mem_powerset] at hSU
  obtain ⟨h_disjoint_hyp_10, h_step_hyp_60736⟩ := hSU
  refine ⟨S, ?_, h_step_hyp_60736, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hi h_step_hyp_1844
    have := h_disjoint_hyp_10 hi
    simp at this
    exact this h_step_hyp_1844
  · intro i h_step_hyp_1844 hiS
    by_contra hno
    push Not at hno
    have hmem : insert i S ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset (by simpa using h_step_hyp_1844) h_disjoint_hyp_10, ?_⟩
      intro u hu v core_arithmetic_eq_lem_15176 huv N hN
      rw [Finset.mem_insert] at hu core_arithmetic_eq_lem_15176
      rcases hu with rfl | hu <;> rcases core_arithmetic_eq_lem_15176 with rfl | core_arithmetic_eq_lem_15176
      · exact huv rfl
      · exact hno v core_arithmetic_eq_lem_15176 N (PolynomialRingsNs360.J.matrix_linear_eq_lem_10672 N _ _ hN)
      · exact hno u hu N hN
      · exact h_step_hyp_60736 u hu v core_arithmetic_eq_lem_15176 huv N hN
    have := h_step_hyp_44422 _ hmem
    rw [Finset.card_insert_of_notMem hiS] at this
    omega

theorem mvpoly_poly_ideal_mem_lem_12 {n : ℕ} (linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ) (ξ : Fin n → ℂ) :
    ξ ∈ mvpolyPolyDef_1024 (Ideal.map (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) linear_recurrence_eq_lem_476 →ₐ[linear_recurrence_eq_lem_476] ℂ))) := by
  have h : Ideal.map (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) linear_recurrence_eq_lem_476 →ₐ[linear_recurrence_eq_lem_476] ℂ)) ≤
      RingHom.ker (aeval ξ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact RingHom.mem_ker.mp hF
  intro F hF
  exact RingHom.mem_ker.mp (h hF)

theorem artin_galois_eq_lem_7174 (hB : WittSubspaceStruct140) (val_fld_454 : IsDisjointCardExistsPred) (h_step_hyp_54832 : IsMvpolyPolyIffPred12) : IsMvpolyPolyIdealExistsPred54 := by
  intro n δ p q hδ h_eq_hyp_4572 h_step_hyp_51478
  classical
  obtain ⟨hq, hpq, artin_galois_exists_of_submodule_matrix_lem⟩ := h_step_hyp_51478
  obtain ⟨subsetLogPrice, hgs⟩ : q.FG := IsNoetherian.noetherian q
  obtain ⟨bs, hbs, h_step_hyp_13716⟩ := mvpoly_poly_ideal_le_lem_38 h_eq_hyp_4572
  let IsAbelianHeightsLePred24 : Fin n → ℂ := fun i => if h : ∃ c : ℂ, ∀ y ∈ mvpolyPolyDef_1024 q, y i = c then h.choose else 0
  have hcst : ∀ i, (∃ c : ℂ, ∀ y ∈ mvpolyPolyDef_1024 q, y i = c) → ∀ y ∈ mvpolyPolyDef_1024 q, y i = IsAbelianHeightsLePred24 i := by
    intro i h y hy
    simp only [IsAbelianHeightsLePred24, dif_pos h]
    exact h.choose_spec y hy
  obtain ⟨linear_recurrence_eq_lem_476, h_step_hyp_25596, h_step_hyp_38660, h_step_hyp_13278⟩ := artin_galois_mem_lem_1280
    (subsetLogPrice.biUnion (fun g => g.coeffs) ∪ bs.biUnion (fun g => g.coeffs) ∪ Finset.univ.image IsAbelianHeightsLePred24)
  have hQb : algebraicClosure ℚ ℂ ≤ linear_recurrence_eq_lem_476 := artin_galois_le_lem_1376 h_step_hyp_38660
  have h_mem_hyp_4068 : ∀ g ∈ subsetLogPrice, g ∈ Set.range (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ)) := fun g hg =>
    mvpoly_poly_mem_lem_32 fun c hc => h_step_hyp_13278 c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inl ⟨g, hg, hc⟩))
  obtain ⟨x, hxq, -, hrel⟩ := TensorLiouvilleNs66.Z.PolynomialRingsNs366.mvpoly_poly_ne_zero_lem_8 TensorLiouvilleNs66.Z.PolynomialRingsNs576.polynomial_rings_eq_lem_6650
    TensorLiouvilleNs66.Z.PolynomialRingsNs576.polynomial_rings_eq_lem_3688 linear_recurrence_eq_lem_476 h_step_hyp_25596 q hq subsetLogPrice hgs h_mem_hyp_4068
  have h_ideal_hyp_46 : Ideal.map (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ))
      (RingHom.ker (aeval x : MvPolynomial (Fin n) linear_recurrence_eq_lem_476 →ₐ[linear_recurrence_eq_lem_476] ℂ)) = q := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro F hF
      exact hrel F (RingHom.mem_ker.mp hF)
    · rw [← hgs, Ideal.span_le]
      intro g hg
      obtain ⟨matrixLinearDef_936, rfl⟩ := h_mem_hyp_4068 g hg
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker]
      have h1 := hxq _ (hgs ▸ Ideal.subset_span hg)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have h_step_hyp_62272 : mvpolyPolyMvpolyDef_206 q = mvpolyPolyIdealDef_142 linear_recurrence_eq_lem_476 x := by
    have h := (hB n linear_recurrence_eq_lem_476 h_step_hyp_38660 x).2
    rwa [h_ideal_hyp_46] at h
  let J : Finset (Fin n) := Finset.univ.filter fun i => IsAlgebraic linear_recurrence_eq_lem_476 (x i)
  have h_iff_hyp_98 : ∀ i, i ∈ J ↔ IsAlgebraic linear_recurrence_eq_lem_476 (x i) := fun i => by simp [J]
  have matrixLinearDef_1242 : ∀ i, i ∈ J → ∃ c : linear_recurrence_eq_lem_476, (c : ℂ) = x i := fun i hi =>
    ⟨⟨x i, h_step_hyp_38660 _ ((h_iff_hyp_98 i).mp hi)⟩, rfl⟩
  have h_mem_hyp_1720 : ∀ i ∈ J, ∀ y ∈ mvpolyPolyDef_1024 q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := matrixLinearDef_1242 i hi
    have h1 : MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
    have h2 := hy _ h1
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  have h_exists_hyp_54 : ∀ i, i ∉ J → ¬ ∃ c : ℂ, ∀ y ∈ mvpolyPolyDef_1024 q, y i = c := by
    intro i hi h
    apply hi
    rw [h_iff_hyp_98, hcst i h x hxq]
    have h2 : IsAbelianHeightsLePred24 i ∈ linear_recurrence_eq_lem_476 := h_step_hyp_13278 _ (by simp)
    exact isAlgebraic_algebraMap (R := linear_recurrence_eq_lem_476) (A := ℂ) ⟨IsAbelianHeightsLePred24 i, h2⟩
  have h_abs_eq_hyp_10 : {r : ℕ | IsMvpolyPolyIdealExistsPred128 (mvpolyPolyDef_1024 q) r}.Nonempty :=
    ⟨n, Finset.univ, by simp, fun i => Or.inr ⟨i, Finset.mem_univ _, 1, fun y _ => TensorLiouvilleNs66.Z.CoreArithmeticNs3310.artin_galois_eq_lem_7038 _⟩⟩
  obtain ⟨T1, h_step_hyp_4462, val_fld_5822⟩ := Nat.sInf_mem h_abs_eq_hyp_10
  have h_exists_hyp_8 : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, IsPolynomialRingsExistsPred266 N (x i) (x a) := by
    intro i hi
    rcases val_fld_5822 i with h | ⟨a, ha, N, hN⟩
    · exact absurd h (h_exists_hyp_54 i hi)
    · exact ⟨a, ha, N, PolynomialRingsNs360.J.matrix_linear_eq_lem_10672 N _ _ (hN x hxq)⟩
  have h_step_hyp_25584 : ∀ i, IsAlgebraic (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x '' (T1 : Set (Fin n)))) (x i) := by
    intro i
    by_cases hi : i ∈ J
    · exact ((h_iff_hyp_98 i).mp hi).tower_top _
    · obtain ⟨a, ha, N, hN⟩ := h_exists_hyp_8 i hi
      exact artin_galois_prop_lem_1556 hQb ha (PolynomialRingsNs360.J.matrix_linear_eq_lem_10672 N _ _ hN)
  obtain ⟨I, h_subset_hyp_46, h_step_hyp_13980, h_step_hyp_26764, h_step_hyp_20092⟩ := card_subset_lem linear_recurrence_eq_lem_476 x T1 h_step_hyp_25584
  by_cases core_arithmetic_exists_lem_828 : mvpolyPolyMvpolyDef_206 q = 0
  · have core_arithmetic_eq_lem_7230 : ∀ i, i ∈ J := fun i => (h_iff_hyp_98 i).mpr (artin_galois_prop_lem_1166 (h_step_hyp_62272 ▸ core_arithmetic_exists_lem_828) i)
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [core_arithmetic_exists_lem_828] at hS
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
      obtain ⟨c, hc⟩ := matrixLinearDef_1242 i (core_arithmetic_eq_lem_7230 i)
      have h1 : MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
      refine ⟨MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ) (X i - C c), h1, ?_, ?_, ?_, fun _ => trivial⟩
      · intro h0
        have h2 := congrArg (MvPolynomial.eval (fun _ => (c : ℂ) + 1)) h0
        simp at h2
      · rw [mvpoly_poly_tot_deg_eq_lem_34]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
          exact Nat.one_le_pow _ _ (by omega)
        · rw [MvPolynomial.totalDegree_C]
          exact Nat.zero_le _
      · rw [mvpoly_poly_eq_lem_1976]
        intro j hj
        have h2 : j ∈ (X i : MvPolynomial (Fin n) linear_recurrence_eq_lem_476).vars ∪ (C c : MvPolynomial (Fin n) linear_recurrence_eq_lem_476).vars :=
          MvPolynomial.vars_sub_subset (X i) hj
        simp [MvPolynomial.vars_X, MvPolynomial.vars_C] at h2
        simpa using h2
    · rintro i k N ⟨core_arithmetic_le_lem_1694, hy1, y2, hy2, coeff_ne_zero_of_val_lem⟩ -
      exact absurd ((h_mem_hyp_1720 i (core_arithmetic_eq_lem_7230 i) core_arithmetic_le_lem_1694 hy1).trans (h_mem_hyp_1720 i (core_arithmetic_eq_lem_7230 i) y2 hy2).symm) coeff_ne_zero_of_val_lem
  have h_nonempty_hyp_8 : I.Nonempty := by
    rw [← Finset.card_pos, h_step_hyp_20092, ← h_step_hyp_62272]
    exact Nat.pos_of_ne_zero core_arithmetic_exists_lem_828
  have hpos : MatrixLinearProductsNs linear_recurrence_eq_lem_476 x J T1 I :=
    { card_le_of_mvpoly_poly_lem_20 := h_step_hyp_25596, artin_galois_exists_lem_488 := hQb, mem := h_iff_hyp_98, sub := h_subset_hyp_46, ne := h_nonempty_hyp_8, ind := h_step_hyp_13980, alg := h_step_hyp_26764, core_arithmetic_eq_lem_14846 := h_exists_hyp_8 }
  obtain ⟨ξ, hD, h_step_hyp_24042, polynomial_rings_eq_lem_148⟩ := val_fld_454 n δ linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_476 x J T1 I le_rfl hpos hδ
  obtain ⟨hQp, h_step_hyp_19510⟩ := hB n linear_recurrence_eq_lem_476 h_step_hyp_38660 ξ
  set Q := Ideal.map (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ))
    (RingHom.ker (aeval ξ : MvPolynomial (Fin n) linear_recurrence_eq_lem_476 →ₐ[linear_recurrence_eq_lem_476] ℂ)) with h_step_hyp_55996
  have h_mem_hyp_2076 : ξ ∈ mvpolyPolyDef_1024 Q := mvpoly_poly_ideal_mem_lem_12 linear_recurrence_eq_lem_476 ξ
  have h_mem_hyp_1020 : ∀ F : MvPolynomial (Fin n) linear_recurrence_eq_lem_476, aeval ξ F = 0 → MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ) F ∈ Q :=
    fun F hF => Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hF)
  have hQq : Q ≤ q := by
    rw [h_step_hyp_55996, Ideal.map_le_iff_le_comap]
    intro F hF
    exact hrel F (hD.1 F (RingHom.mem_ker.mp hF))
  have hpQ : p ≤ Q := by
    refine h_step_hyp_13716.trans ((Ideal.radical_mono ?_).trans hQp.isRadical.radical.le)
    rw [Ideal.span_le]
    intro b hb
    have h_le_hyp_774 : b ∈ Set.range (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ)) := mvpoly_poly_mem_lem_32 fun c hc => h_step_hyp_13278 c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inr ⟨b, hb, hc⟩))
    obtain ⟨matrix_linear_eq_lem_4104, rfl⟩ := h_le_hyp_774
    apply h_mem_hyp_1020
    refine hD.2.1 matrix_linear_eq_lem_4104 ?_ ?_
    · rw [← mvpoly_poly_tot_deg_eq_lem_34]
      exact (hbs _ hb).2
    · have h1 := hxq _ (hpq (hbs _ hb).1)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have h_step_hyp_15044 : ∀ F : MvPolynomial (Fin n) AlgebraicNumbers, aeval ξ F = 0 → MvPolynomial.map (algebraMap AlgebraicNumbers ℂ) F ∈ Q := by
    intro F hF
    have h1 := h_mem_hyp_1020 (MvPolynomial.map (IntermediateField.inclusion hQb : _ →+* linear_recurrence_eq_lem_476) F)
      (by rw [TensorLiouvilleNs66.Z.PolynomialRingsNs366.mvpoly_poly_eq_lem_632 hQb]; exact hF)
    rwa [TensorLiouvilleNs66.Z.PolynomialRingsNs366.mvpoly_poly_eq_lem_908] at h1
  have h_mem_hyp_932 : ∀ i ∈ J, ∀ y ∈ mvpolyPolyDef_1024 Q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := matrixLinearDef_1242 i hi
    have h0 : aeval ξ (X i - C c : MvPolynomial (Fin n) linear_recurrence_eq_lem_476) = 0 := by
      refine hD.2.1 _ ?_ (by simp [hc])
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
        omega
      · rw [MvPolynomial.totalDegree_C]
        omega
    have h2 := hy _ (h_mem_hyp_1020 _ h0)
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  obtain ⟨S, h_disjoint_hyp_10, h_step_hyp_60736, h_step_hyp_44422⟩ := disjoint_exists_lem_20 ξ J
  have h_step_hyp_52394 : IsMvpolyPolyIdealExistsPred128 (mvpolyPolyDef_1024 Q) S.card := by
    refine ⟨S, le_rfl, fun i => ?_⟩
    by_cases hi : i ∈ J
    · exact Or.inl ⟨x i, fun y hy => h_mem_hyp_932 i hi y hy⟩
    · by_cases hiS : i ∈ S
      · exact Or.inr ⟨i, hiS, 1, fun y _ => TensorLiouvilleNs66.Z.CoreArithmeticNs3310.artin_galois_eq_lem_7038 _⟩
      · obtain ⟨s, hs, N, hN⟩ := h_step_hyp_44422 i hi hiS
        exact Or.inr ⟨s, hs, N, fun y hy => TensorLiouvilleNs66.Z.PolynomialRingsNs366.polynomial_rings_prop_of_mvpoly_poly_lem_824 Q ξ h_step_hyp_15044 N s i hN y hy⟩
  have h_step_hyp_48136 := polynomial_rings_eq_lem_148 S h_disjoint_hyp_10 h_step_hyp_60736
  have hgd : mvpolyPolyIdealDef_26 Q ≤ mvpolyPolyIdealDef_26 q := by
    have h1 : sInf {r : ℕ | IsMvpolyPolyIdealExistsPred128 (mvpolyPolyDef_1024 Q) r} ≤ S.card := Nat.sInf_le h_step_hyp_52394
    unfold mvpolyPolyIdealDef_26
    rw [h_step_hyp_19510, h_step_hyp_62272, ← h_step_hyp_20092]
    omega
  have h_step_hyp_59266 : Q = q := by
    by_contra coeff_ne_zero_of_val_lem
    have h1 := artin_galois_exists_of_submodule_matrix_lem Q hQp hpQ (lt_of_le_of_ne hQq coeff_ne_zero_of_val_lem)
    exact absurd (lt_of_lt_of_le h1 hgd) (lt_irrefl _)
  have h_step_hyp_3190 : mvpolyPolyMvpolyDef_206 q = mvpolyPolyIdealDef_142 linear_recurrence_eq_lem_476 ξ := h_step_hyp_59266 ▸ h_step_hyp_19510
  refine ⟨?_, ?_⟩
  · intro S' hS'
    rcases hD.2.2 S' with h_inj_hyp_40 | ⟨G, h_ne_zero_hyp_1506, h_supp_le_hyp_2, h_step_hyp_25640, h_step_hyp_8710⟩
    · have h1 := card_le_lem_1010 h_inj_hyp_40
      omega
    · refine ⟨MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ) G, h_step_hyp_59266 ▸ h_mem_hyp_1020 G h_step_hyp_8710, ?_, ?_, ?_, fun _ => trivial⟩
      · exact fun h0 => h_ne_zero_hyp_1506 (MvPolynomial.map_injective _ (RingHom.injective (algebraMap linear_recurrence_eq_lem_476 ℂ))
          (h0.trans (map_zero _).symm))
      · rw [mvpoly_poly_tot_deg_eq_lem_34]
        exact h_supp_le_hyp_2
      · rw [mvpoly_poly_eq_lem_1976]
        intro i hi
        exact h_step_hyp_25640 i hi
  · rintro i k N ⟨core_arithmetic_le_lem_1694, hy1, y2, hy2, coeff_ne_zero_of_val_lem⟩ hN
    have h_step_hyp_1844 : i ∉ J := fun hi => coeff_ne_zero_of_val_lem ((h_mem_hyp_1720 i hi core_arithmetic_le_lem_1694 hy1).trans (h_mem_hyp_1720 i hi y2 hy2).symm)
    have h_mem_hyp_992 : ξ ∈ mvpolyPolyDef_1024 q := h_step_hyp_59266 ▸ h_mem_hyp_2076
    exact h_step_hyp_24042 i k N h_step_hyp_1844 (hN ξ h_mem_hyp_992)

end

end ArtinGaloisNs1714.C
