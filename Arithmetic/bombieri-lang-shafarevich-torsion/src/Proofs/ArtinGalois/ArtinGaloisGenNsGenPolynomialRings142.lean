import Mathlib
import Proofs.ArtinGalois.ZHyp
import Proofs.ArtinGalois.SMatrixLinearLe
import Proofs.MatrixLinear.JMatrixLinearNs120

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.Z.ArtinGaloisGenNs

open PolynomialRingsNs360 (IsPolynomialRingsExistsPred266 IsCM AlgebraicNumbers)

noncomputable section

abbrev polynomial_rings_prop_lem_142 (K0 : IntermediateField ℚ ℂ) : Algebra K0 (CoreArithmeticNs212 ℂ) :=
  (artinGaloisDef_494.comp (algebraMap K0 ℂ)).toAlgebra

theorem artin_galois_eq_lem_7334 (K0 : IntermediateField ℚ ℂ) (s : Set (CoreArithmeticNs212 ℂ)) :
    artinGaloisDef_1600 K0 s = @TensorLiouvilleNs66.artinGaloisDef_56 K0 (CoreArithmeticNs212 ℂ) _ _ (polynomial_rings_prop_lem_142 K0) s := rfl

theorem mvpoly_poly_eq_lem_784 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    @MvPolynomial.aeval K0 (CoreArithmeticNs212 ℂ) (Fin n) _ _ (polynomial_rings_prop_lem_142 K0) (artinGaloisDef_308 x) F =
      ((fun m => MvPolynomial.aeval (x m) F : ℕ → ℂ) : CoreArithmeticNs212 ℂ) := by
  letI : Algebra K0 (CoreArithmeticNs212 ℂ) := polynomial_rings_prop_lem_142 K0
  induction F using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]; rfl

theorem artin_galois_iff_lem_104 (f : ℕ → ℂ) : ((f : CoreArithmeticNs212 ℂ) = 0) ↔ ∀ᶠ m in hyp, f m = 0 :=
  Filter.Germ.coe_eq

theorem artin_galois_eq_lem_1464 (h_step_hyp_37662 : TensorLiouvilleNs66.S.IsMvpolyPolyIffPred16) {n : ℕ} (K0 : IntermediateField ℚ ℂ)
    (x y : ℕ → Fin n → ℂ) (h : mvpolyPolyDef_840 K0 x = mvpolyPolyDef_840 K0 y) :
    artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 x)) = artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 y)) := by
  rw [artin_galois_eq_lem_7334, artin_galois_eq_lem_7334]
  letI : Algebra K0 (CoreArithmeticNs212 ℂ) := polynomial_rings_prop_lem_142 K0
  have hxy : ∀ p : MvPolynomial (Fin n) K0,
      MvPolynomial.aeval (artinGaloisDef_308 x) p = 0 ↔ MvPolynomial.aeval (artinGaloisDef_308 y) p = 0 := by
    intro p
    rw [mvpoly_poly_eq_lem_784, mvpoly_poly_eq_lem_784, artin_galois_iff_lem_104, artin_galois_iff_lem_104]
    exact Set.ext_iff.1 h p
  have := h_step_hyp_37662 K0 (CoreArithmeticNs212 ℂ) (CoreArithmeticNs212 ℂ) (Fin n) (artinGaloisDef_308 x) (artinGaloisDef_308 y) hxy Set.univ
  rwa [Set.image_univ, Set.image_univ] at this

theorem artin_galois_eventually_lem_20 {β : Type} [Finite β] (f : ℕ → β) : ∃ b, ∀ᶠ m in hyp, f m = b := by
  by_contra h
  have h' : ∀ b, ∀ᶠ m in hyp, f m ≠ b := fun b =>
    (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (fun hb => h ⟨b, hb⟩)
  obtain ⟨m, hm⟩ := (Filter.eventually_all.2 h').exists
  exact hm (f m) rfl

theorem artin_galois_prop_lem_2266 {F : Type} [Field F] [Algebra F ℂ] [Countable F] (S : Set ℂ)
    (hS : S.Countable) : Countable (IntermediateField.adjoin F S) := by
  have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap F ℂ) ∪ S)
  have h2 : Cardinal.mk ↥(Set.range (algebraMap F ℂ) ∪ S) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.2 ((Set.countable_range _).union hS).to_subtype
  have h3 := Cardinal.mk_le_aleph0_iff.1 (h1.trans (max_le h2 le_rfl))
  exact h3

theorem ncard_le_lem_60 {C C' F : Type} [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F]
    [Algebra C F] [IsScalarTower C C' F] (A B : Set F)
    (hB : AlgebraicIndependent C ((↑) : B → F)) (hBA : B ⊆ A)
    (h_subset_hyp_210 : B ⊆ Set.range (algebraMap C' F)) :
    TensorLiouvilleNs66.artinGaloisDef_56 C' A + B.encard ≤ TensorLiouvilleNs66.artinGaloisDef_56 C A := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (AlgebraicIndependent.matroid C' F).exists_isBasis' A
  have hJi : AlgebraicIndependent C' ((↑) : J → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp matrix_eq_zero_lem_168.indep
  have hU := hB.sumElim_of_tower (by rw [Subtype.range_coe]; exact h_subset_hyp_210) hJi
  have hrange : Set.range (Sum.elim ((↑) : J → F) ((↑) : B → F)) = J ∪ B := by
    rw [Set.Sum.elim_range, Subtype.range_coe, Subtype.range_coe]
  have hdisj : Disjoint J B := by
    rw [Set.disjoint_left]
    intro z hzJ h_step_hyp_35344
    exact Sum.inl_ne_inr (hU.injective (show Sum.elim ((↑) : J → F) ((↑) : B → F)
      (Sum.inl ⟨z, hzJ⟩) = Sum.elim ((↑) : J → F) ((↑) : B → F) (Sum.inr ⟨z, h_step_hyp_35344⟩) from rfl))
  have hind : (AlgebraicIndependent.matroid C F).Indep (J ∪ B) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hU.to_subtype_range' hrange
  have h1 := hind.encard_le_eRk_of_subset (Set.union_subset matrix_eq_zero_lem_168.subset hBA)
  rw [Set.encard_union_eq hdisj, matrix_eq_zero_lem_168.encard_eq_eRk] at h1
  exact h1

theorem artin_galois_prop_lem_1128 {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F)
    (h : TensorLiouvilleNs66.artinGaloisDef_56 C A = 0) (a : F) (ha : a ∈ A) : IsAlgebraic C a := by
  by_contra hna
  have hind : (AlgebraicIndependent.matroid C F).Indep {a} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact algebraicIndependent_unique_type_iff.mpr hna
  have h1 := hind.encard_le_eRk_of_subset (Set.singleton_subset_iff.2 ha)
  rw [Set.encard_singleton] at h1
  have h2 : (1 : ℕ∞) ≤ 0 := h1.trans h.le
  exact absurd h2 (by norm_num)

theorem artin_galois_le_lem_2150 (K0 : IntermediateField ℚ ℂ) (σ : ℂ →ₐ[K0] ℂ) (s : Set ℂ) :
    TensorLiouvilleNs66.artinGaloisDef_56 K0 (σ '' s) ≤ TensorLiouvilleNs66.artinGaloisDef_56 K0 s := by
  have hinj : Function.Injective σ := σ.toRingHom.injective
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (AlgebraicIndependent.matroid K0 ℂ).exists_isBasis' (σ '' s)
  have h_step_hyp_62864 : σ '' (s ∩ σ ⁻¹' J) = J := by
    ext z
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      exact hy
    · intro hz
      obtain ⟨y, hy, rfl⟩ := matrix_eq_zero_lem_168.subset hz
      exact ⟨y, ⟨hy, hz⟩, rfl⟩
  have hJi : AlgebraicIndependent K0 ((↑) : J → ℂ) :=
    AlgebraicIndependent.matroid_indep_iff.mp matrix_eq_zero_lem_168.indep
  rw [← h_step_hyp_62864] at hJi
  have h1 : AlgebraicIndependent K0 (fun y : ↥(s ∩ σ ⁻¹' J) => σ (y : ℂ)) :=
    (algebraicIndependent_image hinj.injOn).2 hJi
  have h2 : AlgebraicIndependent K0 ((↑) : ↥(s ∩ σ ⁻¹' J) → ℂ) :=
    AlgebraicIndependent.of_comp σ h1
  have h3 : (AlgebraicIndependent.matroid K0 ℂ).Indep (s ∩ σ ⁻¹' J) :=
    AlgebraicIndependent.matroid_indep_iff.mpr h2
  show (AlgebraicIndependent.matroid K0 ℂ).eRk (σ '' s) ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk s
  rw [← matrix_eq_zero_lem_168.encard_eq_eRk, ← h_step_hyp_62864, hinj.encard_image]
  exact h3.encard_le_eRk_of_subset Set.inter_subset_left

theorem artin_galois_eq_lem_7444 {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    AlgebraicIndependent K0 (fun i : I => y i) := by
  have h := hb.indep
  rw [Matroid.comap_indep_iff] at h
  exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)

theorem ncard_eq_lem_10 {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    TensorLiouvilleNs66.artinGaloisDef_56 K0 (Set.range y) = I.encard := by
  rw [hb.encard_eq_eRk, Matroid.eRk_comap, Set.image_univ]
  rfl

theorem artin_galois_eq_lem_5160 (val_fld_3382 : IsArtinGaloisExistsPred344) (h_step_hyp_39494 : IsArtinGaloisExistsPred342) (K0 : IntermediateField ℚ ℂ) [Countable K0]
    {n : ℕ} (y : Fin n → ℂ) (I : Set (Fin n)) (hI : AlgebraicIndependent K0 (fun i : I => y i))
    (t : I → ℂ) (ht : AlgebraicIndependent K0 t) :
    ∃ σ : ℂ →ₐ[K0] ℂ, ∀ i : I, σ (y i) = t i := by
  let L : IntermediateField K0 ℂ := IntermediateField.adjoin K0 (y '' I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let b : Fin (Nat.card I) → L := fun j =>
    ⟨y (e.symm j), IntermediateField.subset_adjoin K0 _ ⟨_, (e.symm j).2, rfl⟩⟩
  have hb : AlgebraicIndependent K0 b :=
    AlgebraicIndependent.of_comp L.val (hI.comp e.symm e.symm.injective)
  have hrange : L.val '' Set.range b = y '' I := by
    ext z
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨e.symm j, (e.symm j).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨b (e ⟨i, hi⟩), ⟨_, rfl⟩, ?_⟩
      show y ((e.symm (e ⟨i, hi⟩)) : Fin n) = y i
      rw [Equiv.symm_apply_apply]
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K0 (Set.range b)) L := by
    constructor
    intro a
    have ha : (a : ℂ) ∈ (IntermediateField.adjoin K0 (Set.range b)).map L.val := by
      rw [IntermediateField.adjoin_map, hrange]
      exact a.2
    obtain ⟨c, hc, hca⟩ := ha
    have h_step_hyp_29766 : c = a := Subtype.ext hca
    rw [← h_step_hyp_29766]
    exact isAlgebraic_algebraMap (⟨c, hc⟩ : IntermediateField.adjoin K0 (Set.range b))
  have hL : Countable L := by
    have h := artin_galois_prop_lem_2266 (F := K0) (y '' I) ((Set.toFinite _).image y).countable
    exact h
  obtain ⟨ι, hι⟩ := val_fld_3382 K0 L (Nat.card I) b hb halg (t ∘ e.symm) (ht.comp e.symm e.symm.injective)
  obtain ⟨σ, -, hσ, -⟩ := h_step_hyp_39494 K0 L hL ι
  let σ' : ℂ →ₐ[K0] ℂ :=
    { σ with
      commutes' := fun c => by
        have h1 := hσ (algebraMap K0 L c)
        rw [ι.commutes] at h1
        exact h1 }
  refine ⟨σ', fun i => ?_⟩
  have h2 := hσ (b (e i))
  rw [hι (e i)] at h2
  have h3 : ((b (e i) : L) : ℂ) = y i := by
    show y ((e.symm (e i)) : Fin n) = y i
    rw [Equiv.symm_apply_apply]
  rw [h3] at h2
  show σ (y i) = t i
  rw [h2]
  show t (e.symm (e i)) = t i
  rw [Equiv.symm_apply_apply]

theorem artin_galois_eq_lem_4496 (h_step_hyp_37662 : TensorLiouvilleNs66.S.IsMvpolyPolyIffPred16) (val_fld_6008 : IsArtinGaloisExistsPred314) (val_fld_3382 : IsArtinGaloisExistsPred344) (h_step_hyp_39494 : IsArtinGaloisExistsPred342) (h_step_hyp_51114 : IsArtinGaloisEqPred1812) : CoreArithmeticNs124 := by
  intro n hAlg K0 hFG x r w hC
  obtain ⟨S, hS⟩ := hFG
  have h_step_hyp_3592 : Countable K0 := by
    rw [← hS]
    exact artin_galois_prop_lem_2266 _ S.countable_toSet
  have artin_galois_eq_lem_1764 : ∀ m, ∃ I : Set (Fin n),
      ((AlgebraicIndependent.matroid K0 ℂ).comap (x m)).IsBasis' I Set.univ :=
    fun m => Matroid.exists_isBasis' _ _
  choose bas artin_galois_eq_lem_1764 using artin_galois_eq_lem_1764
  obtain ⟨I, hI⟩ := artin_galois_eventually_lem_20 bas
  obtain ⟨tt, h_ne_hyp_304⟩ := val_fld_6008 K0 h_step_hyp_3592 (Nat.card I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let t : I → ℂ := tt ∘ e
  have ht : AlgebraicIndependent K0 t := h_ne_hyp_304.comp e e.injective
  have matrix_linear_mem_of_ideal_lem_42 : ∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, bas m = I → ∀ i : I, σ (x m i) = t i := by
    intro m
    by_cases hm : bas m = I
    · have hb := artin_galois_eq_lem_1764 m
      rw [hm] at hb
      obtain ⟨σ, hσ⟩ := artin_galois_eq_lem_5160 val_fld_3382 h_step_hyp_39494 K0 (x m) I (artin_galois_eq_lem_7444 hb) t ht
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨AlgHom.id K0 ℂ, fun h => absurd h hm⟩
  choose σ hσ using matrix_linear_mem_of_ideal_lem_42
  obtain ⟨hC', coreArithmeticDef_2274⟩ := h_step_hyp_51114 n K0 x r w σ
  have hC'' := hC' hC
  let x' : ℕ → Fin n → ℂ := fun m i => σ m (x m i)
  let h_step_hyp_3624 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((S : Set ℂ) ∪ Set.range t)
  have hle : K0 ≤ h_step_hyp_3624 := by
    rw [← hS]
    exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have h_step_hyp_16470 : h_step_hyp_3624.FG := by
    refine ⟨S ∪ (Set.finite_range t).toFinset, ?_⟩
    simp only [h_step_hyp_3624, Finset.coe_union, Set.Finite.coe_toFinset]
  letI : Algebra K0 h_step_hyp_3624 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower K0 h_step_hyp_3624 ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h_step_hyp_22414 : ∀ i : I, t i ∈ h_step_hyp_3624 := fun i =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have cardSumDef_10 : Set.range t ⊆ Set.range (algebraMap h_step_hyp_3624 ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, h_step_hyp_22414 i⟩, rfl⟩
  have hBt : AlgebraicIndependent K0 ((↑) : Set.range t → ℂ) := ht.to_subtype_range
  have core_arithmetic_eq_zero_lem_600 : Function.Injective t := ht.injective
  have h_ncard_eq_hyp : (Set.range t).encard = I.encard := by
    rw [← Set.image_univ, core_arithmetic_eq_zero_lem_600.encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  have hIfin : I.encard ≠ ⊤ := (Set.toFinite I).encard_lt_top.ne
  have halg : ∀ᶠ m in hyp, ∀ i, IsAlgebraic h_step_hyp_3624 (x' m i) := by
    filter_upwards [hI] with m hm
    intro i
    apply artin_galois_prop_lem_1128 (Set.range (x' m)) _ _ ⟨i, rfl⟩
    have hsub : Set.range t ⊆ Set.range (x' m) := by
      rintro _ ⟨j, rfl⟩
      exact ⟨j, hσ m hm j⟩
    have h1 := ncard_le_lem_60 (C := K0) (C' := h_step_hyp_3624) (Set.range (x' m)) (Set.range t) hBt hsub cardSumDef_10
    have hb := artin_galois_eq_lem_1764 m
    rw [hm] at hb
    have h2 : TensorLiouvilleNs66.artinGaloisDef_56 K0 (Set.range (x' m)) ≤ I.encard := by
      have hr : Set.range (x' m) = σ m '' Set.range (x m) := (Set.range_comp _ _)
      rw [hr, ← ncard_eq_lem_10 hb]
      exact artin_galois_le_lem_2150 K0 (σ m) _
    rw [h_ncard_eq_hyp] at h1
    have h3 := h1.trans h2
    generalize TensorLiouvilleNs66.artinGaloisDef_56 h_step_hyp_3624 (Set.range (x' m)) = a at h3 ⊢
    generalize I.encard = k at h3 hIfin
    induction a using ENat.recTopCoe with
    | top => rw [top_add] at h3; exact (hIfin (top_le_iff.1 h3)).elim
    | coe a =>
      induction k using ENat.recTopCoe with
      | top => exact absurd rfl hIfin
      | coe k =>
        norm_cast at h3 ⊢
        omega
  have h_step_hyp_15130 : IsArtinGaloisEventuallyPred24 h_step_hyp_3624 x' r 0 :=
    ⟨by filter_upwards [hC''.1] with m hm; exact ⟨hm.1, by simp⟩, hC''.2⟩
  have h_eq_hyp_1326 := hAlg h_step_hyp_3624 h_step_hyp_16470 x' r h_step_hyp_15130 halg
  have hrk := artin_galois_eq_lem_1464 h_step_hyp_37662 K0 x' x coreArithmeticDef_2274
  rw [← hrk]
  rw [artin_galois_eq_lem_7334] at h_eq_hyp_1326 ⊢
  letI iK : Algebra K0 (CoreArithmeticNs212 ℂ) := polynomial_rings_prop_lem_142 K0
  letI iK' : Algebra h_step_hyp_3624 (CoreArithmeticNs212 ℂ) := polynomial_rings_prop_lem_142 h_step_hyp_3624
  have h_eq_hyp_5880 := @IsScalarTower.of_algebraMap_eq K0 h_step_hyp_3624 (CoreArithmeticNs212 ℂ) _ _ _ _ (polynomial_rings_prop_lem_142 h_step_hyp_3624) (polynomial_rings_prop_lem_142 K0)
    (fun _ => rfl)
  let IsTensorLiouvilleLePred : ℂ →ₐ[K0] CoreArithmeticNs212 ℂ := { artinGaloisDef_494 with commutes' := fun _ => rfl }
  have h_inj_hyp_324 : Function.Injective IsTensorLiouvilleLePred := IsTensorLiouvilleLePred.toRingHom.injective
  have hBs : AlgebraicIndependent K0 ((↑) : Set.range (IsTensorLiouvilleLePred ∘ t) → CoreArithmeticNs212 ℂ) :=
    (ht.map' h_inj_hyp_324).to_subtype_range
  have hBA : Set.range (IsTensorLiouvilleLePred ∘ t) ⊆ Set.range (artinGaloisDef_308 x') := by
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    show (Filter.Germ.ofFun (fun m => x' m i) : CoreArithmeticNs212 ℂ) = (((fun _ => t i) : ℕ → ℂ) : CoreArithmeticNs212 ℂ)
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [hI] with m hm
    exact hσ m hm i
  have h_subset_hyp_210 : Set.range (IsTensorLiouvilleLePred ∘ t) ⊆ Set.range (algebraMap h_step_hyp_3624 (CoreArithmeticNs212 ℂ)) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, h_step_hyp_22414 i⟩, rfl⟩
  have h_eq_hyp_2502 := @ncard_le_lem_60 K0 h_step_hyp_3624 (CoreArithmeticNs212 ℂ) _ _ _ _ (polynomial_rings_prop_lem_142 h_step_hyp_3624) (polynomial_rings_prop_lem_142 K0) h_eq_hyp_5880
    (Set.range (artinGaloisDef_308 x')) _ hBs hBA h_subset_hyp_210
  have h_ncard_eq_hyp_2 : (Set.range (IsTensorLiouvilleLePred ∘ t)).encard = I.encard := by
    rw [← Set.image_univ, (h_inj_hyp_324.comp core_arithmetic_eq_zero_lem_600).encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  rw [h_ncard_eq_hyp_2] at h_eq_hyp_2502
  have hw : (w : ℕ∞) ≤ I.encard := by
    obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := (hI.and hC.1).exists
    have hb := artin_galois_eq_lem_1764 m
    rw [hm1] at hb
    rw [← ncard_eq_lem_10 hb]
    exact matrix_linear_eq_zero_lem_508.2
  calc ((n : ℕ) : ℕ∞) + w ≤ (r + TensorLiouvilleNs66.artinGaloisDef_56 h_step_hyp_3624 (Set.range (artinGaloisDef_308 x'))) + I.encard :=
        add_le_add h_eq_hyp_1326 hw
    _ = r + (TensorLiouvilleNs66.artinGaloisDef_56 h_step_hyp_3624 (Set.range (artinGaloisDef_308 x')) + I.encard) := add_assoc _ _ _
    _ ≤ r + TensorLiouvilleNs66.artinGaloisDef_56 K0 (Set.range (artinGaloisDef_308 x')) := add_le_add le_rfl h_eq_hyp_2502

open Filter Topology

def artinGaloisDef_478 (s : ArtinGaloisStruct74) : CombinatoricsGraphNs1064 →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ArtinGaloisStruct74 => ℂ) s).comp CombinatoricsGraphNs1064.val

theorem artin_galois_iff_lem_496 (s : ArtinGaloisStruct74) (f : CombinatoricsGraphNs1064) : artinGaloisDef_478 s f = (f : ArtinGaloisStruct74 → ℂ) s := rfl

theorem mvpoly_poly_iff_lem_120 (f : CombinatoricsGraphNs1064) : f = 0 ↔ ∀ s, (f : ArtinGaloisStruct74 → ℂ) s = 0 := by
  constructor
  · rintro rfl s
    rfl
  · intro h
    exact Subtype.ext (funext h)

theorem mvpoly_poly_eq_lem_2558 {σ : Type} (f : σ → CombinatoricsGraphNs1064) (H : MvPolynomial σ ℂ) (s : ArtinGaloisStruct74) :
    (MvPolynomial.aeval f H : ArtinGaloisStruct74 → ℂ) s = MvPolynomial.eval (fun j => (f j : ArtinGaloisStruct74 → ℂ) s) H := by
  have h := MvPolynomial.comp_aeval_apply f (artinGaloisDef_478 s) H
  rw [artin_galois_iff_lem_496] at h
  rw [h]
  rfl

theorem mvpoly_poly_eq_lem_804 [IsDomain CombinatoricsGraphNs1064] {σ : Type} (f : σ → CombinatoricsGraphNs1064) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (f j)) H =
      algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MvPolynomial.aeval f H) :=
  (MvPolynomial.comp_aeval_apply f (IsScalarTower.toAlgHom ℂ CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)) H).symm

theorem mvpoly_poly_eq_zero_lem_72 [IsDomain CombinatoricsGraphNs1064] {σ : Type} (f : σ → CombinatoricsGraphNs1064) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (f j)) H = 0 ↔
      ∀ s : ArtinGaloisStruct74, MvPolynomial.eval (fun j => (f j : ArtinGaloisStruct74 → ℂ) s) H = 0 := by
  rw [mvpoly_poly_eq_lem_804, map_eq_zero_iff _ (IsFractionRing.injective CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)), mvpoly_poly_iff_lem_120]
  simp only [mvpoly_poly_eq_lem_2558]

theorem artin_galois_eq_lem_364 {β : Type} (u v : β) (f : Fin 2 → β) (core_arithmetic_eq_zero_lem_46 : f 0 = u) (hf1 : f 1 = v) :
    f = ![u, v] := by
  funext j
  fin_cases j
  · exact core_arithmetic_eq_zero_lem_46
  · exact hf1

theorem mvpoly_poly_eq_zero_lem_88 [IsDomain CombinatoricsGraphNs1064] (f1 f2 : CombinatoricsGraphNs1064) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval ![algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) f1, algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) f2] H = 0 ↔
      ∀ s : ArtinGaloisStruct74, MvPolynomial.eval ![(f1 : ArtinGaloisStruct74 → ℂ) s, (f2 : ArtinGaloisStruct74 → ℂ) s] H = 0 := by
  have h := mvpoly_poly_eq_zero_lem_72 ![f1, f2] H
  have e1 : (fun j => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (![f1, f2] j)) =
      ![algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) f1, algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) f2] :=
    artin_galois_eq_lem_364 _ _ _ rfl rfl
  rw [e1] at h
  rw [h]
  refine forall_congr' fun s => ?_
  have e2 : (fun j => ((![f1, f2] j : CombinatoricsGraphNs1064) : ArtinGaloisStruct74 → ℂ) s) = ![(f1 : ArtinGaloisStruct74 → ℂ) s, (f2 : ArtinGaloisStruct74 → ℂ) s] :=
    artin_galois_eq_lem_364 _ _ _ rfl rfl
  rw [e2]

theorem artin_galois_mem_of_analytic_lem (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioo 0 1)) :
    (fun s : ArtinGaloisStruct74 => f s) ∈ CombinatoricsGraphNs1064 := by
  show ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : ArtinGaloisStruct74, (fun s : ArtinGaloisStruct74 => f s) t = F t
  exact ⟨f, hf, fun _ => rfl⟩

theorem artin_galois_lt_lem_802 {w : ℂ} (hw : 0 < w.im) : TensorLiouvilleNs66.artinGaloisDef_834 w = PolynomialRingsNs360.artinGaloisDef_834 w := by
  unfold TensorLiouvilleNs66.artinGaloisDef_834 PolynomialRingsNs360.artinGaloisDef_834
  rw [dif_pos hw, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem artin_galois_lt_lem_90 {w : ℂ} (hw : 0 < w.im) : TensorLiouvilleNs66.artinGaloisDef_834 w = PolynomialRingsNs360.discrDef_12 ⟨w, hw⟩ := by
  unfold TensorLiouvilleNs66.artinGaloisDef_834
  rw [dif_pos hw]

theorem artin_galois_lt_lem_152 {w : ℂ} (hw : 0 < w.im) : IsPolynomialRingsExistsPred266 1 (TensorLiouvilleNs66.artinGaloisDef_834 w) (TensorLiouvilleNs66.artinGaloisDef_834 w) := by
  rw [artin_galois_lt_lem_90 hw]
  exact PolynomialRingsNs360.polynomial_rings_eq_lem_4932 _

theorem artin_galois_eq_lem_2532 (hJ1 : PolynomialRingsNs360.P.ConvexMeasureNs1344) {w : ℂ} (hw : 0 < w.im) : AnalyticAt ℂ TensorLiouvilleNs66.artinGaloisDef_834 w := by
  have hopen : IsOpen PolynomialRingsNs360.MatrixLinearNs4 := by
    show IsOpen {u : ℂ | 0 < u.im}
    exact isOpen_lt continuous_const Complex.continuous_im
  have hmem : PolynomialRingsNs360.MatrixLinearNs4 ∈ 𝓝 w := hopen.mem_nhds hw
  have h1 : AnalyticAt ℂ PolynomialRingsNs360.artinGaloisDef_834 w := hJ1.1.1.analyticAt hmem
  refine h1.congr ?_
  filter_upwards [hmem] with u hu
  exact (artin_galois_lt_lem_802 hu).symm

theorem artin_galois_eq_lem_10156 (hJ1 : PolynomialRingsNs360.P.ConvexMeasureNs1344) (f : ℝ → ℂ) (t : ℝ) (hf : AnalyticAt ℝ f t)
    (hw : 0 < (f t).im) : AnalyticAt ℝ (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (f s)) t :=
  ((artin_galois_eq_lem_2532 hJ1 hw).restrictScalars (𝕜 := ℝ)).comp hf

theorem cont_eq_lem_384 (hJ1 : PolynomialRingsNs360.P.ConvexMeasureNs1344) (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (core_arithmetic_eq_of_has_deriv_lem : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (f t).im) :
    ContinuousOn (fun t => TensorLiouvilleNs66.artinGaloisDef_834 (f t)) (Set.Icc 0 1) :=
  fun t ht => ((artin_galois_eq_lem_2532 hJ1 (core_arithmetic_eq_of_has_deriv_lem t ht)).continuousAt).comp_continuousWithinAt (hf t ht)

theorem artin_galois_mem_of_cont_lem_2 {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = g t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = g t :=
  Set.EqOn.of_subset_closure h hf hg Set.Ioo_subset_Icc_self
    (closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)).symm.subset

theorem cont_eq_of_poly_lem (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => p.evalEval z.1 z.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => (Polynomial.monomial n a).evalEval z.1 z.2) =
        fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [Polynomial.evalEval, Polynomial.eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem artin_galois_mem_of_cont_lem_8 (h_step_hyp_39536 : PolynomialRingsNs360.J.IsPolyIffPred) (N : ℕ) (f g : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, IsPolynomialRingsExistsPred266 N (f t) (g t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPolynomialRingsExistsPred266 N (f t) (g t) := by
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (h (1 / 2) ⟨by norm_num, by norm_num⟩) (PolynomialRingsNs360.polynomial_rings_eq_lem_5200 _ _)
    · exact h0
  obtain ⟨Φ, -, hΦ⟩ := h_step_hyp_39536 N hN
  have hc : ContinuousOn (fun t => Φ.evalEval (f t) (g t)) (Set.Icc 0 1) :=
    (cont_eq_of_poly_lem Φ).comp_continuousOn (hf.prodMk hg)
  have h2 := artin_galois_mem_of_cont_lem_2 hc continuousOn_const (fun t ht => (hΦ _ _).2 (h t ht))
  intro t ht
  exact (hΦ _ _).1 (h2 t ht)

theorem artin_galois_mem_of_cont_lem_6 {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ s s' : ArtinGaloisStruct74, f s = f s') : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 := by
  have s0 : ArtinGaloisStruct74 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 := artin_galois_mem_of_cont_lem_2 hf continuousOn_const (fun t ht => h ⟨t, ht⟩ s0)
  intro t ht
  rw [h2 t ht, h2 0 ⟨le_rfl, zero_le_one⟩]

theorem artin_galois_iff_lem_860 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (a : F) :
    a ∈ (AlgebraicIndependent.matroid C F).closure S ↔
      IsAlgebraic (IntermediateField.adjoin C S) a := by
  rw [AlgebraicIndependent.matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  exact Iff.rfl

theorem artin_galois_mem_lem_230 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u : F)
    (hu : u ∈ IntermediateField.adjoin C S) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [artin_galois_iff_lem_860]
  exact isAlgebraic_algebraMap (⟨u, hu⟩ : IntermediateField.adjoin C S)

theorem artin_galois_mem_lem_430 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u A B : F)
    (hA : A ∈ IntermediateField.adjoin C S) (hB : B ∈ IntermediateField.adjoin C S)
    (hAB : A ≠ 0 ∨ B ≠ 0) (h : A * u = B) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  have h_ne_zero_hyp_1368 : A ≠ 0 := by
    intro h0
    rcases hAB with h' | h'
    · exact h' h0
    · exact h' (by rw [← h, h0, zero_mul])
  have hu : u = B / A := (eq_div_iff h_ne_zero_hyp_1368).2 (by rw [mul_comm]; exact h)
  apply artin_galois_mem_lem_230
  rw [hu]
  exact div_mem hB hA

theorem artin_galois_mem_lem_916 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u c2 c1 c0 : F)
    (h2 : c2 ∈ IntermediateField.adjoin C S) (h1 : c1 ∈ IntermediateField.adjoin C S)
    (h0 : c0 ∈ IntermediateField.adjoin C S) (norm_le_lem_26 : c2 ≠ 0)
    (h : c2 * u ^ 2 + c1 * u + c0 = 0) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [artin_galois_iff_lem_860]
  set E := IntermediateField.adjoin C S
  refine ⟨Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) * Polynomial.X +
    Polynomial.C (⟨c0, h0⟩ : E), ?_, ?_⟩
  · intro hp
    have h3 : (Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) *
        Polynomial.X + Polynomial.C (⟨c0, h0⟩ : E)).coeff 2 = (⟨c2, h2⟩ : E) := by
      simp
    rw [hp, Polynomial.coeff_zero] at h3
    exact norm_le_lem_26 (by simpa using congrArg Subtype.val h3.symm)
  · simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      IntermediateField.algebraMap_apply]
    exact h

theorem artin_galois_not_of_mvpoly_poly_lem_2 {C F : Type} [Field C] [Field F] [Algebra C F] {u v : F} (huv : u ≠ v)
    (hI : (AlgebraicIndependent.matroid C F).Indep {u, v}) (H : MvPolynomial (Fin 2) C)
    (hH : H ≠ 0) (h : MvPolynomial.aeval ![u, v] H = 0) : False := by
  have hi : AlgebraicIndependent C ((↑) : ({u, v} : Set F) → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp hI
  let f : Fin 2 → ({u, v} : Set F) := ![⟨u, by simp⟩, ⟨v, by simp⟩]
  have hf : Function.Injective f := by
    intro a b hab
    have core_arithmetic_eq_lem_15176 := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd core_arithmetic_eq_lem_15176 huv
    · exact absurd core_arithmetic_eq_lem_15176.symm huv
    · rfl
  have hcomp : ((↑) : ({u, v} : Set F) → F) ∘ f = ![u, v] := artin_galois_eq_lem_364 _ _ _ rfl rfl
  have h2 : MvPolynomial.aeval ((↑) : ({u, v} : Set F) → F) (MvPolynomial.rename f H) = 0 := by
    rw [MvPolynomial.aeval_rename, hcomp]
    exact h
  have h3 := (algebraicIndependent_iff.1 hi) _ h2
  exact hH (MvPolynomial.rename_injective f hf (by rw [h3, map_zero]))

theorem artin_galois_le_of_mvpoly_poly_lem_62 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0) :
    TensorLiouvilleNs66.artinGaloisDef_56 C S ≤ 1 := by
  by_contra hlt
  have h2 : (2 : ℕ∞) ≤ TensorLiouvilleNs66.artinGaloisDef_56 C S := by
    have h1 : (1 : ℕ∞) < TensorLiouvilleNs66.artinGaloisDef_56 C S := lt_of_not_ge hlt
    have h3 := Order.add_one_le_of_lt h1
    rwa [one_add_one_eq_two] at h3
  obtain ⟨I, hIS, hI, hIc⟩ := Matroid.le_eRk_iff.1 h2
  obtain ⟨u, v, huv, rfl⟩ := Set.encard_eq_two.1 hIc
  obtain ⟨H, hH, h_ne_zero_hyp_280⟩ := h u (hIS (by simp)) v (hIS (by simp)) huv
  exact artin_galois_not_of_mvpoly_poly_lem_2 huv hI H hH h_ne_zero_hyp_280

theorem mvpoly_poly_ne_zero_lem_118 {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : TensorLiouvilleNs66.artinGaloisDef_56 C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · subst huv
    refine ⟨MvPolynomial.X 0 - MvPolynomial.X 1, ?_, by simp⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → C)) h0
    simp at h1
  · by_contra coeff_ne_zero_of_val_lem
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro p hp
      by_contra hp0
      exact coeff_ne_zero_of_val_lem ⟨p, hp0, hp⟩
    have hr : Set.range ![u, v] = {u, v} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hI : (AlgebraicIndependent.matroid C F).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact hind.to_subtype_range' hr
    have h1 := hI.encard_le_eRk_of_subset subset_rfl
    rw [Set.encard_pair huv] at h1
    have h2 : (2 : ℕ∞) ≤ 1 := h1.trans h
    exact absurd h2 (by norm_num)

theorem mvpoly_poly_ne_zero_lem_122 {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (H : MvPolynomial (Fin 2) C) (hH : H ≠ 0)
    (h : MvPolynomial.aeval ![algebraMap C F c * u, algebraMap C F c * v] H = 0) :
    ∃ H' : MvPolynomial (Fin 2) C, H' ≠ 0 ∧ MvPolynomial.aeval ![u, v] H' = 0 := by
  refine ⟨MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) H, ?_, ?_⟩
  · intro h0
    apply hH
    have h1 := congrArg (MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ * MvPolynomial.X j)) h0
    rw [MvPolynomial.bind₁_bind₁, map_zero] at h1
    have coreArithmeticDef_2274 : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ *
        MvPolynomial.X j) (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
      funext j
      rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
        ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
    rw [coreArithmeticDef_2274, MvPolynomial.bind₁_X_left, AlgHom.id_apply] at h1
    exact h1
  · rw [MvPolynomial.aeval_bind₁]
    have hf : (fun j : Fin 2 => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X j)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      apply artin_galois_eq_lem_364 <;> simp
    rw [hf]
    exact h

theorem mvpoly_poly_eq_zero_lem_108 (h_step_hyp_61334 : IsAbsNeZeroPred66) (linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ) [Countable linear_recurrence_eq_lem_476] {n : ℕ}
    (IsDetIffPred4 : Fin n → CombinatoricsGraphNs1064) :
    ∃ s0 : ArtinGaloisStruct74, ∀ p : MvPolynomial (Fin n) linear_recurrence_eq_lem_476,
      MvPolynomial.aeval (fun i => (IsDetIffPred4 i : ArtinGaloisStruct74 → ℂ) s0) p = 0 →
        ∀ s : ArtinGaloisStruct74, MvPolynomial.aeval (fun i => (IsDetIffPred4 i : ArtinGaloisStruct74 → ℂ) s) p = 0 := by
  let sum_le_lem_864 : MvPolynomial (Fin n) linear_recurrence_eq_lem_476 → CombinatoricsGraphNs1064 := fun p =>
    MvPolynomial.aeval IsDetIffPred4 (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ) p)
  have hfp : ∀ p s, (sum_le_lem_864 p : ArtinGaloisStruct74 → ℂ) s = MvPolynomial.aeval (fun i => (IsDetIffPred4 i : ArtinGaloisStruct74 → ℂ) s) p := by
    intro p s
    simp only [sum_le_lem_864]
    rw [mvpoly_poly_eq_lem_2558, MvPolynomial.eval_map, MvPolynomial.aeval_def]
  haveI : Countable (MvPolynomial (Fin n) linear_recurrence_eq_lem_476) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let ArtinGaloisNs2700 : Set ArtinGaloisStruct74 := ⋃ p ∈ {p : MvPolynomial (Fin n) linear_recurrence_eq_lem_476 | sum_le_lem_864 p ≠ 0},
    {s | (sum_le_lem_864 p : ArtinGaloisStruct74 → ℂ) s = 0}
  have h_step_hyp_61488 : ArtinGaloisNs2700.Countable :=
    Set.Countable.biUnion (Set.to_countable _) (fun p hp =>
      h_step_hyp_61334 (sum_le_lem_864 p : ArtinGaloisStruct74 → ℂ) (sum_le_lem_864 p).2 (fun h => hp (Subtype.ext h)))
  have hunc : ¬ (Set.univ : Set ArtinGaloisStruct74).Countable := by
    intro h
    have h1 := Cardinal.mk_Ioo_real (a := 0) (b := 1) (by norm_num)
    have h2 : Cardinal.mk ArtinGaloisStruct74 ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.2 (Set.countable_univ_iff.1 h)
    rw [h1] at h2
    exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)
  obtain ⟨s0, hs0⟩ : ∃ s0 : ArtinGaloisStruct74, s0 ∉ ArtinGaloisNs2700 := by
    by_contra hc
    push_neg at hc
    exact hunc (h_step_hyp_61488.mono (fun s _ => hc s))
  refine ⟨s0, fun p hp s => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  have hp0 : sum_le_lem_864 p ≠ 0 := by
    intro h
    apply coeff_ne_zero_of_val_lem
    rw [← hfp, h]
    rfl
  exact hs0 (Set.mem_biUnion hp0 (by show (sum_le_lem_864 p : ArtinGaloisStruct74 → ℂ) s0 = 0; rw [hfp]; exact hp))

theorem mvpoly_poly_eq_lem_1634 [IsDomain CombinatoricsGraphNs1064] (linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ) {n : ℕ}
    (y : Fin n → FractionRing CombinatoricsGraphNs1064) (p : MvPolynomial (Fin n) linear_recurrence_eq_lem_476) :
    MvPolynomial.aeval y p = MvPolynomial.aeval y (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ) p) :=
  (MvPolynomial.aeval_map_algebraMap ℂ y p).symm

theorem artin_galois_prop_lem_164 (K0 : IntermediateField ℚ ℂ) (hFG : K0.FG) {n : ℕ} (wittSubspaceDef_836 : Fin n → ℂ)
    (J : Finset (Fin n)) : Countable (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) := by
  obtain ⟨S, hS⟩ := hFG
  have hK0 : (K0 : Set ℂ).Countable := by
    have h := artin_galois_prop_lem_2266 (F := ℚ) (S : Set ℂ) S.countable_toSet
    rw [hS] at h
    exact Set.countable_coe_iff.1 h
  have hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
    (Algebraic.countable ℚ ℂ).mono (fun x hx => (mem_algebraicClosure_iff).1 hx)
  exact artin_galois_prop_lem_2266 (F := ℚ) _ ((hQb.union hK0).union ((Set.toFinite _).image wittSubspaceDef_836).countable)

theorem artin_galois_prop_lem_822 (linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ)
    (hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ linear_recurrence_eq_lem_476) (x y : ℂ)
    (h : IsAlgebraic (IntermediateField.adjoin AlgebraicNumbers ({x} : Set ℂ)) y) :
    IsAlgebraic (IntermediateField.adjoin linear_recurrence_eq_lem_476 ({x} : Set ℂ)) y := by
  have hle : ∀ u ∈ IntermediateField.adjoin AlgebraicNumbers ({x} : Set ℂ),
      u ∈ IntermediateField.adjoin linear_recurrence_eq_lem_476 ({x} : Set ℂ) := by
    intro u hu
    have e1 := IntermediateField.restrictScalars_adjoin (F := ℚ)
      (algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) ({x} : Set ℂ)
    have e2 := IntermediateField.restrictScalars_adjoin (F := ℚ) linear_recurrence_eq_lem_476 ({x} : Set ℂ)
    have h1 : u ∈ IntermediateField.adjoin ℚ
        (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ {x}) := by
      rw [← e1]
      exact hu
    have h2 : u ∈ IntermediateField.adjoin ℚ ((linear_recurrence_eq_lem_476 : Set ℂ) ∪ {x}) := by
      refine IntermediateField.adjoin.mono _ _ _ ?_ h1
      intro v core_arithmetic_eq_lem_15176
      rcases core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
      · left
        exact hQb core_arithmetic_eq_lem_15176
      · right
        exact core_arithmetic_eq_lem_15176
    rw [← e2] at h2
    exact h2
  let φ : IntermediateField.adjoin AlgebraicNumbers ({x} : Set ℂ) →+* IntermediateField.adjoin linear_recurrence_eq_lem_476 ({x} : Set ℂ) :=
    { toFun := fun u => ⟨u, hle u u.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin AlgebraicNumbers ({x} : Set ℂ))
      (IntermediateField.adjoin linear_recurrence_eq_lem_476 ({x} : Set ℂ)) := φ.toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin AlgebraicNumbers ({x} : Set ℂ))
      (IntermediateField.adjoin linear_recurrence_eq_lem_476 ({x} : Set ℂ)) ℂ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact h.tower_top (IntermediateField.adjoin linear_recurrence_eq_lem_476 ({x} : Set ℂ))

theorem artin_galois_eq_lem_4724 [IsDomain CombinatoricsGraphNs1064] (D : Derivation ℂ (FractionRing CombinatoricsGraphNs1064) (FractionRing CombinatoricsGraphNs1064))
    (hD : ∀ f : CombinatoricsGraphNs1064, ∃ g : CombinatoricsGraphNs1064, (g : ArtinGaloisStruct74 → ℂ) = matrix_det_sum_eq_lem f ∧
      D (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) f) = algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) g)
    (f u w : CombinatoricsGraphNs1064) (h : ∀ s, matrix_det_sum_eq_lem f s = matrix_det_sum_eq_lem u s * (w : ArtinGaloisStruct74 → ℂ) s) :
    D (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) f) =
      D (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) u) * algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) w := by
  obtain ⟨convexMeasureDef_320, hgf, hDf⟩ := hD f
  obtain ⟨det_eq_lem_344, hgu, h_step_hyp_36800⟩ := hD u
  have hg : convexMeasureDef_320 = det_eq_lem_344 * w := by
    apply Subtype.ext
    funext s
    show (convexMeasureDef_320 : ArtinGaloisStruct74 → ℂ) s = (det_eq_lem_344 : ArtinGaloisStruct74 → ℂ) s * (w : ArtinGaloisStruct74 → ℂ) s
    rw [hgf, hgu]
    exact h s
  rw [hDf, h_step_hyp_36800, hg, map_mul]

theorem artin_galois_eq_lem_6852 [IsDomain CombinatoricsGraphNs1064] (Q R X : CombinatoricsGraphNs1064) (hQR : ∀ s, (Q : ArtinGaloisStruct74 → ℂ) s ^ 3 ≠ (R : ArtinGaloisStruct74 → ℂ) s ^ 2)
    (hX : ∀ s, 1728 * (Q : ArtinGaloisStruct74 → ℂ) s ^ 3 / ((Q : ArtinGaloisStruct74 → ℂ) s ^ 3 - (R : ArtinGaloisStruct74 → ℂ) s ^ 2) =
      (X : ArtinGaloisStruct74 → ℂ) s) (s0 : ArtinGaloisStruct74) :
    1728 * algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) Q ^ 3 /
        (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) Q ^ 3 - algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) R ^ 2) =
      algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) X := by
  have h_eq_hyp_7330 := IsFractionRing.injective CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)
  have hden : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) Q ^ 3 - algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) R ^ 2 ≠ 0 := by
    rw [← map_pow, ← map_pow, ← map_sub]
    intro h0
    have h1 : Q ^ 3 - R ^ 2 = 0 := h_eq_hyp_7330 (by rw [h0, map_zero])
    have h2 := congrArg (fun f : CombinatoricsGraphNs1064 => (f : ArtinGaloisStruct74 → ℂ) s0) h1
    simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.sub_apply, Pi.pow_apply,
      ZeroMemClass.coe_zero, Pi.zero_apply] at h2
    exact hQR s0 (sub_eq_zero.1 h2)
  rw [div_eq_iff hden]
  have h3 : (1728 : CombinatoricsGraphNs1064) * Q ^ 3 = X * (Q ^ 3 - R ^ 2) := by
    apply Subtype.ext
    funext s
    have hs := hX s
    have hd : (Q : ArtinGaloisStruct74 → ℂ) s ^ 3 - (R : ArtinGaloisStruct74 → ℂ) s ^ 2 ≠ 0 := sub_ne_zero.2 (hQR s)
    rw [div_eq_iff hd] at hs
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.mul_apply,
      Pi.sub_apply, Pi.pow_apply]
    rw [← hs]
    rfl
  have h4 := congrArg (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)) h3
  simp only [map_mul, map_sub, map_pow, map_ofNat] at h4
  exact h4

theorem matrix_linear_prop_of_prime_lem_22 {n : ℕ} (U : Finset (Fin n)) (PolynomialRingsNs756 : Fin n → Fin n → Prop)
    (hsymm : ∀ i k, PolynomialRingsNs756 i k → PolynomialRingsNs756 k i) (hrefl : ∀ i, PolynomialRingsNs756 i i) :
    ∃ T1 : Finset (Fin n), T1 ⊆ U ∧ (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ¬ PolynomialRingsNs756 i k) ∧
      ∀ i ∈ U, ∃ k ∈ T1, PolynomialRingsNs756 i k := by
  classical
  let P : Finset (Finset (Fin n)) :=
    U.powerset.filter (fun A => ∀ i ∈ A, ∀ k ∈ A, i ≠ k → ¬ PolynomialRingsNs756 i k)
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨T1, h_step_hyp_26584, hmax⟩ := Finset.exists_max_image P Finset.card hP
  simp only [P, Finset.mem_filter, Finset.mem_powerset] at h_step_hyp_26584
  refine ⟨T1, h_step_hyp_26584.1, h_step_hyp_26584.2, fun i hi => ?_⟩
  by_cases h_mem_hyp_4128 : i ∈ T1
  · exact ⟨i, h_mem_hyp_4128, hrefl i⟩
  by_contra hno
  push_neg at hno
  have h_mem_hyp_2722 : insert i T1 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hi h_step_hyp_26584.1, fun x hx y hy hxy => ?_⟩
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hno y hy
    · exact fun h => hno x hx (hsymm _ _ h)
    · exact h_step_hyp_26584.2 x hx y hy hxy
  have h1 := hmax _ h_mem_hyp_2722
  rw [Finset.card_insert_of_notMem h_mem_hyp_4128] at h1
  omega


section gen
variable [IsDomain CombinatoricsGraphNs1064] [FaithfulSMul ℂ (FractionRing CombinatoricsGraphNs1064)]

theorem artin_galois_prop_lem_1078 (S : Set (FractionRing CombinatoricsGraphNs1064)) (p q r s w v : CombinatoricsGraphNs1064) (s0 : ArtinGaloisStruct74)
    (hp : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) s ∈ IntermediateField.adjoin ℂ S)
    (hw : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) w ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = v * (r * w + s))
    (diff_det_eq_of_matrix_lem_6 : (p : ArtinGaloisStruct74 → ℂ) s0 * (s : ArtinGaloisStruct74 → ℂ) s0 - (q : ArtinGaloisStruct74 → ℂ) s0 * (r : ArtinGaloisStruct74 → ℂ) s0 ≠ 0) :
    algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing CombinatoricsGraphNs1064)).closure S := by
  have h_eq_hyp_7330 := IsFractionRing.injective CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)
  have hA : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (r * w + s) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hr hw) hs
  have hB : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (p * w + q) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hp hw) hq
  refine artin_galois_mem_lem_430 S _ _ _ hA hB ?_ ?_
  · by_contra hc
    push_neg at hc
    obtain ⟨h_ne_zero_hyp_1368, hB0⟩ := hc
    have hA1 : (r : ArtinGaloisStruct74 → ℂ) s0 * (w : ArtinGaloisStruct74 → ℂ) s0 + (s : ArtinGaloisStruct74 → ℂ) s0 = 0 :=
      congrArg (fun f : CombinatoricsGraphNs1064 => (f : ArtinGaloisStruct74 → ℂ) s0) (h_eq_hyp_7330 (h_ne_zero_hyp_1368.trans (map_zero _).symm))
    have hB1 : (p : ArtinGaloisStruct74 → ℂ) s0 * (w : ArtinGaloisStruct74 → ℂ) s0 + (q : ArtinGaloisStruct74 → ℂ) s0 = 0 :=
      congrArg (fun f : CombinatoricsGraphNs1064 => (f : ArtinGaloisStruct74 → ℂ) s0) (h_eq_hyp_7330 (hB0.trans (map_zero _).symm))
    apply diff_det_eq_of_matrix_lem_6
    linear_combination ((p : ArtinGaloisStruct74 → ℂ) s0) * hA1 - ((r : ArtinGaloisStruct74 → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)) (by rw [hm]; exact mul_comm _ _)

theorem artin_galois_prop_lem_926 (S : Set (FractionRing CombinatoricsGraphNs1064)) (p q r s v : CombinatoricsGraphNs1064) (s0 : ArtinGaloisStruct74)
    (hp : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * v + q = v * (r * v + s)) (hr0 : (r : ArtinGaloisStruct74 → ℂ) s0 ≠ 0) :
    algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing CombinatoricsGraphNs1064)).closure S := by
  have h_eq_hyp_7330 := IsFractionRing.injective CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)
  refine artin_galois_mem_lem_916 S _ (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) r)
    (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) s - algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) p)
    (- algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) q) hr (sub_mem hs hp) (neg_mem hq) ?_ ?_
  · intro h0
    exact hr0 (congrArg (fun f : CombinatoricsGraphNs1064 => (f : ArtinGaloisStruct74 → ℂ) s0) (h_eq_hyp_7330 (h0.trans (map_zero _).symm)))
  · have h2 := congrArg (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)) hm
    simp only [map_add, map_mul] at h2
    linear_combination (-1 : FractionRing CombinatoricsGraphNs1064) * h2

theorem artin_galois_prop_lem_1440 (S : Set (FractionRing CombinatoricsGraphNs1064)) (p q r s w : CombinatoricsGraphNs1064) (c : ℂ) (s0 : ArtinGaloisStruct74)
    (hp : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = algebraMap ℂ CombinatoricsGraphNs1064 c * (r * w + s))
    (diff_det_eq_of_matrix_lem_6 : (p : ArtinGaloisStruct74 → ℂ) s0 * (s : ArtinGaloisStruct74 → ℂ) s0 - (q : ArtinGaloisStruct74 → ℂ) s0 * (r : ArtinGaloisStruct74 → ℂ) s0 ≠ 0) :
    algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) w ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing CombinatoricsGraphNs1064)).closure S := by
  have h_eq_hyp_7330 := IsFractionRing.injective CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)
  have hc : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (algebraMap ℂ CombinatoricsGraphNs1064 c) ∈ IntermediateField.adjoin ℂ S := by
    rw [← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ _
  have hA : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (p - algebraMap ℂ CombinatoricsGraphNs1064 c * r) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem hp (mul_mem hc hr)
  have hB : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (algebraMap ℂ CombinatoricsGraphNs1064 c * s - q) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem (mul_mem hc hs) hq
  refine artin_galois_mem_lem_430 S _ _ _ hA hB ?_ ?_
  · by_contra hcon
    push_neg at hcon
    obtain ⟨h_ne_zero_hyp_1368, hB0⟩ := hcon
    have hA1 : (p : ArtinGaloisStruct74 → ℂ) s0 - c * (r : ArtinGaloisStruct74 → ℂ) s0 = 0 :=
      congrArg (fun f : CombinatoricsGraphNs1064 => (f : ArtinGaloisStruct74 → ℂ) s0) (h_eq_hyp_7330 (h_ne_zero_hyp_1368.trans (map_zero _).symm))
    have hB1 : c * (s : ArtinGaloisStruct74 → ℂ) s0 - (q : ArtinGaloisStruct74 → ℂ) s0 = 0 :=
      congrArg (fun f : CombinatoricsGraphNs1064 => (f : ArtinGaloisStruct74 → ℂ) s0) (h_eq_hyp_7330 (hB0.trans (map_zero _).symm))
    apply diff_det_eq_of_matrix_lem_6
    linear_combination ((s : ArtinGaloisStruct74 → ℂ) s0) * hA1 + ((r : ArtinGaloisStruct74 → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)) (by linear_combination hm)

end gen

theorem artin_galois_prop_of_mvpoly_poly_lem_42 [IsDomain CombinatoricsGraphNs1064] [FaithfulSMul ℂ (FractionRing CombinatoricsGraphNs1064)] {n : ℕ} (T CoreArithmeticNs782 : Finset (Fin n)) (a : Fin n → Fin n)
    (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)) (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (z : ℝ → Fin n → ℂ) (wittSubspaceDef_836 : Fin n → ℂ) (h_eq_hyp_9522 : WittSubspaceNs8 T CoreArithmeticNs782 a wittSubspaceDef_836) (h_step_hyp_40584 : IsMvpolyPolyCoeffEqZeroPred2 PolynomialRingsNs1066 a CoreArithmeticNs782 g z)
    (J : Finset (Fin n)) (matrix_eq_zero_lem_168 : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
    (Z : Fin n → CombinatoricsGraphNs1064) (IsConvexMeasureExistsPred82 : ∀ i s, (Z i : ArtinGaloisStruct74 → ℂ) s = z s i) :
    ∃ S : Set (FractionRing CombinatoricsGraphNs1064),
      TensorLiouvilleNs66.artinGaloisDef_56 ℂ S ≤ 1 + ((T.card - ((J \ CoreArithmeticNs782).image a).card : ℕ) : ℕ∞) ∧
      ∀ i, algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (Z i) ∈
        (AlgebraicIndependent.matroid ℂ (FractionRing CombinatoricsGraphNs1064)).closure S := by
  classical
  obtain ⟨hgA, -, -, matrix_linear_exists_lem_288, hH⟩ := h_step_hyp_40584
  obtain ⟨-, h_step_hyp_58332, -, hoff⟩ := h_eq_hyp_9522
  have hIoo : ∀ s : ArtinGaloisStruct74, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : ArtinGaloisStruct74 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h_eq_hyp_7330 := IsFractionRing.injective CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing CombinatoricsGraphNs1064)
  let MatrixLinearNs556 : Fin n → Fin 2 → Fin 2 → CombinatoricsGraphNs1064 := fun i r s =>
    ⟨fun u => g u i r s, artin_galois_mem_of_analytic_lem _ (hgA i r s).2⟩
  let h_step_hyp_33066 : Set (FractionRing CombinatoricsGraphNs1064) :=
    Set.range (fun q : Fin n × Fin 2 × Fin 2 => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs556 q.1 q.2.1 q.2.2))
  let X := (J \ CoreArithmeticNs782).image a
  let PolynomialRingsNs988 : Set (FractionRing CombinatoricsGraphNs1064) := (fun k => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (Z k)) '' ↑(T \ X)
  have h_le_hyp_470 : X ⊆ T := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    exact (hoff j (Finset.mem_sdiff.1 hj).2).1
  have h_step_hyp_61138 : ∀ S : Set (FractionRing CombinatoricsGraphNs1064), h_step_hyp_33066 ⊆ S → ∀ i r s,
      algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs556 i r s) ∈ IntermediateField.adjoin ℂ S :=
    fun S hS i r s => IntermediateField.subset_adjoin ℂ S (hS ⟨(i, r, s), rfl⟩)
  have h_step_hyp_7210 : ∀ i, MatrixLinearNs556 i 0 0 * Z (a i) + MatrixLinearNs556 i 0 1 = Z i * (MatrixLinearNs556 i 1 0 * Z (a i) + MatrixLinearNs556 i 1 1) := by
    intro i
    apply Subtype.ext
    funext s
    show g s i 0 0 * (Z (a i) : ArtinGaloisStruct74 → ℂ) s + g s i 0 1 =
      (Z i : ArtinGaloisStruct74 → ℂ) s * (g s i 1 0 * (Z (a i) : ArtinGaloisStruct74 → ℂ) s + g s i 1 1)
    rw [IsConvexMeasureExistsPred82, IsConvexMeasureExistsPred82]
    exact ((matrix_linear_exists_lem_288 s (hIoo s)).2 i).2.2.1
  have diff_det_eq_of_matrix_lem_6 : ∀ i (s : ArtinGaloisStruct74), g s i 0 0 * g s i 1 1 - g s i 0 1 * g s i 1 0 ≠ 0 := by
    intro i s
    rw [← Matrix.det_fin_two]
    exact ((matrix_linear_exists_lem_288 s (hIoo s)).2 i).2.1
  have hdet' : ∀ i, (MatrixLinearNs556 i 0 0 : ArtinGaloisStruct74 → ℂ) s0 * (MatrixLinearNs556 i 1 1 : ArtinGaloisStruct74 → ℂ) s0 -
      (MatrixLinearNs556 i 0 1 : ArtinGaloisStruct74 → ℂ) s0 * (MatrixLinearNs556 i 1 0 : ArtinGaloisStruct74 → ℂ) s0 ≠ 0 := fun i => diff_det_eq_of_matrix_lem_6 i s0
  have matrixLinearDef_1242 : ∀ i, ∀ S : Set (FractionRing CombinatoricsGraphNs1064), h_step_hyp_33066 ⊆ S →
      algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (Z (a i)) ∈ S →
        algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (Z i) ∈ M.closure S := fun i S h_step_hyp_45194 hZS =>
    artin_galois_prop_lem_1078 S _ _ _ _ _ _ s0 (h_step_hyp_61138 S h_step_hyp_45194 _ _ _) (h_step_hyp_61138 S h_step_hyp_45194 _ _ _) (h_step_hyp_61138 S h_step_hyp_45194 _ _ _)
      (h_step_hyp_61138 S h_step_hyp_45194 _ _ _) (IntermediateField.subset_adjoin ℂ S hZS) (h_step_hyp_7210 i) (hdet' i)
  have abs_eq_lem_1044 : ∀ i ∈ CoreArithmeticNs782, ∀ S : Set (FractionRing CombinatoricsGraphNs1064), h_step_hyp_33066 ⊆ S →
      algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (Z i) ∈ M.closure S := by
    intro i hi S h_step_hyp_45194
    have hm := h_step_hyp_7210 i
    rw [h_step_hyp_58332 i hi] at hm
    exact artin_galois_prop_lem_926 S _ _ _ _ _ s0 (h_step_hyp_61138 S h_step_hyp_45194 _ _ _) (h_step_hyp_61138 S h_step_hyp_45194 _ _ _) (h_step_hyp_61138 S h_step_hyp_45194 _ _ _)
      (h_step_hyp_61138 S h_step_hyp_45194 _ _ _) hm (((matrix_linear_exists_lem_288 s0 (hIoo s0)).2 i).2.2.2 hi)
  have hjc : ∀ j ∈ J, j ∉ CoreArithmeticNs782 → ∀ S : Set (FractionRing CombinatoricsGraphNs1064), h_step_hyp_33066 ⊆ S →
      algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (Z (a j)) ∈ M.closure S := by
    intro j hj _ S h_step_hyp_45194
    have hconst : Z j = algebraMap ℂ CombinatoricsGraphNs1064 (z 0 j) := by
      apply Subtype.ext
      funext s
      show (Z j : ArtinGaloisStruct74 → ℂ) s = z 0 j
      rw [IsConvexMeasureExistsPred82]
      exact (matrix_eq_zero_lem_168 j).1 hj s (hIoo s)
    have hm := h_step_hyp_7210 j
    rw [hconst] at hm
    exact artin_galois_prop_lem_1440 S _ _ _ _ _ _ s0 (h_step_hyp_61138 S h_step_hyp_45194 _ _ _) (h_step_hyp_61138 S h_step_hyp_45194 _ _ _) (h_step_hyp_61138 S h_step_hyp_45194 _ _ _)
      (h_step_hyp_61138 S h_step_hyp_45194 _ _ _) hm (hdet' j)
  have h_step_hyp_25990 : ∀ i, algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (Z i) ∈ M.closure (h_step_hyp_33066 ∪ PolynomialRingsNs988) := by
    intro i
    by_cases hi : i ∈ CoreArithmeticNs782
    · exact abs_eq_lem_1044 i hi _ Set.subset_union_left
    · obtain ⟨h_step_hyp_25766, -, -⟩ := hoff i hi
      have h_step_hyp_42240 : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (Z (a i)) ∈ M.closure (h_step_hyp_33066 ∪ PolynomialRingsNs988) := by
        by_cases hX : a i ∈ X
        · obtain ⟨j, hj, h_ne_hyp_46⟩ := Finset.mem_image.1 hX
          rw [Finset.mem_sdiff] at hj
          rw [← h_ne_hyp_46]
          exact hjc j hj.1 hj.2 _ Set.subset_union_left
        · exact M.subset_closure _ (Set.subset_univ _)
            (Or.inr ⟨a i, Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨h_step_hyp_25766, hX⟩), rfl⟩)
      have h1 := matrixLinearDef_1242 i (h_step_hyp_33066 ∪ {algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (Z (a i))})
        Set.subset_union_left (Or.inr rfl)
      exact M.closure_subset_closure_of_subset_closure
        (Set.union_subset (Set.subset_union_left.trans (M.subset_closure _ (Set.subset_univ _)))
          (Set.singleton_subset_iff.2 h_step_hyp_42240)) h1
  have val_fld_2938 : TensorLiouvilleNs66.artinGaloisDef_56 ℂ h_step_hyp_33066 ≤ 1 := by
    apply artin_galois_le_of_mvpoly_poly_lem_62
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _
    obtain ⟨H, h_ne_zero_hyp_280, h_mem_hyp_2294⟩ := hH p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2
    exact ⟨H, h_ne_zero_hyp_280, (mvpoly_poly_eq_zero_lem_88 _ _ H).2 (fun s => h_mem_hyp_2294 s (hIoo s))⟩
  have h_le_hyp_12500 : TensorLiouvilleNs66.artinGaloisDef_56 ℂ PolynomialRingsNs988 ≤ ((T.card - X.card : ℕ) : ℕ∞) := by
    refine (M.eRk_le_encard PolynomialRingsNs988).trans ((Set.encard_image_le _ _).trans ?_)
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_sdiff_of_subset h_le_hyp_470]
  refine ⟨h_step_hyp_33066 ∪ PolynomialRingsNs988, ?_, h_step_hyp_25990⟩
  calc TensorLiouvilleNs66.artinGaloisDef_56 ℂ (h_step_hyp_33066 ∪ PolynomialRingsNs988) ≤ TensorLiouvilleNs66.artinGaloisDef_56 ℂ h_step_hyp_33066 + TensorLiouvilleNs66.artinGaloisDef_56 ℂ PolynomialRingsNs988 := M.eRk_union_le_eRk_add_eRk _ _
    _ ≤ 1 + ((T.card - X.card : ℕ) : ℕ∞) := add_le_add val_fld_2938 h_le_hyp_12500

theorem artin_galois_prop_of_mvpoly_poly_lem_282 [IsDomain CombinatoricsGraphNs1064] [FaithfulSMul ℂ (FractionRing CombinatoricsGraphNs1064)] (h_step_hyp_43826 : TensorLiouvilleNs66.ComplexAnalyticStruct14) (h_step_hyp_38544 : IsArtinGaloisExistsPred388)
    (h_step_hyp_53540 : ArtinGaloisNs2846) (val_fld_5822 : PolynomialRingsNs120) (h_step_hyp_39536 : PolynomialRingsNs360.J.IsPolyIffPred) (hJ1 : PolynomialRingsNs360.P.ConvexMeasureNs1344) {n : ℕ} (T CoreArithmeticNs782 : Finset (Fin n))
    (a : Fin n → Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (wittSubspaceDef_836 : Fin n → ℂ)
    (h_eq_hyp_9522 : WittSubspaceNs8 T CoreArithmeticNs782 a wittSubspaceDef_836) (h_step_hyp_40584 : IsMvpolyPolyCoeffEqZeroPred2 PolynomialRingsNs1066 a CoreArithmeticNs782 g z) (J : Finset (Fin n))
    (matrix_eq_zero_lem_168 : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) (T1 : Finset (Fin n))
    (h_disjoint_hyp_18 : Disjoint T1 J) (h_nonempty_hyp_6 : T1.Nonempty)
    (h_eq_hyp_6708 : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPolynomialRingsExistsPred266 N (TensorLiouvilleNs66.artinGaloisDef_834 (z t i)) (TensorLiouvilleNs66.artinGaloisDef_834 (z t k)))
    (Z IsDetIffPred4 : Fin n → CombinatoricsGraphNs1064) (IsConvexMeasureExistsPred82 : ∀ i s, (Z i : ArtinGaloisStruct74 → ℂ) s = z s i)
    (h_step_hyp_62782 : ∀ i s, (IsDetIffPred4 i : ArtinGaloisStruct74 → ℂ) s = TensorLiouvilleNs66.artinGaloisDef_834 (z s i)) :
    (T1.card : ℕ∞) ≤ ((T.card - ((J \ CoreArithmeticNs782).image a).card : ℕ) : ℕ∞) +
      TensorLiouvilleNs66.artinGaloisDef_56 ℂ ((fun i => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsDetIffPred4 i)) '' ↑T1) := by
  classical
  have h_eq_hyp_8106 := h_step_hyp_40584
  obtain ⟨-, h_mem_hyp_1534, -, matrix_linear_exists_lem_288, -⟩ := h_step_hyp_40584
  have core_arithmetic_eq_of_has_deriv_lem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((matrix_linear_exists_lem_288 t ht).2 i).1
  have hIoo : ∀ s : ArtinGaloisStruct74, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : ArtinGaloisStruct74 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h_eq_hyp_7330 := IsFractionRing.injective CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing CombinatoricsGraphNs1064)
  have hz : ∀ i (s : ArtinGaloisStruct74), 0 < ((Z i : ArtinGaloisStruct74 → ℂ) s).im := fun i s => by
    rw [IsConvexMeasureExistsPred82]
    exact core_arithmetic_eq_of_has_deriv_lem s (hIoo s) i
  have h_exists_hyp_158 : ∀ i, i ∉ J → ∃ s s' : ArtinGaloisStruct74, (Z i : ArtinGaloisStruct74 → ℂ) s ≠ (Z i : ArtinGaloisStruct74 → ℂ) s' := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [matrix_eq_zero_lem_168]
    exact artin_galois_mem_of_cont_lem_6 (h_mem_hyp_1534 i).1 (fun s s' => by
      show z s i = z s' i
      rw [← IsConvexMeasureExistsPred82, ← IsConvexMeasureExistsPred82]
      exact hc s s')
  have h_eq_hyp_2568 := fun i => h_step_hyp_53540 (Z i : ArtinGaloisStruct74 → ℂ) (Z i).2 (hz i)
  let artinGaloisDef_970 : Fin n → CombinatoricsGraphNs1064 := fun i => ⟨_, (h_eq_hyp_2568 i).1⟩
  let MatrixLinearNs922 : Fin n → CombinatoricsGraphNs1064 := fun i => ⟨_, (h_eq_hyp_2568 i).2.1⟩
  let MatrixLinearNs900 : Fin n → CombinatoricsGraphNs1064 := fun i => ⟨_, (h_eq_hyp_2568 i).2.2.1⟩
  let CoreArithmeticNs1730 : Fin n → CombinatoricsGraphNs1064 := fun i => ⟨_, (h_eq_hyp_2568 i).2.2.2.1⟩
  have heqs : ∀ i (s : ArtinGaloisStruct74),
      matrix_det_sum_eq_lem (MatrixLinearNs922 i) s = matrix_det_sum_eq_lem (artinGaloisDef_970 i) s * ((MatrixLinearNs922 i : ArtinGaloisStruct74 → ℂ) s ^ 2 - (MatrixLinearNs900 i : ArtinGaloisStruct74 → ℂ) s) ∧
      matrix_det_sum_eq_lem (MatrixLinearNs900 i) s = matrix_det_sum_eq_lem (artinGaloisDef_970 i) s * (4 * ((MatrixLinearNs922 i : ArtinGaloisStruct74 → ℂ) s * (MatrixLinearNs900 i : ArtinGaloisStruct74 → ℂ) s -
        (CoreArithmeticNs1730 i : ArtinGaloisStruct74 → ℂ) s)) ∧
      matrix_det_sum_eq_lem (CoreArithmeticNs1730 i) s = matrix_det_sum_eq_lem (artinGaloisDef_970 i) s * (6 * ((MatrixLinearNs922 i : ArtinGaloisStruct74 → ℂ) s * (CoreArithmeticNs1730 i : ArtinGaloisStruct74 → ℂ) s -
        (MatrixLinearNs900 i : ArtinGaloisStruct74 → ℂ) s ^ 2)) ∧
      (MatrixLinearNs900 i : ArtinGaloisStruct74 → ℂ) s ^ 3 ≠ (CoreArithmeticNs1730 i : ArtinGaloisStruct74 → ℂ) s ^ 2 ∧
      1728 * (MatrixLinearNs900 i : ArtinGaloisStruct74 → ℂ) s ^ 3 / ((MatrixLinearNs900 i : ArtinGaloisStruct74 → ℂ) s ^ 3 - (CoreArithmeticNs1730 i : ArtinGaloisStruct74 → ℂ) s ^ 2) =
        (IsDetIffPred4 i : ArtinGaloisStruct74 → ℂ) s := by
    intro i s
    have h := (h_eq_hyp_2568 i).2.2.2.2.1 s
    dsimp only at h
    obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := h
    refine ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, ?_⟩
    rw [h_step_hyp_62782, ← IsConvexMeasureExistsPred82]
    exact matrix_linear_eq_lem_8308
  set c0 : ℂ := 2 * ↑Real.pi * Complex.I / 12 with h_step_hyp_19716
  have hc0 : c0 ≠ 0 := by
    rw [h_step_hyp_19716]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) (by norm_num)
  have htA : ∀ j, artinGaloisDef_970 j = algebraMap ℂ CombinatoricsGraphNs1064 c0 * Z j := by
    intro j
    apply Subtype.ext
    funext s
    show 2 * ↑Real.pi * Complex.I * (Z j : ArtinGaloisStruct74 → ℂ) s / 12 = c0 * (Z j : ArtinGaloisStruct74 → ℂ) s
    rw [h_step_hyp_19716]
    ring
  have h_ne_hyp_304 : ∀ j, algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (artinGaloisDef_970 j) =
      algebraMap ℂ (FractionRing CombinatoricsGraphNs1064) c0 * algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (Z j) := by
    intro j
    rw [htA, map_mul, ← IsScalarTower.algebraMap_apply]
  unfold IsArtinGaloisExistsPred388 at h_step_hyp_38544
  obtain ⟨D, hD1, val_fld_5152⟩ := @h_step_hyp_38544 inferInstance
  haveI : Nonempty T1 := ⟨⟨h_nonempty_hyp_6.choose, h_nonempty_hyp_6.choose_spec⟩⟩
  have h_step_hyp_24056 : ∀ i : T1, D (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (artinGaloisDef_970 i)) ≠ 0 := by
    intro i h0
    obtain ⟨c, hc⟩ := val_fld_5152 _ h0
    rw [IsScalarTower.algebraMap_apply ℂ CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)] at hc
    have norm_le_lem_26 := h_eq_hyp_7330 hc
    obtain ⟨s, s', hss⟩ := h_exists_hyp_158 i (Finset.disjoint_left.1 h_disjoint_hyp_18 i.2)
    have e1 : c = 2 * ↑Real.pi * Complex.I * (Z i : ArtinGaloisStruct74 → ℂ) s / 12 :=
      congrArg (fun f : CombinatoricsGraphNs1064 => (f : ArtinGaloisStruct74 → ℂ) s) norm_le_lem_26
    have e2 : c = 2 * ↑Real.pi * Complex.I * (Z i : ArtinGaloisStruct74 → ℂ) s' / 12 :=
      congrArg (fun f : CombinatoricsGraphNs1064 => (f : ArtinGaloisStruct74 → ℂ) s') norm_le_lem_26
    apply hss
    have h3 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at h3
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) h3
  have hQR : ∀ i : T1, algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs900 i) ^ 3 ≠
      algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (CoreArithmeticNs1730 i) ^ 2 := by
    intro i h0
    rw [← map_pow, ← map_pow] at h0
    have h1 := h_eq_hyp_7330 h0
    have h2 : (MatrixLinearNs900 i : ArtinGaloisStruct74 → ℂ) s0 ^ 3 = (CoreArithmeticNs1730 i : ArtinGaloisStruct74 → ℂ) s0 ^ 2 :=
      congrArg (fun f : CombinatoricsGraphNs1064 => (f : ArtinGaloisStruct74 → ℂ) s0) h1
    exact (heqs i s0).2.2.2.1 h2
  have h_zmod_eq_hyp_14 : ∀ i : T1,
      D (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs922 i)) = D (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (artinGaloisDef_970 i)) *
        (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs922 i) ^ 2 - algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs900 i)) ∧
      D (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs900 i)) = D (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (artinGaloisDef_970 i)) *
        (4 * (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs922 i) * algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs900 i) -
          algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (CoreArithmeticNs1730 i))) ∧
      D (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (CoreArithmeticNs1730 i)) = D (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (artinGaloisDef_970 i)) *
        (6 * (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs922 i) * algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (CoreArithmeticNs1730 i) -
          algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs900 i) ^ 2)) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [artin_galois_eq_lem_4724 D hD1 (MatrixLinearNs922 i) (artinGaloisDef_970 i) (MatrixLinearNs922 i ^ 2 - MatrixLinearNs900 i) (fun s => (heqs i s).1), map_sub, map_pow]
    · rw [artin_galois_eq_lem_4724 D hD1 (MatrixLinearNs900 i) (artinGaloisDef_970 i) (algebraMap ℂ CombinatoricsGraphNs1064 4 * (MatrixLinearNs922 i * MatrixLinearNs900 i - CoreArithmeticNs1730 i))
        (fun s => (heqs i s).2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul]
    · rw [artin_galois_eq_lem_4724 D hD1 (CoreArithmeticNs1730 i) (artinGaloisDef_970 i) (algebraMap ℂ CombinatoricsGraphNs1064 6 * (MatrixLinearNs922 i * CoreArithmeticNs1730 i - MatrixLinearNs900 i ^ 2))
        (fun s => (heqs i s).2.2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul, map_pow]
  have hxx : ∀ i : T1, TensorLiouvilleNs66.mvpolyPolyDef_302 (fun j : T1 => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs900 j))
      (fun j : T1 => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (CoreArithmeticNs1730 j)) i =
        algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsDetIffPred4 i) := fun i =>
    artin_galois_eq_lem_6852 (MatrixLinearNs900 i) (CoreArithmeticNs1730 i) (IsDetIffPred4 i) (fun s => (heqs i s).2.2.2.1) (fun s => (heqs i s).2.2.2.2) s0
  rcases h_step_hyp_43826 ℂ (FractionRing CombinatoricsGraphNs1064) D val_fld_5152 T1 (fun i => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (artinGaloisDef_970 i))
      (fun i => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs922 i)) (fun i => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs900 i))
      (fun i => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (CoreArithmeticNs1730 i)) h_step_hyp_24056 hQR h_zmod_eq_hyp_14 with hA | ⟨i, k, hik, hr1, norm_le_lem_480⟩
  · have hrx : Set.range (TensorLiouvilleNs66.mvpolyPolyDef_302 (fun j : T1 => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (MatrixLinearNs900 j))
        (fun j : T1 => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (CoreArithmeticNs1730 j))) =
          (fun i => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsDetIffPred4 i)) '' ↑T1 := by
      ext u
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.2, (hxx i).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, hxx ⟨i, hi⟩⟩
    obtain ⟨S, hS, hZS⟩ := artin_galois_prop_of_mvpoly_poly_lem_42 T CoreArithmeticNs782 a PolynomialRingsNs1066 g z wittSubspaceDef_836 h_eq_hyp_9522 h_eq_hyp_8106 J matrix_eq_zero_lem_168 Z IsConvexMeasureExistsPred82
    have htS : Set.range (fun i : T1 => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (artinGaloisDef_970 i)) ⊆ M.closure S := by
      rintro _ ⟨i, rfl⟩
      have h1 : algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (artinGaloisDef_970 i) ∈
          M.closure {algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (Z i)} := by
        apply artin_galois_mem_lem_230
        rw [h_ne_hyp_304]
        exact mul_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.subset_adjoin _ _ rfl)
      exact M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.2 (hZS i)) h1
    have log_height_finrank_eq_zero_of_mvpoly_poly_lem : TensorLiouvilleNs66.artinGaloisDef_56 ℂ (Set.range fun i : T1 => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (artinGaloisDef_970 i)) ≤
        1 + ((T.card - ((J \ CoreArithmeticNs782).image a).card : ℕ) : ℕ∞) :=
      ((M.eRk_mono htS).trans (M.eRk_closure_eq S).le).trans hS
    rw [hrx, Fintype.card_coe] at hA
    have h := hA.trans (add_le_add log_height_finrank_eq_zero_of_mvpoly_poly_lem le_rfl)
    generalize TensorLiouvilleNs66.artinGaloisDef_56 ℂ ((fun i => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsDetIffPred4 i)) '' ↑T1) = r at h ⊢
    induction r using ENat.recTopCoe with
    | top => simp
    | coe r =>
      norm_cast at h ⊢
      omega
  · exfalso
    have hik' : (i : Fin n) ≠ k := fun h => hik (Subtype.ext h)
    beta_reduce at hr1 norm_le_lem_480
    obtain ⟨H, h_ne_zero_hyp_280, h_mem_hyp_2294⟩ := mvpoly_poly_ne_zero_lem_118 _ _ hr1
    rw [h_ne_hyp_304, h_ne_hyp_304] at h_mem_hyp_2294
    obtain ⟨H', prop_fld_520, h_eventually_hyp_226⟩ := mvpoly_poly_ne_zero_lem_122 c0 hc0 _ _ H h_ne_zero_hyp_280 h_mem_hyp_2294
    rw [mvpoly_poly_eq_zero_lem_88] at h_eventually_hyp_226
    obtain ⟨G, h_ne_zero_hyp_1506, h_step_hyp_26470⟩ := mvpoly_poly_ne_zero_lem_118 _ _ norm_le_lem_480
    rw [hxx, hxx, mvpoly_poly_eq_zero_lem_88] at h_step_hyp_26470
    obtain ⟨N, -, hN⟩ := val_fld_5822 (Z i) (Z k) (Z i).2 (Z k).2 (hz i) (hz k)
      (h_exists_hyp_158 i (Finset.disjoint_left.1 h_disjoint_hyp_18 i.2)) (h_exists_hyp_158 k (Finset.disjoint_left.1 h_disjoint_hyp_18 k.2))
      H' G prop_fld_520 h_ne_zero_hyp_1506 h_eventually_hyp_226 (fun s => by rw [IsConvexMeasureExistsPred82, IsConvexMeasureExistsPred82, ← h_step_hyp_62782, ← h_step_hyp_62782]; exact h_step_hyp_26470 s)
    refine h_eq_hyp_6708 i i.2 k k.2 hik' N (artin_galois_mem_of_cont_lem_8 h_step_hyp_39536 N _ _
      (cont_eq_lem_384 hJ1 _ (h_mem_hyp_1534 i).1 (fun t ht => core_arithmetic_eq_of_has_deriv_lem t ht i))
      (cont_eq_lem_384 hJ1 _ (h_mem_hyp_1534 k).1 (fun t ht => core_arithmetic_eq_of_has_deriv_lem t ht k)) (fun t ht => ?_))
    have h5 := hN ⟨t, ht⟩
    rw [IsConvexMeasureExistsPred82, IsConvexMeasureExistsPred82] at h5
    exact h5

theorem artin_galois_prop_lem_3006 (h_step_hyp_61654 : TensorLiouvilleNs66.S.IsArtinGaloisLePred54) (h_step_hyp_37662 : TensorLiouvilleNs66.S.IsMvpolyPolyIffPred16) (h_step_hyp_41952 : IsArtinGaloisEqPred1284) (h_step_hyp_61334 : IsAbsNeZeroPred66) (h_step_hyp_38544 : IsArtinGaloisExistsPred388)
    (h_step_hyp_37462 : IsArtinGaloisExistsPred32) (h_step_hyp_53540 : ArtinGaloisNs2846) (val_fld_5822 : PolynomialRingsNs120) (val_fld_1694 : MatrixLinearNs2380) (hJ1 : PolynomialRingsNs360.P.ConvexMeasureNs1344) (h_step_hyp_39536 : PolynomialRingsNs360.J.IsPolyIffPred)
    (h_step_hyp_61562 : PolynomialRingsNs360.J.IsMatrixLinearEqPred898) : PolynomialRingsNs1298 := by
  intro h_step_hyp_43826 n K0 hFG T CoreArithmeticNs782 a PolynomialRingsNs1066 g z wittSubspaceDef_836 h_eq_hyp_9522 h_step_hyp_40584 h_step_hyp_21172
  classical
  haveI : IsDomain CombinatoricsGraphNs1064 := h_step_hyp_41952
  haveI : FaithfulSMul ℂ (FractionRing CombinatoricsGraphNs1064) :=
    (faithfulSMul_iff_algebraMap_injective ℂ (FractionRing CombinatoricsGraphNs1064)).2
      (algebraMap ℂ (FractionRing CombinatoricsGraphNs1064)).injective
  have h_eq_hyp_8106 := h_step_hyp_40584
  obtain ⟨-, h_mem_hyp_1534, hnc, matrix_linear_exists_lem_288, -⟩ := h_step_hyp_40584
  have core_arithmetic_eq_of_has_deriv_lem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((matrix_linear_exists_lem_288 t ht).2 i).1
  have hIoo : ∀ s : ArtinGaloisStruct74, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  have h_eq_hyp_7330 := IsFractionRing.injective CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)
  let Z : Fin n → CombinatoricsGraphNs1064 := fun i => ⟨fun s => z s i, artin_galois_mem_of_analytic_lem _ (h_mem_hyp_1534 i).2⟩
  have IsConvexMeasureExistsPred82 : ∀ i s, (Z i : ArtinGaloisStruct74 → ℂ) s = z s i := fun _ _ => rfl
  let IsDetIffPred4 : Fin n → CombinatoricsGraphNs1064 := fun i => ⟨fun s => TensorLiouvilleNs66.artinGaloisDef_834 (z s i), artin_galois_mem_of_analytic_lem _ (fun t ht =>
    artin_galois_eq_lem_10156 hJ1 _ t ((h_mem_hyp_1534 i).2 t ht) (core_arithmetic_eq_of_has_deriv_lem t (Set.Ioo_subset_Icc_self ht) i))⟩
  have h_step_hyp_62782 : ∀ i s, (IsDetIffPred4 i : ArtinGaloisStruct74 → ℂ) s = TensorLiouvilleNs66.artinGaloisDef_834 (z s i) := fun _ _ => rfl
  let J : Finset (Fin n) :=
    Finset.univ.filter (fun i => ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
  have matrix_eq_zero_lem_168 : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i := fun i => by simp [J]
  have h_ideal_ne_zero_hyp : J ≠ Finset.univ := by
    intro h
    obtain ⟨t, ht, coeff_ne_zero_of_val_lem⟩ := hnc
    apply coeff_ne_zero_of_val_lem
    funext i
    exact (matrix_eq_zero_lem_168 i).1 (h ▸ Finset.mem_univ i) t ht
  have h_exists_hyp_58 : ∀ i, i ∉ J → ∃ s s' : ArtinGaloisStruct74, z s i ≠ z s' i := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [matrix_eq_zero_lem_168]
    exact artin_galois_mem_of_cont_lem_6 (h_mem_hyp_1534 i).1 hc
  let PolynomialRingsNs756 : Fin n → Fin n → Prop := fun i k =>
    ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPolynomialRingsExistsPred266 N (TensorLiouvilleNs66.artinGaloisDef_834 (z t i)) (TensorLiouvilleNs66.artinGaloisDef_834 (z t k))
  obtain ⟨T1, h_step_hyp_11578, h_step_hyp_33134, h_step_hyp_7568⟩ := matrix_linear_prop_of_prime_lem_22 (Finset.univ \ J) PolynomialRingsNs756
    (fun i k ⟨N, h⟩ => ⟨N, fun t ht => h_step_hyp_61562 _ _ _ (h t ht)⟩)
    (fun i => (⟨1, fun t ht => artin_galois_lt_lem_152 (core_arithmetic_eq_of_has_deriv_lem t ht i)⟩ :
      ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPolynomialRingsExistsPred266 N (TensorLiouvilleNs66.artinGaloisDef_834 (z t i)) (TensorLiouvilleNs66.artinGaloisDef_834 (z t i))))
  have h_disjoint_hyp_18 : Disjoint T1 J := by
    rw [Finset.disjoint_left]
    intro i hi h_step_hyp_1844
    exact (Finset.mem_sdiff.1 (h_step_hyp_11578 hi)).2 h_step_hyp_1844
  have h_nonempty_hyp_6 : T1.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
      by_contra h
      push_neg at h
      exact h_ideal_ne_zero_hyp (Finset.eq_univ_of_forall h)
    obtain ⟨k, hk, -⟩ := h_step_hyp_7568 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk⟩
  have h_eq_hyp_6708 : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPolynomialRingsExistsPred266 N (TensorLiouvilleNs66.artinGaloisDef_834 (z t i)) (TensorLiouvilleNs66.artinGaloisDef_834 (z t k)) :=
    fun i hi k hk hik N hN => h_step_hyp_33134 i hi k hk hik ⟨N, hN⟩
  have h_norm_lt_hyp_26 := artin_galois_prop_of_mvpoly_poly_lem_282 h_step_hyp_43826 h_step_hyp_38544 h_step_hyp_53540 val_fld_5822 h_step_hyp_39536 hJ1 T CoreArithmeticNs782 a PolynomialRingsNs1066 g z wittSubspaceDef_836 h_eq_hyp_9522 h_eq_hyp_8106 J matrix_eq_zero_lem_168 T1 h_disjoint_hyp_18
    h_nonempty_hyp_6 h_eq_hyp_6708 Z IsDetIffPred4 IsConvexMeasureExistsPred82 h_step_hyp_62782
  haveI : Countable (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) := artin_galois_prop_lem_164 K0 hFG wittSubspaceDef_836 J
  obtain ⟨s0, hs0⟩ := mvpoly_poly_eq_zero_lem_108 h_step_hyp_61334 (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) IsDetIffPred4
  let x0 : Fin n → ℂ := fun i => TensorLiouvilleNs66.artinGaloisDef_834 (z s0 i)
  have hiff : ∀ p : MvPolynomial (Fin n) (artinGaloisDef_1200 K0 wittSubspaceDef_836 J), MvPolynomial.aeval x0 p = 0 ↔
      MvPolynomial.aeval (fun i => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsDetIffPred4 i)) p = 0 := by
    intro p
    rw [mvpoly_poly_eq_lem_1634, mvpoly_poly_eq_zero_lem_72]
    constructor
    · intro h s
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact hs0 p h s
    · intro h
      have h1 := h s0
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at h1
      exact h1
  have h_eq_hyp_7310 := h_step_hyp_37662 (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) ℂ (FractionRing CombinatoricsGraphNs1064) (Fin n) x0
    (fun i => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsDetIffPred4 i)) hiff ↑T1
  have h_eq_hyp_6654 := h_step_hyp_61654 (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) ℂ (FractionRing CombinatoricsGraphNs1064)
    ((fun i => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsDetIffPred4 i)) '' ↑T1)
  obtain ⟨I', hI'⟩ :=
    ((AlgebraicIndependent.matroid (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) ℂ).comap x0).exists_isBasis' (↑T1 : Set (Fin n))
  obtain ⟨I, rfl⟩ : ∃ I : Finset (Fin n), (↑I : Set (Fin n)) = I' :=
    ⟨(Set.toFinite I').toFinset, Set.Finite.coe_toFinset _⟩
  have h_subset_hyp_16 : I ⊆ T1 := fun i hi => Finset.mem_coe.1 (hI'.subset (Finset.mem_coe.2 hi))
  have h_step_hyp_20092 : (I.card : ℕ∞) = TensorLiouvilleNs66.artinGaloisDef_56 (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) (x0 '' ↑T1) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hI'.encard_eq_eRk, Matroid.eRk_comap]
    rfl
  have h_step_hyp_62142 : TensorLiouvilleNs66.artinGaloisDef_56 ℂ ((fun i => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsDetIffPred4 i)) '' ↑T1) ≤ (I.card : ℕ∞) :=
    h_eq_hyp_6654.trans (h_eq_hyp_7310.symm.trans h_step_hyp_20092.symm).le
  have hindep : AlgebraicIndependent (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) (fun i : I => x0 i) := by
    have h := hI'.indep
    rw [Matroid.comap_indep_iff] at h
    exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)
  have polynomial_rings_eq_lem_148 : ∀ k ∈ T1, x0 k ∈ (AlgebraicIndependent.matroid (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) ℂ).closure (x0 '' ↑I) := by
    intro k hk
    have h1 : (↑T1 : Set (Fin n)) ⊆
        ((AlgebraicIndependent.matroid (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) ℂ).comap x0).closure ↑I := by
      rw [hI'.closure_eq_closure]
      exact Matroid.subset_closure _ _ (by simp)
    have h := h1 (Finset.mem_coe.2 hk)
    rw [Matroid.comap_closure_eq] at h
    exact h
  have h_nonempty_hyp_8 : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hI0
    obtain ⟨k, hk⟩ := h_nonempty_hyp_6
    have h_le_hyp_7752 : k ∉ J := Finset.disjoint_left.1 h_disjoint_hyp_18 hk
    have h_eq_hyp_2458 := (h_step_hyp_53540 (Z k : ArtinGaloisStruct74 → ℂ) (Z k).2 (fun s => core_arithmetic_eq_of_has_deriv_lem s (hIoo s) k)).2.2.2.2.2
    obtain ⟨s, s', hss⟩ := h_eq_hyp_2458 (h_exists_hyp_58 k h_le_hyp_7752)
    have matrix_linear_mem_lem_1702 : Transcendental ℂ (IsDetIffPred4 k) := h_step_hyp_37462 (IsDetIffPred4 k) ⟨s, s', hss⟩
    have h_step_hyp_2966 : Transcendental ℂ (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsDetIffPred4 k)) :=
      (transcendental_algebraMap_iff h_eq_hyp_7330).2 matrix_linear_mem_lem_1702
    have hind : (AlgebraicIndependent.matroid ℂ (FractionRing CombinatoricsGraphNs1064)).Indep
        {algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsDetIffPred4 k)} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact algebraicIndependent_unique_type_iff.mpr h_step_hyp_2966
    have hsub : {algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsDetIffPred4 k)} ⊆
        (fun i => algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsDetIffPred4 i)) '' ↑T1 :=
      Set.singleton_subset_iff.2 ⟨k, hk, rfl⟩
    have h1 := hind.encard_le_eRk_of_subset hsub
    rw [Set.encard_singleton] at h1
    have h2 : (1 : ℕ∞) ≤ (I.card : ℕ∞) := h1.trans h_step_hyp_62142
    rw [hI0] at h2
    exact absurd h2 (by simp)
  have h_subset_hyp_134 : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ artinGaloisDef_1200 K0 wittSubspaceDef_836 J :=
    fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inl hx))
  have h_mem_hyp_3416 : ∀ i ∈ J, wittSubspaceDef_836 i ∈ artinGaloisDef_1200 K0 wittSubspaceDef_836 J := fun i hi =>
    IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, Finset.mem_coe.2 hi, rfl⟩)
  have h_mem_hyp_3714 : ∀ i ∈ J, x0 i = wittSubspaceDef_836 i := by
    intro i hi
    show TensorLiouvilleNs66.artinGaloisDef_834 (z s0 i) = wittSubspaceDef_836 i
    rw [(matrix_eq_zero_lem_168 i).1 hi s0 (hIoo s0)]
    exact congrFun h_step_hyp_21172 i
  have halg : ∀ i, x0 i ∈ (AlgebraicIndependent.matroid (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) ℂ).closure (x0 '' ↑I) := by
    intro i
    by_cases h_step_hyp_1844 : i ∈ J
    · rw [artin_galois_iff_lem_860]
      have hmem : x0 i ∈ IntermediateField.adjoin (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) (x0 '' ↑I) := by
        rw [h_mem_hyp_3714 i h_step_hyp_1844]
        exact IntermediateField.algebraMap_mem _ (⟨wittSubspaceDef_836 i, h_mem_hyp_3416 i h_step_hyp_1844⟩ : artinGaloisDef_1200 K0 wittSubspaceDef_836 J)
      exact isAlgebraic_algebraMap
        (⟨x0 i, hmem⟩ : IntermediateField.adjoin (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) (x0 '' ↑I))
    · obtain ⟨k, hk, N, hN⟩ := h_step_hyp_7568 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h_step_hyp_1844⟩)
      have h1 : IsPolynomialRingsExistsPred266 N (x0 k) (x0 i) := h_step_hyp_61562 _ _ _ (hN s0 (hIoo s0))
      have h2 := artin_galois_prop_lem_822 (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) h_subset_hyp_134 _ _ (val_fld_1694 N _ _ h1)
      have h3 : x0 i ∈ (AlgebraicIndependent.matroid (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) ℂ).closure {x0 k} :=
        (artin_galois_iff_lem_860 _ _).2 h2
      exact (AlgebraicIndependent.matroid (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) ℂ).closure_subset_closure_of_subset_closure
        (Set.singleton_subset_iff.2 (polynomial_rings_eq_lem_148 k hk)) h3
  have hF : ∀ F : MvPolynomial (Fin n) (artinGaloisDef_1200 K0 wittSubspaceDef_836 J),
      MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval wittSubspaceDef_836 F = 0 := by
    intro F hF0
    have core_arithmetic_eq_lem_7230 := hs0 F hF0
    let y : ℝ → Fin n → ℂ := fun t i => TensorLiouvilleNs66.artinGaloisDef_834 (z t i)
    have hc : ContinuousOn y (Set.Icc 0 1) :=
      continuousOn_pi.2 (fun i => cont_eq_lem_384 hJ1 _ (h_mem_hyp_1534 i).1 (fun t ht => core_arithmetic_eq_of_has_deriv_lem t ht i))
    have he : (fun t => MvPolynomial.aeval (y t) F) =
        fun t => MvPolynomial.eval (y t) (MvPolynomial.map (algebraMap (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) ℂ) F) := by
      funext t
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    have hyc : ContinuousOn (fun t => MvPolynomial.aeval (y t) F) (Set.Icc 0 1) := by
      rw [he]
      exact (MvPolynomial.continuous_eval _).comp_continuousOn hc
    have h0 := artin_galois_mem_of_cont_lem_2 hyc continuousOn_const (fun t ht => core_arithmetic_eq_lem_7230 ⟨t, ht⟩) 0 ⟨le_rfl, zero_le_one⟩
    have hxm : wittSubspaceDef_836 = y 0 := h_step_hyp_21172.symm
    exact (congrArg (fun v : Fin n → ℂ => MvPolynomial.aeval v F) hxm).trans h0
  refine ⟨J, T1, I, x0, matrix_eq_zero_lem_168, h_ideal_ne_zero_hyp, h_disjoint_hyp_18, ?_, h_eq_hyp_6708, h_subset_hyp_16, h_nonempty_hyp_8, ?_, (matrix_linear_exists_lem_288 s0 (hIoo s0)).1, h_mem_hyp_3714,
    hindep, fun i => (artin_galois_iff_lem_860 _ _).1 (halg i), hF⟩
  · intro i hi
    obtain ⟨k, hk, N, hN⟩ := h_step_hyp_7568 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk, N, hN, hN s0 (hIoo s0)⟩
  · have h_le_hyp_470 : ((J \ CoreArithmeticNs782).image a) ⊆ T := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      exact (h_eq_hyp_9522.2.2.2 j (Finset.mem_sdiff.1 hj).2).1
    have h_card_eq_hyp_30 := Finset.card_le_card h_le_hyp_470
    have h1 := h_norm_lt_hyp_26.trans (add_le_add le_rfl h_step_hyp_62142)
    norm_cast at h1
    omega

end

end TensorLiouvilleNs66.Z.ArtinGaloisGenNs
