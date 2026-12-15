import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace SchemesCurvesBasisNs

theorem schemes_curves_mem_lem_44 {K : Type} [Field K] (A : ValuationSubring K) {x y : K} (hx : x ∈ A)
    (hy : y ∈ A.nonunits) : x * y ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  have hx' := (A.valuation_le_one_iff x).2 hx
  calc A.valuation x * A.valuation y ≤ 1 * A.valuation y := by gcongr
    _ < 1 := by rwa [one_mul]

theorem schemes_curves_iff_lem_108 {K L : Type} [Field K] [Field L] (f : K →+* L) (V : ValuationSubring L)
    (x : K) : x ∈ (V.comap f).nonunits ↔ f x ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem schemes_curves_mem_lem_356 {K : Type} [Field K] (A : ValuationSubring K) {x : K}
    (hx : x ∉ A.nonunits) : x ≠ 0 ∧ x⁻¹ ∈ A := by
  rw [ValuationSubring.mem_nonunits_iff_or] at hx
  push Not at hx
  exact hx

theorem schemes_curves_mem_of_poly_lem {F K : Type} [Field F] [Field K] [Algebra F ArtinGaloisStruct462] [Algebra ArtinGaloisStruct462 K] [Algebra F K]
    [IsScalarTower F ArtinGaloisStruct462 K] (O : ValuationSubring F) (V : ValuationSubring K)
    (hV : ∀ a : O, algebraMap F K a ∈ V) (b : K) (hb : b ∈ V) (p : Polynomial O) (hp : p.Monic)
    (hpb : p.eval₂ ((algebraMap F K).comp O.subtype) b ∈ V.nonunits) :
    ∃ a : ArtinGaloisStruct462, b - algebraMap ArtinGaloisStruct462 K a ∈ V.nonunits := by
  set q := p.map ((algebraMap F ArtinGaloisStruct462).comp O.subtype) with hq
  have hqm : q.Monic := hp.map _
  have hcomp : (algebraMap ArtinGaloisStruct462 K).comp ((algebraMap F ArtinGaloisStruct462).comp O.subtype) =
      (algebraMap F K).comp O.subtype := by
    ext a; simp [IsScalarTower.algebraMap_apply F ArtinGaloisStruct462 K]
  have hsplit : q = (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (IsAlgClosed.splits q).eq_prod_roots_of_monic hqm
  have heval : p.eval₂ ((algebraMap F K).comp O.subtype) b =
      (q.roots.map fun r => b - algebraMap ArtinGaloisStruct462 K r).prod := by
    rw [← hcomp, ← Polynomial.eval₂_map, ← hq]
    conv_lhs => rw [hsplit]
    rw [Polynomial.eval₂_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    simp
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ r ∈ q.roots, algebraMap ArtinGaloisStruct462 K r ∈ V := by
    intro r hr
    have hr0 : q.eval r = 0 := (Polynomial.mem_roots hqm.ne_zero).1 hr
    let φ : O →+* V := ((algebraMap F K).comp O.subtype).codRestrict V.toSubring hV
    have hint : IsIntegral V (algebraMap ArtinGaloisStruct462 K r) := by
      refine ⟨p.map φ, hp.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have : (algebraMap V K).comp φ = (algebraMap F K).comp O.subtype := by
        ext a; rfl
      rw [this, ← hcomp, ← Polynomial.eval₂_map, ← hq]
      have h2 := Polynomial.hom_eval₂ q (RingHom.id ArtinGaloisStruct462) (algebraMap ArtinGaloisStruct462 K) r
      rw [RingHom.comp_id] at h2
      rw [← h2]
      change algebraMap ArtinGaloisStruct462 K (q.eval r) = 0
      simp [hr0]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hy]; exact y.2
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have matrix_linear_le_lem_796 : V.valuation (q.roots.map fun r => b - algebraMap ArtinGaloisStruct462 K r).prod = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hmem : b - algebraMap ArtinGaloisStruct462 K r ∈ V := V.sub_mem hb (witt_subspace_prop_of_mvpoly_poly_lem_138 r hr)
    have hle := (V.valuation_le_one_iff _).2 hmem
    have hnl : ¬ V.valuation (b - algebraMap ArtinGaloisStruct462 K r) < 1 := by
      rw [← ValuationSubring.mem_nonunits_iff]; exact coeff_ne_zero_of_val_lem r
    exact le_antisymm hle (not_lt.1 hnl)
  rw [heval, ValuationSubring.mem_nonunits_iff, matrix_linear_le_lem_796] at hpb
  exact lt_irrefl _ hpb


section basis

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (d : Derivation F K K) {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K)

theorem val_exists_lem_148 {w N : ℕ} {G : Fin N → K} (hG : LinearRecurrenceNs4 O d B θ w G) (c : Fin N → O) (i : Fin n) :
    (∑ j, ((c j : O) : F) • G j) / θ i ^ w ∈ B i :=
  (hG.2.2 (fun j => (c j : F))).1 (fun j => (c j).2) i

theorem schemes_curves_mem_lem_200 {w N : ℕ} {G : Fin N → K} (hG : LinearRecurrenceNs4 O d B θ w G) (j : Fin N)
    (i : Fin n) : G j / θ i ^ w ∈ B i := by
  have h := val_exists_lem_148 O d B θ hG (Pi.single j 1) i
  have hs : ∑ k, (((Pi.single j 1 : Fin N → O) k : O) : F) • G k = G j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  rwa [hs] at h

theorem card_sum_eq_lem_2 {N : ℕ} (G : Fin N → K) (γ : Matrix (Fin N) (Fin N) F) (c : Fin N → F) :
    ∑ j, c j • ∑ k, γ j k • G k = ∑ k, (Matrix.vecMul c γ) k • G k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
  exact Finset.sum_comm

theorem matrix_mem_lem_136 {N : ℕ} (γ : Matrix (Fin N) (Fin N) O) (c : Fin N → F)
    (hc : ∀ j, c j ∈ O) (k : Fin N) : Matrix.vecMul c (γ.map (↑)) k ∈ O := by
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  exact O.sum_mem fun j _ => O.mul_mem _ _ (hc j) (γ j k).2

theorem sum_eq_of_matrix_det_lem_4 {w N : ℕ} {G : Fin N → K} (hG : LinearRecurrenceNs4 O d B θ w G)
    (γ : Matrix (Fin N) (Fin N) O) (hγ : IsUnit γ.det) :
    LinearRecurrenceNs4 O d B θ w (fun j => ∑ k, ((γ j k : O) : F) • G k) := by
  set h_matrix_hyp_46 : Matrix (Fin N) (Fin N) F := γ.map (↑) with h_mem_hyp_414
  set h_matrix_hyp_14 : Matrix (Fin N) (Fin N) F := γ⁻¹.map (↑) with h_deriv_hyp_24
  have mvpoly_poly_coeff_eq_lem_106 : ∀ M M' : Matrix (Fin N) (Fin N) O,
      (M * M').map (fun x : O => (x : F)) = M.map (↑) * M'.map (↑) := fun M M' =>
    Matrix.map_mul (f := O.subtype)
  have h1 : h_matrix_hyp_46 * h_matrix_hyp_14 = 1 := by
    rw [h_mem_hyp_414, h_deriv_hyp_24, ← mvpoly_poly_coeff_eq_lem_106, Matrix.mul_nonsing_inv _ hγ]; simp
  have h2 : h_matrix_hyp_14 * h_matrix_hyp_46 = 1 := by
    rw [h_mem_hyp_414, h_deriv_hyp_24, ← mvpoly_poly_coeff_eq_lem_106, Matrix.nonsing_inv_mul _ hγ]; simp
  have hsum : ∀ c : Fin N → F, ∑ j, c j • (fun j => ∑ k, ((γ j k : O) : F) • G k) j =
      ∑ k, (Matrix.vecMul c h_matrix_hyp_46) k • G k := fun c => card_sum_eq_lem_2 G h_matrix_hyp_46 c
  have h_step_hyp_16948 : ∀ c : Fin N → F, Matrix.vecMul (Matrix.vecMul c h_matrix_hyp_46) h_matrix_hyp_14 = c := by
    intro c; rw [Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  have h_step_hyp_45844 : ∀ c : Fin N → F, Matrix.vecMul (Matrix.vecMul c h_matrix_hyp_14) h_matrix_hyp_46 = c := by
    intro c; rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
  have h_mem_hyp_2074 : ∀ φ, φ ∈ Submodule.span F (Set.range G) ↔
      φ ∈ Submodule.span F (Set.range fun j => ∑ k, ((γ j k : O) : F) • G k) := by
    intro φ
    rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨Matrix.vecMul b h_matrix_hyp_14, by rw [hsum, h_step_hyp_45844]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨Matrix.vecMul c h_matrix_hyp_46, (hsum c).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [hsum] at hc
    have h0 := Fintype.linearIndependent_iff.1 hG.1 _ hc
    have : Matrix.vecMul c h_matrix_hyp_46 = 0 := funext h0
    intro j
    rw [← h_step_hyp_16948 c, this, Matrix.zero_vecMul]; rfl
  · intro φ
    rw [hG.2.1 φ, h_mem_hyp_2074]
  · intro a
    rw [hsum, ← hG.2.2]
    constructor
    · intro ha k; exact matrix_mem_lem_136 O γ a ha k
    · intro ha j
      rw [← h_step_hyp_16948 a]
      exact matrix_mem_lem_136 O γ⁻¹ _ ha j

end basis


section lam

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (d : Derivation F K K) {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K)
  (ch : ValuationSubring K → Fin n)

def lam {N : ℕ} (G : Fin N → K) (w : ℕ) : Submodule O (Fin N → O) where
  carrier := {c | PolynomialRingsNs2168 O d B θ ch (fun i => (∑ k, ((c k : O) : F) • G k) / θ i ^ w)}
  add_mem' := by
    intro c c' hc hc' W hW hs
    have h1 := hc W hW hs
    have h2 := hc' W hW hs
    simp only [Pi.add_apply]
    push_cast
    simp only [add_smul, Finset.sum_add_distrib, add_div]
    exact W.nonunits.add_mem h1 h2
  zero_mem' := by
    intro W _ _
    simp
  smul_mem' := by
    intro c x hx W hW hs
    have h1 := hx W hW hs
    have heq : (∑ k, (((c • x) k : O) : F) • G k) / θ (ch W) ^ w =
        algebraMap F K c * ((∑ k, ((x k : O) : F) • G k) / θ (ch W) ^ w) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      simp only [mul_smul, ← Finset.smul_sum]
      rw [Algebra.smul_def, mul_div_assoc]
    simp only at h1 ⊢
    rw [heq]
    exact schemes_curves_mem_lem_44 W ((hW c).2 c.2) h1

theorem schemes_curves_le_lem_450 (combinatoricsGraphDef_90 : CombinatoricsGraphNs42) {ν N w : ℕ} (hA : IsAbsExistsPred288 O d B θ ch ν)
    {G : Fin N → K} (hG : LinearRecurrenceNs4 O d B θ w G) :
    ∃ G' : Fin N → K, LinearRecurrenceNs4 O d B θ w G' ∧
      ∀ j : Fin N, ν ≤ j → PolynomialRingsNs2168 O d B θ ch (fun i => G' j / θ i ^ w) := by
  obtain ⟨γ, hγ, artin_galois_le_lem_3434⟩ := combinatoricsGraphDef_90 O N ν (lam O d B θ ch G w) (by
    intro h
    obtain ⟨a, hu, core_arithmetic_eq_lem_15176⟩ := hA.count (fun k i => (∑ j, ((h k j : O) : F) • G j) / θ i ^ w)
      (fun k i => val_exists_lem_148 O d B θ hG (h k) i)
    refine ⟨a, hu, ?_⟩
    change PolynomialRingsNs2168 O d B θ ch (fun i => (∑ j, (((∑ k, a k • h k) j : O) : F) • G j) / θ i ^ w)
    have heq : (fun i => (∑ j, (((∑ k, a k • h k) j : O) : F) • G j) / θ i ^ w) =
        ∑ k, a k • (fun i => (∑ j, ((h k j : O) : F) • G j) / θ i ^ w) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      simp only [Algebra.smul_def, map_sum, map_mul, Finset.sum_mul, Finset.sum_div,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show algebraMap O K (a x) = algebraMap F K (a x) from rfl]
      ring
    rw [heq]; exact core_arithmetic_eq_lem_15176)
  exact ⟨_, sum_eq_of_matrix_det_lem_4 O d B θ hG γ hγ, fun j hj => artin_galois_le_lem_3434 j hj⟩

end lam

theorem submodule_eq_lem_436 {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F ArtinGaloisStruct462] [Algebra K₀ K]
    [Algebra ArtinGaloisStruct462 K] [Algebra F K₀] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F ArtinGaloisStruct462 K]
    {N : ℕ} (G : Fin N → K₀) :
    Submodule.span ArtinGaloisStruct462 (algebraMap K₀ K '' (Submodule.span F (Set.range G) : Set K₀)) =
      Submodule.span ArtinGaloisStruct462 (Set.range (algebraMap K₀ K ∘ G)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have : algebraMap K₀ K (c j • G j) = algebraMap F ArtinGaloisStruct462 (c j) • algebraMap K₀ K (G j) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨G j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩

end SchemesCurvesBasisNs
theorem SchemesCurvesBasisNs : IsSchemesCurvesEqPred88 := by
  intro h_step_hyp_53560 h_step_hyp_31524 combinatoricsGraphDef_90 h_step_hyp_31704 h_le_hyp_8554 h_step_hyp_18034 F K₀ _ _ _ _ h_mem_hyp_2840 K _ _ _ _ _ _ _ _ X d hadj hx hD n' C l O n ν
    B θ ch hg hO h_step_hyp_56674 hA
  have h_ne_hyp_202 : O ≠ ⊤ := by
    obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.maximalIdeal.ne_bot
    have hlt : l (algebraMap (𝓞 F) F x) < 1 := by
      rw [← NumberField.FinitePlace.norm_embedding_eq]
      exact (NumberField.FinitePlace.norm_lt_one_iff_mem F l.maximalIdeal x).2 hxm
    have hy0 : algebraMap (𝓞 F) F x ≠ 0 := fun h =>
      hx0 (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    have hpos : 0 < l (algebraMap (𝓞 F) F x) := NumberField.FinitePlace.pos_iff.2 hy0
    intro htop
    have hmem : (algebraMap (𝓞 F) F x)⁻¹ ∈ O := htop ▸ ValuationSubring.mem_top _
    have hle := (hO _).1 hmem
    rw [map_inv₀] at hle
    have := (one_lt_inv₀ hpos).2 hlt
    linarith
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hx
    have h1 := hD t
    rw [ht, X.hD] at h1
    simp at h1
  have hB : ∀ w, ∃ G : Fin (dim (CoreArithmeticNs3662.genus ArtinGaloisStruct462 K) w) → K₀,
      (2 ≤ w → LinearRecurrenceNs4 O d B θ w G) ∧
      (2 ≤ w → ∀ j : Fin (dim (CoreArithmeticNs3662.genus ArtinGaloisStruct462 K) w), ν ≤ j →
        PolynomialRingsNs2168 O d B θ ch (fun i => G j / θ i ^ w)) := by
    intro w
    by_cases hw : 2 ≤ w
    · obtain ⟨e, he, h_mem_hyp_2074⟩ := (h_le_hyp_8554 F K₀ h_mem_hyp_2840 K X d hadj hx hD w).2.2 hw hg
      obtain ⟨G, hG⟩ := h_step_hyp_31524 F K₀ h_mem_hyp_2840 O d h_ne_hyp_202 hd n ν B θ ch hA w _ e he h_mem_hyp_2074
      obtain ⟨G', hG', h_mem_hyp_1406⟩ := SchemesCurvesBasisNs.schemes_curves_le_lem_450 O d B θ ch combinatoricsGraphDef_90 hA hG
      exact ⟨G', fun _ => hG', fun _ => h_mem_hyp_1406⟩
    · exact ⟨0, fun h => absurd h hw, fun h => absurd h hw⟩
  choose IsNatDegLePred24 h_eq_hyp_696 using hB
  choose sumDef_210 h_mem_hyp_1064 using fun i => h_step_hyp_31704 F K₀ h_mem_hyp_2840 O d h_ne_hyp_202 hd (B i) (θ i) (hA.patch i)
  refine ⟨fun w j => algebraMap K₀ K (IsNatDegLePred24 w j),
    (Finset.univ.biUnion sumDef_210).image
      (fun W : ValuationSubring K₀ => (algebraMap K₀ K '' (W : Set K₀))),
    ?_, ?_⟩
  · intro w hw
    refine ⟨?_, fun j => (h_step_hyp_56674 _).2 ⟨_, rfl⟩⟩
    rw [(h_le_hyp_8554 F K₀ h_mem_hyp_2840 K X d hadj hx hD w).1]
    have h_closed_hyp_32 : {φ | MatrixLinearNs2330 d w φ} = (Submodule.span F (Set.range (IsNatDegLePred24 w)) : Set K₀) := by
      ext φ; exact ((h_eq_hyp_696 w).1 hw).2.1 φ
    rw [h_closed_hyp_32, SchemesCurvesBasisNs.submodule_eq_lem_436]; rfl
  intro v core_arithmetic_eq_lem_15176
  have h_step_hyp_49218 : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (core_arithmetic_eq_lem_15176 a).trans (hO a).symm
  refine ⟨fun w hw a U polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 => h_step_hyp_18034 F K₀ h_mem_hyp_2840 K X d hadj hx hD O n B θ h_ne_hyp_202 hA.patch w _ (IsNatDegLePred24 w)
    ((h_eq_hyp_696 w).1 hw) v h_step_hyp_49218 a U polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406, ?_⟩
  intro V hV
  set W := V.comap (algebraMap K₀ K) with h_eq_hyp_5796
  have h_iff_hyp_44 : ∀ f, f ∈ W ↔ algebraMap K₀ K f ∈ V := fun f => ValuationSubring.mem_comap
  have h_step_hyp_47076 : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := by
    intro a; rw [IsScalarTower.algebraMap_apply F ArtinGaloisStruct462 K, hV]; exact h_step_hyp_49218 a
  have h_det_mem_hyp_6 : WittSubspaceWeightNs2 O W := by
    intro a; rw [h_iff_hyp_44, ← IsScalarTower.algebraMap_apply]; exact h_step_hyp_47076 a
  set i := ch W with hi
  have h_mem_hyp_3230 : (B i : Set K₀) ⊆ W := hA.cover W h_det_mem_hyp_6
  have P := hA.patch i
  obtain ⟨c, h_step_hyp_42952, u, hθ⟩ := P.log W h_mem_hyp_3230
  have h_mem_hyp_2764 : algebraMap K₀ K (θ i) =
      algebraMap K₀ K c * (X.D (algebraMap K₀ K u) / algebraMap K₀ K u) := by
    rw [hθ, map_mul, map_div₀, hD]
  have h_ne_zero_hyp_1202 : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have h_mem_hyp_686 : ∀ w, 2 ≤ w → ∀ j, IsNatDegLePred24 w j / θ i ^ w ∈ B i := fun w hw j =>
    SchemesCurvesBasisNs.schemes_curves_mem_lem_200 O d B θ ((h_eq_hyp_696 w).1 hw) j i
  have mvpoly_poly_coeff_eq_lem_106 : ∀ w j, algebraMap K₀ K (IsNatDegLePred24 w j) / algebraMap K₀ K (θ i) ^ w =
      algebraMap K₀ K (IsNatDegLePred24 w j / θ i ^ w) := by
    intro w j; rw [map_div₀, map_pow]
  refine ⟨algebraMap K₀ K (θ i), h_ne_zero_hyp_1202,
    ⟨algebraMap K₀ K c, (h_iff_hyp_44 c).1 h_step_hyp_42952, algebraMap K₀ K u, by rw [pow_one]; exact h_mem_hyp_2764⟩, ?_, ?_⟩
  · intro w hw j
    rw [mvpoly_poly_coeff_eq_lem_106]; exact (h_iff_hyp_44 _).1 (h_mem_hyp_3230 (h_mem_hyp_686 w hw j))
  intro hT
  have h_norm_le_hyp_174 : W ∉ sumDef_210 i := by
    intro h_integrable_hyp_114
    apply hT
    have h_closed_hyp_32 : {φ ∈ V | C.WittSubspaceNs42 F φ} = algebraMap K₀ K '' (W : Set K₀) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, h_step_hyp_56674]
      constructor
      · rintro ⟨hφ, f, rfl⟩; exact ⟨f, (h_iff_hyp_44 f).2 hφ, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(h_iff_hyp_44 f).1 hf, f, rfl⟩
    rw [h_closed_hyp_32]
    exact Finset.mem_image.2 ⟨W, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h_integrable_hyp_114⟩, rfl⟩
  have polynomial_rings_eq_lem_148 := h_mem_hyp_1064 i W h_norm_le_hyp_174 h_det_mem_hyp_6 h_mem_hyp_3230
  have h_step_hyp_47996 : ∀ b ∈ B i, ∃ a : ArtinGaloisStruct462, algebraMap K₀ K b - algebraMap ArtinGaloisStruct462 K a ∈ V.nonunits := by
    intro b hb
    obtain ⟨p, matrix_linear_eq_lem_7668, hpb⟩ := polynomial_rings_eq_lem_148 b hb
    refine SchemesCurvesBasisNs.schemes_curves_mem_of_poly_lem O V (fun a => (h_step_hyp_47076 a).2 a.2) _ ((h_iff_hyp_44 b).1 (h_mem_hyp_3230 hb)) p matrix_linear_eq_lem_7668 ?_
    rw [h_eq_hyp_5796, SchemesCurvesBasisNs.schemes_curves_iff_lem_108] at hpb
    have heq : Polynomial.eval₂ ((algebraMap F K).comp O.subtype) (algebraMap K₀ K b) p =
        algebraMap K₀ K (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [IsScalarTower.algebraMap_apply F K₀ K]
      rfl
    rw [heq]; exact hpb
  refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := h_step_hyp_47996 _ (h_mem_hyp_686 w hw j)
    exact ⟨a, by rw [mvpoly_poly_coeff_eq_lem_106]; exact ha⟩
  have h_step_hyp_18622 : algebraMap K₀ K (IsNatDegLePred24 2 j) =
      algebraMap K₀ K (IsNatDegLePred24 2 j / θ i ^ 2) * algebraMap K₀ K (θ i) ^ 2 := by
    rw [← mvpoly_poly_coeff_eq_lem_106, div_mul_cancel₀ _ (pow_ne_zero _ h_ne_zero_hyp_1202)]
  have hq : algebraMap K₀ K (IsNatDegLePred24 2 j / θ i ^ 2) ∈ V := (h_iff_hyp_44 _).1 (h_mem_hyp_3230 (h_mem_hyp_686 2 le_rfl j))
  by_cases h_step_hyp_33510 : ∀ b ∈ B i, d b / θ i ∈ W.nonunits
  ·
    have h_mem_hyp_1406 : IsNatDegLePred24 2 j / θ i ^ 2 ∈ W.nonunits := (h_eq_hyp_696 2).2 le_rfl j hj W h_det_mem_hyp_6 h_step_hyp_33510
    rw [h_eq_hyp_5796, SchemesCurvesBasisNs.schemes_curves_iff_lem_108] at h_mem_hyp_1406
    have h2 := SchemesCurvesBasisNs.schemes_curves_mem_lem_44 V (V.pow_mem ((h_iff_hyp_44 c).1 h_step_hyp_42952) 2) h_mem_hyp_1406
    refine ⟨algebraMap K₀ K (IsNatDegLePred24 2 j / θ i ^ 2) * algebraMap K₀ K c ^ 2, ?_, algebraMap K₀ K u, ?_⟩
    · rw [mul_comm]; exact h2
    · beta_reduce; rw [h_step_hyp_18622, h_mem_hyp_2764]; ring
  ·
    push Not at h_step_hyp_33510
    obtain ⟨b, hb, core_arithmetic_prop_lem_3428⟩ := h_step_hyp_33510
    obtain ⟨a, ha⟩ := h_step_hyp_47996 b hb
    set u' := algebraMap K₀ K b - algebraMap ArtinGaloisStruct462 K a with hu'
    have h_step_hyp_36800 : X.D u' = algebraMap K₀ K (d b) := by
      rw [hu', map_sub, hD, Derivation.map_algebraMap, sub_zero]
    rw [h_eq_hyp_5796, SchemesCurvesBasisNs.schemes_curves_iff_lem_108] at core_arithmetic_prop_lem_3428
    obtain ⟨hs0, h_mem_hyp_2552⟩ := SchemesCurvesBasisNs.schemes_curves_mem_lem_356 V core_arithmetic_prop_lem_3428
    have hs : algebraMap K₀ K (d b / θ i) = X.D u' / algebraMap K₀ K (θ i) := by
      rw [map_div₀, h_step_hyp_36800]
    have h_ne_zero_hyp_638 : X.D u' ≠ 0 := by intro h0; apply hs0; rw [hs, h0, zero_div]
    have hu0 : u' ≠ 0 := by intro h0; apply h_ne_zero_hyp_638; rw [h0, map_zero]
    have hc' : u' * (algebraMap K₀ K (d b / θ i))⁻¹ ∈ V.nonunits := by
      rw [mul_comm]; exact SchemesCurvesBasisNs.schemes_curves_mem_lem_44 V h_mem_hyp_2552 ha
    have h_step_hyp_27092 : algebraMap K₀ K (θ i) =
        u' * (algebraMap K₀ K (d b / θ i))⁻¹ * (X.D u' / u') := by
      rw [hs]; field_simp
    have h1 := SchemesCurvesBasisNs.schemes_curves_mem_lem_44 V hq hc'
    have h2 := SchemesCurvesBasisNs.schemes_curves_mem_lem_44 V (ValuationSubring.nonunits_subset hc') h1
    refine ⟨algebraMap K₀ K (IsNatDegLePred24 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2, ?_,
      u', ?_⟩
    · have e : algebraMap K₀ K (IsNatDegLePred24 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2 =
          u' * (algebraMap K₀ K (d b / θ i))⁻¹ *
            (algebraMap K₀ K (IsNatDegLePred24 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹)) := by
        ring
      rw [e]; exact h2
    · beta_reduce; rw [h_step_hyp_18622, h_step_hyp_27092]; ring

end Arithmetic2.Parshin.Scheme
