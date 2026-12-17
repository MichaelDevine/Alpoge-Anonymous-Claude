import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace AuxNs1920

theorem aux_mem_lem_243 {K : Type} [Field K] (A : ValuationSubring K) {x y : K} (hx : x ∈ A)
    (hy : y ∈ A.nonunits) : x * y ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  have hx' := (A.valuation_le_one_iff x).2 hx
  calc A.valuation x * A.valuation y ≤ 1 * A.valuation y := by gcongr
    _ < 1 := by rwa [one_mul]

theorem comap_iff_of_ring_hom_lem_15 {K L : Type} [Field K] [Field L] (f : K →+* L) (V : ValuationSubring L)
    (x : K) : x ∈ (V.comap f).nonunits ↔ f x ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem aux_lem_27300 {K : Type} [Field K] (A : ValuationSubring K) {x : K}
    (hx : x ∉ A.nonunits) : x ≠ 0 ∧ x⁻¹ ∈ A := by
  rw [ValuationSubring.mem_nonunits_iff_or] at hx
  push Not at hx
  exact hx

theorem aux_lem_8155 {F K : Type} [Field F] [Field K] [Algebra F aux_sym_7787] [Algebra aux_sym_7787 K] [Algebra F K]
    [IsScalarTower F aux_sym_7787 K] (O : ValuationSubring F) (V : ValuationSubring K)
    (hV : ∀ a : O, algebraMap F K a ∈ V) (b : K) (hb : b ∈ V) (p : Polynomial O) (hp : p.Monic)
    (hpb : p.eval₂ ((algebraMap F K).comp O.subtype) b ∈ V.nonunits) :
    ∃ a : aux_sym_7787, b - algebraMap aux_sym_7787 K a ∈ V.nonunits := by
  set q := p.map ((algebraMap F aux_sym_7787).comp O.subtype) with hq
  have hqm : q.Monic := hp.map _
  have hcomp : (algebraMap aux_sym_7787 K).comp ((algebraMap F aux_sym_7787).comp O.subtype) =
      (algebraMap F K).comp O.subtype := by
    ext a; simp [IsScalarTower.algebraMap_apply F aux_sym_7787 K]
  have hsplit : q = (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (IsAlgClosed.splits q).eq_prod_roots_of_monic hqm
  have heval : p.eval₂ ((algebraMap F K).comp O.subtype) b =
      (q.roots.map fun r => b - algebraMap aux_sym_7787 K r).prod := by
    rw [← hcomp, ← Polynomial.eval₂_map, ← hq]
    conv_lhs => rw [hsplit]
    rw [Polynomial.eval₂_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    simp
  have aux_sym_5102 : ∀ r ∈ q.roots, algebraMap aux_sym_7787 K r ∈ V := by
    intro r hr
    have hr0 : q.eval r = 0 := (Polynomial.mem_roots hqm.ne_zero).1 hr
    let φ : O →+* V := ((algebraMap F K).comp O.subtype).codRestrict V.toSubring hV
    have hint : IsIntegral V (algebraMap aux_sym_7787 K r) := by
      refine ⟨p.map φ, hp.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have : (algebraMap V K).comp φ = (algebraMap F K).comp O.subtype := by
        ext a; rfl
      rw [this, ← hcomp, ← Polynomial.eval₂_map, ← hq]
      have h2 := Polynomial.hom_eval₂ q (RingHom.id aux_sym_7787) (algebraMap aux_sym_7787 K) r
      rw [RingHom.comp_id] at h2
      rw [← h2]
      change algebraMap aux_sym_7787 K (q.eval r) = 0
      simp [hr0]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hy]; exact y.2
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have aux_sym_3753 : V.valuation (q.roots.map fun r => b - algebraMap aux_sym_7787 K r).prod = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hmem : b - algebraMap aux_sym_7787 K r ∈ V := V.sub_mem hb (aux_sym_5102 r hr)
    have hle := (V.valuation_le_one_iff _).2 hmem
    have hnl : ¬ V.valuation (b - algebraMap aux_sym_7787 K r) < 1 := by
      rw [← ValuationSubring.mem_nonunits_iff]; exact aux_sym_8036 r
    exact le_antisymm hle (not_lt.1 hnl)
  rw [heval, ValuationSubring.mem_nonunits_iff, aux_sym_3753] at hpb
  exact lt_irrefl _ hpb


section basis

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (d : Derivation F K K) {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K)

theorem aux_sym_7997 {w N : ℕ} {G : Fin N → K} (hG : AuxNs146 O d B θ w G) (c : Fin N → O) (i : Fin n) :
    (∑ j, ((c j : O) : F) • G j) / θ i ^ w ∈ B i :=
  (hG.2.2 (fun j => (c j : F))).1 (fun j => (c j).2) i

theorem aux_mem_lem_1177 {w N : ℕ} {G : Fin N → K} (hG : AuxNs146 O d B θ w G) (j : Fin N)
    (i : Fin n) : G j / θ i ^ w ∈ B i := by
  have h := aux_sym_7997 O d B θ hG (Pi.single j 1) i
  have hs : ∑ k, (((Pi.single j 1 : Fin N → O) k : O) : F) • G k = G j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  rwa [hs] at h

theorem sum_lem_6 {N : ℕ} (G : Fin N → K) (γ : Matrix (Fin N) (Fin N) F) (c : Fin N → F) :
    ∑ j, c j • ∑ k, γ j k • G k = ∑ k, (Matrix.vecMul c γ) k • G k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
  exact Finset.sum_comm

theorem aux_sym_5609 {N : ℕ} (γ : Matrix (Fin N) (Fin N) O) (c : Fin N → F)
    (hc : ∀ j, c j ∈ O) (k : Fin N) : Matrix.vecMul c (γ.map (↑)) k ∈ O := by
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  exact O.sum_mem fun j _ => O.mul_mem _ _ (hc j) (γ j k).2

theorem sum_of_matrix_det_lem {w N : ℕ} {G : Fin N → K} (hG : AuxNs146 O d B θ w G)
    (γ : Matrix (Fin N) (Fin N) O) (hγ : IsUnit γ.det) :
    AuxNs146 O d B θ w (fun j => ∑ k, ((γ j k : O) : F) • G k) := by
  set h_step_31654 : Matrix (Fin N) (Fin N) F := γ.map (↑) with h_step_4862
  set h_step_22018 : Matrix (Fin N) (Fin N) F := γ⁻¹.map (↑) with h_step_44505
  have aux_sym_5060 : ∀ M M' : Matrix (Fin N) (Fin N) O,
      (M * M').map (fun x : O => (x : F)) = M.map (↑) * M'.map (↑) := fun M M' =>
    Matrix.map_mul (f := O.subtype)
  have h1 : h_step_31654 * h_step_22018 = 1 := by
    rw [h_step_4862, h_step_44505, ← aux_sym_5060, Matrix.mul_nonsing_inv _ hγ]; simp
  have h2 : h_step_22018 * h_step_31654 = 1 := by
    rw [h_step_4862, h_step_44505, ← aux_sym_5060, Matrix.nonsing_inv_mul _ hγ]; simp
  have hsum : ∀ c : Fin N → F, ∑ j, c j • (fun j => ∑ k, ((γ j k : O) : F) • G k) j =
      ∑ k, (Matrix.vecMul c h_step_31654) k • G k := fun c => sum_lem_6 G h_step_31654 c
  have h_step_14939 : ∀ c : Fin N → F, Matrix.vecMul (Matrix.vecMul c h_step_31654) h_step_22018 = c := by
    intro c; rw [Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  have h_step_40480 : ∀ c : Fin N → F, Matrix.vecMul (Matrix.vecMul c h_step_22018) h_step_31654 = c := by
    intro c; rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
  have h_step_26873 : ∀ φ, φ ∈ Submodule.span F (Set.range G) ↔
      φ ∈ Submodule.span F (Set.range fun j => ∑ k, ((γ j k : O) : F) • G k) := by
    intro φ
    rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨Matrix.vecMul b h_step_22018, by rw [hsum, h_step_40480]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨Matrix.vecMul c h_step_31654, (hsum c).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [hsum] at hc
    have h0 := Fintype.linearIndependent_iff.1 hG.1 _ hc
    have : Matrix.vecMul c h_step_31654 = 0 := funext h0
    intro j
    rw [← h_step_14939 c, this, Matrix.zero_vecMul]; rfl
  · intro φ
    rw [hG.2.1 φ, h_step_26873]
  · intro a
    rw [hsum, ← hG.2.2]
    constructor
    · intro ha k; exact aux_sym_5609 O γ a ha k
    · intro ha j
      rw [← h_step_14939 a]
      exact aux_sym_5609 O γ⁻¹ _ ha j

end basis


section lam

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (d : Derivation F K K) {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K)
  (ch : ValuationSubring K → Fin n)

def lam {N : ℕ} (G : Fin N → K) (w : ℕ) : Submodule O (Fin N → O) where
  carrier := {c | AuxNs6466 O d B θ ch (fun i => (∑ k, ((c k : O) : F) • G k) / θ i ^ w)}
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
    exact aux_mem_lem_243 W ((hW c).2 c.2) h1

theorem aux_le_lem_10210 (aux_sym_1012 : AuxNs464) {ν N w : ℕ} (hA : aux_decl_856 O d B θ ch ν)
    {G : Fin N → K} (hG : AuxNs146 O d B θ w G) :
    ∃ G' : Fin N → K, AuxNs146 O d B θ w G' ∧
      ∀ j : Fin N, ν ≤ j → AuxNs6466 O d B θ ch (fun i => G' j / θ i ^ w) := by
  obtain ⟨γ, hγ, aux_sym_10077⟩ := aux_sym_1012 O N ν (lam O d B θ ch G w) (by
    intro h
    obtain ⟨a, hu, aux_sym_6589⟩ := hA.count (fun k i => (∑ j, ((h k j : O) : F) • G j) / θ i ^ w)
      (fun k i => aux_sym_7997 O d B θ hG (h k) i)
    refine ⟨a, hu, ?_⟩
    change AuxNs6466 O d B θ ch (fun i => (∑ j, (((∑ k, a k • h k) j : O) : F) • G j) / θ i ^ w)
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
    rw [heq]; exact aux_sym_6589)
  exact ⟨_, sum_of_matrix_det_lem O d B θ hG γ hγ, fun j hj => aux_sym_10077 j hj⟩

end lam

theorem submodule_alg_hom_lem {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F aux_sym_7787] [Algebra K₀ K]
    [Algebra aux_sym_7787 K] [Algebra F K₀] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F aux_sym_7787 K]
    {N : ℕ} (G : Fin N → K₀) :
    Submodule.span aux_sym_7787 (algebraMap K₀ K '' (Submodule.span F (Set.range G) : Set K₀)) =
      Submodule.span aux_sym_7787 (Set.range (algebraMap K₀ K ∘ G)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have : algebraMap K₀ K (c j • G j) = algebraMap F aux_sym_7787 (c j) • algebraMap K₀ K (G j) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨G j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩

end AuxNs1920
theorem AuxNs1920 : auxDef_3153 := by
  intro h_step_47409 h_step_27805 aux_sym_1012 h_step_27958 h_step_30675 h_step_15932 F K₀ _ _ _ _ h_step_36822 K _ _ _ _ _ _ _ _ X d hadj hx hD n' C l O n ν
    B θ ch hg hO h_step_50180 hA
  have h_step_23611 : O ≠ ⊤ := by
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
  have hB : ∀ w, ∃ G : Fin (dim (AuxNs6291.aux_sym_2928 aux_sym_7787 K) w) → K₀,
      (2 ≤ w → AuxNs146 O d B θ w G) ∧
      (2 ≤ w → ∀ j : Fin (dim (AuxNs6291.aux_sym_2928 aux_sym_7787 K) w), ν ≤ j →
        AuxNs6466 O d B θ ch (fun i => G j / θ i ^ w)) := by
    intro w
    by_cases hw : 2 ≤ w
    · obtain ⟨e, he, h_step_26873⟩ := (h_step_30675 F K₀ h_step_36822 K X d hadj hx hD w).2.2 hw hg
      obtain ⟨G, hG⟩ := h_step_27805 F K₀ h_step_36822 O d h_step_23611 hd n ν B θ ch hA w _ e he h_step_26873
      obtain ⟨G', hG', h_step_17180⟩ := AuxNs1920.aux_le_lem_10210 O d B θ ch aux_sym_1012 hA hG
      exact ⟨G', fun _ => hG', fun _ => h_step_17180⟩
    · exact ⟨0, fun h => absurd h hw, fun h => absurd h hw⟩
  choose aux_sym_10304 h_step_4260 using hB
  choose aux_sym_3296 h_step_13241 using fun i => h_step_27958 F K₀ h_step_36822 O d h_step_23611 hd (B i) (θ i) (hA.patch i)
  refine ⟨fun w j => algebraMap K₀ K (aux_sym_10304 w j),
    (Finset.univ.biUnion aux_sym_3296).image
      (fun W : ValuationSubring K₀ => (algebraMap K₀ K '' (W : Set K₀))),
    ?_, ?_⟩
  · intro w hw
    refine ⟨?_, fun j => (h_step_50180 _).2 ⟨_, rfl⟩⟩
    rw [(h_step_30675 F K₀ h_step_36822 K X d hadj hx hD w).1]
    have h_step_10179 : {φ | aux_sym_8954 d w φ} = (Submodule.span F (Set.range (aux_sym_10304 w)) : Set K₀) := by
      ext φ; exact ((h_step_4260 w).1 hw).2.1 φ
    rw [h_step_10179, AuxNs1920.submodule_alg_hom_lem]; rfl
  intro v aux_sym_6589
  have h_step_43541 : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (aux_sym_6589 a).trans (hO a).symm
  refine ⟨fun w hw a U aux_sym_4153 aux_sym_2090 => h_step_15932 F K₀ h_step_36822 K X d hadj hx hD O n B θ h_step_23611 hA.patch w _ (aux_sym_10304 w)
    ((h_step_4260 w).1 hw) v h_step_43541 a U aux_sym_4153 aux_sym_2090, ?_⟩
  intro V hV
  set W := V.comap (algebraMap K₀ K) with h_step_33335
  have h_step_23287 : ∀ f, f ∈ W ↔ algebraMap K₀ K f ∈ V := fun f => ValuationSubring.mem_comap
  have h_step_41594 : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := by
    intro a; rw [IsScalarTower.algebraMap_apply F aux_sym_7787 K, hV]; exact h_step_43541 a
  have h_step_11963 : AuxNs4698 O W := by
    intro a; rw [h_step_23287, ← IsScalarTower.algebraMap_apply]; exact h_step_41594 a
  set i := ch W with hi
  have h_step_41714 : (B i : Set K₀) ⊆ W := hA.cover W h_step_11963
  have P := hA.patch i
  obtain ⟨c, h_step_37944, u, hθ⟩ := P.log W h_step_41714
  have h_step_35864 : algebraMap K₀ K (θ i) =
      algebraMap K₀ K c * (X.D (algebraMap K₀ K u) / algebraMap K₀ K u) := by
    rw [hθ, map_mul, map_div₀, hD]
  have h_step_33380 : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have h_step_8321 : ∀ w, 2 ≤ w → ∀ j, aux_sym_10304 w j / θ i ^ w ∈ B i := fun w hw j =>
    AuxNs1920.aux_mem_lem_1177 O d B θ ((h_step_4260 w).1 hw) j i
  have aux_sym_5060 : ∀ w j, algebraMap K₀ K (aux_sym_10304 w j) / algebraMap K₀ K (θ i) ^ w =
      algebraMap K₀ K (aux_sym_10304 w j / θ i ^ w) := by
    intro w j; rw [map_div₀, map_pow]
  refine ⟨algebraMap K₀ K (θ i), h_step_33380,
    ⟨algebraMap K₀ K c, (h_step_23287 c).1 h_step_37944, algebraMap K₀ K u, by rw [pow_one]; exact h_step_35864⟩, ?_, ?_⟩
  · intro w hw j
    rw [aux_sym_5060]; exact (h_step_23287 _).1 (h_step_41714 (h_step_8321 w hw j))
  intro hT
  have h_step_54597 : W ∉ aux_sym_3296 i := by
    intro h_step_34015
    apply hT
    have h_step_10179 : {φ ∈ V | C.AuxNs243 F φ} = algebraMap K₀ K '' (W : Set K₀) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, h_step_50180]
      constructor
      · rintro ⟨hφ, f, rfl⟩; exact ⟨f, (h_step_23287 f).2 hφ, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(h_step_23287 f).1 hf, f, rfl⟩
    rw [h_step_10179]
    exact Finset.mem_image.2 ⟨W, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h_step_34015⟩, rfl⟩
  have aux_sym_446 := h_step_13241 i W h_step_54597 h_step_11963 h_step_41714
  have h_step_42453 : ∀ b ∈ B i, ∃ a : aux_sym_7787, algebraMap K₀ K b - algebraMap aux_sym_7787 K a ∈ V.nonunits := by
    intro b hb
    obtain ⟨p, aux_sym_6094, hpb⟩ := aux_sym_446 b hb
    refine AuxNs1920.aux_lem_8155 O V (fun a => (h_step_41594 a).2 a.2) _ ((h_step_23287 b).1 (h_step_41714 hb)) p aux_sym_6094 ?_
    rw [h_step_33335, AuxNs1920.comap_iff_of_ring_hom_lem_15] at hpb
    have heq : Polynomial.eval₂ ((algebraMap F K).comp O.subtype) (algebraMap K₀ K b) p =
        algebraMap K₀ K (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [IsScalarTower.algebraMap_apply F K₀ K]
      rfl
    rw [heq]; exact hpb
  refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := h_step_42453 _ (h_step_8321 w hw j)
    exact ⟨a, by rw [aux_sym_5060]; exact ha⟩
  have h_step_16450 : algebraMap K₀ K (aux_sym_10304 2 j) =
      algebraMap K₀ K (aux_sym_10304 2 j / θ i ^ 2) * algebraMap K₀ K (θ i) ^ 2 := by
    rw [← aux_sym_5060, div_mul_cancel₀ _ (pow_ne_zero _ h_step_33380)]
  have hq : algebraMap K₀ K (aux_sym_10304 2 j / θ i ^ 2) ∈ V := (h_step_23287 _).1 (h_step_41714 (h_step_8321 2 le_rfl j))
  by_cases h_step_29503 : ∀ b ∈ B i, d b / θ i ∈ W.nonunits
  ·
    have h_step_17180 : aux_sym_10304 2 j / θ i ^ 2 ∈ W.nonunits := (h_step_4260 2).2 le_rfl j hj W h_step_11963 h_step_29503
    rw [h_step_33335, AuxNs1920.comap_iff_of_ring_hom_lem_15] at h_step_17180
    have h2 := AuxNs1920.aux_mem_lem_243 V (V.pow_mem ((h_step_23287 c).1 h_step_37944) 2) h_step_17180
    refine ⟨algebraMap K₀ K (aux_sym_10304 2 j / θ i ^ 2) * algebraMap K₀ K c ^ 2, ?_, algebraMap K₀ K u, ?_⟩
    · rw [mul_comm]; exact h2
    · beta_reduce; rw [h_step_16450, h_step_35864]; ring
  ·
    push Not at h_step_29503
    obtain ⟨b, hb, aux_sym_9715⟩ := h_step_29503
    obtain ⟨a, ha⟩ := h_step_42453 b hb
    set u' := algebraMap K₀ K b - algebraMap aux_sym_7787 K a with hu'
    have h_step_32482 : X.D u' = algebraMap K₀ K (d b) := by
      rw [hu', map_sub, hD, Derivation.map_algebraMap, sub_zero]
    rw [h_step_33335, AuxNs1920.comap_iff_of_ring_hom_lem_15] at aux_sym_9715
    obtain ⟨hs0, h_step_32981⟩ := AuxNs1920.aux_lem_27300 V aux_sym_9715
    have hs : algebraMap K₀ K (d b / θ i) = X.D u' / algebraMap K₀ K (θ i) := by
      rw [map_div₀, h_step_32482]
    have h_step_18347 : X.D u' ≠ 0 := by intro h0; apply hs0; rw [hs, h0, zero_div]
    have hu0 : u' ≠ 0 := by intro h0; apply h_step_18347; rw [h0, map_zero]
    have hc' : u' * (algebraMap K₀ K (d b / θ i))⁻¹ ∈ V.nonunits := by
      rw [mul_comm]; exact AuxNs1920.aux_mem_lem_243 V h_step_32981 ha
    have h_step_23956 : algebraMap K₀ K (θ i) =
        u' * (algebraMap K₀ K (d b / θ i))⁻¹ * (X.D u' / u') := by
      rw [hs]; field_simp
    have h1 := AuxNs1920.aux_mem_lem_243 V hq hc'
    have h2 := AuxNs1920.aux_mem_lem_243 V (ValuationSubring.nonunits_subset hc') h1
    refine ⟨algebraMap K₀ K (aux_sym_10304 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2, ?_,
      u', ?_⟩
    · have e : algebraMap K₀ K (aux_sym_10304 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2 =
          u' * (algebraMap K₀ K (d b / θ i))⁻¹ *
            (algebraMap K₀ K (aux_sym_10304 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹)) := by
        ring
      rw [e]; exact h2
    · beta_reduce; rw [h_step_16450, h_step_23956]; ring

end aux_sym_5167.AuxNs6225.Scheme
